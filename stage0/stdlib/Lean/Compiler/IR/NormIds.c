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
lean_object* v_size_18_; lean_object* v_k_19_; lean_object* v_v_20_; lean_object* v_l_21_; lean_object* v_r_22_; lean_object* v___x_24_; uint8_t v_isShared_25_; uint8_t v_isSharedCheck_285_; 
v_size_18_ = lean_ctor_get(v_t_17_, 0);
v_k_19_ = lean_ctor_get(v_t_17_, 1);
v_v_20_ = lean_ctor_get(v_t_17_, 2);
v_l_21_ = lean_ctor_get(v_t_17_, 3);
v_r_22_ = lean_ctor_get(v_t_17_, 4);
v_isSharedCheck_285_ = !lean_is_exclusive(v_t_17_);
if (v_isSharedCheck_285_ == 0)
{
v___x_24_ = v_t_17_;
v_isShared_25_ = v_isSharedCheck_285_;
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
v_isShared_25_ = v_isSharedCheck_285_;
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
lean_object* v___x_45_; uint8_t v_isShared_46_; uint8_t v_isSharedCheck_98_; 
lean_inc(v_r_35_);
lean_inc(v_v_33_);
lean_inc(v_k_32_);
lean_inc(v_size_31_);
v_isSharedCheck_98_ = !lean_is_exclusive(v_impl_28_);
if (v_isSharedCheck_98_ == 0)
{
lean_object* v_unused_99_; lean_object* v_unused_100_; lean_object* v_unused_101_; lean_object* v_unused_102_; lean_object* v_unused_103_; 
v_unused_99_ = lean_ctor_get(v_impl_28_, 4);
lean_dec(v_unused_99_);
v_unused_100_ = lean_ctor_get(v_impl_28_, 3);
lean_dec(v_unused_100_);
v_unused_101_ = lean_ctor_get(v_impl_28_, 2);
lean_dec(v_unused_101_);
v_unused_102_ = lean_ctor_get(v_impl_28_, 1);
lean_dec(v_unused_102_);
v_unused_103_ = lean_ctor_get(v_impl_28_, 0);
lean_dec(v_unused_103_);
v___x_45_ = v_impl_28_;
v_isShared_46_ = v_isSharedCheck_98_;
goto v_resetjp_44_;
}
else
{
lean_dec(v_impl_28_);
v___x_45_ = lean_box(0);
v_isShared_46_ = v_isSharedCheck_98_;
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
v___x_89_ = lean_nat_add(v___x_29_, v_size_30_);
v___x_90_ = lean_nat_add(v___x_89_, v_size_31_);
lean_dec(v_size_31_);
v___x_91_ = lean_nat_add(v___x_89_, v_size_47_);
lean_dec(v___x_89_);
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
lean_object* v_reuseFailAlloc_97_; 
v_reuseFailAlloc_97_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_97_, 0, v___x_91_);
lean_ctor_set(v_reuseFailAlloc_97_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_97_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_97_, 3, v_l_21_);
lean_ctor_set(v_reuseFailAlloc_97_, 4, v_l_34_);
v___x_93_ = v_reuseFailAlloc_97_;
goto v_reusejp_92_;
}
v_reusejp_92_:
{
lean_object* v___x_95_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_r_35_);
lean_ctor_set(v___x_24_, 3, v___x_93_);
lean_ctor_set(v___x_24_, 2, v_v_33_);
lean_ctor_set(v___x_24_, 1, v_k_32_);
lean_ctor_set(v___x_24_, 0, v___x_90_);
v___x_95_ = v___x_24_;
goto v_reusejp_94_;
}
else
{
lean_object* v_reuseFailAlloc_96_; 
v_reuseFailAlloc_96_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_96_, 0, v___x_90_);
lean_ctor_set(v_reuseFailAlloc_96_, 1, v_k_32_);
lean_ctor_set(v_reuseFailAlloc_96_, 2, v_v_33_);
lean_ctor_set(v_reuseFailAlloc_96_, 3, v___x_93_);
lean_ctor_set(v_reuseFailAlloc_96_, 4, v_r_35_);
v___x_95_ = v_reuseFailAlloc_96_;
goto v_reusejp_94_;
}
v_reusejp_94_:
{
return v___x_95_;
}
}
}
}
}
}
else
{
lean_object* v_l_104_; 
v_l_104_ = lean_ctor_get(v_impl_28_, 3);
lean_inc(v_l_104_);
if (!lean_is_scalar(v_l_104_))
{
lean_object* v_r_105_; lean_object* v_k_106_; lean_object* v_v_107_; lean_object* v___x_109_; uint8_t v_isShared_110_; uint8_t v_isSharedCheck_130_; 
v_r_105_ = lean_ctor_get(v_impl_28_, 4);
v_k_106_ = lean_ctor_get(v_impl_28_, 1);
v_v_107_ = lean_ctor_get(v_impl_28_, 2);
v_isSharedCheck_130_ = !lean_is_exclusive(v_impl_28_);
if (v_isSharedCheck_130_ == 0)
{
lean_object* v_unused_131_; lean_object* v_unused_132_; 
v_unused_131_ = lean_ctor_get(v_impl_28_, 3);
lean_dec(v_unused_131_);
v_unused_132_ = lean_ctor_get(v_impl_28_, 0);
lean_dec(v_unused_132_);
v___x_109_ = v_impl_28_;
v_isShared_110_ = v_isSharedCheck_130_;
goto v_resetjp_108_;
}
else
{
lean_inc(v_r_105_);
lean_inc(v_v_107_);
lean_inc(v_k_106_);
lean_dec(v_impl_28_);
v___x_109_ = lean_box(0);
v_isShared_110_ = v_isSharedCheck_130_;
goto v_resetjp_108_;
}
v_resetjp_108_:
{
lean_object* v_k_111_; lean_object* v_v_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_126_; 
v_k_111_ = lean_ctor_get(v_l_104_, 1);
v_v_112_ = lean_ctor_get(v_l_104_, 2);
v_isSharedCheck_126_ = !lean_is_exclusive(v_l_104_);
if (v_isSharedCheck_126_ == 0)
{
lean_object* v_unused_127_; lean_object* v_unused_128_; lean_object* v_unused_129_; 
v_unused_127_ = lean_ctor_get(v_l_104_, 4);
lean_dec(v_unused_127_);
v_unused_128_ = lean_ctor_get(v_l_104_, 3);
lean_dec(v_unused_128_);
v_unused_129_ = lean_ctor_get(v_l_104_, 0);
lean_dec(v_unused_129_);
v___x_114_ = v_l_104_;
v_isShared_115_ = v_isSharedCheck_126_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_v_112_);
lean_inc(v_k_111_);
lean_dec(v_l_104_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_126_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v___x_116_; lean_object* v___x_118_; 
v___x_116_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_105_, 2);
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 4, v_r_105_);
lean_ctor_set(v___x_114_, 3, v_r_105_);
lean_ctor_set(v___x_114_, 2, v_v_20_);
lean_ctor_set(v___x_114_, 1, v_k_19_);
lean_ctor_set(v___x_114_, 0, v___x_29_);
v___x_118_ = v___x_114_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v___x_29_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_125_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_125_, 3, v_r_105_);
lean_ctor_set(v_reuseFailAlloc_125_, 4, v_r_105_);
v___x_118_ = v_reuseFailAlloc_125_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
lean_object* v___x_120_; 
lean_inc(v_r_105_);
if (v_isShared_110_ == 0)
{
lean_ctor_set(v___x_109_, 3, v_r_105_);
lean_ctor_set(v___x_109_, 0, v___x_29_);
v___x_120_ = v___x_109_;
goto v_reusejp_119_;
}
else
{
lean_object* v_reuseFailAlloc_124_; 
v_reuseFailAlloc_124_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_124_, 0, v___x_29_);
lean_ctor_set(v_reuseFailAlloc_124_, 1, v_k_106_);
lean_ctor_set(v_reuseFailAlloc_124_, 2, v_v_107_);
lean_ctor_set(v_reuseFailAlloc_124_, 3, v_r_105_);
lean_ctor_set(v_reuseFailAlloc_124_, 4, v_r_105_);
v___x_120_ = v_reuseFailAlloc_124_;
goto v_reusejp_119_;
}
v_reusejp_119_:
{
lean_object* v___x_122_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v___x_120_);
lean_ctor_set(v___x_24_, 3, v___x_118_);
lean_ctor_set(v___x_24_, 2, v_v_112_);
lean_ctor_set(v___x_24_, 1, v_k_111_);
lean_ctor_set(v___x_24_, 0, v___x_116_);
v___x_122_ = v___x_24_;
goto v_reusejp_121_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v___x_116_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v_k_111_);
lean_ctor_set(v_reuseFailAlloc_123_, 2, v_v_112_);
lean_ctor_set(v_reuseFailAlloc_123_, 3, v___x_118_);
lean_ctor_set(v_reuseFailAlloc_123_, 4, v___x_120_);
v___x_122_ = v_reuseFailAlloc_123_;
goto v_reusejp_121_;
}
v_reusejp_121_:
{
return v___x_122_;
}
}
}
}
}
}
else
{
lean_object* v_r_133_; 
v_r_133_ = lean_ctor_get(v_impl_28_, 4);
lean_inc(v_r_133_);
if (!lean_is_scalar(v_r_133_))
{
lean_object* v_k_134_; lean_object* v_v_135_; lean_object* v___x_137_; uint8_t v_isShared_138_; uint8_t v_isSharedCheck_146_; 
v_k_134_ = lean_ctor_get(v_impl_28_, 1);
v_v_135_ = lean_ctor_get(v_impl_28_, 2);
v_isSharedCheck_146_ = !lean_is_exclusive(v_impl_28_);
if (v_isSharedCheck_146_ == 0)
{
lean_object* v_unused_147_; lean_object* v_unused_148_; lean_object* v_unused_149_; 
v_unused_147_ = lean_ctor_get(v_impl_28_, 4);
lean_dec(v_unused_147_);
v_unused_148_ = lean_ctor_get(v_impl_28_, 3);
lean_dec(v_unused_148_);
v_unused_149_ = lean_ctor_get(v_impl_28_, 0);
lean_dec(v_unused_149_);
v___x_137_ = v_impl_28_;
v_isShared_138_ = v_isSharedCheck_146_;
goto v_resetjp_136_;
}
else
{
lean_inc(v_v_135_);
lean_inc(v_k_134_);
lean_dec(v_impl_28_);
v___x_137_ = lean_box(0);
v_isShared_138_ = v_isSharedCheck_146_;
goto v_resetjp_136_;
}
v_resetjp_136_:
{
lean_object* v___x_139_; lean_object* v___x_141_; 
v___x_139_ = lean_unsigned_to_nat(3u);
if (v_isShared_138_ == 0)
{
lean_ctor_set(v___x_137_, 4, v_l_104_);
lean_ctor_set(v___x_137_, 2, v_v_20_);
lean_ctor_set(v___x_137_, 1, v_k_19_);
lean_ctor_set(v___x_137_, 0, v___x_29_);
v___x_141_ = v___x_137_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v___x_29_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_145_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_145_, 3, v_l_104_);
lean_ctor_set(v_reuseFailAlloc_145_, 4, v_l_104_);
v___x_141_ = v_reuseFailAlloc_145_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
lean_object* v___x_143_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_r_133_);
lean_ctor_set(v___x_24_, 3, v___x_141_);
lean_ctor_set(v___x_24_, 2, v_v_135_);
lean_ctor_set(v___x_24_, 1, v_k_134_);
lean_ctor_set(v___x_24_, 0, v___x_139_);
v___x_143_ = v___x_24_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_144_; 
v_reuseFailAlloc_144_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_144_, 0, v___x_139_);
lean_ctor_set(v_reuseFailAlloc_144_, 1, v_k_134_);
lean_ctor_set(v_reuseFailAlloc_144_, 2, v_v_135_);
lean_ctor_set(v_reuseFailAlloc_144_, 3, v___x_141_);
lean_ctor_set(v_reuseFailAlloc_144_, 4, v_r_133_);
v___x_143_ = v_reuseFailAlloc_144_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
return v___x_143_;
}
}
}
}
else
{
lean_object* v___x_150_; lean_object* v___x_152_; 
v___x_150_ = lean_unsigned_to_nat(2u);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_impl_28_);
lean_ctor_set(v___x_24_, 3, v_r_133_);
lean_ctor_set(v___x_24_, 0, v___x_150_);
v___x_152_ = v___x_24_;
goto v_reusejp_151_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v___x_150_);
lean_ctor_set(v_reuseFailAlloc_153_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_153_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_153_, 3, v_r_133_);
lean_ctor_set(v_reuseFailAlloc_153_, 4, v_impl_28_);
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
}
else
{
lean_object* v___x_155_; 
lean_dec(v_v_20_);
lean_dec(v_k_19_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 2, v_v_16_);
lean_ctor_set(v___x_24_, 1, v_k_15_);
v___x_155_ = v___x_24_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v_size_18_);
lean_ctor_set(v_reuseFailAlloc_156_, 1, v_k_15_);
lean_ctor_set(v_reuseFailAlloc_156_, 2, v_v_16_);
lean_ctor_set(v_reuseFailAlloc_156_, 3, v_l_21_);
lean_ctor_set(v_reuseFailAlloc_156_, 4, v_r_22_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
return v___x_155_;
}
}
}
else
{
lean_object* v_impl_157_; lean_object* v___x_158_; 
lean_dec(v_size_18_);
v_impl_157_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_k_15_, v_v_16_, v_l_21_);
v___x_158_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_22_))
{
lean_object* v_size_159_; lean_object* v_size_160_; lean_object* v_k_161_; lean_object* v_v_162_; lean_object* v_l_163_; lean_object* v_r_164_; lean_object* v___x_165_; lean_object* v___x_166_; uint8_t v___x_167_; 
v_size_159_ = lean_ctor_get(v_r_22_, 0);
v_size_160_ = lean_ctor_get(v_impl_157_, 0);
v_k_161_ = lean_ctor_get(v_impl_157_, 1);
v_v_162_ = lean_ctor_get(v_impl_157_, 2);
v_l_163_ = lean_ctor_get(v_impl_157_, 3);
v_r_164_ = lean_ctor_get(v_impl_157_, 4);
lean_inc(v_r_164_);
v___x_165_ = lean_unsigned_to_nat(3u);
v___x_166_ = lean_nat_mul(v___x_165_, v_size_159_);
v___x_167_ = lean_nat_dec_lt(v___x_166_, v_size_160_);
lean_dec(v___x_166_);
if (v___x_167_ == 0)
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_171_; 
lean_dec(v_r_164_);
v___x_168_ = lean_nat_add(v___x_158_, v_size_160_);
v___x_169_ = lean_nat_add(v___x_168_, v_size_159_);
lean_dec(v___x_168_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 3, v_impl_157_);
lean_ctor_set(v___x_24_, 0, v___x_169_);
v___x_171_ = v___x_24_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v___x_169_);
lean_ctor_set(v_reuseFailAlloc_172_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_172_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_172_, 3, v_impl_157_);
lean_ctor_set(v_reuseFailAlloc_172_, 4, v_r_22_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
else
{
lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_229_; 
lean_inc(v_l_163_);
lean_inc(v_v_162_);
lean_inc(v_k_161_);
lean_inc(v_size_160_);
v_isSharedCheck_229_ = !lean_is_exclusive(v_impl_157_);
if (v_isSharedCheck_229_ == 0)
{
lean_object* v_unused_230_; lean_object* v_unused_231_; lean_object* v_unused_232_; lean_object* v_unused_233_; lean_object* v_unused_234_; 
v_unused_230_ = lean_ctor_get(v_impl_157_, 4);
lean_dec(v_unused_230_);
v_unused_231_ = lean_ctor_get(v_impl_157_, 3);
lean_dec(v_unused_231_);
v_unused_232_ = lean_ctor_get(v_impl_157_, 2);
lean_dec(v_unused_232_);
v_unused_233_ = lean_ctor_get(v_impl_157_, 1);
lean_dec(v_unused_233_);
v_unused_234_ = lean_ctor_get(v_impl_157_, 0);
lean_dec(v_unused_234_);
v___x_174_ = v_impl_157_;
v_isShared_175_ = v_isSharedCheck_229_;
goto v_resetjp_173_;
}
else
{
lean_dec(v_impl_157_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_229_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
lean_object* v_size_176_; lean_object* v_size_177_; lean_object* v_k_178_; lean_object* v_v_179_; lean_object* v_l_180_; lean_object* v_r_181_; lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v_size_176_ = lean_ctor_get(v_l_163_, 0);
v_size_177_ = lean_ctor_get(v_r_164_, 0);
v_k_178_ = lean_ctor_get(v_r_164_, 1);
v_v_179_ = lean_ctor_get(v_r_164_, 2);
v_l_180_ = lean_ctor_get(v_r_164_, 3);
v_r_181_ = lean_ctor_get(v_r_164_, 4);
v___x_182_ = lean_unsigned_to_nat(2u);
v___x_183_ = lean_nat_mul(v___x_182_, v_size_176_);
v___x_184_ = lean_nat_dec_lt(v_size_177_, v___x_183_);
lean_dec(v___x_183_);
if (v___x_184_ == 0)
{
lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_213_; 
lean_inc(v_r_181_);
lean_inc(v_l_180_);
lean_inc(v_v_179_);
lean_inc(v_k_178_);
v_isSharedCheck_213_ = !lean_is_exclusive(v_r_164_);
if (v_isSharedCheck_213_ == 0)
{
lean_object* v_unused_214_; lean_object* v_unused_215_; lean_object* v_unused_216_; lean_object* v_unused_217_; lean_object* v_unused_218_; 
v_unused_214_ = lean_ctor_get(v_r_164_, 4);
lean_dec(v_unused_214_);
v_unused_215_ = lean_ctor_get(v_r_164_, 3);
lean_dec(v_unused_215_);
v_unused_216_ = lean_ctor_get(v_r_164_, 2);
lean_dec(v_unused_216_);
v_unused_217_ = lean_ctor_get(v_r_164_, 1);
lean_dec(v_unused_217_);
v_unused_218_ = lean_ctor_get(v_r_164_, 0);
lean_dec(v_unused_218_);
v___x_186_ = v_r_164_;
v_isShared_187_ = v_isSharedCheck_213_;
goto v_resetjp_185_;
}
else
{
lean_dec(v_r_164_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_213_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___y_191_; lean_object* v___y_192_; lean_object* v___y_193_; lean_object* v___x_201_; lean_object* v___y_203_; 
v___x_188_ = lean_nat_add(v___x_158_, v_size_160_);
lean_dec(v_size_160_);
v___x_189_ = lean_nat_add(v___x_188_, v_size_159_);
lean_dec(v___x_188_);
v___x_201_ = lean_nat_add(v___x_158_, v_size_176_);
if (!lean_is_scalar(v_l_180_))
{
lean_object* v_size_211_; 
v_size_211_ = lean_ctor_get(v_l_180_, 0);
lean_inc(v_size_211_);
v___y_203_ = v_size_211_;
goto v___jp_202_;
}
else
{
lean_object* v___x_212_; 
v___x_212_ = lean_unsigned_to_nat(0u);
v___y_203_ = v___x_212_;
goto v___jp_202_;
}
v___jp_190_:
{
lean_object* v___x_194_; lean_object* v___x_196_; 
v___x_194_ = lean_nat_add(v___y_192_, v___y_193_);
lean_dec(v___y_193_);
lean_dec(v___y_192_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 4, v_r_22_);
lean_ctor_set(v___x_186_, 3, v_r_181_);
lean_ctor_set(v___x_186_, 2, v_v_20_);
lean_ctor_set(v___x_186_, 1, v_k_19_);
lean_ctor_set(v___x_186_, 0, v___x_194_);
v___x_196_ = v___x_186_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_200_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_200_, 3, v_r_181_);
lean_ctor_set(v_reuseFailAlloc_200_, 4, v_r_22_);
v___x_196_ = v_reuseFailAlloc_200_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
lean_object* v___x_198_; 
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 4, v___x_196_);
lean_ctor_set(v___x_174_, 3, v___y_191_);
lean_ctor_set(v___x_174_, 2, v_v_179_);
lean_ctor_set(v___x_174_, 1, v_k_178_);
lean_ctor_set(v___x_174_, 0, v___x_189_);
v___x_198_ = v___x_174_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_189_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v_k_178_);
lean_ctor_set(v_reuseFailAlloc_199_, 2, v_v_179_);
lean_ctor_set(v_reuseFailAlloc_199_, 3, v___y_191_);
lean_ctor_set(v_reuseFailAlloc_199_, 4, v___x_196_);
v___x_198_ = v_reuseFailAlloc_199_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
return v___x_198_;
}
}
}
v___jp_202_:
{
lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_204_ = lean_nat_add(v___x_201_, v___y_203_);
lean_dec(v___y_203_);
lean_dec(v___x_201_);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_l_180_);
lean_ctor_set(v___x_24_, 3, v_l_163_);
lean_ctor_set(v___x_24_, 2, v_v_162_);
lean_ctor_set(v___x_24_, 1, v_k_161_);
lean_ctor_set(v___x_24_, 0, v___x_204_);
v___x_206_ = v___x_24_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v___x_204_);
lean_ctor_set(v_reuseFailAlloc_210_, 1, v_k_161_);
lean_ctor_set(v_reuseFailAlloc_210_, 2, v_v_162_);
lean_ctor_set(v_reuseFailAlloc_210_, 3, v_l_163_);
lean_ctor_set(v_reuseFailAlloc_210_, 4, v_l_180_);
v___x_206_ = v_reuseFailAlloc_210_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
lean_object* v___x_207_; 
v___x_207_ = lean_nat_add(v___x_158_, v_size_159_);
if (!lean_is_scalar(v_r_181_))
{
lean_object* v_size_208_; 
v_size_208_ = lean_ctor_get(v_r_181_, 0);
lean_inc(v_size_208_);
v___y_191_ = v___x_206_;
v___y_192_ = v___x_207_;
v___y_193_ = v_size_208_;
goto v___jp_190_;
}
else
{
lean_object* v___x_209_; 
v___x_209_ = lean_unsigned_to_nat(0u);
v___y_191_ = v___x_206_;
v___y_192_ = v___x_207_;
v___y_193_ = v___x_209_;
goto v___jp_190_;
}
}
}
}
}
else
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_224_; 
v___x_219_ = lean_nat_add(v___x_158_, v_size_160_);
lean_dec(v_size_160_);
v___x_220_ = lean_nat_add(v___x_219_, v_size_159_);
lean_dec(v___x_219_);
v___x_221_ = lean_nat_add(v___x_158_, v_size_159_);
v___x_222_ = lean_nat_add(v___x_221_, v_size_177_);
lean_dec(v___x_221_);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 4, v_r_22_);
lean_ctor_set(v___x_174_, 3, v_r_164_);
lean_ctor_set(v___x_174_, 2, v_v_20_);
lean_ctor_set(v___x_174_, 1, v_k_19_);
lean_ctor_set(v___x_174_, 0, v___x_222_);
v___x_224_ = v___x_174_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_228_; 
v_reuseFailAlloc_228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_228_, 0, v___x_222_);
lean_ctor_set(v_reuseFailAlloc_228_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_228_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_228_, 3, v_r_164_);
lean_ctor_set(v_reuseFailAlloc_228_, 4, v_r_22_);
v___x_224_ = v_reuseFailAlloc_228_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
lean_object* v___x_226_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v___x_224_);
lean_ctor_set(v___x_24_, 3, v_l_163_);
lean_ctor_set(v___x_24_, 2, v_v_162_);
lean_ctor_set(v___x_24_, 1, v_k_161_);
lean_ctor_set(v___x_24_, 0, v___x_220_);
v___x_226_ = v___x_24_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v___x_220_);
lean_ctor_set(v_reuseFailAlloc_227_, 1, v_k_161_);
lean_ctor_set(v_reuseFailAlloc_227_, 2, v_v_162_);
lean_ctor_set(v_reuseFailAlloc_227_, 3, v_l_163_);
lean_ctor_set(v_reuseFailAlloc_227_, 4, v___x_224_);
v___x_226_ = v_reuseFailAlloc_227_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
return v___x_226_;
}
}
}
}
}
}
else
{
lean_object* v_l_235_; 
v_l_235_ = lean_ctor_get(v_impl_157_, 3);
if (!lean_is_scalar(v_l_235_))
{
lean_object* v_r_236_; lean_object* v_k_237_; lean_object* v_v_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_249_; 
lean_inc_ref(v_l_235_);
v_r_236_ = lean_ctor_get(v_impl_157_, 4);
v_k_237_ = lean_ctor_get(v_impl_157_, 1);
v_v_238_ = lean_ctor_get(v_impl_157_, 2);
v_isSharedCheck_249_ = !lean_is_exclusive(v_impl_157_);
if (v_isSharedCheck_249_ == 0)
{
lean_object* v_unused_250_; lean_object* v_unused_251_; 
v_unused_250_ = lean_ctor_get(v_impl_157_, 3);
lean_dec(v_unused_250_);
v_unused_251_ = lean_ctor_get(v_impl_157_, 0);
lean_dec(v_unused_251_);
v___x_240_ = v_impl_157_;
v_isShared_241_ = v_isSharedCheck_249_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_r_236_);
lean_inc(v_v_238_);
lean_inc(v_k_237_);
lean_dec(v_impl_157_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_249_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_242_; lean_object* v___x_244_; 
v___x_242_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_236_);
if (v_isShared_241_ == 0)
{
lean_ctor_set(v___x_240_, 3, v_r_236_);
lean_ctor_set(v___x_240_, 2, v_v_20_);
lean_ctor_set(v___x_240_, 1, v_k_19_);
lean_ctor_set(v___x_240_, 0, v___x_158_);
v___x_244_ = v___x_240_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_248_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_248_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_248_, 3, v_r_236_);
lean_ctor_set(v_reuseFailAlloc_248_, 4, v_r_236_);
v___x_244_ = v_reuseFailAlloc_248_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
lean_object* v___x_246_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v___x_244_);
lean_ctor_set(v___x_24_, 3, v_l_235_);
lean_ctor_set(v___x_24_, 2, v_v_238_);
lean_ctor_set(v___x_24_, 1, v_k_237_);
lean_ctor_set(v___x_24_, 0, v___x_242_);
v___x_246_ = v___x_24_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v___x_242_);
lean_ctor_set(v_reuseFailAlloc_247_, 1, v_k_237_);
lean_ctor_set(v_reuseFailAlloc_247_, 2, v_v_238_);
lean_ctor_set(v_reuseFailAlloc_247_, 3, v_l_235_);
lean_ctor_set(v_reuseFailAlloc_247_, 4, v___x_244_);
v___x_246_ = v_reuseFailAlloc_247_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
return v___x_246_;
}
}
}
}
else
{
lean_object* v_r_252_; 
v_r_252_ = lean_ctor_get(v_impl_157_, 4);
lean_inc(v_r_252_);
if (!lean_is_scalar(v_r_252_))
{
lean_object* v_k_253_; lean_object* v_v_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_277_; 
lean_inc(v_l_235_);
v_k_253_ = lean_ctor_get(v_impl_157_, 1);
v_v_254_ = lean_ctor_get(v_impl_157_, 2);
v_isSharedCheck_277_ = !lean_is_exclusive(v_impl_157_);
if (v_isSharedCheck_277_ == 0)
{
lean_object* v_unused_278_; lean_object* v_unused_279_; lean_object* v_unused_280_; 
v_unused_278_ = lean_ctor_get(v_impl_157_, 4);
lean_dec(v_unused_278_);
v_unused_279_ = lean_ctor_get(v_impl_157_, 3);
lean_dec(v_unused_279_);
v_unused_280_ = lean_ctor_get(v_impl_157_, 0);
lean_dec(v_unused_280_);
v___x_256_ = v_impl_157_;
v_isShared_257_ = v_isSharedCheck_277_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_v_254_);
lean_inc(v_k_253_);
lean_dec(v_impl_157_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_277_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v_k_258_; lean_object* v_v_259_; lean_object* v___x_261_; uint8_t v_isShared_262_; uint8_t v_isSharedCheck_273_; 
v_k_258_ = lean_ctor_get(v_r_252_, 1);
v_v_259_ = lean_ctor_get(v_r_252_, 2);
v_isSharedCheck_273_ = !lean_is_exclusive(v_r_252_);
if (v_isSharedCheck_273_ == 0)
{
lean_object* v_unused_274_; lean_object* v_unused_275_; lean_object* v_unused_276_; 
v_unused_274_ = lean_ctor_get(v_r_252_, 4);
lean_dec(v_unused_274_);
v_unused_275_ = lean_ctor_get(v_r_252_, 3);
lean_dec(v_unused_275_);
v_unused_276_ = lean_ctor_get(v_r_252_, 0);
lean_dec(v_unused_276_);
v___x_261_ = v_r_252_;
v_isShared_262_ = v_isSharedCheck_273_;
goto v_resetjp_260_;
}
else
{
lean_inc(v_v_259_);
lean_inc(v_k_258_);
lean_dec(v_r_252_);
v___x_261_ = lean_box(0);
v_isShared_262_ = v_isSharedCheck_273_;
goto v_resetjp_260_;
}
v_resetjp_260_:
{
lean_object* v___x_263_; lean_object* v___x_265_; 
v___x_263_ = lean_unsigned_to_nat(3u);
if (v_isShared_262_ == 0)
{
lean_ctor_set(v___x_261_, 4, v_l_235_);
lean_ctor_set(v___x_261_, 3, v_l_235_);
lean_ctor_set(v___x_261_, 2, v_v_254_);
lean_ctor_set(v___x_261_, 1, v_k_253_);
lean_ctor_set(v___x_261_, 0, v___x_158_);
v___x_265_ = v___x_261_;
goto v_reusejp_264_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v_k_253_);
lean_ctor_set(v_reuseFailAlloc_272_, 2, v_v_254_);
lean_ctor_set(v_reuseFailAlloc_272_, 3, v_l_235_);
lean_ctor_set(v_reuseFailAlloc_272_, 4, v_l_235_);
v___x_265_ = v_reuseFailAlloc_272_;
goto v_reusejp_264_;
}
v_reusejp_264_:
{
lean_object* v___x_267_; 
if (v_isShared_257_ == 0)
{
lean_ctor_set(v___x_256_, 4, v_l_235_);
lean_ctor_set(v___x_256_, 2, v_v_20_);
lean_ctor_set(v___x_256_, 1, v_k_19_);
lean_ctor_set(v___x_256_, 0, v___x_158_);
v___x_267_ = v___x_256_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v___x_158_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_271_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_271_, 3, v_l_235_);
lean_ctor_set(v_reuseFailAlloc_271_, 4, v_l_235_);
v___x_267_ = v_reuseFailAlloc_271_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
lean_object* v___x_269_; 
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v___x_267_);
lean_ctor_set(v___x_24_, 3, v___x_265_);
lean_ctor_set(v___x_24_, 2, v_v_259_);
lean_ctor_set(v___x_24_, 1, v_k_258_);
lean_ctor_set(v___x_24_, 0, v___x_263_);
v___x_269_ = v___x_24_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v___x_263_);
lean_ctor_set(v_reuseFailAlloc_270_, 1, v_k_258_);
lean_ctor_set(v_reuseFailAlloc_270_, 2, v_v_259_);
lean_ctor_set(v_reuseFailAlloc_270_, 3, v___x_265_);
lean_ctor_set(v_reuseFailAlloc_270_, 4, v___x_267_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
}
}
}
}
else
{
lean_object* v___x_281_; lean_object* v___x_283_; 
v___x_281_ = lean_unsigned_to_nat(2u);
if (v_isShared_25_ == 0)
{
lean_ctor_set(v___x_24_, 4, v_r_252_);
lean_ctor_set(v___x_24_, 3, v_impl_157_);
lean_ctor_set(v___x_24_, 0, v___x_281_);
v___x_283_ = v___x_24_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_284_; 
v_reuseFailAlloc_284_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_284_, 0, v___x_281_);
lean_ctor_set(v_reuseFailAlloc_284_, 1, v_k_19_);
lean_ctor_set(v_reuseFailAlloc_284_, 2, v_v_20_);
lean_ctor_set(v_reuseFailAlloc_284_, 3, v_impl_157_);
lean_ctor_set(v_reuseFailAlloc_284_, 4, v_r_252_);
v___x_283_ = v_reuseFailAlloc_284_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
return v___x_283_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_286_ = lean_unsigned_to_nat(1u);
v___x_287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_287_, 0, v___x_286_);
lean_ctor_set(v___x_287_, 1, v_k_15_);
lean_ctor_set(v___x_287_, 2, v_v_16_);
lean_ctor_set(v___x_287_, 3, v_t_17_);
lean_ctor_set(v___x_287_, 4, v_t_17_);
return v___x_287_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkId(lean_object* v_id_288_, lean_object* v_a_289_){
_start:
{
uint8_t v___x_290_; 
v___x_290_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___redArg(v_id_288_, v_a_289_);
if (v___x_290_ == 0)
{
uint8_t v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_291_ = 1;
v___x_292_ = lean_box(0);
v___x_293_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_id_288_, v___x_292_, v_a_289_);
v___x_294_ = lean_box(v___x_291_);
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
lean_ctor_set(v___x_295_, 1, v___x_293_);
return v___x_295_;
}
else
{
uint8_t v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
lean_dec(v_id_288_);
v___x_296_ = 0;
v___x_297_ = lean_box(v___x_296_);
v___x_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
lean_ctor_set(v___x_298_, 1, v_a_289_);
return v___x_298_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0(lean_object* v_00_u03b2_299_, lean_object* v_k_300_, lean_object* v_t_301_){
_start:
{
uint8_t v___x_302_; 
v___x_302_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___redArg(v_k_300_, v_t_301_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0___boxed(lean_object* v_00_u03b2_303_, lean_object* v_k_304_, lean_object* v_t_305_){
_start:
{
uint8_t v_res_306_; lean_object* v_r_307_; 
v_res_306_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_IR_UniqueIds_checkId_spec__0(v_00_u03b2_303_, v_k_304_, v_t_305_);
lean_dec(v_t_305_);
lean_dec(v_k_304_);
v_r_307_ = lean_box(v_res_306_);
return v_r_307_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1(lean_object* v_00_u03b2_308_, lean_object* v_k_309_, lean_object* v_v_310_, lean_object* v_t_311_, lean_object* v_hl_312_){
_start:
{
lean_object* v___x_313_; 
v___x_313_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_k_309_, v_v_310_, v_t_311_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkParams_spec__0(lean_object* v_as_314_, size_t v_i_315_, size_t v_stop_316_, lean_object* v___y_317_){
_start:
{
uint8_t v___x_318_; 
v___x_318_ = lean_usize_dec_eq(v_i_315_, v_stop_316_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; lean_object* v_x_320_; lean_object* v___x_321_; lean_object* v_fst_322_; uint8_t v___x_323_; 
v___x_319_ = lean_array_uget_borrowed(v_as_314_, v_i_315_);
v_x_320_ = lean_ctor_get(v___x_319_, 0);
lean_inc(v_x_320_);
v___x_321_ = l_Lean_IR_UniqueIds_checkId(v_x_320_, v___y_317_);
v_fst_322_ = lean_ctor_get(v___x_321_, 0);
v___x_323_ = lean_unbox(v_fst_322_);
if (v___x_323_ == 0)
{
lean_object* v_snd_324_; lean_object* v___x_326_; uint8_t v_isShared_327_; uint8_t v_isSharedCheck_333_; 
v_snd_324_ = lean_ctor_get(v___x_321_, 1);
v_isSharedCheck_333_ = !lean_is_exclusive(v___x_321_);
if (v_isSharedCheck_333_ == 0)
{
lean_object* v_unused_334_; 
v_unused_334_ = lean_ctor_get(v___x_321_, 0);
lean_dec(v_unused_334_);
v___x_326_ = v___x_321_;
v_isShared_327_ = v_isSharedCheck_333_;
goto v_resetjp_325_;
}
else
{
lean_inc(v_snd_324_);
lean_dec(v___x_321_);
v___x_326_ = lean_box(0);
v_isShared_327_ = v_isSharedCheck_333_;
goto v_resetjp_325_;
}
v_resetjp_325_:
{
uint8_t v___x_328_; lean_object* v___x_329_; lean_object* v___x_331_; 
v___x_328_ = 1;
v___x_329_ = lean_box(v___x_328_);
if (v_isShared_327_ == 0)
{
lean_ctor_set(v___x_326_, 0, v___x_329_);
v___x_331_ = v___x_326_;
goto v_reusejp_330_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v___x_329_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_snd_324_);
v___x_331_ = v_reuseFailAlloc_332_;
goto v_reusejp_330_;
}
v_reusejp_330_:
{
return v___x_331_;
}
}
}
else
{
lean_object* v_snd_335_; size_t v___x_336_; size_t v___x_337_; 
v_snd_335_ = lean_ctor_get(v___x_321_, 1);
lean_inc(v_snd_335_);
lean_dec_ref(v___x_321_);
v___x_336_ = ((size_t)1ULL);
v___x_337_ = lean_usize_add(v_i_315_, v___x_336_);
v_i_315_ = v___x_337_;
v___y_317_ = v_snd_335_;
goto _start;
}
}
else
{
uint8_t v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_339_ = 0;
v___x_340_ = lean_box(v___x_339_);
v___x_341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_341_, 0, v___x_340_);
lean_ctor_set(v___x_341_, 1, v___y_317_);
return v___x_341_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkParams_spec__0___boxed(lean_object* v_as_342_, lean_object* v_i_343_, lean_object* v_stop_344_, lean_object* v___y_345_){
_start:
{
size_t v_i_boxed_346_; size_t v_stop_boxed_347_; lean_object* v_res_348_; 
v_i_boxed_346_ = lean_unbox_usize(v_i_343_);
lean_dec(v_i_343_);
v_stop_boxed_347_ = lean_unbox_usize(v_stop_344_);
lean_dec(v_stop_344_);
v_res_348_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkParams_spec__0(v_as_342_, v_i_boxed_346_, v_stop_boxed_347_, v___y_345_);
lean_dec_ref(v_as_342_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkParams(lean_object* v_ps_349_, lean_object* v_a_350_){
_start:
{
lean_object* v___y_352_; lean_object* v___x_356_; lean_object* v___x_357_; uint8_t v___x_358_; 
v___x_356_ = lean_unsigned_to_nat(0u);
v___x_357_ = lean_array_get_size(v_ps_349_);
v___x_358_ = lean_nat_dec_lt(v___x_356_, v___x_357_);
if (v___x_358_ == 0)
{
v___y_352_ = v_a_350_;
goto v___jp_351_;
}
else
{
if (v___x_358_ == 0)
{
v___y_352_ = v_a_350_;
goto v___jp_351_;
}
else
{
size_t v___x_359_; size_t v___x_360_; lean_object* v___x_361_; lean_object* v_fst_362_; uint8_t v___x_363_; 
v___x_359_ = ((size_t)0ULL);
v___x_360_ = lean_usize_of_nat(v___x_357_);
v___x_361_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkParams_spec__0(v_ps_349_, v___x_359_, v___x_360_, v_a_350_);
v_fst_362_ = lean_ctor_get(v___x_361_, 0);
v___x_363_ = lean_unbox(v_fst_362_);
if (v___x_363_ == 0)
{
lean_object* v_snd_364_; 
v_snd_364_ = lean_ctor_get(v___x_361_, 1);
lean_inc(v_snd_364_);
lean_dec_ref(v___x_361_);
v___y_352_ = v_snd_364_;
goto v___jp_351_;
}
else
{
lean_object* v_snd_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_374_; 
v_snd_365_ = lean_ctor_get(v___x_361_, 1);
v_isSharedCheck_374_ = !lean_is_exclusive(v___x_361_);
if (v_isSharedCheck_374_ == 0)
{
lean_object* v_unused_375_; 
v_unused_375_ = lean_ctor_get(v___x_361_, 0);
lean_dec(v_unused_375_);
v___x_367_ = v___x_361_;
v_isShared_368_ = v_isSharedCheck_374_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_snd_365_);
lean_dec(v___x_361_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_374_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
uint8_t v___x_369_; lean_object* v___x_370_; lean_object* v___x_372_; 
v___x_369_ = 0;
v___x_370_ = lean_box(v___x_369_);
if (v_isShared_368_ == 0)
{
lean_ctor_set(v___x_367_, 0, v___x_370_);
v___x_372_ = v___x_367_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v___x_370_);
lean_ctor_set(v_reuseFailAlloc_373_, 1, v_snd_365_);
v___x_372_ = v_reuseFailAlloc_373_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
return v___x_372_;
}
}
}
}
}
v___jp_351_:
{
uint8_t v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; 
v___x_353_ = 1;
v___x_354_ = lean_box(v___x_353_);
v___x_355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
lean_ctor_set(v___x_355_, 1, v___y_352_);
return v___x_355_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkParams___boxed(lean_object* v_ps_376_, lean_object* v_a_377_){
_start:
{
lean_object* v_res_378_; 
v_res_378_ = l_Lean_IR_UniqueIds_checkParams(v_ps_376_, v_a_377_);
lean_dec_ref(v_ps_376_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkFnBody(lean_object* v_x_379_, lean_object* v_a_380_){
_start:
{
lean_object* v___y_382_; 
switch(lean_obj_tag(v_x_379_))
{
case 0:
{
lean_object* v_x_386_; lean_object* v_b_387_; lean_object* v___x_388_; lean_object* v_fst_389_; uint8_t v___x_390_; 
v_x_386_ = lean_ctor_get(v_x_379_, 0);
lean_inc(v_x_386_);
v_b_387_ = lean_ctor_get(v_x_379_, 3);
lean_inc(v_b_387_);
lean_dec_ref_known(v_x_379_, 4);
v___x_388_ = l_Lean_IR_UniqueIds_checkId(v_x_386_, v_a_380_);
v_fst_389_ = lean_ctor_get(v___x_388_, 0);
v___x_390_ = lean_unbox(v_fst_389_);
if (v___x_390_ == 0)
{
lean_dec(v_b_387_);
return v___x_388_;
}
else
{
lean_object* v_snd_391_; 
v_snd_391_ = lean_ctor_get(v___x_388_, 1);
lean_inc(v_snd_391_);
lean_dec_ref(v___x_388_);
v_x_379_ = v_b_387_;
v_a_380_ = v_snd_391_;
goto _start;
}
}
case 1:
{
lean_object* v_j_393_; lean_object* v_xs_394_; lean_object* v_b_395_; lean_object* v___x_396_; lean_object* v_fst_397_; uint8_t v___x_398_; 
v_j_393_ = lean_ctor_get(v_x_379_, 0);
lean_inc(v_j_393_);
v_xs_394_ = lean_ctor_get(v_x_379_, 1);
lean_inc_ref(v_xs_394_);
v_b_395_ = lean_ctor_get(v_x_379_, 3);
lean_inc(v_b_395_);
lean_dec_ref_known(v_x_379_, 4);
v___x_396_ = l_Lean_IR_UniqueIds_checkId(v_j_393_, v_a_380_);
v_fst_397_ = lean_ctor_get(v___x_396_, 0);
v___x_398_ = lean_unbox(v_fst_397_);
if (v___x_398_ == 0)
{
lean_dec(v_b_395_);
lean_dec_ref(v_xs_394_);
return v___x_396_;
}
else
{
lean_object* v_snd_399_; lean_object* v___x_400_; lean_object* v_fst_401_; uint8_t v___x_402_; 
v_snd_399_ = lean_ctor_get(v___x_396_, 1);
lean_inc(v_snd_399_);
lean_dec_ref(v___x_396_);
v___x_400_ = l_Lean_IR_UniqueIds_checkParams(v_xs_394_, v_snd_399_);
lean_dec_ref(v_xs_394_);
v_fst_401_ = lean_ctor_get(v___x_400_, 0);
v___x_402_ = lean_unbox(v_fst_401_);
if (v___x_402_ == 0)
{
lean_dec(v_b_395_);
return v___x_400_;
}
else
{
lean_object* v_snd_403_; 
v_snd_403_ = lean_ctor_get(v___x_400_, 1);
lean_inc(v_snd_403_);
lean_dec_ref(v___x_400_);
v_x_379_ = v_b_395_;
v_a_380_ = v_snd_403_;
goto _start;
}
}
}
case 9:
{
lean_object* v_cs_405_; lean_object* v___x_406_; lean_object* v___x_407_; uint8_t v___x_408_; 
v_cs_405_ = lean_ctor_get(v_x_379_, 3);
lean_inc_ref(v_cs_405_);
lean_dec_ref_known(v_x_379_, 4);
v___x_406_ = lean_unsigned_to_nat(0u);
v___x_407_ = lean_array_get_size(v_cs_405_);
v___x_408_ = lean_nat_dec_lt(v___x_406_, v___x_407_);
if (v___x_408_ == 0)
{
lean_dec_ref(v_cs_405_);
v___y_382_ = v_a_380_;
goto v___jp_381_;
}
else
{
if (v___x_408_ == 0)
{
lean_dec_ref(v_cs_405_);
v___y_382_ = v_a_380_;
goto v___jp_381_;
}
else
{
size_t v___x_409_; size_t v___x_410_; lean_object* v___x_411_; lean_object* v_fst_412_; uint8_t v___x_413_; 
v___x_409_ = ((size_t)0ULL);
v___x_410_ = lean_usize_of_nat(v___x_407_);
v___x_411_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkFnBody_spec__0(v_cs_405_, v___x_409_, v___x_410_, v_a_380_);
lean_dec_ref(v_cs_405_);
v_fst_412_ = lean_ctor_get(v___x_411_, 0);
v___x_413_ = lean_unbox(v_fst_412_);
if (v___x_413_ == 0)
{
lean_object* v_snd_414_; 
v_snd_414_ = lean_ctor_get(v___x_411_, 1);
lean_inc(v_snd_414_);
lean_dec_ref(v___x_411_);
v___y_382_ = v_snd_414_;
goto v___jp_381_;
}
else
{
lean_object* v_snd_415_; lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_424_; 
v_snd_415_ = lean_ctor_get(v___x_411_, 1);
v_isSharedCheck_424_ = !lean_is_exclusive(v___x_411_);
if (v_isSharedCheck_424_ == 0)
{
lean_object* v_unused_425_; 
v_unused_425_ = lean_ctor_get(v___x_411_, 0);
lean_dec(v_unused_425_);
v___x_417_ = v___x_411_;
v_isShared_418_ = v_isSharedCheck_424_;
goto v_resetjp_416_;
}
else
{
lean_inc(v_snd_415_);
lean_dec(v___x_411_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_424_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
uint8_t v___x_419_; lean_object* v___x_420_; lean_object* v___x_422_; 
v___x_419_ = 0;
v___x_420_ = lean_box(v___x_419_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 0, v___x_420_);
v___x_422_ = v___x_417_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v_snd_415_);
v___x_422_ = v_reuseFailAlloc_423_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
return v___x_422_;
}
}
}
}
}
}
default: 
{
uint8_t v___x_426_; 
v___x_426_ = l_Lean_IR_FnBody_isTerminal(v_x_379_);
if (v___x_426_ == 0)
{
lean_object* v___x_427_; 
v___x_427_ = l_Lean_IR_FnBody_body(v_x_379_);
lean_dec(v_x_379_);
v_x_379_ = v___x_427_;
goto _start;
}
else
{
lean_object* v___x_429_; lean_object* v___x_430_; 
lean_dec(v_x_379_);
v___x_429_ = lean_box(v___x_426_);
v___x_430_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_430_, 0, v___x_429_);
lean_ctor_set(v___x_430_, 1, v_a_380_);
return v___x_430_;
}
}
}
v___jp_381_:
{
uint8_t v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_383_ = 1;
v___x_384_ = lean_box(v___x_383_);
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v___x_384_);
lean_ctor_set(v___x_385_, 1, v___y_382_);
return v___x_385_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkFnBody_spec__0(lean_object* v_as_431_, size_t v_i_432_, size_t v_stop_433_, lean_object* v___y_434_){
_start:
{
uint8_t v___x_435_; 
v___x_435_ = lean_usize_dec_eq(v_i_432_, v_stop_433_);
if (v___x_435_ == 0)
{
lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v_fst_439_; uint8_t v___x_440_; 
v___x_436_ = lean_array_uget_borrowed(v_as_431_, v_i_432_);
v___x_437_ = l_Lean_IR_Alt_body(v___x_436_);
v___x_438_ = l_Lean_IR_UniqueIds_checkFnBody(v___x_437_, v___y_434_);
v_fst_439_ = lean_ctor_get(v___x_438_, 0);
v___x_440_ = lean_unbox(v_fst_439_);
if (v___x_440_ == 0)
{
lean_object* v_snd_441_; lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_450_; 
v_snd_441_ = lean_ctor_get(v___x_438_, 1);
v_isSharedCheck_450_ = !lean_is_exclusive(v___x_438_);
if (v_isSharedCheck_450_ == 0)
{
lean_object* v_unused_451_; 
v_unused_451_ = lean_ctor_get(v___x_438_, 0);
lean_dec(v_unused_451_);
v___x_443_ = v___x_438_;
v_isShared_444_ = v_isSharedCheck_450_;
goto v_resetjp_442_;
}
else
{
lean_inc(v_snd_441_);
lean_dec(v___x_438_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_450_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
uint8_t v___x_445_; lean_object* v___x_446_; lean_object* v___x_448_; 
v___x_445_ = 1;
v___x_446_ = lean_box(v___x_445_);
if (v_isShared_444_ == 0)
{
lean_ctor_set(v___x_443_, 0, v___x_446_);
v___x_448_ = v___x_443_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v___x_446_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v_snd_441_);
v___x_448_ = v_reuseFailAlloc_449_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
return v___x_448_;
}
}
}
else
{
lean_object* v_snd_452_; size_t v___x_453_; size_t v___x_454_; 
v_snd_452_ = lean_ctor_get(v___x_438_, 1);
lean_inc(v_snd_452_);
lean_dec_ref(v___x_438_);
v___x_453_ = ((size_t)1ULL);
v___x_454_ = lean_usize_add(v_i_432_, v___x_453_);
v_i_432_ = v___x_454_;
v___y_434_ = v_snd_452_;
goto _start;
}
}
else
{
uint8_t v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_456_ = 0;
v___x_457_ = lean_box(v___x_456_);
v___x_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_458_, 0, v___x_457_);
lean_ctor_set(v___x_458_, 1, v___y_434_);
return v___x_458_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkFnBody_spec__0___boxed(lean_object* v_as_459_, lean_object* v_i_460_, lean_object* v_stop_461_, lean_object* v___y_462_){
_start:
{
size_t v_i_boxed_463_; size_t v_stop_boxed_464_; lean_object* v_res_465_; 
v_i_boxed_463_ = lean_unbox_usize(v_i_460_);
lean_dec(v_i_460_);
v_stop_boxed_464_ = lean_unbox_usize(v_stop_461_);
lean_dec(v_stop_461_);
v_res_465_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_IR_UniqueIds_checkFnBody_spec__0(v_as_459_, v_i_boxed_463_, v_stop_boxed_464_, v___y_462_);
lean_dec_ref(v_as_459_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_UniqueIds_checkDecl(lean_object* v_x_466_, lean_object* v_a_467_){
_start:
{
if (lean_ptr_tag(v_x_466_) == 0)
{
lean_object* v_xs_468_; lean_object* v_body_469_; lean_object* v___x_470_; lean_object* v_fst_471_; uint8_t v___x_472_; 
v_xs_468_ = lean_ctor_get(v_x_466_, 1);
lean_inc_ref(v_xs_468_);
v_body_469_ = lean_ctor_get(v_x_466_, 3);
lean_inc(v_body_469_);
lean_dec_ref_known(v_x_466_, 5);
v___x_470_ = l_Lean_IR_UniqueIds_checkParams(v_xs_468_, v_a_467_);
lean_dec_ref(v_xs_468_);
v_fst_471_ = lean_ctor_get(v___x_470_, 0);
v___x_472_ = lean_unbox(v_fst_471_);
if (v___x_472_ == 0)
{
lean_dec(v_body_469_);
return v___x_470_;
}
else
{
lean_object* v_snd_473_; lean_object* v___x_474_; 
v_snd_473_ = lean_ctor_get(v___x_470_, 1);
lean_inc(v_snd_473_);
lean_dec_ref(v___x_470_);
v___x_474_ = l_Lean_IR_UniqueIds_checkFnBody(v_body_469_, v_snd_473_);
return v___x_474_;
}
}
else
{
lean_object* v_xs_475_; lean_object* v___x_476_; 
v_xs_475_ = lean_ctor_get(v_x_466_, 1);
lean_inc_ref(v_xs_475_);
lean_dec_ref_known(v_x_466_, 4);
v___x_476_ = l_Lean_IR_UniqueIds_checkParams(v_xs_475_, v_a_467_);
lean_dec_ref(v_xs_475_);
return v___x_476_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_IR_Decl_uniqueIds(lean_object* v_d_477_){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v_fst_480_; uint8_t v___x_481_; 
v___x_478_ = lean_box(1);
v___x_479_ = l_Lean_IR_UniqueIds_checkDecl(v_d_477_, v___x_478_);
v_fst_480_ = lean_ctor_get(v___x_479_, 0);
lean_inc(v_fst_480_);
lean_dec_ref(v___x_479_);
v___x_481_ = lean_unbox(v_fst_480_);
lean_dec(v_fst_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_uniqueIds___boxed(lean_object* v_d_482_){
_start:
{
uint8_t v_res_483_; lean_object* v_r_484_; 
v_res_483_ = l_Lean_IR_Decl_uniqueIds(v_d_482_);
v_r_484_ = lean_box(v_res_483_);
return v_r_484_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg(lean_object* v_t_485_, lean_object* v_k_486_){
_start:
{
if (!lean_is_scalar(v_t_485_))
{
lean_object* v_k_487_; lean_object* v_v_488_; lean_object* v_l_489_; lean_object* v_r_490_; uint8_t v___x_491_; 
v_k_487_ = lean_ctor_get(v_t_485_, 1);
v_v_488_ = lean_ctor_get(v_t_485_, 2);
v_l_489_ = lean_ctor_get(v_t_485_, 3);
v_r_490_ = lean_ctor_get(v_t_485_, 4);
v___x_491_ = lean_nat_dec_lt(v_k_486_, v_k_487_);
if (v___x_491_ == 0)
{
uint8_t v___x_492_; 
v___x_492_ = lean_nat_dec_eq(v_k_486_, v_k_487_);
if (v___x_492_ == 0)
{
v_t_485_ = v_r_490_;
goto _start;
}
else
{
lean_object* v___x_494_; 
lean_inc(v_v_488_);
v___x_494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_494_, 0, v_v_488_);
return v___x_494_;
}
}
else
{
v_t_485_ = v_l_489_;
goto _start;
}
}
else
{
lean_object* v___x_496_; 
v___x_496_ = lean_box(0);
return v___x_496_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg___boxed(lean_object* v_t_497_, lean_object* v_k_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg(v_t_497_, v_k_498_);
lean_dec(v_k_498_);
lean_dec(v_t_497_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normIndex(lean_object* v_x_500_, lean_object* v_m_501_){
_start:
{
lean_object* v___x_502_; 
v___x_502_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg(v_m_501_, v_x_500_);
if (!lean_is_scalar(v___x_502_))
{
lean_object* v_val_503_; 
v_val_503_ = lean_ctor_get(v___x_502_, 0);
lean_inc(v_val_503_);
lean_dec_ref_known(v___x_502_, 1);
return v_val_503_;
}
else
{
lean_inc(v_x_500_);
return v_x_500_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normIndex___boxed(lean_object* v_x_504_, lean_object* v_m_505_){
_start:
{
lean_object* v_res_506_; 
v_res_506_ = l_Lean_IR_NormalizeIds_normIndex(v_x_504_, v_m_505_);
lean_dec(v_m_505_);
lean_dec(v_x_504_);
return v_res_506_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0(lean_object* v_00_u03b4_507_, lean_object* v_t_508_, lean_object* v_k_509_){
_start:
{
lean_object* v___x_510_; 
v___x_510_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___redArg(v_t_508_, v_k_509_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0___boxed(lean_object* v_00_u03b4_511_, lean_object* v_t_512_, lean_object* v_k_513_){
_start:
{
lean_object* v_res_514_; 
v_res_514_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_IR_NormalizeIds_normIndex_spec__0(v_00_u03b4_511_, v_t_512_, v_k_513_);
lean_dec(v_k_513_);
lean_dec(v_t_512_);
return v_res_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normVar(lean_object* v_x_515_, lean_object* v_a_516_){
_start:
{
lean_object* v___x_517_; 
v___x_517_ = l_Lean_IR_NormalizeIds_normIndex(v_x_515_, v_a_516_);
return v___x_517_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normVar___boxed(lean_object* v_x_518_, lean_object* v_a_519_){
_start:
{
lean_object* v_res_520_; 
v_res_520_ = l_Lean_IR_NormalizeIds_normVar(v_x_518_, v_a_519_);
lean_dec(v_a_519_);
lean_dec(v_x_518_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normJP(lean_object* v_x_521_, lean_object* v_a_522_){
_start:
{
lean_object* v___x_523_; 
v___x_523_ = l_Lean_IR_NormalizeIds_normIndex(v_x_521_, v_a_522_);
return v___x_523_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normJP___boxed(lean_object* v_x_524_, lean_object* v_a_525_){
_start:
{
lean_object* v_res_526_; 
v_res_526_ = l_Lean_IR_NormalizeIds_normJP(v_x_524_, v_a_525_);
lean_dec(v_a_525_);
lean_dec(v_x_524_);
return v_res_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArg(lean_object* v_x_527_, lean_object* v_a_528_){
_start:
{
if (!lean_is_scalar(v_x_527_))
{
lean_object* v_id_529_; lean_object* v___x_531_; uint8_t v_isShared_532_; uint8_t v_isSharedCheck_537_; 
v_id_529_ = lean_ctor_get(v_x_527_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v_x_527_);
if (v_isSharedCheck_537_ == 0)
{
v___x_531_ = v_x_527_;
v_isShared_532_ = v_isSharedCheck_537_;
goto v_resetjp_530_;
}
else
{
lean_inc(v_id_529_);
lean_dec(v_x_527_);
v___x_531_ = lean_box(0);
v_isShared_532_ = v_isSharedCheck_537_;
goto v_resetjp_530_;
}
v_resetjp_530_:
{
lean_object* v___x_533_; lean_object* v___x_535_; 
v___x_533_ = l_Lean_IR_NormalizeIds_normIndex(v_id_529_, v_a_528_);
lean_dec(v_id_529_);
if (v_isShared_532_ == 0)
{
lean_ctor_set(v___x_531_, 0, v___x_533_);
v___x_535_ = v___x_531_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v___x_533_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
else
{
return v_x_527_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArg___boxed(lean_object* v_x_538_, lean_object* v_a_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_Lean_IR_NormalizeIds_normArg(v_x_538_, v_a_539_);
lean_dec(v_a_539_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normArgs_spec__0(lean_object* v_m_541_, size_t v_sz_542_, size_t v_i_543_, lean_object* v_bs_544_){
_start:
{
uint8_t v___x_545_; 
v___x_545_ = lean_usize_dec_lt(v_i_543_, v_sz_542_);
if (v___x_545_ == 0)
{
return v_bs_544_;
}
else
{
lean_object* v_v_546_; lean_object* v___x_547_; lean_object* v_bs_x27_548_; lean_object* v___x_549_; size_t v___x_550_; size_t v___x_551_; lean_object* v___x_552_; 
v_v_546_ = lean_array_uget(v_bs_544_, v_i_543_);
v___x_547_ = lean_unsigned_to_nat(0u);
v_bs_x27_548_ = lean_array_uset(v_bs_544_, v_i_543_, v___x_547_);
v___x_549_ = l_Lean_IR_NormalizeIds_normArg(v_v_546_, v_m_541_);
v___x_550_ = ((size_t)1ULL);
v___x_551_ = lean_usize_add(v_i_543_, v___x_550_);
v___x_552_ = lean_array_uset(v_bs_x27_548_, v_i_543_, v___x_549_);
v_i_543_ = v___x_551_;
v_bs_544_ = v___x_552_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normArgs_spec__0___boxed(lean_object* v_m_554_, lean_object* v_sz_555_, lean_object* v_i_556_, lean_object* v_bs_557_){
_start:
{
size_t v_sz_boxed_558_; size_t v_i_boxed_559_; lean_object* v_res_560_; 
v_sz_boxed_558_ = lean_unbox_usize(v_sz_555_);
lean_dec(v_sz_555_);
v_i_boxed_559_ = lean_unbox_usize(v_i_556_);
lean_dec(v_i_556_);
v_res_560_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normArgs_spec__0(v_m_554_, v_sz_boxed_558_, v_i_boxed_559_, v_bs_557_);
lean_dec(v_m_554_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArgs(lean_object* v_as_561_, lean_object* v_m_562_){
_start:
{
size_t v_sz_563_; size_t v___x_564_; lean_object* v___x_565_; 
v_sz_563_ = lean_array_size(v_as_561_);
v___x_564_ = ((size_t)0ULL);
v___x_565_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normArgs_spec__0(v_m_562_, v_sz_563_, v___x_564_, v_as_561_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normArgs___boxed(lean_object* v_as_566_, lean_object* v_m_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l_Lean_IR_NormalizeIds_normArgs(v_as_566_, v_m_567_);
lean_dec(v_m_567_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normExpr(lean_object* v_x_569_, lean_object* v_x_570_){
_start:
{
switch(lean_ptr_tag(v_x_569_))
{
case 0:
{
lean_object* v_i_571_; lean_object* v_ys_572_; lean_object* v___x_574_; uint8_t v_isShared_575_; uint8_t v_isSharedCheck_580_; 
v_i_571_ = lean_ctor_get(v_x_569_, 0);
v_ys_572_ = lean_ctor_get(v_x_569_, 1);
v_isSharedCheck_580_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_580_ == 0)
{
v___x_574_ = v_x_569_;
v_isShared_575_ = v_isSharedCheck_580_;
goto v_resetjp_573_;
}
else
{
lean_inc(v_ys_572_);
lean_inc(v_i_571_);
lean_dec(v_x_569_);
v___x_574_ = lean_box(0);
v_isShared_575_ = v_isSharedCheck_580_;
goto v_resetjp_573_;
}
v_resetjp_573_:
{
lean_object* v___x_576_; lean_object* v___x_578_; 
v___x_576_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_572_, v_x_570_);
if (v_isShared_575_ == 0)
{
lean_ctor_set(v___x_574_, 1, v___x_576_);
v___x_578_ = v___x_574_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_579_; 
v_reuseFailAlloc_579_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_579_, 0, v_i_571_);
lean_ctor_set(v_reuseFailAlloc_579_, 1, v___x_576_);
v___x_578_ = v_reuseFailAlloc_579_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
return v___x_578_;
}
}
}
case 1:
{
lean_object* v_n_581_; lean_object* v_x_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_590_; 
v_n_581_ = lean_ctor_get(v_x_569_, 0);
v_x_582_ = lean_ctor_get(v_x_569_, 1);
v_isSharedCheck_590_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_590_ == 0)
{
v___x_584_ = v_x_569_;
v_isShared_585_ = v_isSharedCheck_590_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_x_582_);
lean_inc(v_n_581_);
lean_dec(v_x_569_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_590_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_586_; lean_object* v___x_588_; 
v___x_586_ = l_Lean_IR_NormalizeIds_normIndex(v_x_582_, v_x_570_);
lean_dec(v_x_582_);
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 1, v___x_586_);
v___x_588_ = v___x_584_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_n_581_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v___x_586_);
v___x_588_ = v_reuseFailAlloc_589_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
return v___x_588_;
}
}
}
case 2:
{
lean_object* v_x_591_; lean_object* v_i_592_; uint8_t v_updtHeader_593_; lean_object* v_ys_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_603_; 
v_x_591_ = lean_ctor_get(v_x_569_, 0);
v_i_592_ = lean_ctor_get(v_x_569_, 1);
v_updtHeader_593_ = lean_ctor_get_uint8(v_x_569_, sizeof(void*)*3);
v_ys_594_ = lean_ctor_get(v_x_569_, 2);
v_isSharedCheck_603_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_603_ == 0)
{
v___x_596_ = v_x_569_;
v_isShared_597_ = v_isSharedCheck_603_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_ys_594_);
lean_inc(v_i_592_);
lean_inc(v_x_591_);
lean_dec(v_x_569_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_603_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_601_; 
v___x_598_ = l_Lean_IR_NormalizeIds_normIndex(v_x_591_, v_x_570_);
lean_dec(v_x_591_);
v___x_599_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_594_, v_x_570_);
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 2, v___x_599_);
lean_ctor_set(v___x_596_, 0, v___x_598_);
v___x_601_ = v___x_596_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(2, 3, 1);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v___x_598_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v_i_592_);
lean_ctor_set(v_reuseFailAlloc_602_, 2, v___x_599_);
lean_ctor_set_uint8(v_reuseFailAlloc_602_, sizeof(void*)*3, v_updtHeader_593_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
}
case 3:
{
lean_object* v_i_604_; lean_object* v_x_605_; lean_object* v___x_607_; uint8_t v_isShared_608_; uint8_t v_isSharedCheck_613_; 
v_i_604_ = lean_ctor_get(v_x_569_, 0);
v_x_605_ = lean_ctor_get(v_x_569_, 1);
v_isSharedCheck_613_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_613_ == 0)
{
v___x_607_ = v_x_569_;
v_isShared_608_ = v_isSharedCheck_613_;
goto v_resetjp_606_;
}
else
{
lean_inc(v_x_605_);
lean_inc(v_i_604_);
lean_dec(v_x_569_);
v___x_607_ = lean_box(0);
v_isShared_608_ = v_isSharedCheck_613_;
goto v_resetjp_606_;
}
v_resetjp_606_:
{
lean_object* v___x_609_; lean_object* v___x_611_; 
v___x_609_ = l_Lean_IR_NormalizeIds_normIndex(v_x_605_, v_x_570_);
lean_dec(v_x_605_);
if (v_isShared_608_ == 0)
{
lean_ctor_set(v___x_607_, 1, v___x_609_);
v___x_611_ = v___x_607_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v_i_604_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v___x_609_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
}
case 4:
{
lean_object* v_i_614_; lean_object* v_x_615_; lean_object* v___x_617_; uint8_t v_isShared_618_; uint8_t v_isSharedCheck_623_; 
v_i_614_ = lean_ctor_get(v_x_569_, 0);
v_x_615_ = lean_ctor_get(v_x_569_, 1);
v_isSharedCheck_623_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_623_ == 0)
{
v___x_617_ = v_x_569_;
v_isShared_618_ = v_isSharedCheck_623_;
goto v_resetjp_616_;
}
else
{
lean_inc(v_x_615_);
lean_inc(v_i_614_);
lean_dec(v_x_569_);
v___x_617_ = lean_box(0);
v_isShared_618_ = v_isSharedCheck_623_;
goto v_resetjp_616_;
}
v_resetjp_616_:
{
lean_object* v___x_619_; lean_object* v___x_621_; 
v___x_619_ = l_Lean_IR_NormalizeIds_normIndex(v_x_615_, v_x_570_);
lean_dec(v_x_615_);
if (v_isShared_618_ == 0)
{
lean_ctor_set(v___x_617_, 1, v___x_619_);
v___x_621_ = v___x_617_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_i_614_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v___x_619_);
v___x_621_ = v_reuseFailAlloc_622_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
return v___x_621_;
}
}
}
case 5:
{
lean_object* v_n_624_; lean_object* v_offset_625_; lean_object* v_x_626_; lean_object* v___x_628_; uint8_t v_isShared_629_; uint8_t v_isSharedCheck_634_; 
v_n_624_ = lean_ctor_get(v_x_569_, 0);
v_offset_625_ = lean_ctor_get(v_x_569_, 1);
v_x_626_ = lean_ctor_get(v_x_569_, 2);
v_isSharedCheck_634_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_634_ == 0)
{
v___x_628_ = v_x_569_;
v_isShared_629_ = v_isSharedCheck_634_;
goto v_resetjp_627_;
}
else
{
lean_inc(v_x_626_);
lean_inc(v_offset_625_);
lean_inc(v_n_624_);
lean_dec(v_x_569_);
v___x_628_ = lean_box(0);
v_isShared_629_ = v_isSharedCheck_634_;
goto v_resetjp_627_;
}
v_resetjp_627_:
{
lean_object* v___x_630_; lean_object* v___x_632_; 
v___x_630_ = l_Lean_IR_NormalizeIds_normIndex(v_x_626_, v_x_570_);
lean_dec(v_x_626_);
if (v_isShared_629_ == 0)
{
lean_ctor_set(v___x_628_, 2, v___x_630_);
v___x_632_ = v___x_628_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_633_; 
v_reuseFailAlloc_633_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v_reuseFailAlloc_633_, 0, v_n_624_);
lean_ctor_set(v_reuseFailAlloc_633_, 1, v_offset_625_);
lean_ctor_set(v_reuseFailAlloc_633_, 2, v___x_630_);
v___x_632_ = v_reuseFailAlloc_633_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
return v___x_632_;
}
}
}
case 6:
{
lean_object* v_c_635_; lean_object* v_ys_636_; lean_object* v_mod_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_645_; 
v_c_635_ = lean_ctor_get(v_x_569_, 0);
v_ys_636_ = lean_ctor_get(v_x_569_, 1);
v_mod_637_ = lean_ctor_get(v_x_569_, 2);
v_isSharedCheck_645_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_645_ == 0)
{
v___x_639_ = v_x_569_;
v_isShared_640_ = v_isSharedCheck_645_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_mod_637_);
lean_inc(v_ys_636_);
lean_inc(v_c_635_);
lean_dec(v_x_569_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_645_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_641_; lean_object* v___x_643_; 
v___x_641_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_636_, v_x_570_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 1, v___x_641_);
v___x_643_ = v___x_639_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v_c_635_);
lean_ctor_set(v_reuseFailAlloc_644_, 1, v___x_641_);
lean_ctor_set(v_reuseFailAlloc_644_, 2, v_mod_637_);
v___x_643_ = v_reuseFailAlloc_644_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
return v___x_643_;
}
}
}
case 7:
{
lean_object* v_c_646_; lean_object* v_ys_647_; lean_object* v_mod_648_; lean_object* v___x_650_; uint8_t v_isShared_651_; uint8_t v_isSharedCheck_656_; 
v_c_646_ = lean_ctor_get(v_x_569_, 0);
v_ys_647_ = lean_ctor_get(v_x_569_, 1);
v_mod_648_ = lean_ctor_get(v_x_569_, 2);
v_isSharedCheck_656_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_656_ == 0)
{
v___x_650_ = v_x_569_;
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
else
{
lean_inc(v_mod_648_);
lean_inc(v_ys_647_);
lean_inc(v_c_646_);
lean_dec(v_x_569_);
v___x_650_ = lean_box(0);
v_isShared_651_ = v_isSharedCheck_656_;
goto v_resetjp_649_;
}
v_resetjp_649_:
{
lean_object* v___x_652_; lean_object* v___x_654_; 
v___x_652_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_647_, v_x_570_);
if (v_isShared_651_ == 0)
{
lean_ctor_set(v___x_650_, 1, v___x_652_);
v___x_654_ = v___x_650_;
goto v_reusejp_653_;
}
else
{
lean_object* v_reuseFailAlloc_655_; 
v_reuseFailAlloc_655_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v_reuseFailAlloc_655_, 0, v_c_646_);
lean_ctor_set(v_reuseFailAlloc_655_, 1, v___x_652_);
lean_ctor_set(v_reuseFailAlloc_655_, 2, v_mod_648_);
v___x_654_ = v_reuseFailAlloc_655_;
goto v_reusejp_653_;
}
v_reusejp_653_:
{
return v___x_654_;
}
}
}
case 8:
{
lean_object* v_x_657_; lean_object* v_ys_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_667_; 
v_x_657_ = lean_ctor_get(v_x_569_, 0);
v_ys_658_ = lean_ctor_get(v_x_569_, 1);
v_isSharedCheck_667_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_667_ == 0)
{
v___x_660_ = v_x_569_;
v_isShared_661_ = v_isSharedCheck_667_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_ys_658_);
lean_inc(v_x_657_);
lean_dec(v_x_569_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_667_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_665_; 
v___x_662_ = l_Lean_IR_NormalizeIds_normIndex(v_x_657_, v_x_570_);
lean_dec(v_x_657_);
v___x_663_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_658_, v_x_570_);
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 1, v___x_663_);
lean_ctor_set(v___x_660_, 0, v___x_662_);
v___x_665_ = v___x_660_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v___x_662_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v___x_663_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
return v___x_665_;
}
}
}
case 9:
{
lean_object* v_ty_668_; lean_object* v_x_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_677_; 
v_ty_668_ = lean_ctor_get(v_x_569_, 0);
v_x_669_ = lean_ctor_get(v_x_569_, 1);
v_isSharedCheck_677_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_677_ == 0)
{
v___x_671_ = v_x_569_;
v_isShared_672_ = v_isSharedCheck_677_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_x_669_);
lean_inc(v_ty_668_);
lean_dec(v_x_569_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_677_;
goto v_resetjp_670_;
}
v_resetjp_670_:
{
lean_object* v___x_673_; lean_object* v___x_675_; 
v___x_673_ = l_Lean_IR_NormalizeIds_normIndex(v_x_669_, v_x_570_);
lean_dec(v_x_669_);
if (v_isShared_672_ == 0)
{
lean_ctor_set(v___x_671_, 1, v___x_673_);
v___x_675_ = v___x_671_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_ty_668_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v___x_673_);
v___x_675_ = v_reuseFailAlloc_676_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
return v___x_675_;
}
}
}
case 10:
{
lean_object* v_x_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_686_; 
v_x_678_ = lean_ctor_get(v_x_569_, 0);
v_isSharedCheck_686_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_686_ == 0)
{
v___x_680_ = v_x_569_;
v_isShared_681_ = v_isSharedCheck_686_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_x_678_);
lean_dec(v_x_569_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_686_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v___x_682_; lean_object* v___x_684_; 
v___x_682_ = l_Lean_IR_NormalizeIds_normIndex(v_x_678_, v_x_570_);
lean_dec(v_x_678_);
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 0, v___x_682_);
v___x_684_ = v___x_680_;
goto v_reusejp_683_;
}
else
{
lean_object* v_reuseFailAlloc_685_; 
v_reuseFailAlloc_685_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_685_, 0, v___x_682_);
v___x_684_ = v_reuseFailAlloc_685_;
goto v_reusejp_683_;
}
v_reusejp_683_:
{
return v___x_684_;
}
}
}
case 11:
{
return v_x_569_;
}
case 12:
{
lean_object* v_x_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_695_; 
v_x_687_ = lean_ctor_get(v_x_569_, 0);
v_isSharedCheck_695_ = !lean_is_exclusive(v_x_569_);
if (v_isSharedCheck_695_ == 0)
{
v___x_689_ = v_x_569_;
v_isShared_690_ = v_isSharedCheck_695_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_x_687_);
lean_dec(v_x_569_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_695_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
lean_object* v___x_691_; lean_object* v___x_693_; 
v___x_691_ = l_Lean_IR_NormalizeIds_normIndex(v_x_687_, v_x_570_);
lean_dec(v_x_687_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 0, v___x_691_);
v___x_693_ = v___x_689_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v___x_691_);
v___x_693_ = v_reuseFailAlloc_694_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
return v___x_693_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normExpr___boxed(lean_object* v_x_696_, lean_object* v_x_697_){
_start:
{
lean_object* v_res_698_; 
v_res_698_ = l_Lean_IR_NormalizeIds_normExpr(v_x_696_, v_x_697_);
lean_dec(v_x_697_);
return v_res_698_;
}
}
LEAN_EXPORT uint8_t l_Lean_IR_NormalizeIds_withVar___redArg___lam__0(lean_object* v_x_699_, lean_object* v_y_700_){
_start:
{
uint8_t v___x_701_; 
v___x_701_ = lean_nat_dec_lt(v_x_699_, v_y_700_);
if (v___x_701_ == 0)
{
uint8_t v___x_702_; 
v___x_702_ = lean_nat_dec_eq(v_x_699_, v_y_700_);
if (v___x_702_ == 0)
{
uint8_t v___x_703_; 
v___x_703_ = 2;
return v___x_703_;
}
else
{
uint8_t v___x_704_; 
v___x_704_ = 1;
return v___x_704_;
}
}
else
{
uint8_t v___x_705_; 
v___x_705_ = 0;
return v___x_705_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___redArg___lam__0___boxed(lean_object* v_x_706_, lean_object* v_y_707_){
_start:
{
uint8_t v_res_708_; lean_object* v_r_709_; 
v_res_708_ = l_Lean_IR_NormalizeIds_withVar___redArg___lam__0(v_x_706_, v_y_707_);
lean_dec(v_y_707_);
lean_dec(v_x_706_);
v_r_709_ = lean_box(v_res_708_);
return v_r_709_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___redArg(lean_object* v_x_711_, lean_object* v_k_712_, lean_object* v_m_713_, lean_object* v_a_714_){
_start:
{
lean_object* v___f_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; 
v___f_715_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withVar___redArg___closed__0));
v___x_716_ = lean_unsigned_to_nat(1u);
v___x_717_ = lean_nat_add(v_a_714_, v___x_716_);
lean_inc(v_m_713_);
lean_inc(v_a_714_);
v___x_718_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_715_, v_x_711_, v_a_714_, v_m_713_);
v___x_719_ = lean_apply_3(v_k_712_, v_a_714_, v___x_718_, v___x_717_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___redArg___boxed(lean_object* v_x_720_, lean_object* v_k_721_, lean_object* v_m_722_, lean_object* v_a_723_){
_start:
{
lean_object* v_res_724_; 
v_res_724_ = l_Lean_IR_NormalizeIds_withVar___redArg(v_x_720_, v_k_721_, v_m_722_, v_a_723_);
lean_dec(v_m_722_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar(lean_object* v_00_u03b1_725_, lean_object* v_x_726_, lean_object* v_k_727_, lean_object* v_m_728_, lean_object* v_a_729_){
_start:
{
lean_object* v___f_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; 
v___f_730_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withVar___redArg___closed__0));
v___x_731_ = lean_unsigned_to_nat(1u);
v___x_732_ = lean_nat_add(v_a_729_, v___x_731_);
lean_inc(v_m_728_);
lean_inc(v_a_729_);
v___x_733_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_730_, v_x_726_, v_a_729_, v_m_728_);
v___x_734_ = lean_apply_3(v_k_727_, v_a_729_, v___x_733_, v___x_732_);
return v___x_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withVar___boxed(lean_object* v_00_u03b1_735_, lean_object* v_x_736_, lean_object* v_k_737_, lean_object* v_m_738_, lean_object* v_a_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = l_Lean_IR_NormalizeIds_withVar(v_00_u03b1_735_, v_x_736_, v_k_737_, v_m_738_, v_a_739_);
lean_dec(v_m_738_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP___redArg(lean_object* v_x_741_, lean_object* v_k_742_, lean_object* v_m_743_, lean_object* v_a_744_){
_start:
{
lean_object* v___f_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v___f_745_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withVar___redArg___closed__0));
v___x_746_ = lean_unsigned_to_nat(1u);
v___x_747_ = lean_nat_add(v_a_744_, v___x_746_);
lean_inc(v_m_743_);
lean_inc(v_a_744_);
v___x_748_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_745_, v_x_741_, v_a_744_, v_m_743_);
v___x_749_ = lean_apply_3(v_k_742_, v_a_744_, v___x_748_, v___x_747_);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP___redArg___boxed(lean_object* v_x_750_, lean_object* v_k_751_, lean_object* v_m_752_, lean_object* v_a_753_){
_start:
{
lean_object* v_res_754_; 
v_res_754_ = l_Lean_IR_NormalizeIds_withJP___redArg(v_x_750_, v_k_751_, v_m_752_, v_a_753_);
lean_dec(v_m_752_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP(lean_object* v_00_u03b1_755_, lean_object* v_x_756_, lean_object* v_k_757_, lean_object* v_m_758_, lean_object* v_a_759_){
_start:
{
lean_object* v___f_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; 
v___f_760_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withVar___redArg___closed__0));
v___x_761_ = lean_unsigned_to_nat(1u);
v___x_762_ = lean_nat_add(v_a_759_, v___x_761_);
lean_inc(v_m_758_);
lean_inc(v_a_759_);
v___x_763_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_760_, v_x_756_, v_a_759_, v_m_758_);
v___x_764_ = lean_apply_3(v_k_757_, v_a_759_, v___x_763_, v___x_762_);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withJP___boxed(lean_object* v_00_u03b1_765_, lean_object* v_x_766_, lean_object* v_k_767_, lean_object* v_m_768_, lean_object* v_a_769_){
_start:
{
lean_object* v_res_770_; 
v_res_770_ = l_Lean_IR_NormalizeIds_withJP(v_00_u03b1_765_, v_x_766_, v_k_767_, v_m_768_, v_a_769_);
lean_dec(v_m_768_);
return v_res_770_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___lam__0(lean_object* v_fst_771_, lean_object* v_x_772_){
_start:
{
lean_object* v_x_773_; uint8_t v_borrow_774_; lean_object* v_ty_775_; lean_object* v___x_777_; uint8_t v_isShared_778_; uint8_t v_isSharedCheck_783_; 
v_x_773_ = lean_ctor_get(v_x_772_, 0);
v_borrow_774_ = lean_ctor_get_uint8(v_x_772_, sizeof(void*)*2);
v_ty_775_ = lean_ctor_get(v_x_772_, 1);
v_isSharedCheck_783_ = !lean_is_exclusive(v_x_772_);
if (v_isSharedCheck_783_ == 0)
{
v___x_777_ = v_x_772_;
v_isShared_778_ = v_isSharedCheck_783_;
goto v_resetjp_776_;
}
else
{
lean_inc(v_ty_775_);
lean_inc(v_x_773_);
lean_dec(v_x_772_);
v___x_777_ = lean_box(0);
v_isShared_778_ = v_isSharedCheck_783_;
goto v_resetjp_776_;
}
v_resetjp_776_:
{
lean_object* v___x_779_; lean_object* v___x_781_; 
v___x_779_ = l_Lean_IR_NormalizeIds_normIndex(v_x_773_, v_fst_771_);
lean_dec(v_x_773_);
if (v_isShared_778_ == 0)
{
lean_ctor_set(v___x_777_, 0, v___x_779_);
v___x_781_ = v___x_777_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v___x_779_);
lean_ctor_set(v_reuseFailAlloc_782_, 1, v_ty_775_);
lean_ctor_set_uint8(v_reuseFailAlloc_782_, sizeof(void*)*2, v_borrow_774_);
v___x_781_ = v_reuseFailAlloc_782_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
return v___x_781_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___lam__0___boxed(lean_object* v_fst_784_, lean_object* v_x_785_){
_start:
{
lean_object* v_res_786_; 
v_res_786_ = l_Lean_IR_NormalizeIds_withParams___redArg___lam__0(v_fst_784_, v_x_785_);
lean_dec(v_fst_784_);
return v_res_786_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___lam__2(lean_object* v___f_787_, lean_object* v_m_788_, lean_object* v_p_789_, lean_object* v___y_790_){
_start:
{
lean_object* v_x_791_; lean_object* v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; lean_object* v___x_795_; 
v_x_791_ = lean_ctor_get(v_p_789_, 0);
lean_inc(v_x_791_);
lean_dec_ref(v_p_789_);
v___x_792_ = lean_unsigned_to_nat(1u);
v___x_793_ = lean_nat_add(v___y_790_, v___x_792_);
v___x_794_ = l_Std_DTreeMap_Internal_Impl_insert___redArg(v___f_787_, v_x_791_, v___y_790_, v_m_788_);
v___x_795_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_795_, 0, v___x_794_);
lean_ctor_set(v___x_795_, 1, v___x_793_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg(lean_object* v_ps_843_, lean_object* v_k_844_, lean_object* v_m_845_, lean_object* v_a_846_){
_start:
{
lean_object* v___x_847_; lean_object* v_fst_849_; lean_object* v_snd_850_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; uint8_t v___x_859_; 
v___x_847_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__9));
v___x_856_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__19));
v___x_857_ = lean_unsigned_to_nat(0u);
v___x_858_ = lean_array_get_size(v_ps_843_);
v___x_859_ = lean_nat_dec_lt(v___x_857_, v___x_858_);
if (v___x_859_ == 0)
{
lean_inc(v_m_845_);
v_fst_849_ = v_m_845_;
v_snd_850_ = v_a_846_;
goto v___jp_848_;
}
else
{
lean_object* v___f_860_; size_t v___x_861_; size_t v___x_862_; lean_object* v___x_284__overap_863_; lean_object* v___x_864_; lean_object* v_fst_865_; lean_object* v_snd_866_; 
v___f_860_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__20));
v___x_861_ = ((size_t)0ULL);
v___x_862_ = lean_usize_of_nat(v___x_858_);
lean_inc(v_m_845_);
lean_inc_ref(v_ps_843_);
v___x_284__overap_863_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_856_, v___f_860_, v_ps_843_, v___x_861_, v___x_862_, v_m_845_);
v___x_864_ = lean_apply_1(v___x_284__overap_863_, v_a_846_);
v_fst_865_ = lean_ctor_get(v___x_864_, 0);
lean_inc(v_fst_865_);
v_snd_866_ = lean_ctor_get(v___x_864_, 1);
lean_inc(v_snd_866_);
lean_dec_ref(v___x_864_);
v_fst_849_ = v_fst_865_;
v_snd_850_ = v_snd_866_;
goto v___jp_848_;
}
v___jp_848_:
{
lean_object* v___f_851_; size_t v_sz_852_; size_t v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
lean_inc(v_fst_849_);
v___f_851_ = lean_alloc_closure((void*)(l_Lean_IR_NormalizeIds_withParams___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_851_, 0, v_fst_849_);
v_sz_852_ = lean_array_size(v_ps_843_);
v___x_853_ = ((size_t)0ULL);
v___x_854_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_847_, v___f_851_, v_sz_852_, v___x_853_, v_ps_843_);
v___x_855_ = lean_apply_3(v_k_844_, v___x_854_, v_fst_849_, v_snd_850_);
return v___x_855_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___redArg___boxed(lean_object* v_ps_867_, lean_object* v_k_868_, lean_object* v_m_869_, lean_object* v_a_870_){
_start:
{
lean_object* v_res_871_; 
v_res_871_ = l_Lean_IR_NormalizeIds_withParams___redArg(v_ps_867_, v_k_868_, v_m_869_, v_a_870_);
lean_dec(v_m_869_);
return v_res_871_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams(lean_object* v_00_u03b1_872_, lean_object* v_ps_873_, lean_object* v_k_874_, lean_object* v_m_875_, lean_object* v_a_876_){
_start:
{
lean_object* v___x_877_; lean_object* v_fst_879_; lean_object* v_snd_880_; lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v___x_889_; 
v___x_877_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__9));
v___x_886_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__19));
v___x_887_ = lean_unsigned_to_nat(0u);
v___x_888_ = lean_array_get_size(v_ps_873_);
v___x_889_ = lean_nat_dec_lt(v___x_887_, v___x_888_);
if (v___x_889_ == 0)
{
lean_inc(v_m_875_);
v_fst_879_ = v_m_875_;
v_snd_880_ = v_a_876_;
goto v___jp_878_;
}
else
{
lean_object* v___f_890_; size_t v___x_891_; size_t v___x_892_; lean_object* v___x_402__overap_893_; lean_object* v___x_894_; lean_object* v_fst_895_; lean_object* v_snd_896_; 
v___f_890_ = ((lean_object*)(l_Lean_IR_NormalizeIds_withParams___redArg___closed__20));
v___x_891_ = ((size_t)0ULL);
v___x_892_ = lean_usize_of_nat(v___x_888_);
lean_inc(v_m_875_);
lean_inc_ref(v_ps_873_);
v___x_402__overap_893_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_886_, v___f_890_, v_ps_873_, v___x_891_, v___x_892_, v_m_875_);
v___x_894_ = lean_apply_1(v___x_402__overap_893_, v_a_876_);
v_fst_895_ = lean_ctor_get(v___x_894_, 0);
lean_inc(v_fst_895_);
v_snd_896_ = lean_ctor_get(v___x_894_, 1);
lean_inc(v_snd_896_);
lean_dec_ref(v___x_894_);
v_fst_879_ = v_fst_895_;
v_snd_880_ = v_snd_896_;
goto v___jp_878_;
}
v___jp_878_:
{
lean_object* v___f_881_; size_t v_sz_882_; size_t v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; 
lean_inc(v_fst_879_);
v___f_881_ = lean_alloc_closure((void*)(l_Lean_IR_NormalizeIds_withParams___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_881_, 0, v_fst_879_);
v_sz_882_ = lean_array_size(v_ps_873_);
v___x_883_ = ((size_t)0ULL);
v___x_884_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_877_, v___f_881_, v_sz_882_, v___x_883_, v_ps_873_);
v___x_885_ = lean_apply_3(v_k_874_, v___x_884_, v_fst_879_, v_snd_880_);
return v___x_885_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_withParams___boxed(lean_object* v_00_u03b1_897_, lean_object* v_ps_898_, lean_object* v_k_899_, lean_object* v_m_900_, lean_object* v_a_901_){
_start:
{
lean_object* v_res_902_; 
v_res_902_ = l_Lean_IR_NormalizeIds_withParams(v_00_u03b1_897_, v_ps_898_, v_k_899_, v_m_900_, v_a_901_);
lean_dec(v_m_900_);
return v_res_902_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_instMonadLiftMN___lam__0(lean_object* v_00_u03b1_903_, lean_object* v_x_904_, lean_object* v_m_905_, lean_object* v___y_906_){
_start:
{
lean_object* v___x_907_; lean_object* v___x_908_; 
v___x_907_ = lean_apply_1(v_x_904_, v_m_905_);
v___x_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_907_);
lean_ctor_set(v___x_908_, 1, v___y_906_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__0(lean_object* v_fst_911_, size_t v_sz_912_, size_t v_i_913_, lean_object* v_bs_914_){
_start:
{
uint8_t v___x_915_; 
v___x_915_ = lean_usize_dec_lt(v_i_913_, v_sz_912_);
if (v___x_915_ == 0)
{
return v_bs_914_;
}
else
{
lean_object* v_v_916_; lean_object* v_x_917_; uint8_t v_borrow_918_; lean_object* v_ty_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_933_; 
v_v_916_ = lean_array_uget(v_bs_914_, v_i_913_);
v_x_917_ = lean_ctor_get(v_v_916_, 0);
v_borrow_918_ = lean_ctor_get_uint8(v_v_916_, sizeof(void*)*2);
v_ty_919_ = lean_ctor_get(v_v_916_, 1);
v_isSharedCheck_933_ = !lean_is_exclusive(v_v_916_);
if (v_isSharedCheck_933_ == 0)
{
v___x_921_ = v_v_916_;
v_isShared_922_ = v_isSharedCheck_933_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_ty_919_);
lean_inc(v_x_917_);
lean_dec(v_v_916_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_933_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___x_923_; lean_object* v_bs_x27_924_; lean_object* v___x_925_; lean_object* v___x_927_; 
v___x_923_ = lean_unsigned_to_nat(0u);
v_bs_x27_924_ = lean_array_uset(v_bs_914_, v_i_913_, v___x_923_);
v___x_925_ = l_Lean_IR_NormalizeIds_normIndex(v_x_917_, v_fst_911_);
lean_dec(v_x_917_);
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 0, v___x_925_);
v___x_927_ = v___x_921_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_925_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v_ty_919_);
lean_ctor_set_uint8(v_reuseFailAlloc_932_, sizeof(void*)*2, v_borrow_918_);
v___x_927_ = v_reuseFailAlloc_932_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
size_t v___x_928_; size_t v___x_929_; lean_object* v___x_930_; 
v___x_928_ = ((size_t)1ULL);
v___x_929_ = lean_usize_add(v_i_913_, v___x_928_);
v___x_930_ = lean_array_uset(v_bs_x27_924_, v_i_913_, v___x_927_);
v_i_913_ = v___x_929_;
v_bs_914_ = v___x_930_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__0___boxed(lean_object* v_fst_934_, lean_object* v_sz_935_, lean_object* v_i_936_, lean_object* v_bs_937_){
_start:
{
size_t v_sz_boxed_938_; size_t v_i_boxed_939_; lean_object* v_res_940_; 
v_sz_boxed_938_ = lean_unbox_usize(v_sz_935_);
lean_dec(v_sz_935_);
v_i_boxed_939_ = lean_unbox_usize(v_i_936_);
lean_dec(v_i_936_);
v_res_940_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__0(v_fst_934_, v_sz_boxed_938_, v_i_boxed_939_, v_bs_937_);
lean_dec(v_fst_934_);
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1(lean_object* v_as_941_, size_t v_i_942_, size_t v_stop_943_, lean_object* v_b_944_, lean_object* v___y_945_){
_start:
{
uint8_t v___x_946_; 
v___x_946_ = lean_usize_dec_eq(v_i_942_, v_stop_943_);
if (v___x_946_ == 0)
{
lean_object* v___x_947_; lean_object* v_x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; size_t v___x_952_; size_t v___x_953_; 
v___x_947_ = lean_array_uget_borrowed(v_as_941_, v_i_942_);
v_x_948_ = lean_ctor_get(v___x_947_, 0);
v___x_949_ = lean_unsigned_to_nat(1u);
v___x_950_ = lean_nat_add(v___y_945_, v___x_949_);
lean_inc(v_x_948_);
v___x_951_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_x_948_, v___y_945_, v_b_944_);
v___x_952_ = ((size_t)1ULL);
v___x_953_ = lean_usize_add(v_i_942_, v___x_952_);
v_i_942_ = v___x_953_;
v_b_944_ = v___x_951_;
v___y_945_ = v___x_950_;
goto _start;
}
else
{
lean_object* v___x_955_; 
v___x_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_955_, 0, v_b_944_);
lean_ctor_set(v___x_955_, 1, v___y_945_);
return v___x_955_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1___boxed(lean_object* v_as_956_, lean_object* v_i_957_, lean_object* v_stop_958_, lean_object* v_b_959_, lean_object* v___y_960_){
_start:
{
size_t v_i_boxed_961_; size_t v_stop_boxed_962_; lean_object* v_res_963_; 
v_i_boxed_961_ = lean_unbox_usize(v_i_957_);
lean_dec(v_i_957_);
v_stop_boxed_962_ = lean_unbox_usize(v_stop_958_);
lean_dec(v_stop_958_);
v_res_963_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1(v_as_956_, v_i_boxed_961_, v_stop_boxed_962_, v_b_959_, v___y_960_);
lean_dec_ref(v_as_956_);
return v_res_963_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normFnBody(lean_object* v_x_964_, lean_object* v_a_965_, lean_object* v_a_966_){
_start:
{
switch(lean_obj_tag(v_x_964_))
{
case 0:
{
lean_object* v_x_967_; lean_object* v_ty_968_; lean_object* v_e_969_; lean_object* v_b_970_; lean_object* v___x_972_; uint8_t v_isShared_973_; uint8_t v_isSharedCheck_991_; 
v_x_967_ = lean_ctor_get(v_x_964_, 0);
v_ty_968_ = lean_ctor_get(v_x_964_, 1);
v_e_969_ = lean_ctor_get(v_x_964_, 2);
v_b_970_ = lean_ctor_get(v_x_964_, 3);
v_isSharedCheck_991_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_991_ == 0)
{
v___x_972_ = v_x_964_;
v_isShared_973_ = v_isSharedCheck_991_;
goto v_resetjp_971_;
}
else
{
lean_inc(v_b_970_);
lean_inc(v_e_969_);
lean_inc(v_ty_968_);
lean_inc(v_x_967_);
lean_dec(v_x_964_);
v___x_972_ = lean_box(0);
v_isShared_973_ = v_isSharedCheck_991_;
goto v_resetjp_971_;
}
v_resetjp_971_:
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v_fst_978_; lean_object* v_snd_979_; lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_990_; 
v___x_974_ = lean_unsigned_to_nat(1u);
v___x_975_ = lean_nat_add(v_a_966_, v___x_974_);
lean_inc(v_a_965_);
lean_inc(v_a_966_);
v___x_976_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_x_967_, v_a_966_, v_a_965_);
v___x_977_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_970_, v___x_976_, v___x_975_);
lean_dec(v___x_976_);
v_fst_978_ = lean_ctor_get(v___x_977_, 0);
v_snd_979_ = lean_ctor_get(v___x_977_, 1);
v_isSharedCheck_990_ = !lean_is_exclusive(v___x_977_);
if (v_isSharedCheck_990_ == 0)
{
v___x_981_ = v___x_977_;
v_isShared_982_ = v_isSharedCheck_990_;
goto v_resetjp_980_;
}
else
{
lean_inc(v_snd_979_);
lean_inc(v_fst_978_);
lean_dec(v___x_977_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_990_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___x_983_; lean_object* v___x_985_; 
v___x_983_ = l_Lean_IR_NormalizeIds_normExpr(v_e_969_, v_a_965_);
if (v_isShared_973_ == 0)
{
lean_ctor_set(v___x_972_, 3, v_fst_978_);
lean_ctor_set(v___x_972_, 2, v___x_983_);
lean_ctor_set(v___x_972_, 0, v_a_966_);
v___x_985_ = v___x_972_;
goto v_reusejp_984_;
}
else
{
lean_object* v_reuseFailAlloc_989_; 
v_reuseFailAlloc_989_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_989_, 0, v_a_966_);
lean_ctor_set(v_reuseFailAlloc_989_, 1, v_ty_968_);
lean_ctor_set(v_reuseFailAlloc_989_, 2, v___x_983_);
lean_ctor_set(v_reuseFailAlloc_989_, 3, v_fst_978_);
v___x_985_ = v_reuseFailAlloc_989_;
goto v_reusejp_984_;
}
v_reusejp_984_:
{
lean_object* v___x_987_; 
if (v_isShared_982_ == 0)
{
lean_ctor_set(v___x_981_, 0, v___x_985_);
v___x_987_ = v___x_981_;
goto v_reusejp_986_;
}
else
{
lean_object* v_reuseFailAlloc_988_; 
v_reuseFailAlloc_988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_988_, 0, v___x_985_);
lean_ctor_set(v_reuseFailAlloc_988_, 1, v_snd_979_);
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
}
case 1:
{
lean_object* v_j_992_; lean_object* v_xs_993_; lean_object* v_v_994_; lean_object* v_b_995_; lean_object* v___x_997_; uint8_t v_isShared_998_; uint8_t v_isSharedCheck_1032_; 
v_j_992_ = lean_ctor_get(v_x_964_, 0);
v_xs_993_ = lean_ctor_get(v_x_964_, 1);
v_v_994_ = lean_ctor_get(v_x_964_, 2);
v_b_995_ = lean_ctor_get(v_x_964_, 3);
v_isSharedCheck_1032_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_997_ = v_x_964_;
v_isShared_998_ = v_isSharedCheck_1032_;
goto v_resetjp_996_;
}
else
{
lean_inc(v_b_995_);
lean_inc(v_v_994_);
lean_inc(v_xs_993_);
lean_inc(v_j_992_);
lean_dec(v_x_964_);
v___x_997_ = lean_box(0);
v_isShared_998_ = v_isSharedCheck_1032_;
goto v_resetjp_996_;
}
v_resetjp_996_:
{
lean_object* v_fst_1000_; lean_object* v_snd_1001_; lean_object* v___x_1024_; lean_object* v___x_1025_; uint8_t v___x_1026_; 
v___x_1024_ = lean_unsigned_to_nat(0u);
v___x_1025_ = lean_array_get_size(v_xs_993_);
v___x_1026_ = lean_nat_dec_lt(v___x_1024_, v___x_1025_);
if (v___x_1026_ == 0)
{
lean_inc(v_a_965_);
v_fst_1000_ = v_a_965_;
v_snd_1001_ = v_a_966_;
goto v___jp_999_;
}
else
{
size_t v___x_1027_; size_t v___x_1028_; lean_object* v___x_1029_; lean_object* v_fst_1030_; lean_object* v_snd_1031_; 
v___x_1027_ = ((size_t)0ULL);
v___x_1028_ = lean_usize_of_nat(v___x_1025_);
lean_inc(v_a_965_);
v___x_1029_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1(v_xs_993_, v___x_1027_, v___x_1028_, v_a_965_, v_a_966_);
v_fst_1030_ = lean_ctor_get(v___x_1029_, 0);
lean_inc(v_fst_1030_);
v_snd_1031_ = lean_ctor_get(v___x_1029_, 1);
lean_inc(v_snd_1031_);
lean_dec_ref(v___x_1029_);
v_fst_1000_ = v_fst_1030_;
v_snd_1001_ = v_snd_1031_;
goto v___jp_999_;
}
v___jp_999_:
{
lean_object* v___x_1002_; lean_object* v_fst_1003_; lean_object* v_snd_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v_fst_1009_; lean_object* v_snd_1010_; lean_object* v___x_1012_; uint8_t v_isShared_1013_; uint8_t v_isSharedCheck_1023_; 
v___x_1002_ = l_Lean_IR_NormalizeIds_normFnBody(v_v_994_, v_fst_1000_, v_snd_1001_);
v_fst_1003_ = lean_ctor_get(v___x_1002_, 0);
lean_inc(v_fst_1003_);
v_snd_1004_ = lean_ctor_get(v___x_1002_, 1);
lean_inc_n(v_snd_1004_, 2);
lean_dec_ref(v___x_1002_);
v___x_1005_ = lean_unsigned_to_nat(1u);
v___x_1006_ = lean_nat_add(v_snd_1004_, v___x_1005_);
lean_inc(v_a_965_);
v___x_1007_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_IR_UniqueIds_checkId_spec__1___redArg(v_j_992_, v_snd_1004_, v_a_965_);
v___x_1008_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_995_, v___x_1007_, v___x_1006_);
lean_dec(v___x_1007_);
v_fst_1009_ = lean_ctor_get(v___x_1008_, 0);
v_snd_1010_ = lean_ctor_get(v___x_1008_, 1);
v_isSharedCheck_1023_ = !lean_is_exclusive(v___x_1008_);
if (v_isSharedCheck_1023_ == 0)
{
v___x_1012_ = v___x_1008_;
v_isShared_1013_ = v_isSharedCheck_1023_;
goto v_resetjp_1011_;
}
else
{
lean_inc(v_snd_1010_);
lean_inc(v_fst_1009_);
lean_dec(v___x_1008_);
v___x_1012_ = lean_box(0);
v_isShared_1013_ = v_isSharedCheck_1023_;
goto v_resetjp_1011_;
}
v_resetjp_1011_:
{
size_t v_sz_1014_; size_t v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1018_; 
v_sz_1014_ = lean_array_size(v_xs_993_);
v___x_1015_ = ((size_t)0ULL);
v___x_1016_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__0(v_fst_1000_, v_sz_1014_, v___x_1015_, v_xs_993_);
lean_dec(v_fst_1000_);
if (v_isShared_998_ == 0)
{
lean_ctor_set(v___x_997_, 3, v_fst_1009_);
lean_ctor_set(v___x_997_, 2, v_fst_1003_);
lean_ctor_set(v___x_997_, 1, v___x_1016_);
lean_ctor_set(v___x_997_, 0, v_snd_1004_);
v___x_1018_ = v___x_997_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1022_; 
v_reuseFailAlloc_1022_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1022_, 0, v_snd_1004_);
lean_ctor_set(v_reuseFailAlloc_1022_, 1, v___x_1016_);
lean_ctor_set(v_reuseFailAlloc_1022_, 2, v_fst_1003_);
lean_ctor_set(v_reuseFailAlloc_1022_, 3, v_fst_1009_);
v___x_1018_ = v_reuseFailAlloc_1022_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
lean_object* v___x_1020_; 
if (v_isShared_1013_ == 0)
{
lean_ctor_set(v___x_1012_, 0, v___x_1018_);
v___x_1020_ = v___x_1012_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v___x_1018_);
lean_ctor_set(v_reuseFailAlloc_1021_, 1, v_snd_1010_);
v___x_1020_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
return v___x_1020_;
}
}
}
}
}
}
case 2:
{
lean_object* v_x_1033_; lean_object* v_i_1034_; lean_object* v_y_1035_; lean_object* v_b_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1055_; 
v_x_1033_ = lean_ctor_get(v_x_964_, 0);
v_i_1034_ = lean_ctor_get(v_x_964_, 1);
v_y_1035_ = lean_ctor_get(v_x_964_, 2);
v_b_1036_ = lean_ctor_get(v_x_964_, 3);
v_isSharedCheck_1055_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1055_ == 0)
{
v___x_1038_ = v_x_964_;
v_isShared_1039_ = v_isSharedCheck_1055_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_b_1036_);
lean_inc(v_y_1035_);
lean_inc(v_i_1034_);
lean_inc(v_x_1033_);
lean_dec(v_x_964_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1055_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v_fst_1043_; lean_object* v_snd_1044_; lean_object* v___x_1046_; uint8_t v_isShared_1047_; uint8_t v_isSharedCheck_1054_; 
v___x_1040_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1033_, v_a_965_);
lean_dec(v_x_1033_);
v___x_1041_ = l_Lean_IR_NormalizeIds_normArg(v_y_1035_, v_a_965_);
v___x_1042_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1036_, v_a_965_, v_a_966_);
v_fst_1043_ = lean_ctor_get(v___x_1042_, 0);
v_snd_1044_ = lean_ctor_get(v___x_1042_, 1);
v_isSharedCheck_1054_ = !lean_is_exclusive(v___x_1042_);
if (v_isSharedCheck_1054_ == 0)
{
v___x_1046_ = v___x_1042_;
v_isShared_1047_ = v_isSharedCheck_1054_;
goto v_resetjp_1045_;
}
else
{
lean_inc(v_snd_1044_);
lean_inc(v_fst_1043_);
lean_dec(v___x_1042_);
v___x_1046_ = lean_box(0);
v_isShared_1047_ = v_isSharedCheck_1054_;
goto v_resetjp_1045_;
}
v_resetjp_1045_:
{
lean_object* v___x_1049_; 
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 3, v_fst_1043_);
lean_ctor_set(v___x_1038_, 2, v___x_1041_);
lean_ctor_set(v___x_1038_, 0, v___x_1040_);
v___x_1049_ = v___x_1038_;
goto v_reusejp_1048_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v___x_1040_);
lean_ctor_set(v_reuseFailAlloc_1053_, 1, v_i_1034_);
lean_ctor_set(v_reuseFailAlloc_1053_, 2, v___x_1041_);
lean_ctor_set(v_reuseFailAlloc_1053_, 3, v_fst_1043_);
v___x_1049_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1048_;
}
v_reusejp_1048_:
{
lean_object* v___x_1051_; 
if (v_isShared_1047_ == 0)
{
lean_ctor_set(v___x_1046_, 0, v___x_1049_);
v___x_1051_ = v___x_1046_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v___x_1049_);
lean_ctor_set(v_reuseFailAlloc_1052_, 1, v_snd_1044_);
v___x_1051_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
return v___x_1051_;
}
}
}
}
}
case 3:
{
lean_object* v_x_1056_; lean_object* v_cidx_1057_; lean_object* v_b_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1076_; 
v_x_1056_ = lean_ctor_get(v_x_964_, 0);
v_cidx_1057_ = lean_ctor_get(v_x_964_, 1);
v_b_1058_ = lean_ctor_get(v_x_964_, 2);
v_isSharedCheck_1076_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1076_ == 0)
{
v___x_1060_ = v_x_964_;
v_isShared_1061_ = v_isSharedCheck_1076_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_b_1058_);
lean_inc(v_cidx_1057_);
lean_inc(v_x_1056_);
lean_dec(v_x_964_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1076_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v_fst_1064_; lean_object* v_snd_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1075_; 
v___x_1062_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1056_, v_a_965_);
lean_dec(v_x_1056_);
v___x_1063_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1058_, v_a_965_, v_a_966_);
v_fst_1064_ = lean_ctor_get(v___x_1063_, 0);
v_snd_1065_ = lean_ctor_get(v___x_1063_, 1);
v_isSharedCheck_1075_ = !lean_is_exclusive(v___x_1063_);
if (v_isSharedCheck_1075_ == 0)
{
v___x_1067_ = v___x_1063_;
v_isShared_1068_ = v_isSharedCheck_1075_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_snd_1065_);
lean_inc(v_fst_1064_);
lean_dec(v___x_1063_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1075_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v___x_1070_; 
if (v_isShared_1061_ == 0)
{
lean_ctor_set(v___x_1060_, 2, v_fst_1064_);
lean_ctor_set(v___x_1060_, 0, v___x_1062_);
v___x_1070_ = v___x_1060_;
goto v_reusejp_1069_;
}
else
{
lean_object* v_reuseFailAlloc_1074_; 
v_reuseFailAlloc_1074_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1074_, 0, v___x_1062_);
lean_ctor_set(v_reuseFailAlloc_1074_, 1, v_cidx_1057_);
lean_ctor_set(v_reuseFailAlloc_1074_, 2, v_fst_1064_);
v___x_1070_ = v_reuseFailAlloc_1074_;
goto v_reusejp_1069_;
}
v_reusejp_1069_:
{
lean_object* v___x_1072_; 
if (v_isShared_1068_ == 0)
{
lean_ctor_set(v___x_1067_, 0, v___x_1070_);
v___x_1072_ = v___x_1067_;
goto v_reusejp_1071_;
}
else
{
lean_object* v_reuseFailAlloc_1073_; 
v_reuseFailAlloc_1073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1073_, 0, v___x_1070_);
lean_ctor_set(v_reuseFailAlloc_1073_, 1, v_snd_1065_);
v___x_1072_ = v_reuseFailAlloc_1073_;
goto v_reusejp_1071_;
}
v_reusejp_1071_:
{
return v___x_1072_;
}
}
}
}
}
case 4:
{
lean_object* v_x_1077_; lean_object* v_i_1078_; lean_object* v_y_1079_; lean_object* v_b_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1099_; 
v_x_1077_ = lean_ctor_get(v_x_964_, 0);
v_i_1078_ = lean_ctor_get(v_x_964_, 1);
v_y_1079_ = lean_ctor_get(v_x_964_, 2);
v_b_1080_ = lean_ctor_get(v_x_964_, 3);
v_isSharedCheck_1099_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1099_ == 0)
{
v___x_1082_ = v_x_964_;
v_isShared_1083_ = v_isSharedCheck_1099_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_b_1080_);
lean_inc(v_y_1079_);
lean_inc(v_i_1078_);
lean_inc(v_x_1077_);
lean_dec(v_x_964_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1099_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v_fst_1087_; lean_object* v_snd_1088_; lean_object* v___x_1090_; uint8_t v_isShared_1091_; uint8_t v_isSharedCheck_1098_; 
v___x_1084_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1077_, v_a_965_);
lean_dec(v_x_1077_);
v___x_1085_ = l_Lean_IR_NormalizeIds_normIndex(v_y_1079_, v_a_965_);
lean_dec(v_y_1079_);
v___x_1086_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1080_, v_a_965_, v_a_966_);
v_fst_1087_ = lean_ctor_get(v___x_1086_, 0);
v_snd_1088_ = lean_ctor_get(v___x_1086_, 1);
v_isSharedCheck_1098_ = !lean_is_exclusive(v___x_1086_);
if (v_isSharedCheck_1098_ == 0)
{
v___x_1090_ = v___x_1086_;
v_isShared_1091_ = v_isSharedCheck_1098_;
goto v_resetjp_1089_;
}
else
{
lean_inc(v_snd_1088_);
lean_inc(v_fst_1087_);
lean_dec(v___x_1086_);
v___x_1090_ = lean_box(0);
v_isShared_1091_ = v_isSharedCheck_1098_;
goto v_resetjp_1089_;
}
v_resetjp_1089_:
{
lean_object* v___x_1093_; 
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 3, v_fst_1087_);
lean_ctor_set(v___x_1082_, 2, v___x_1085_);
lean_ctor_set(v___x_1082_, 0, v___x_1084_);
v___x_1093_ = v___x_1082_;
goto v_reusejp_1092_;
}
else
{
lean_object* v_reuseFailAlloc_1097_; 
v_reuseFailAlloc_1097_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1097_, 0, v___x_1084_);
lean_ctor_set(v_reuseFailAlloc_1097_, 1, v_i_1078_);
lean_ctor_set(v_reuseFailAlloc_1097_, 2, v___x_1085_);
lean_ctor_set(v_reuseFailAlloc_1097_, 3, v_fst_1087_);
v___x_1093_ = v_reuseFailAlloc_1097_;
goto v_reusejp_1092_;
}
v_reusejp_1092_:
{
lean_object* v___x_1095_; 
if (v_isShared_1091_ == 0)
{
lean_ctor_set(v___x_1090_, 0, v___x_1093_);
v___x_1095_ = v___x_1090_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v___x_1093_);
lean_ctor_set(v_reuseFailAlloc_1096_, 1, v_snd_1088_);
v___x_1095_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
return v___x_1095_;
}
}
}
}
}
case 5:
{
lean_object* v_x_1100_; lean_object* v_i_1101_; lean_object* v_offset_1102_; lean_object* v_y_1103_; lean_object* v_ty_1104_; lean_object* v_b_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1124_; 
v_x_1100_ = lean_ctor_get(v_x_964_, 0);
v_i_1101_ = lean_ctor_get(v_x_964_, 1);
v_offset_1102_ = lean_ctor_get(v_x_964_, 2);
v_y_1103_ = lean_ctor_get(v_x_964_, 3);
v_ty_1104_ = lean_ctor_get(v_x_964_, 4);
v_b_1105_ = lean_ctor_get(v_x_964_, 5);
v_isSharedCheck_1124_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1124_ == 0)
{
v___x_1107_ = v_x_964_;
v_isShared_1108_ = v_isSharedCheck_1124_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_b_1105_);
lean_inc(v_ty_1104_);
lean_inc(v_y_1103_);
lean_inc(v_offset_1102_);
lean_inc(v_i_1101_);
lean_inc(v_x_1100_);
lean_dec(v_x_964_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1124_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v_fst_1112_; lean_object* v_snd_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1123_; 
v___x_1109_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1100_, v_a_965_);
lean_dec(v_x_1100_);
v___x_1110_ = l_Lean_IR_NormalizeIds_normIndex(v_y_1103_, v_a_965_);
lean_dec(v_y_1103_);
v___x_1111_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1105_, v_a_965_, v_a_966_);
v_fst_1112_ = lean_ctor_get(v___x_1111_, 0);
v_snd_1113_ = lean_ctor_get(v___x_1111_, 1);
v_isSharedCheck_1123_ = !lean_is_exclusive(v___x_1111_);
if (v_isSharedCheck_1123_ == 0)
{
v___x_1115_ = v___x_1111_;
v_isShared_1116_ = v_isSharedCheck_1123_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_snd_1113_);
lean_inc(v_fst_1112_);
lean_dec(v___x_1111_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1123_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1108_ == 0)
{
lean_ctor_set(v___x_1107_, 5, v_fst_1112_);
lean_ctor_set(v___x_1107_, 3, v___x_1110_);
lean_ctor_set(v___x_1107_, 0, v___x_1109_);
v___x_1118_ = v___x_1107_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1122_; 
v_reuseFailAlloc_1122_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1122_, 0, v___x_1109_);
lean_ctor_set(v_reuseFailAlloc_1122_, 1, v_i_1101_);
lean_ctor_set(v_reuseFailAlloc_1122_, 2, v_offset_1102_);
lean_ctor_set(v_reuseFailAlloc_1122_, 3, v___x_1110_);
lean_ctor_set(v_reuseFailAlloc_1122_, 4, v_ty_1104_);
lean_ctor_set(v_reuseFailAlloc_1122_, 5, v_fst_1112_);
v___x_1118_ = v_reuseFailAlloc_1122_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
lean_object* v___x_1120_; 
if (v_isShared_1116_ == 0)
{
lean_ctor_set(v___x_1115_, 0, v___x_1118_);
v___x_1120_ = v___x_1115_;
goto v_reusejp_1119_;
}
else
{
lean_object* v_reuseFailAlloc_1121_; 
v_reuseFailAlloc_1121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1121_, 0, v___x_1118_);
lean_ctor_set(v_reuseFailAlloc_1121_, 1, v_snd_1113_);
v___x_1120_ = v_reuseFailAlloc_1121_;
goto v_reusejp_1119_;
}
v_reusejp_1119_:
{
return v___x_1120_;
}
}
}
}
}
case 6:
{
lean_object* v_x_1125_; lean_object* v_n_1126_; uint8_t v_c_1127_; uint8_t v_persistent_1128_; lean_object* v_b_1129_; lean_object* v___x_1131_; uint8_t v_isShared_1132_; uint8_t v_isSharedCheck_1147_; 
v_x_1125_ = lean_ctor_get(v_x_964_, 0);
v_n_1126_ = lean_ctor_get(v_x_964_, 1);
v_c_1127_ = lean_ctor_get_uint8(v_x_964_, sizeof(void*)*3);
v_persistent_1128_ = lean_ctor_get_uint8(v_x_964_, sizeof(void*)*3 + 1);
v_b_1129_ = lean_ctor_get(v_x_964_, 2);
v_isSharedCheck_1147_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1147_ == 0)
{
v___x_1131_ = v_x_964_;
v_isShared_1132_ = v_isSharedCheck_1147_;
goto v_resetjp_1130_;
}
else
{
lean_inc(v_b_1129_);
lean_inc(v_n_1126_);
lean_inc(v_x_1125_);
lean_dec(v_x_964_);
v___x_1131_ = lean_box(0);
v_isShared_1132_ = v_isSharedCheck_1147_;
goto v_resetjp_1130_;
}
v_resetjp_1130_:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v_fst_1135_; lean_object* v_snd_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1146_; 
v___x_1133_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1125_, v_a_965_);
lean_dec(v_x_1125_);
v___x_1134_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1129_, v_a_965_, v_a_966_);
v_fst_1135_ = lean_ctor_get(v___x_1134_, 0);
v_snd_1136_ = lean_ctor_get(v___x_1134_, 1);
v_isSharedCheck_1146_ = !lean_is_exclusive(v___x_1134_);
if (v_isSharedCheck_1146_ == 0)
{
v___x_1138_ = v___x_1134_;
v_isShared_1139_ = v_isSharedCheck_1146_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_snd_1136_);
lean_inc(v_fst_1135_);
lean_dec(v___x_1134_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1146_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
lean_object* v___x_1141_; 
if (v_isShared_1132_ == 0)
{
lean_ctor_set(v___x_1131_, 2, v_fst_1135_);
lean_ctor_set(v___x_1131_, 0, v___x_1133_);
v___x_1141_ = v___x_1131_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v___x_1133_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v_n_1126_);
lean_ctor_set(v_reuseFailAlloc_1145_, 2, v_fst_1135_);
lean_ctor_set_uint8(v_reuseFailAlloc_1145_, sizeof(void*)*3, v_c_1127_);
lean_ctor_set_uint8(v_reuseFailAlloc_1145_, sizeof(void*)*3 + 1, v_persistent_1128_);
v___x_1141_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
lean_object* v___x_1143_; 
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 0, v___x_1141_);
v___x_1143_ = v___x_1138_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v___x_1141_);
lean_ctor_set(v_reuseFailAlloc_1144_, 1, v_snd_1136_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
}
}
}
case 7:
{
lean_object* v_x_1148_; lean_object* v_n_1149_; uint8_t v_c_1150_; uint8_t v_persistent_1151_; lean_object* v_b_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1170_; 
v_x_1148_ = lean_ctor_get(v_x_964_, 0);
v_n_1149_ = lean_ctor_get(v_x_964_, 1);
v_c_1150_ = lean_ctor_get_uint8(v_x_964_, sizeof(void*)*3);
v_persistent_1151_ = lean_ctor_get_uint8(v_x_964_, sizeof(void*)*3 + 1);
v_b_1152_ = lean_ctor_get(v_x_964_, 2);
v_isSharedCheck_1170_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1170_ == 0)
{
v___x_1154_ = v_x_964_;
v_isShared_1155_ = v_isSharedCheck_1170_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_b_1152_);
lean_inc(v_n_1149_);
lean_inc(v_x_1148_);
lean_dec(v_x_964_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1170_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v_fst_1158_; lean_object* v_snd_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1169_; 
v___x_1156_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1148_, v_a_965_);
lean_dec(v_x_1148_);
v___x_1157_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1152_, v_a_965_, v_a_966_);
v_fst_1158_ = lean_ctor_get(v___x_1157_, 0);
v_snd_1159_ = lean_ctor_get(v___x_1157_, 1);
v_isSharedCheck_1169_ = !lean_is_exclusive(v___x_1157_);
if (v_isSharedCheck_1169_ == 0)
{
v___x_1161_ = v___x_1157_;
v_isShared_1162_ = v_isSharedCheck_1169_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_snd_1159_);
lean_inc(v_fst_1158_);
lean_dec(v___x_1157_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1169_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v___x_1164_; 
if (v_isShared_1155_ == 0)
{
lean_ctor_set(v___x_1154_, 2, v_fst_1158_);
lean_ctor_set(v___x_1154_, 0, v___x_1156_);
v___x_1164_ = v___x_1154_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v___x_1156_);
lean_ctor_set(v_reuseFailAlloc_1168_, 1, v_n_1149_);
lean_ctor_set(v_reuseFailAlloc_1168_, 2, v_fst_1158_);
lean_ctor_set_uint8(v_reuseFailAlloc_1168_, sizeof(void*)*3, v_c_1150_);
lean_ctor_set_uint8(v_reuseFailAlloc_1168_, sizeof(void*)*3 + 1, v_persistent_1151_);
v___x_1164_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1166_; 
if (v_isShared_1162_ == 0)
{
lean_ctor_set(v___x_1161_, 0, v___x_1164_);
v___x_1166_ = v___x_1161_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v___x_1164_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_snd_1159_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
}
case 8:
{
lean_object* v_x_1171_; lean_object* v_b_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1190_; 
v_x_1171_ = lean_ctor_get(v_x_964_, 0);
v_b_1172_ = lean_ctor_get(v_x_964_, 1);
v_isSharedCheck_1190_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1190_ == 0)
{
v___x_1174_ = v_x_964_;
v_isShared_1175_ = v_isSharedCheck_1190_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_b_1172_);
lean_inc(v_x_1171_);
lean_dec(v_x_964_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1190_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; lean_object* v_fst_1178_; lean_object* v_snd_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1189_; 
v___x_1176_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1171_, v_a_965_);
lean_dec(v_x_1171_);
v___x_1177_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1172_, v_a_965_, v_a_966_);
v_fst_1178_ = lean_ctor_get(v___x_1177_, 0);
v_snd_1179_ = lean_ctor_get(v___x_1177_, 1);
v_isSharedCheck_1189_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1189_ == 0)
{
v___x_1181_ = v___x_1177_;
v_isShared_1182_ = v_isSharedCheck_1189_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_snd_1179_);
lean_inc(v_fst_1178_);
lean_dec(v___x_1177_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1189_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v___x_1184_; 
if (v_isShared_1175_ == 0)
{
lean_ctor_set(v___x_1174_, 1, v_fst_1178_);
lean_ctor_set(v___x_1174_, 0, v___x_1176_);
v___x_1184_ = v___x_1174_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1188_; 
v_reuseFailAlloc_1188_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1188_, 0, v___x_1176_);
lean_ctor_set(v_reuseFailAlloc_1188_, 1, v_fst_1178_);
v___x_1184_ = v_reuseFailAlloc_1188_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
lean_object* v___x_1186_; 
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 0, v___x_1184_);
v___x_1186_ = v___x_1181_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v___x_1184_);
lean_ctor_set(v_reuseFailAlloc_1187_, 1, v_snd_1179_);
v___x_1186_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
return v___x_1186_;
}
}
}
}
}
case 9:
{
lean_object* v_tid_1191_; lean_object* v_x_1192_; lean_object* v_xType_1193_; lean_object* v_cs_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1214_; 
v_tid_1191_ = lean_ctor_get(v_x_964_, 0);
v_x_1192_ = lean_ctor_get(v_x_964_, 1);
v_xType_1193_ = lean_ctor_get(v_x_964_, 2);
v_cs_1194_ = lean_ctor_get(v_x_964_, 3);
v_isSharedCheck_1214_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1214_ == 0)
{
v___x_1196_ = v_x_964_;
v_isShared_1197_ = v_isSharedCheck_1214_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_cs_1194_);
lean_inc(v_xType_1193_);
lean_inc(v_x_1192_);
lean_inc(v_tid_1191_);
lean_dec(v_x_964_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1214_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v___x_1198_; size_t v_sz_1199_; size_t v___x_1200_; lean_object* v___x_1201_; lean_object* v_fst_1202_; lean_object* v_snd_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1213_; 
v___x_1198_ = l_Lean_IR_NormalizeIds_normIndex(v_x_1192_, v_a_965_);
lean_dec(v_x_1192_);
v_sz_1199_ = lean_array_size(v_cs_1194_);
v___x_1200_ = ((size_t)0ULL);
v___x_1201_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__2(v_sz_1199_, v___x_1200_, v_cs_1194_, v_a_965_, v_a_966_);
v_fst_1202_ = lean_ctor_get(v___x_1201_, 0);
v_snd_1203_ = lean_ctor_get(v___x_1201_, 1);
v_isSharedCheck_1213_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1213_ == 0)
{
v___x_1205_ = v___x_1201_;
v_isShared_1206_ = v_isSharedCheck_1213_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_snd_1203_);
lean_inc(v_fst_1202_);
lean_dec(v___x_1201_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1213_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v___x_1208_; 
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 3, v_fst_1202_);
lean_ctor_set(v___x_1196_, 1, v___x_1198_);
v___x_1208_ = v___x_1196_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v_tid_1191_);
lean_ctor_set(v_reuseFailAlloc_1212_, 1, v___x_1198_);
lean_ctor_set(v_reuseFailAlloc_1212_, 2, v_xType_1193_);
lean_ctor_set(v_reuseFailAlloc_1212_, 3, v_fst_1202_);
v___x_1208_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
lean_object* v___x_1210_; 
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 0, v___x_1208_);
v___x_1210_ = v___x_1205_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1208_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v_snd_1203_);
v___x_1210_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1209_;
}
v_reusejp_1209_:
{
return v___x_1210_;
}
}
}
}
}
case 10:
{
lean_object* v_x_1215_; lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1224_; 
v_x_1215_ = lean_ctor_get(v_x_964_, 0);
v_isSharedCheck_1224_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1224_ == 0)
{
v___x_1217_ = v_x_964_;
v_isShared_1218_ = v_isSharedCheck_1224_;
goto v_resetjp_1216_;
}
else
{
lean_inc(v_x_1215_);
lean_dec(v_x_964_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1224_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v___x_1219_; lean_object* v___x_1221_; 
v___x_1219_ = l_Lean_IR_NormalizeIds_normArg(v_x_1215_, v_a_965_);
if (v_isShared_1218_ == 0)
{
lean_ctor_set(v___x_1217_, 0, v___x_1219_);
v___x_1221_ = v___x_1217_;
goto v_reusejp_1220_;
}
else
{
lean_object* v_reuseFailAlloc_1223_; 
v_reuseFailAlloc_1223_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1223_, 0, v___x_1219_);
v___x_1221_ = v_reuseFailAlloc_1223_;
goto v_reusejp_1220_;
}
v_reusejp_1220_:
{
lean_object* v___x_1222_; 
v___x_1222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1222_, 0, v___x_1221_);
lean_ctor_set(v___x_1222_, 1, v_a_966_);
return v___x_1222_;
}
}
}
case 11:
{
lean_object* v_j_1225_; lean_object* v_ys_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1236_; 
v_j_1225_ = lean_ctor_get(v_x_964_, 0);
v_ys_1226_ = lean_ctor_get(v_x_964_, 1);
v_isSharedCheck_1236_ = !lean_is_exclusive(v_x_964_);
if (v_isSharedCheck_1236_ == 0)
{
v___x_1228_ = v_x_964_;
v_isShared_1229_ = v_isSharedCheck_1236_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_ys_1226_);
lean_inc(v_j_1225_);
lean_dec(v_x_964_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1236_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1233_; 
v___x_1230_ = l_Lean_IR_NormalizeIds_normIndex(v_j_1225_, v_a_965_);
lean_dec(v_j_1225_);
v___x_1231_ = l_Lean_IR_NormalizeIds_normArgs(v_ys_1226_, v_a_965_);
if (v_isShared_1229_ == 0)
{
lean_ctor_set(v___x_1228_, 1, v___x_1231_);
lean_ctor_set(v___x_1228_, 0, v___x_1230_);
v___x_1233_ = v___x_1228_;
goto v_reusejp_1232_;
}
else
{
lean_object* v_reuseFailAlloc_1235_; 
v_reuseFailAlloc_1235_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1235_, 0, v___x_1230_);
lean_ctor_set(v_reuseFailAlloc_1235_, 1, v___x_1231_);
v___x_1233_ = v_reuseFailAlloc_1235_;
goto v_reusejp_1232_;
}
v_reusejp_1232_:
{
lean_object* v___x_1234_; 
v___x_1234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1234_, 0, v___x_1233_);
lean_ctor_set(v___x_1234_, 1, v_a_966_);
return v___x_1234_;
}
}
}
case 12:
{
lean_object* v___x_1237_; 
v___x_1237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1237_, 0, v_x_964_);
lean_ctor_set(v___x_1237_, 1, v_a_966_);
return v___x_1237_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__2(size_t v_sz_1238_, size_t v_i_1239_, lean_object* v_bs_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_){
_start:
{
uint8_t v___x_1243_; 
v___x_1243_ = lean_usize_dec_lt(v_i_1239_, v_sz_1238_);
if (v___x_1243_ == 0)
{
lean_object* v___x_1244_; 
v___x_1244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1244_, 0, v_bs_1240_);
lean_ctor_set(v___x_1244_, 1, v___y_1242_);
return v___x_1244_;
}
else
{
lean_object* v_v_1245_; lean_object* v___x_1246_; lean_object* v_bs_x27_1247_; lean_object* v_fst_1249_; lean_object* v_snd_1250_; 
v_v_1245_ = lean_array_uget(v_bs_1240_, v_i_1239_);
v___x_1246_ = lean_unsigned_to_nat(0u);
v_bs_x27_1247_ = lean_array_uset(v_bs_1240_, v_i_1239_, v___x_1246_);
if (lean_obj_tag(v_v_1245_) == 0)
{
lean_object* v_info_1255_; lean_object* v_b_1256_; lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1266_; 
v_info_1255_ = lean_ctor_get(v_v_1245_, 0);
v_b_1256_ = lean_ctor_get(v_v_1245_, 1);
v_isSharedCheck_1266_ = !lean_is_exclusive(v_v_1245_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1258_ = v_v_1245_;
v_isShared_1259_ = v_isSharedCheck_1266_;
goto v_resetjp_1257_;
}
else
{
lean_inc(v_b_1256_);
lean_inc(v_info_1255_);
lean_dec(v_v_1245_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1266_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v___x_1260_; lean_object* v_fst_1261_; lean_object* v_snd_1262_; lean_object* v___x_1264_; 
v___x_1260_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1256_, v___y_1241_, v___y_1242_);
v_fst_1261_ = lean_ctor_get(v___x_1260_, 0);
lean_inc(v_fst_1261_);
v_snd_1262_ = lean_ctor_get(v___x_1260_, 1);
lean_inc(v_snd_1262_);
lean_dec_ref(v___x_1260_);
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 1, v_fst_1261_);
v___x_1264_ = v___x_1258_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v_info_1255_);
lean_ctor_set(v_reuseFailAlloc_1265_, 1, v_fst_1261_);
v___x_1264_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
v_fst_1249_ = v___x_1264_;
v_snd_1250_ = v_snd_1262_;
goto v___jp_1248_;
}
}
}
else
{
lean_object* v_b_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1277_; 
v_b_1267_ = lean_ctor_get(v_v_1245_, 0);
v_isSharedCheck_1277_ = !lean_is_exclusive(v_v_1245_);
if (v_isSharedCheck_1277_ == 0)
{
v___x_1269_ = v_v_1245_;
v_isShared_1270_ = v_isSharedCheck_1277_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_b_1267_);
lean_dec(v_v_1245_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1277_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1271_; lean_object* v_fst_1272_; lean_object* v_snd_1273_; lean_object* v___x_1275_; 
v___x_1271_ = l_Lean_IR_NormalizeIds_normFnBody(v_b_1267_, v___y_1241_, v___y_1242_);
v_fst_1272_ = lean_ctor_get(v___x_1271_, 0);
lean_inc(v_fst_1272_);
v_snd_1273_ = lean_ctor_get(v___x_1271_, 1);
lean_inc(v_snd_1273_);
lean_dec_ref(v___x_1271_);
if (v_isShared_1270_ == 0)
{
lean_ctor_set(v___x_1269_, 0, v_fst_1272_);
v___x_1275_ = v___x_1269_;
goto v_reusejp_1274_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_fst_1272_);
v___x_1275_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1274_;
}
v_reusejp_1274_:
{
v_fst_1249_ = v___x_1275_;
v_snd_1250_ = v_snd_1273_;
goto v___jp_1248_;
}
}
}
v___jp_1248_:
{
size_t v___x_1251_; size_t v___x_1252_; lean_object* v___x_1253_; 
v___x_1251_ = ((size_t)1ULL);
v___x_1252_ = lean_usize_add(v_i_1239_, v___x_1251_);
v___x_1253_ = lean_array_uset(v_bs_x27_1247_, v_i_1239_, v_fst_1249_);
v_i_1239_ = v___x_1252_;
v_bs_1240_ = v___x_1253_;
v___y_1242_ = v_snd_1250_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__2___boxed(lean_object* v_sz_1278_, lean_object* v_i_1279_, lean_object* v_bs_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
size_t v_sz_boxed_1283_; size_t v_i_boxed_1284_; lean_object* v_res_1285_; 
v_sz_boxed_1283_ = lean_unbox_usize(v_sz_1278_);
lean_dec(v_sz_1278_);
v_i_boxed_1284_ = lean_unbox_usize(v_i_1279_);
lean_dec(v_i_1279_);
v_res_1285_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_NormalizeIds_normFnBody_spec__2(v_sz_boxed_1283_, v_i_boxed_1284_, v_bs_1280_, v___y_1281_, v___y_1282_);
lean_dec(v___y_1281_);
return v_res_1285_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normFnBody___boxed(lean_object* v_x_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_){
_start:
{
lean_object* v_res_1289_; 
v_res_1289_ = l_Lean_IR_NormalizeIds_normFnBody(v_x_1286_, v_a_1287_, v_a_1288_);
lean_dec(v_a_1287_);
return v_res_1289_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normDecl(lean_object* v_d_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_){
_start:
{
if (lean_ptr_tag(v_d_1290_) == 0)
{
lean_object* v_xs_1293_; lean_object* v_body_1294_; lean_object* v_fst_1296_; lean_object* v_snd_1297_; lean_object* v___x_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
v_xs_1293_ = lean_ctor_get(v_d_1290_, 1);
v_body_1294_ = lean_ctor_get(v_d_1290_, 3);
v___x_1309_ = lean_unsigned_to_nat(0u);
v___x_1310_ = lean_array_get_size(v_xs_1293_);
v___x_1311_ = lean_nat_dec_lt(v___x_1309_, v___x_1310_);
if (v___x_1311_ == 0)
{
lean_inc(v_a_1291_);
v_fst_1296_ = v_a_1291_;
v_snd_1297_ = v_a_1292_;
goto v___jp_1295_;
}
else
{
size_t v___x_1312_; size_t v___x_1313_; lean_object* v___x_1314_; lean_object* v_fst_1315_; lean_object* v_snd_1316_; 
v___x_1312_ = ((size_t)0ULL);
v___x_1313_ = lean_usize_of_nat(v___x_1310_);
lean_inc(v_a_1291_);
v___x_1314_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_IR_NormalizeIds_normFnBody_spec__1(v_xs_1293_, v___x_1312_, v___x_1313_, v_a_1291_, v_a_1292_);
v_fst_1315_ = lean_ctor_get(v___x_1314_, 0);
lean_inc(v_fst_1315_);
v_snd_1316_ = lean_ctor_get(v___x_1314_, 1);
lean_inc(v_snd_1316_);
lean_dec_ref(v___x_1314_);
v_fst_1296_ = v_fst_1315_;
v_snd_1297_ = v_snd_1316_;
goto v___jp_1295_;
}
v___jp_1295_:
{
lean_object* v___x_1298_; lean_object* v_fst_1299_; lean_object* v_snd_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1308_; 
lean_inc(v_body_1294_);
v___x_1298_ = l_Lean_IR_NormalizeIds_normFnBody(v_body_1294_, v_fst_1296_, v_snd_1297_);
lean_dec(v_fst_1296_);
v_fst_1299_ = lean_ctor_get(v___x_1298_, 0);
v_snd_1300_ = lean_ctor_get(v___x_1298_, 1);
v_isSharedCheck_1308_ = !lean_is_exclusive(v___x_1298_);
if (v_isSharedCheck_1308_ == 0)
{
v___x_1302_ = v___x_1298_;
v_isShared_1303_ = v_isSharedCheck_1308_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_snd_1300_);
lean_inc(v_fst_1299_);
lean_dec(v___x_1298_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1308_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1304_; lean_object* v___x_1306_; 
v___x_1304_ = l_Lean_IR_Decl_updateBody_x21(v_d_1290_, v_fst_1299_);
if (v_isShared_1303_ == 0)
{
lean_ctor_set(v___x_1302_, 0, v___x_1304_);
v___x_1306_ = v___x_1302_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_snd_1300_);
v___x_1306_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
return v___x_1306_;
}
}
}
}
else
{
lean_object* v___x_1317_; 
v___x_1317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1317_, 0, v_d_1290_);
lean_ctor_set(v___x_1317_, 1, v_a_1292_);
return v___x_1317_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_NormalizeIds_normDecl___boxed(lean_object* v_d_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_){
_start:
{
lean_object* v_res_1321_; 
v_res_1321_ = l_Lean_IR_NormalizeIds_normDecl(v_d_1318_, v_a_1319_, v_a_1320_);
lean_dec(v_a_1319_);
return v_res_1321_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_Decl_normalizeIds(lean_object* v_d_1322_){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v_fst_1326_; 
v___x_1323_ = lean_box(1);
v___x_1324_ = lean_unsigned_to_nat(1u);
v___x_1325_ = l_Lean_IR_NormalizeIds_normDecl(v_d_1322_, v___x_1323_, v___x_1324_);
v_fst_1326_ = lean_ctor_get(v___x_1325_, 0);
lean_inc(v_fst_1326_);
lean_dec_ref(v___x_1325_);
return v_fst_1326_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapArg(lean_object* v_f_1327_, lean_object* v_x_1328_){
_start:
{
if (!lean_is_scalar(v_x_1328_))
{
lean_object* v_id_1329_; lean_object* v___x_1331_; uint8_t v_isShared_1332_; uint8_t v_isSharedCheck_1337_; 
v_id_1329_ = lean_ctor_get(v_x_1328_, 0);
v_isSharedCheck_1337_ = !lean_is_exclusive(v_x_1328_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1331_ = v_x_1328_;
v_isShared_1332_ = v_isSharedCheck_1337_;
goto v_resetjp_1330_;
}
else
{
lean_inc(v_id_1329_);
lean_dec(v_x_1328_);
v___x_1331_ = lean_box(0);
v_isShared_1332_ = v_isSharedCheck_1337_;
goto v_resetjp_1330_;
}
v_resetjp_1330_:
{
lean_object* v___x_1333_; lean_object* v___x_1335_; 
v___x_1333_ = lean_apply_1(v_f_1327_, v_id_1329_);
if (v_isShared_1332_ == 0)
{
lean_ctor_set(v___x_1331_, 0, v___x_1333_);
v___x_1335_ = v___x_1331_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v___x_1333_);
v___x_1335_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
return v___x_1335_;
}
}
}
else
{
lean_dec_ref(v_f_1327_);
return v_x_1328_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapArgs_spec__0(lean_object* v_f_1338_, size_t v_sz_1339_, size_t v_i_1340_, lean_object* v_bs_1341_){
_start:
{
uint8_t v___x_1342_; 
v___x_1342_ = lean_usize_dec_lt(v_i_1340_, v_sz_1339_);
if (v___x_1342_ == 0)
{
lean_dec_ref(v_f_1338_);
return v_bs_1341_;
}
else
{
lean_object* v_v_1343_; lean_object* v___x_1344_; lean_object* v_bs_x27_1345_; lean_object* v___y_1347_; 
v_v_1343_ = lean_array_uget(v_bs_1341_, v_i_1340_);
v___x_1344_ = lean_unsigned_to_nat(0u);
v_bs_x27_1345_ = lean_array_uset(v_bs_1341_, v_i_1340_, v___x_1344_);
if (!lean_is_scalar(v_v_1343_))
{
lean_object* v_id_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1360_; 
v_id_1352_ = lean_ctor_get(v_v_1343_, 0);
v_isSharedCheck_1360_ = !lean_is_exclusive(v_v_1343_);
if (v_isSharedCheck_1360_ == 0)
{
v___x_1354_ = v_v_1343_;
v_isShared_1355_ = v_isSharedCheck_1360_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_id_1352_);
lean_dec(v_v_1343_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1360_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
lean_object* v___x_1356_; lean_object* v___x_1358_; 
lean_inc_ref(v_f_1338_);
v___x_1356_ = lean_apply_1(v_f_1338_, v_id_1352_);
if (v_isShared_1355_ == 0)
{
lean_ctor_set(v___x_1354_, 0, v___x_1356_);
v___x_1358_ = v___x_1354_;
goto v_reusejp_1357_;
}
else
{
lean_object* v_reuseFailAlloc_1359_; 
v_reuseFailAlloc_1359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1359_, 0, v___x_1356_);
v___x_1358_ = v_reuseFailAlloc_1359_;
goto v_reusejp_1357_;
}
v_reusejp_1357_:
{
v___y_1347_ = v___x_1358_;
goto v___jp_1346_;
}
}
}
else
{
v___y_1347_ = v_v_1343_;
goto v___jp_1346_;
}
v___jp_1346_:
{
size_t v___x_1348_; size_t v___x_1349_; lean_object* v___x_1350_; 
v___x_1348_ = ((size_t)1ULL);
v___x_1349_ = lean_usize_add(v_i_1340_, v___x_1348_);
v___x_1350_ = lean_array_uset(v_bs_x27_1345_, v_i_1340_, v___y_1347_);
v_i_1340_ = v___x_1349_;
v_bs_1341_ = v___x_1350_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapArgs_spec__0___boxed(lean_object* v_f_1361_, lean_object* v_sz_1362_, lean_object* v_i_1363_, lean_object* v_bs_1364_){
_start:
{
size_t v_sz_boxed_1365_; size_t v_i_boxed_1366_; lean_object* v_res_1367_; 
v_sz_boxed_1365_ = lean_unbox_usize(v_sz_1362_);
lean_dec(v_sz_1362_);
v_i_boxed_1366_ = lean_unbox_usize(v_i_1363_);
lean_dec(v_i_1363_);
v_res_1367_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapArgs_spec__0(v_f_1361_, v_sz_boxed_1365_, v_i_boxed_1366_, v_bs_1364_);
return v_res_1367_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapArgs(lean_object* v_f_1368_, lean_object* v_as_1369_){
_start:
{
size_t v_sz_1370_; size_t v___x_1371_; lean_object* v___x_1372_; 
v_sz_1370_ = lean_array_size(v_as_1369_);
v___x_1371_ = ((size_t)0ULL);
v___x_1372_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapArgs_spec__0(v_f_1368_, v_sz_1370_, v___x_1371_, v_as_1369_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapExpr(lean_object* v_f_1373_, lean_object* v_x_1374_){
_start:
{
switch(lean_ptr_tag(v_x_1374_))
{
case 0:
{
lean_object* v_i_1375_; lean_object* v_ys_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1384_; 
v_i_1375_ = lean_ctor_get(v_x_1374_, 0);
v_ys_1376_ = lean_ctor_get(v_x_1374_, 1);
v_isSharedCheck_1384_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1384_ == 0)
{
v___x_1378_ = v_x_1374_;
v_isShared_1379_ = v_isSharedCheck_1384_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_ys_1376_);
lean_inc(v_i_1375_);
lean_dec(v_x_1374_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1384_;
goto v_resetjp_1377_;
}
v_resetjp_1377_:
{
lean_object* v___x_1380_; lean_object* v___x_1382_; 
v___x_1380_ = l_Lean_IR_MapVars_mapArgs(v_f_1373_, v_ys_1376_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set(v___x_1378_, 1, v___x_1380_);
v___x_1382_ = v___x_1378_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1383_; 
v_reuseFailAlloc_1383_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1383_, 0, v_i_1375_);
lean_ctor_set(v_reuseFailAlloc_1383_, 1, v___x_1380_);
v___x_1382_ = v_reuseFailAlloc_1383_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
return v___x_1382_;
}
}
}
case 1:
{
lean_object* v_n_1385_; lean_object* v_x_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1394_; 
v_n_1385_ = lean_ctor_get(v_x_1374_, 0);
v_x_1386_ = lean_ctor_get(v_x_1374_, 1);
v_isSharedCheck_1394_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1394_ == 0)
{
v___x_1388_ = v_x_1374_;
v_isShared_1389_ = v_isSharedCheck_1394_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_x_1386_);
lean_inc(v_n_1385_);
lean_dec(v_x_1374_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1394_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
lean_object* v___x_1390_; lean_object* v___x_1392_; 
v___x_1390_ = lean_apply_1(v_f_1373_, v_x_1386_);
if (v_isShared_1389_ == 0)
{
lean_ctor_set(v___x_1388_, 1, v___x_1390_);
v___x_1392_ = v___x_1388_;
goto v_reusejp_1391_;
}
else
{
lean_object* v_reuseFailAlloc_1393_; 
v_reuseFailAlloc_1393_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1393_, 0, v_n_1385_);
lean_ctor_set(v_reuseFailAlloc_1393_, 1, v___x_1390_);
v___x_1392_ = v_reuseFailAlloc_1393_;
goto v_reusejp_1391_;
}
v_reusejp_1391_:
{
return v___x_1392_;
}
}
}
case 2:
{
lean_object* v_x_1395_; lean_object* v_i_1396_; uint8_t v_updtHeader_1397_; lean_object* v_ys_1398_; lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1407_; 
v_x_1395_ = lean_ctor_get(v_x_1374_, 0);
v_i_1396_ = lean_ctor_get(v_x_1374_, 1);
v_updtHeader_1397_ = lean_ctor_get_uint8(v_x_1374_, sizeof(void*)*3);
v_ys_1398_ = lean_ctor_get(v_x_1374_, 2);
v_isSharedCheck_1407_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1407_ == 0)
{
v___x_1400_ = v_x_1374_;
v_isShared_1401_ = v_isSharedCheck_1407_;
goto v_resetjp_1399_;
}
else
{
lean_inc(v_ys_1398_);
lean_inc(v_i_1396_);
lean_inc(v_x_1395_);
lean_dec(v_x_1374_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1407_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1405_; 
lean_inc_ref(v_f_1373_);
v___x_1402_ = lean_apply_1(v_f_1373_, v_x_1395_);
v___x_1403_ = l_Lean_IR_MapVars_mapArgs(v_f_1373_, v_ys_1398_);
if (v_isShared_1401_ == 0)
{
lean_ctor_set(v___x_1400_, 2, v___x_1403_);
lean_ctor_set(v___x_1400_, 0, v___x_1402_);
v___x_1405_ = v___x_1400_;
goto v_reusejp_1404_;
}
else
{
lean_object* v_reuseFailAlloc_1406_; 
v_reuseFailAlloc_1406_ = lean_alloc_ctor(2, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1406_, 0, v___x_1402_);
lean_ctor_set(v_reuseFailAlloc_1406_, 1, v_i_1396_);
lean_ctor_set(v_reuseFailAlloc_1406_, 2, v___x_1403_);
lean_ctor_set_uint8(v_reuseFailAlloc_1406_, sizeof(void*)*3, v_updtHeader_1397_);
v___x_1405_ = v_reuseFailAlloc_1406_;
goto v_reusejp_1404_;
}
v_reusejp_1404_:
{
return v___x_1405_;
}
}
}
case 3:
{
lean_object* v_i_1408_; lean_object* v_x_1409_; lean_object* v___x_1411_; uint8_t v_isShared_1412_; uint8_t v_isSharedCheck_1417_; 
v_i_1408_ = lean_ctor_get(v_x_1374_, 0);
v_x_1409_ = lean_ctor_get(v_x_1374_, 1);
v_isSharedCheck_1417_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1417_ == 0)
{
v___x_1411_ = v_x_1374_;
v_isShared_1412_ = v_isSharedCheck_1417_;
goto v_resetjp_1410_;
}
else
{
lean_inc(v_x_1409_);
lean_inc(v_i_1408_);
lean_dec(v_x_1374_);
v___x_1411_ = lean_box(0);
v_isShared_1412_ = v_isSharedCheck_1417_;
goto v_resetjp_1410_;
}
v_resetjp_1410_:
{
lean_object* v___x_1413_; lean_object* v___x_1415_; 
v___x_1413_ = lean_apply_1(v_f_1373_, v_x_1409_);
if (v_isShared_1412_ == 0)
{
lean_ctor_set(v___x_1411_, 1, v___x_1413_);
v___x_1415_ = v___x_1411_;
goto v_reusejp_1414_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v_i_1408_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v___x_1413_);
v___x_1415_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1414_;
}
v_reusejp_1414_:
{
return v___x_1415_;
}
}
}
case 4:
{
lean_object* v_i_1418_; lean_object* v_x_1419_; lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1427_; 
v_i_1418_ = lean_ctor_get(v_x_1374_, 0);
v_x_1419_ = lean_ctor_get(v_x_1374_, 1);
v_isSharedCheck_1427_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1427_ == 0)
{
v___x_1421_ = v_x_1374_;
v_isShared_1422_ = v_isSharedCheck_1427_;
goto v_resetjp_1420_;
}
else
{
lean_inc(v_x_1419_);
lean_inc(v_i_1418_);
lean_dec(v_x_1374_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1427_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
lean_object* v___x_1423_; lean_object* v___x_1425_; 
v___x_1423_ = lean_apply_1(v_f_1373_, v_x_1419_);
if (v_isShared_1422_ == 0)
{
lean_ctor_set(v___x_1421_, 1, v___x_1423_);
v___x_1425_ = v___x_1421_;
goto v_reusejp_1424_;
}
else
{
lean_object* v_reuseFailAlloc_1426_; 
v_reuseFailAlloc_1426_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1426_, 0, v_i_1418_);
lean_ctor_set(v_reuseFailAlloc_1426_, 1, v___x_1423_);
v___x_1425_ = v_reuseFailAlloc_1426_;
goto v_reusejp_1424_;
}
v_reusejp_1424_:
{
return v___x_1425_;
}
}
}
case 5:
{
lean_object* v_n_1428_; lean_object* v_offset_1429_; lean_object* v_x_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1438_; 
v_n_1428_ = lean_ctor_get(v_x_1374_, 0);
v_offset_1429_ = lean_ctor_get(v_x_1374_, 1);
v_x_1430_ = lean_ctor_get(v_x_1374_, 2);
v_isSharedCheck_1438_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1438_ == 0)
{
v___x_1432_ = v_x_1374_;
v_isShared_1433_ = v_isSharedCheck_1438_;
goto v_resetjp_1431_;
}
else
{
lean_inc(v_x_1430_);
lean_inc(v_offset_1429_);
lean_inc(v_n_1428_);
lean_dec(v_x_1374_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1438_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
lean_object* v___x_1434_; lean_object* v___x_1436_; 
v___x_1434_ = lean_apply_1(v_f_1373_, v_x_1430_);
if (v_isShared_1433_ == 0)
{
lean_ctor_set(v___x_1432_, 2, v___x_1434_);
v___x_1436_ = v___x_1432_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v_n_1428_);
lean_ctor_set(v_reuseFailAlloc_1437_, 1, v_offset_1429_);
lean_ctor_set(v_reuseFailAlloc_1437_, 2, v___x_1434_);
v___x_1436_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
return v___x_1436_;
}
}
}
case 6:
{
lean_object* v_c_1439_; lean_object* v_ys_1440_; lean_object* v_mod_1441_; lean_object* v___x_1443_; uint8_t v_isShared_1444_; uint8_t v_isSharedCheck_1449_; 
v_c_1439_ = lean_ctor_get(v_x_1374_, 0);
v_ys_1440_ = lean_ctor_get(v_x_1374_, 1);
v_mod_1441_ = lean_ctor_get(v_x_1374_, 2);
v_isSharedCheck_1449_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1449_ == 0)
{
v___x_1443_ = v_x_1374_;
v_isShared_1444_ = v_isSharedCheck_1449_;
goto v_resetjp_1442_;
}
else
{
lean_inc(v_mod_1441_);
lean_inc(v_ys_1440_);
lean_inc(v_c_1439_);
lean_dec(v_x_1374_);
v___x_1443_ = lean_box(0);
v_isShared_1444_ = v_isSharedCheck_1449_;
goto v_resetjp_1442_;
}
v_resetjp_1442_:
{
lean_object* v___x_1445_; lean_object* v___x_1447_; 
v___x_1445_ = l_Lean_IR_MapVars_mapArgs(v_f_1373_, v_ys_1440_);
if (v_isShared_1444_ == 0)
{
lean_ctor_set(v___x_1443_, 1, v___x_1445_);
v___x_1447_ = v___x_1443_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(6, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v_c_1439_);
lean_ctor_set(v_reuseFailAlloc_1448_, 1, v___x_1445_);
lean_ctor_set(v_reuseFailAlloc_1448_, 2, v_mod_1441_);
v___x_1447_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
return v___x_1447_;
}
}
}
case 7:
{
lean_object* v_c_1450_; lean_object* v_ys_1451_; lean_object* v_mod_1452_; lean_object* v___x_1454_; uint8_t v_isShared_1455_; uint8_t v_isSharedCheck_1460_; 
v_c_1450_ = lean_ctor_get(v_x_1374_, 0);
v_ys_1451_ = lean_ctor_get(v_x_1374_, 1);
v_mod_1452_ = lean_ctor_get(v_x_1374_, 2);
v_isSharedCheck_1460_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1454_ = v_x_1374_;
v_isShared_1455_ = v_isSharedCheck_1460_;
goto v_resetjp_1453_;
}
else
{
lean_inc(v_mod_1452_);
lean_inc(v_ys_1451_);
lean_inc(v_c_1450_);
lean_dec(v_x_1374_);
v___x_1454_ = lean_box(0);
v_isShared_1455_ = v_isSharedCheck_1460_;
goto v_resetjp_1453_;
}
v_resetjp_1453_:
{
lean_object* v___x_1456_; lean_object* v___x_1458_; 
v___x_1456_ = l_Lean_IR_MapVars_mapArgs(v_f_1373_, v_ys_1451_);
if (v_isShared_1455_ == 0)
{
lean_ctor_set(v___x_1454_, 1, v___x_1456_);
v___x_1458_ = v___x_1454_;
goto v_reusejp_1457_;
}
else
{
lean_object* v_reuseFailAlloc_1459_; 
v_reuseFailAlloc_1459_ = lean_alloc_ctor(7, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1459_, 0, v_c_1450_);
lean_ctor_set(v_reuseFailAlloc_1459_, 1, v___x_1456_);
lean_ctor_set(v_reuseFailAlloc_1459_, 2, v_mod_1452_);
v___x_1458_ = v_reuseFailAlloc_1459_;
goto v_reusejp_1457_;
}
v_reusejp_1457_:
{
return v___x_1458_;
}
}
}
case 8:
{
lean_object* v_x_1461_; lean_object* v_ys_1462_; lean_object* v___x_1464_; uint8_t v_isShared_1465_; uint8_t v_isSharedCheck_1471_; 
v_x_1461_ = lean_ctor_get(v_x_1374_, 0);
v_ys_1462_ = lean_ctor_get(v_x_1374_, 1);
v_isSharedCheck_1471_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1464_ = v_x_1374_;
v_isShared_1465_ = v_isSharedCheck_1471_;
goto v_resetjp_1463_;
}
else
{
lean_inc(v_ys_1462_);
lean_inc(v_x_1461_);
lean_dec(v_x_1374_);
v___x_1464_ = lean_box(0);
v_isShared_1465_ = v_isSharedCheck_1471_;
goto v_resetjp_1463_;
}
v_resetjp_1463_:
{
lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1469_; 
lean_inc_ref(v_f_1373_);
v___x_1466_ = lean_apply_1(v_f_1373_, v_x_1461_);
v___x_1467_ = l_Lean_IR_MapVars_mapArgs(v_f_1373_, v_ys_1462_);
if (v_isShared_1465_ == 0)
{
lean_ctor_set(v___x_1464_, 1, v___x_1467_);
lean_ctor_set(v___x_1464_, 0, v___x_1466_);
v___x_1469_ = v___x_1464_;
goto v_reusejp_1468_;
}
else
{
lean_object* v_reuseFailAlloc_1470_; 
v_reuseFailAlloc_1470_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1470_, 0, v___x_1466_);
lean_ctor_set(v_reuseFailAlloc_1470_, 1, v___x_1467_);
v___x_1469_ = v_reuseFailAlloc_1470_;
goto v_reusejp_1468_;
}
v_reusejp_1468_:
{
return v___x_1469_;
}
}
}
case 9:
{
lean_object* v_ty_1472_; lean_object* v_x_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1481_; 
v_ty_1472_ = lean_ctor_get(v_x_1374_, 0);
v_x_1473_ = lean_ctor_get(v_x_1374_, 1);
v_isSharedCheck_1481_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1481_ == 0)
{
v___x_1475_ = v_x_1374_;
v_isShared_1476_ = v_isSharedCheck_1481_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_x_1473_);
lean_inc(v_ty_1472_);
lean_dec(v_x_1374_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1481_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v___x_1477_; lean_object* v___x_1479_; 
v___x_1477_ = lean_apply_1(v_f_1373_, v_x_1473_);
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 1, v___x_1477_);
v___x_1479_ = v___x_1475_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v_ty_1472_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v___x_1477_);
v___x_1479_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
return v___x_1479_;
}
}
}
case 10:
{
lean_object* v_x_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1490_; 
v_x_1482_ = lean_ctor_get(v_x_1374_, 0);
v_isSharedCheck_1490_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1490_ == 0)
{
v___x_1484_ = v_x_1374_;
v_isShared_1485_ = v_isSharedCheck_1490_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_x_1482_);
lean_dec(v_x_1374_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1490_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1486_; lean_object* v___x_1488_; 
v___x_1486_ = lean_apply_1(v_f_1373_, v_x_1482_);
if (v_isShared_1485_ == 0)
{
lean_ctor_set(v___x_1484_, 0, v___x_1486_);
v___x_1488_ = v___x_1484_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1489_; 
v_reuseFailAlloc_1489_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1489_, 0, v___x_1486_);
v___x_1488_ = v_reuseFailAlloc_1489_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
return v___x_1488_;
}
}
}
case 11:
{
lean_dec_ref(v_f_1373_);
return v_x_1374_;
}
case 12:
{
lean_object* v_x_1491_; lean_object* v___x_1493_; uint8_t v_isShared_1494_; uint8_t v_isSharedCheck_1499_; 
v_x_1491_ = lean_ctor_get(v_x_1374_, 0);
v_isSharedCheck_1499_ = !lean_is_exclusive(v_x_1374_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1493_ = v_x_1374_;
v_isShared_1494_ = v_isSharedCheck_1499_;
goto v_resetjp_1492_;
}
else
{
lean_inc(v_x_1491_);
lean_dec(v_x_1374_);
v___x_1493_ = lean_box(0);
v_isShared_1494_ = v_isSharedCheck_1499_;
goto v_resetjp_1492_;
}
v_resetjp_1492_:
{
lean_object* v___x_1495_; lean_object* v___x_1497_; 
v___x_1495_ = lean_apply_1(v_f_1373_, v_x_1491_);
if (v_isShared_1494_ == 0)
{
lean_ctor_set(v___x_1493_, 0, v___x_1495_);
v___x_1497_ = v___x_1493_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(12, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v___x_1495_);
v___x_1497_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
return v___x_1497_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_MapVars_mapFnBody(lean_object* v_f_1500_, lean_object* v_x_1501_){
_start:
{
switch(lean_obj_tag(v_x_1501_))
{
case 0:
{
lean_object* v_x_1502_; lean_object* v_ty_1503_; lean_object* v_e_1504_; lean_object* v_b_1505_; lean_object* v___x_1507_; uint8_t v_isShared_1508_; uint8_t v_isSharedCheck_1514_; 
v_x_1502_ = lean_ctor_get(v_x_1501_, 0);
v_ty_1503_ = lean_ctor_get(v_x_1501_, 1);
v_e_1504_ = lean_ctor_get(v_x_1501_, 2);
v_b_1505_ = lean_ctor_get(v_x_1501_, 3);
v_isSharedCheck_1514_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1514_ == 0)
{
v___x_1507_ = v_x_1501_;
v_isShared_1508_ = v_isSharedCheck_1514_;
goto v_resetjp_1506_;
}
else
{
lean_inc(v_b_1505_);
lean_inc(v_e_1504_);
lean_inc(v_ty_1503_);
lean_inc(v_x_1502_);
lean_dec(v_x_1501_);
v___x_1507_ = lean_box(0);
v_isShared_1508_ = v_isSharedCheck_1514_;
goto v_resetjp_1506_;
}
v_resetjp_1506_:
{
lean_object* v___x_1509_; lean_object* v___x_1510_; lean_object* v___x_1512_; 
lean_inc_ref(v_f_1500_);
v___x_1509_ = l_Lean_IR_MapVars_mapExpr(v_f_1500_, v_e_1504_);
v___x_1510_ = l_Lean_IR_MapVars_mapFnBody(v_f_1500_, v_b_1505_);
if (v_isShared_1508_ == 0)
{
lean_ctor_set(v___x_1507_, 3, v___x_1510_);
lean_ctor_set(v___x_1507_, 2, v___x_1509_);
v___x_1512_ = v___x_1507_;
goto v_reusejp_1511_;
}
else
{
lean_object* v_reuseFailAlloc_1513_; 
v_reuseFailAlloc_1513_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1513_, 0, v_x_1502_);
lean_ctor_set(v_reuseFailAlloc_1513_, 1, v_ty_1503_);
lean_ctor_set(v_reuseFailAlloc_1513_, 2, v___x_1509_);
lean_ctor_set(v_reuseFailAlloc_1513_, 3, v___x_1510_);
v___x_1512_ = v_reuseFailAlloc_1513_;
goto v_reusejp_1511_;
}
v_reusejp_1511_:
{
return v___x_1512_;
}
}
}
case 1:
{
lean_object* v_j_1515_; lean_object* v_xs_1516_; lean_object* v_v_1517_; lean_object* v_b_1518_; lean_object* v___x_1520_; uint8_t v_isShared_1521_; uint8_t v_isSharedCheck_1527_; 
v_j_1515_ = lean_ctor_get(v_x_1501_, 0);
v_xs_1516_ = lean_ctor_get(v_x_1501_, 1);
v_v_1517_ = lean_ctor_get(v_x_1501_, 2);
v_b_1518_ = lean_ctor_get(v_x_1501_, 3);
v_isSharedCheck_1527_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1527_ == 0)
{
v___x_1520_ = v_x_1501_;
v_isShared_1521_ = v_isSharedCheck_1527_;
goto v_resetjp_1519_;
}
else
{
lean_inc(v_b_1518_);
lean_inc(v_v_1517_);
lean_inc(v_xs_1516_);
lean_inc(v_j_1515_);
lean_dec(v_x_1501_);
v___x_1520_ = lean_box(0);
v_isShared_1521_ = v_isSharedCheck_1527_;
goto v_resetjp_1519_;
}
v_resetjp_1519_:
{
lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1525_; 
lean_inc_ref(v_f_1500_);
v___x_1522_ = l_Lean_IR_MapVars_mapFnBody(v_f_1500_, v_v_1517_);
v___x_1523_ = l_Lean_IR_MapVars_mapFnBody(v_f_1500_, v_b_1518_);
if (v_isShared_1521_ == 0)
{
lean_ctor_set(v___x_1520_, 3, v___x_1523_);
lean_ctor_set(v___x_1520_, 2, v___x_1522_);
v___x_1525_ = v___x_1520_;
goto v_reusejp_1524_;
}
else
{
lean_object* v_reuseFailAlloc_1526_; 
v_reuseFailAlloc_1526_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1526_, 0, v_j_1515_);
lean_ctor_set(v_reuseFailAlloc_1526_, 1, v_xs_1516_);
lean_ctor_set(v_reuseFailAlloc_1526_, 2, v___x_1522_);
lean_ctor_set(v_reuseFailAlloc_1526_, 3, v___x_1523_);
v___x_1525_ = v_reuseFailAlloc_1526_;
goto v_reusejp_1524_;
}
v_reusejp_1524_:
{
return v___x_1525_;
}
}
}
case 2:
{
lean_object* v_x_1528_; lean_object* v_i_1529_; lean_object* v_y_1530_; lean_object* v_b_1531_; lean_object* v___x_1533_; uint8_t v_isShared_1534_; uint8_t v_isSharedCheck_1551_; 
v_x_1528_ = lean_ctor_get(v_x_1501_, 0);
v_i_1529_ = lean_ctor_get(v_x_1501_, 1);
v_y_1530_ = lean_ctor_get(v_x_1501_, 2);
v_b_1531_ = lean_ctor_get(v_x_1501_, 3);
v_isSharedCheck_1551_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1533_ = v_x_1501_;
v_isShared_1534_ = v_isSharedCheck_1551_;
goto v_resetjp_1532_;
}
else
{
lean_inc(v_b_1531_);
lean_inc(v_y_1530_);
lean_inc(v_i_1529_);
lean_inc(v_x_1528_);
lean_dec(v_x_1501_);
v___x_1533_ = lean_box(0);
v_isShared_1534_ = v_isSharedCheck_1551_;
goto v_resetjp_1532_;
}
v_resetjp_1532_:
{
lean_object* v___x_1535_; lean_object* v___y_1537_; 
lean_inc_ref(v_f_1500_);
v___x_1535_ = lean_apply_1(v_f_1500_, v_x_1528_);
if (!lean_is_scalar(v_y_1530_))
{
lean_object* v_id_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1550_; 
v_id_1542_ = lean_ctor_get(v_y_1530_, 0);
v_isSharedCheck_1550_ = !lean_is_exclusive(v_y_1530_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1544_ = v_y_1530_;
v_isShared_1545_ = v_isSharedCheck_1550_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_id_1542_);
lean_dec(v_y_1530_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1550_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1546_; lean_object* v___x_1548_; 
lean_inc_ref(v_f_1500_);
v___x_1546_ = lean_apply_1(v_f_1500_, v_id_1542_);
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 0, v___x_1546_);
v___x_1548_ = v___x_1544_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1546_);
v___x_1548_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
v___y_1537_ = v___x_1548_;
goto v___jp_1536_;
}
}
}
else
{
v___y_1537_ = v_y_1530_;
goto v___jp_1536_;
}
v___jp_1536_:
{
lean_object* v___x_1538_; lean_object* v___x_1540_; 
v___x_1538_ = l_Lean_IR_MapVars_mapFnBody(v_f_1500_, v_b_1531_);
if (v_isShared_1534_ == 0)
{
lean_ctor_set(v___x_1533_, 3, v___x_1538_);
lean_ctor_set(v___x_1533_, 2, v___y_1537_);
lean_ctor_set(v___x_1533_, 0, v___x_1535_);
v___x_1540_ = v___x_1533_;
goto v_reusejp_1539_;
}
else
{
lean_object* v_reuseFailAlloc_1541_; 
v_reuseFailAlloc_1541_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1541_, 0, v___x_1535_);
lean_ctor_set(v_reuseFailAlloc_1541_, 1, v_i_1529_);
lean_ctor_set(v_reuseFailAlloc_1541_, 2, v___y_1537_);
lean_ctor_set(v_reuseFailAlloc_1541_, 3, v___x_1538_);
v___x_1540_ = v_reuseFailAlloc_1541_;
goto v_reusejp_1539_;
}
v_reusejp_1539_:
{
return v___x_1540_;
}
}
}
}
case 3:
{
lean_object* v_x_1552_; lean_object* v_cidx_1553_; lean_object* v_b_1554_; lean_object* v___x_1556_; uint8_t v_isShared_1557_; uint8_t v_isSharedCheck_1563_; 
v_x_1552_ = lean_ctor_get(v_x_1501_, 0);
v_cidx_1553_ = lean_ctor_get(v_x_1501_, 1);
v_b_1554_ = lean_ctor_get(v_x_1501_, 2);
v_isSharedCheck_1563_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1563_ == 0)
{
v___x_1556_ = v_x_1501_;
v_isShared_1557_ = v_isSharedCheck_1563_;
goto v_resetjp_1555_;
}
else
{
lean_inc(v_b_1554_);
lean_inc(v_cidx_1553_);
lean_inc(v_x_1552_);
lean_dec(v_x_1501_);
v___x_1556_ = lean_box(0);
v_isShared_1557_ = v_isSharedCheck_1563_;
goto v_resetjp_1555_;
}
v_resetjp_1555_:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1561_; 
lean_inc_ref(v_f_1500_);
v___x_1558_ = lean_apply_1(v_f_1500_, v_x_1552_);
v___x_1559_ = l_Lean_IR_MapVars_mapFnBody(v_f_1500_, v_b_1554_);
if (v_isShared_1557_ == 0)
{
lean_ctor_set(v___x_1556_, 2, v___x_1559_);
lean_ctor_set(v___x_1556_, 0, v___x_1558_);
v___x_1561_ = v___x_1556_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v___x_1558_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v_cidx_1553_);
lean_ctor_set(v_reuseFailAlloc_1562_, 2, v___x_1559_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
return v___x_1561_;
}
}
}
case 4:
{
lean_object* v_x_1564_; lean_object* v_i_1565_; lean_object* v_y_1566_; lean_object* v_b_1567_; lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1577_; 
v_x_1564_ = lean_ctor_get(v_x_1501_, 0);
v_i_1565_ = lean_ctor_get(v_x_1501_, 1);
v_y_1566_ = lean_ctor_get(v_x_1501_, 2);
v_b_1567_ = lean_ctor_get(v_x_1501_, 3);
v_isSharedCheck_1577_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1577_ == 0)
{
v___x_1569_ = v_x_1501_;
v_isShared_1570_ = v_isSharedCheck_1577_;
goto v_resetjp_1568_;
}
else
{
lean_inc(v_b_1567_);
lean_inc(v_y_1566_);
lean_inc(v_i_1565_);
lean_inc(v_x_1564_);
lean_dec(v_x_1501_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1577_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1575_; 
lean_inc_ref_n(v_f_1500_, 2);
v___x_1571_ = lean_apply_1(v_f_1500_, v_x_1564_);
v___x_1572_ = lean_apply_1(v_f_1500_, v_y_1566_);
v___x_1573_ = l_Lean_IR_MapVars_mapFnBody(v_f_1500_, v_b_1567_);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 3, v___x_1573_);
lean_ctor_set(v___x_1569_, 2, v___x_1572_);
lean_ctor_set(v___x_1569_, 0, v___x_1571_);
v___x_1575_ = v___x_1569_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(4, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v___x_1571_);
lean_ctor_set(v_reuseFailAlloc_1576_, 1, v_i_1565_);
lean_ctor_set(v_reuseFailAlloc_1576_, 2, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1576_, 3, v___x_1573_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
return v___x_1575_;
}
}
}
case 5:
{
lean_object* v_x_1578_; lean_object* v_i_1579_; lean_object* v_offset_1580_; lean_object* v_y_1581_; lean_object* v_ty_1582_; lean_object* v_b_1583_; lean_object* v___x_1585_; uint8_t v_isShared_1586_; uint8_t v_isSharedCheck_1593_; 
v_x_1578_ = lean_ctor_get(v_x_1501_, 0);
v_i_1579_ = lean_ctor_get(v_x_1501_, 1);
v_offset_1580_ = lean_ctor_get(v_x_1501_, 2);
v_y_1581_ = lean_ctor_get(v_x_1501_, 3);
v_ty_1582_ = lean_ctor_get(v_x_1501_, 4);
v_b_1583_ = lean_ctor_get(v_x_1501_, 5);
v_isSharedCheck_1593_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1585_ = v_x_1501_;
v_isShared_1586_ = v_isSharedCheck_1593_;
goto v_resetjp_1584_;
}
else
{
lean_inc(v_b_1583_);
lean_inc(v_ty_1582_);
lean_inc(v_y_1581_);
lean_inc(v_offset_1580_);
lean_inc(v_i_1579_);
lean_inc(v_x_1578_);
lean_dec(v_x_1501_);
v___x_1585_ = lean_box(0);
v_isShared_1586_ = v_isSharedCheck_1593_;
goto v_resetjp_1584_;
}
v_resetjp_1584_:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v___x_1591_; 
lean_inc_ref_n(v_f_1500_, 2);
v___x_1587_ = lean_apply_1(v_f_1500_, v_x_1578_);
v___x_1588_ = lean_apply_1(v_f_1500_, v_y_1581_);
v___x_1589_ = l_Lean_IR_MapVars_mapFnBody(v_f_1500_, v_b_1583_);
if (v_isShared_1586_ == 0)
{
lean_ctor_set(v___x_1585_, 5, v___x_1589_);
lean_ctor_set(v___x_1585_, 3, v___x_1588_);
lean_ctor_set(v___x_1585_, 0, v___x_1587_);
v___x_1591_ = v___x_1585_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(5, 6, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v___x_1587_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v_i_1579_);
lean_ctor_set(v_reuseFailAlloc_1592_, 2, v_offset_1580_);
lean_ctor_set(v_reuseFailAlloc_1592_, 3, v___x_1588_);
lean_ctor_set(v_reuseFailAlloc_1592_, 4, v_ty_1582_);
lean_ctor_set(v_reuseFailAlloc_1592_, 5, v___x_1589_);
v___x_1591_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
return v___x_1591_;
}
}
}
case 6:
{
lean_object* v_x_1594_; lean_object* v_n_1595_; uint8_t v_c_1596_; uint8_t v_persistent_1597_; lean_object* v_b_1598_; lean_object* v___x_1600_; uint8_t v_isShared_1601_; uint8_t v_isSharedCheck_1607_; 
v_x_1594_ = lean_ctor_get(v_x_1501_, 0);
v_n_1595_ = lean_ctor_get(v_x_1501_, 1);
v_c_1596_ = lean_ctor_get_uint8(v_x_1501_, sizeof(void*)*3);
v_persistent_1597_ = lean_ctor_get_uint8(v_x_1501_, sizeof(void*)*3 + 1);
v_b_1598_ = lean_ctor_get(v_x_1501_, 2);
v_isSharedCheck_1607_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1607_ == 0)
{
v___x_1600_ = v_x_1501_;
v_isShared_1601_ = v_isSharedCheck_1607_;
goto v_resetjp_1599_;
}
else
{
lean_inc(v_b_1598_);
lean_inc(v_n_1595_);
lean_inc(v_x_1594_);
lean_dec(v_x_1501_);
v___x_1600_ = lean_box(0);
v_isShared_1601_ = v_isSharedCheck_1607_;
goto v_resetjp_1599_;
}
v_resetjp_1599_:
{
lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1605_; 
lean_inc_ref(v_f_1500_);
v___x_1602_ = lean_apply_1(v_f_1500_, v_x_1594_);
v___x_1603_ = l_Lean_IR_MapVars_mapFnBody(v_f_1500_, v_b_1598_);
if (v_isShared_1601_ == 0)
{
lean_ctor_set(v___x_1600_, 2, v___x_1603_);
lean_ctor_set(v___x_1600_, 0, v___x_1602_);
v___x_1605_ = v___x_1600_;
goto v_reusejp_1604_;
}
else
{
lean_object* v_reuseFailAlloc_1606_; 
v_reuseFailAlloc_1606_ = lean_alloc_ctor(6, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1606_, 0, v___x_1602_);
lean_ctor_set(v_reuseFailAlloc_1606_, 1, v_n_1595_);
lean_ctor_set(v_reuseFailAlloc_1606_, 2, v___x_1603_);
lean_ctor_set_uint8(v_reuseFailAlloc_1606_, sizeof(void*)*3, v_c_1596_);
lean_ctor_set_uint8(v_reuseFailAlloc_1606_, sizeof(void*)*3 + 1, v_persistent_1597_);
v___x_1605_ = v_reuseFailAlloc_1606_;
goto v_reusejp_1604_;
}
v_reusejp_1604_:
{
return v___x_1605_;
}
}
}
case 7:
{
lean_object* v_x_1608_; lean_object* v_n_1609_; uint8_t v_c_1610_; uint8_t v_persistent_1611_; lean_object* v_b_1612_; lean_object* v___x_1614_; uint8_t v_isShared_1615_; uint8_t v_isSharedCheck_1621_; 
v_x_1608_ = lean_ctor_get(v_x_1501_, 0);
v_n_1609_ = lean_ctor_get(v_x_1501_, 1);
v_c_1610_ = lean_ctor_get_uint8(v_x_1501_, sizeof(void*)*3);
v_persistent_1611_ = lean_ctor_get_uint8(v_x_1501_, sizeof(void*)*3 + 1);
v_b_1612_ = lean_ctor_get(v_x_1501_, 2);
v_isSharedCheck_1621_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1621_ == 0)
{
v___x_1614_ = v_x_1501_;
v_isShared_1615_ = v_isSharedCheck_1621_;
goto v_resetjp_1613_;
}
else
{
lean_inc(v_b_1612_);
lean_inc(v_n_1609_);
lean_inc(v_x_1608_);
lean_dec(v_x_1501_);
v___x_1614_ = lean_box(0);
v_isShared_1615_ = v_isSharedCheck_1621_;
goto v_resetjp_1613_;
}
v_resetjp_1613_:
{
lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1619_; 
lean_inc_ref(v_f_1500_);
v___x_1616_ = lean_apply_1(v_f_1500_, v_x_1608_);
v___x_1617_ = l_Lean_IR_MapVars_mapFnBody(v_f_1500_, v_b_1612_);
if (v_isShared_1615_ == 0)
{
lean_ctor_set(v___x_1614_, 2, v___x_1617_);
lean_ctor_set(v___x_1614_, 0, v___x_1616_);
v___x_1619_ = v___x_1614_;
goto v_reusejp_1618_;
}
else
{
lean_object* v_reuseFailAlloc_1620_; 
v_reuseFailAlloc_1620_ = lean_alloc_ctor(7, 3, 2);
lean_ctor_set(v_reuseFailAlloc_1620_, 0, v___x_1616_);
lean_ctor_set(v_reuseFailAlloc_1620_, 1, v_n_1609_);
lean_ctor_set(v_reuseFailAlloc_1620_, 2, v___x_1617_);
lean_ctor_set_uint8(v_reuseFailAlloc_1620_, sizeof(void*)*3, v_c_1610_);
lean_ctor_set_uint8(v_reuseFailAlloc_1620_, sizeof(void*)*3 + 1, v_persistent_1611_);
v___x_1619_ = v_reuseFailAlloc_1620_;
goto v_reusejp_1618_;
}
v_reusejp_1618_:
{
return v___x_1619_;
}
}
}
case 8:
{
lean_object* v_x_1622_; lean_object* v_b_1623_; lean_object* v___x_1625_; uint8_t v_isShared_1626_; uint8_t v_isSharedCheck_1632_; 
v_x_1622_ = lean_ctor_get(v_x_1501_, 0);
v_b_1623_ = lean_ctor_get(v_x_1501_, 1);
v_isSharedCheck_1632_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1632_ == 0)
{
v___x_1625_ = v_x_1501_;
v_isShared_1626_ = v_isSharedCheck_1632_;
goto v_resetjp_1624_;
}
else
{
lean_inc(v_b_1623_);
lean_inc(v_x_1622_);
lean_dec(v_x_1501_);
v___x_1625_ = lean_box(0);
v_isShared_1626_ = v_isSharedCheck_1632_;
goto v_resetjp_1624_;
}
v_resetjp_1624_:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1630_; 
lean_inc_ref(v_f_1500_);
v___x_1627_ = lean_apply_1(v_f_1500_, v_x_1622_);
v___x_1628_ = l_Lean_IR_MapVars_mapFnBody(v_f_1500_, v_b_1623_);
if (v_isShared_1626_ == 0)
{
lean_ctor_set(v___x_1625_, 1, v___x_1628_);
lean_ctor_set(v___x_1625_, 0, v___x_1627_);
v___x_1630_ = v___x_1625_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v___x_1627_);
lean_ctor_set(v_reuseFailAlloc_1631_, 1, v___x_1628_);
v___x_1630_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
return v___x_1630_;
}
}
}
case 9:
{
lean_object* v_tid_1633_; lean_object* v_x_1634_; lean_object* v_xType_1635_; lean_object* v_cs_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1647_; 
v_tid_1633_ = lean_ctor_get(v_x_1501_, 0);
v_x_1634_ = lean_ctor_get(v_x_1501_, 1);
v_xType_1635_ = lean_ctor_get(v_x_1501_, 2);
v_cs_1636_ = lean_ctor_get(v_x_1501_, 3);
v_isSharedCheck_1647_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1647_ == 0)
{
v___x_1638_ = v_x_1501_;
v_isShared_1639_ = v_isSharedCheck_1647_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_cs_1636_);
lean_inc(v_xType_1635_);
lean_inc(v_x_1634_);
lean_inc(v_tid_1633_);
lean_dec(v_x_1501_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1647_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
lean_object* v___x_1640_; size_t v_sz_1641_; size_t v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1645_; 
lean_inc_ref(v_f_1500_);
v___x_1640_ = lean_apply_1(v_f_1500_, v_x_1634_);
v_sz_1641_ = lean_array_size(v_cs_1636_);
v___x_1642_ = ((size_t)0ULL);
v___x_1643_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapFnBody_spec__0(v_f_1500_, v_sz_1641_, v___x_1642_, v_cs_1636_);
if (v_isShared_1639_ == 0)
{
lean_ctor_set(v___x_1638_, 3, v___x_1643_);
lean_ctor_set(v___x_1638_, 1, v___x_1640_);
v___x_1645_ = v___x_1638_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1646_; 
v_reuseFailAlloc_1646_ = lean_alloc_ctor(9, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1646_, 0, v_tid_1633_);
lean_ctor_set(v_reuseFailAlloc_1646_, 1, v___x_1640_);
lean_ctor_set(v_reuseFailAlloc_1646_, 2, v_xType_1635_);
lean_ctor_set(v_reuseFailAlloc_1646_, 3, v___x_1643_);
v___x_1645_ = v_reuseFailAlloc_1646_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
return v___x_1645_;
}
}
}
case 10:
{
lean_object* v_x_1648_; 
v_x_1648_ = lean_ctor_get(v_x_1501_, 0);
lean_inc(v_x_1648_);
if (!lean_is_scalar(v_x_1648_))
{
lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1664_; 
v_isSharedCheck_1664_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1664_ == 0)
{
lean_object* v_unused_1665_; 
v_unused_1665_ = lean_ctor_get(v_x_1501_, 0);
lean_dec(v_unused_1665_);
v___x_1650_ = v_x_1501_;
v_isShared_1651_ = v_isSharedCheck_1664_;
goto v_resetjp_1649_;
}
else
{
lean_dec(v_x_1501_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1664_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v_id_1652_; lean_object* v___x_1654_; uint8_t v_isShared_1655_; uint8_t v_isSharedCheck_1663_; 
v_id_1652_ = lean_ctor_get(v_x_1648_, 0);
v_isSharedCheck_1663_ = !lean_is_exclusive(v_x_1648_);
if (v_isSharedCheck_1663_ == 0)
{
v___x_1654_ = v_x_1648_;
v_isShared_1655_ = v_isSharedCheck_1663_;
goto v_resetjp_1653_;
}
else
{
lean_inc(v_id_1652_);
lean_dec(v_x_1648_);
v___x_1654_ = lean_box(0);
v_isShared_1655_ = v_isSharedCheck_1663_;
goto v_resetjp_1653_;
}
v_resetjp_1653_:
{
lean_object* v___x_1656_; lean_object* v___x_1658_; 
v___x_1656_ = lean_apply_1(v_f_1500_, v_id_1652_);
if (v_isShared_1655_ == 0)
{
lean_ctor_set(v___x_1654_, 0, v___x_1656_);
v___x_1658_ = v___x_1654_;
goto v_reusejp_1657_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v___x_1656_);
v___x_1658_ = v_reuseFailAlloc_1662_;
goto v_reusejp_1657_;
}
v_reusejp_1657_:
{
lean_object* v___x_1660_; 
if (v_isShared_1651_ == 0)
{
lean_ctor_set(v___x_1650_, 0, v___x_1658_);
v___x_1660_ = v___x_1650_;
goto v_reusejp_1659_;
}
else
{
lean_object* v_reuseFailAlloc_1661_; 
v_reuseFailAlloc_1661_ = lean_alloc_ctor(10, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1661_, 0, v___x_1658_);
v___x_1660_ = v_reuseFailAlloc_1661_;
goto v_reusejp_1659_;
}
v_reusejp_1659_:
{
return v___x_1660_;
}
}
}
}
}
else
{
lean_dec_ref(v_f_1500_);
return v_x_1501_;
}
}
case 11:
{
lean_object* v_j_1666_; lean_object* v_ys_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1675_; 
v_j_1666_ = lean_ctor_get(v_x_1501_, 0);
v_ys_1667_ = lean_ctor_get(v_x_1501_, 1);
v_isSharedCheck_1675_ = !lean_is_exclusive(v_x_1501_);
if (v_isSharedCheck_1675_ == 0)
{
v___x_1669_ = v_x_1501_;
v_isShared_1670_ = v_isSharedCheck_1675_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_ys_1667_);
lean_inc(v_j_1666_);
lean_dec(v_x_1501_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1675_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1671_; lean_object* v___x_1673_; 
v___x_1671_ = l_Lean_IR_MapVars_mapArgs(v_f_1500_, v_ys_1667_);
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 1, v___x_1671_);
v___x_1673_ = v___x_1669_;
goto v_reusejp_1672_;
}
else
{
lean_object* v_reuseFailAlloc_1674_; 
v_reuseFailAlloc_1674_ = lean_alloc_ctor(11, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1674_, 0, v_j_1666_);
lean_ctor_set(v_reuseFailAlloc_1674_, 1, v___x_1671_);
v___x_1673_ = v_reuseFailAlloc_1674_;
goto v_reusejp_1672_;
}
v_reusejp_1672_:
{
return v___x_1673_;
}
}
}
case 12:
{
lean_dec_ref(v_f_1500_);
return v_x_1501_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapFnBody_spec__0(lean_object* v_f_1676_, size_t v_sz_1677_, size_t v_i_1678_, lean_object* v_bs_1679_){
_start:
{
uint8_t v___x_1680_; 
v___x_1680_ = lean_usize_dec_lt(v_i_1678_, v_sz_1677_);
if (v___x_1680_ == 0)
{
lean_dec_ref(v_f_1676_);
return v_bs_1679_;
}
else
{
lean_object* v_v_1681_; lean_object* v___x_1682_; lean_object* v_bs_x27_1683_; lean_object* v___y_1685_; 
v_v_1681_ = lean_array_uget(v_bs_1679_, v_i_1678_);
v___x_1682_ = lean_unsigned_to_nat(0u);
v_bs_x27_1683_ = lean_array_uset(v_bs_1679_, v_i_1678_, v___x_1682_);
if (lean_obj_tag(v_v_1681_) == 0)
{
lean_object* v_info_1690_; lean_object* v_b_1691_; lean_object* v___x_1693_; uint8_t v_isShared_1694_; uint8_t v_isSharedCheck_1699_; 
v_info_1690_ = lean_ctor_get(v_v_1681_, 0);
v_b_1691_ = lean_ctor_get(v_v_1681_, 1);
v_isSharedCheck_1699_ = !lean_is_exclusive(v_v_1681_);
if (v_isSharedCheck_1699_ == 0)
{
v___x_1693_ = v_v_1681_;
v_isShared_1694_ = v_isSharedCheck_1699_;
goto v_resetjp_1692_;
}
else
{
lean_inc(v_b_1691_);
lean_inc(v_info_1690_);
lean_dec(v_v_1681_);
v___x_1693_ = lean_box(0);
v_isShared_1694_ = v_isSharedCheck_1699_;
goto v_resetjp_1692_;
}
v_resetjp_1692_:
{
lean_object* v___x_1695_; lean_object* v___x_1697_; 
lean_inc_ref(v_f_1676_);
v___x_1695_ = l_Lean_IR_MapVars_mapFnBody(v_f_1676_, v_b_1691_);
if (v_isShared_1694_ == 0)
{
lean_ctor_set(v___x_1693_, 1, v___x_1695_);
v___x_1697_ = v___x_1693_;
goto v_reusejp_1696_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_info_1690_);
lean_ctor_set(v_reuseFailAlloc_1698_, 1, v___x_1695_);
v___x_1697_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1696_;
}
v_reusejp_1696_:
{
v___y_1685_ = v___x_1697_;
goto v___jp_1684_;
}
}
}
else
{
lean_object* v_b_1700_; lean_object* v___x_1702_; uint8_t v_isShared_1703_; uint8_t v_isSharedCheck_1708_; 
v_b_1700_ = lean_ctor_get(v_v_1681_, 0);
v_isSharedCheck_1708_ = !lean_is_exclusive(v_v_1681_);
if (v_isSharedCheck_1708_ == 0)
{
v___x_1702_ = v_v_1681_;
v_isShared_1703_ = v_isSharedCheck_1708_;
goto v_resetjp_1701_;
}
else
{
lean_inc(v_b_1700_);
lean_dec(v_v_1681_);
v___x_1702_ = lean_box(0);
v_isShared_1703_ = v_isSharedCheck_1708_;
goto v_resetjp_1701_;
}
v_resetjp_1701_:
{
lean_object* v___x_1704_; lean_object* v___x_1706_; 
lean_inc_ref(v_f_1676_);
v___x_1704_ = l_Lean_IR_MapVars_mapFnBody(v_f_1676_, v_b_1700_);
if (v_isShared_1703_ == 0)
{
lean_ctor_set(v___x_1702_, 0, v___x_1704_);
v___x_1706_ = v___x_1702_;
goto v_reusejp_1705_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v___x_1704_);
v___x_1706_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1705_;
}
v_reusejp_1705_:
{
v___y_1685_ = v___x_1706_;
goto v___jp_1684_;
}
}
}
v___jp_1684_:
{
size_t v___x_1686_; size_t v___x_1687_; lean_object* v___x_1688_; 
v___x_1686_ = ((size_t)1ULL);
v___x_1687_ = lean_usize_add(v_i_1678_, v___x_1686_);
v___x_1688_ = lean_array_uset(v_bs_x27_1683_, v_i_1678_, v___y_1685_);
v_i_1678_ = v___x_1687_;
v_bs_1679_ = v___x_1688_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapFnBody_spec__0___boxed(lean_object* v_f_1709_, lean_object* v_sz_1710_, lean_object* v_i_1711_, lean_object* v_bs_1712_){
_start:
{
size_t v_sz_boxed_1713_; size_t v_i_boxed_1714_; lean_object* v_res_1715_; 
v_sz_boxed_1713_ = lean_unbox_usize(v_sz_1710_);
lean_dec(v_sz_1710_);
v_i_boxed_1714_ = lean_unbox_usize(v_i_1711_);
lean_dec(v_i_1711_);
v_res_1715_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_IR_MapVars_mapFnBody_spec__0(v_f_1709_, v_sz_boxed_1713_, v_i_boxed_1714_, v_bs_1712_);
return v_res_1715_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_mapVars(lean_object* v_f_1716_, lean_object* v_b_1717_){
_start:
{
lean_object* v___x_1718_; 
v___x_1718_ = l_Lean_IR_MapVars_mapFnBody(v_f_1716_, v_b_1717_);
return v___x_1718_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_replaceVar___lam__0(lean_object* v_x_1719_, lean_object* v_y_1720_, lean_object* v_z_1721_){
_start:
{
uint8_t v___x_1722_; 
v___x_1722_ = l_Lean_IR_instBEqVarId_beq(v_x_1719_, v_z_1721_);
if (v___x_1722_ == 0)
{
lean_inc(v_z_1721_);
return v_z_1721_;
}
else
{
lean_inc(v_y_1720_);
return v_y_1720_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_replaceVar___lam__0___boxed(lean_object* v_x_1723_, lean_object* v_y_1724_, lean_object* v_z_1725_){
_start:
{
lean_object* v_res_1726_; 
v_res_1726_ = l_Lean_IR_FnBody_replaceVar___lam__0(v_x_1723_, v_y_1724_, v_z_1725_);
lean_dec(v_z_1725_);
lean_dec(v_y_1724_);
lean_dec(v_x_1723_);
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l_Lean_IR_FnBody_replaceVar(lean_object* v_x_1727_, lean_object* v_y_1728_, lean_object* v_b_1729_){
_start:
{
lean_object* v___f_1730_; lean_object* v___x_1731_; 
v___f_1730_ = lean_alloc_closure((void*)(l_Lean_IR_FnBody_replaceVar___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1730_, 0, v_x_1727_);
lean_closure_set(v___f_1730_, 1, v_y_1728_);
v___x_1731_ = l_Lean_IR_MapVars_mapFnBody(v___f_1730_, v_b_1729_);
return v___x_1731_;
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
