// Lean compiler output
// Module: Lean.Elab.Tactic.Meta
// Imports: public import Lean.Elab.SyntheticMVars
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Lean_instInhabitedPersistentArrayNode_default___redArg();
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkAuxDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedLocalContext_default;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_LocalContext_mkLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_evalTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_pruneSolvedGoals(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getDecl(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_sharecommon_quick(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Elab_Tactic_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_TermElabM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runTactic___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runTactic___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runTactic___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runTactic___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__0;
static const lean_closure_object l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__1 = (const lean_object*)&l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__2 = (const lean_object*)&l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__3 = (const lean_object*)&l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__4 = (const lean_object*)&l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "Lean.MetavarContext"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.instantiateLCtxMVars"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "Invalid auxiliary declaration found in local context: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = " does not have an associated full name."};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7_spec__9(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8_spec__12___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_runTactic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runTactic___lam__0(lean_object* v_tacticCode_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
lean_object* v___y_11_; uint8_t v___y_12_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalTactic(v_tacticCode_1_, v___y_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_);
v___y_11_ = _res.v0;
v___y_12_ = _res.v1;
}
if (v___y_12_ == 0)
{
lean_dec(v___y_11_);
return l_Lean_Elab_Tactic_pruneSolvedGoals(v___y_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_);
}
else
{
struct lean_results_1 _res = {v___y_11_, v___y_12_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runTactic___lam__0___boxed(lean_object* v_tacticCode_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_){
_start:
{
lean_object* v_res_25_; 
{
struct lean_results_1 _res = l_Lean_Elab_runTactic___lam__0(v_tacticCode_15_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_);
v_res_25_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_25_, 0, _res.v0);
}
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
lean_dec_ref(v___y_18_);
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
return v_res_25_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runTactic___lam__1(lean_object* v___x_26_, uint8_t v___x_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_){
_start:
{
return l___private_Lean_Elab_SyntheticMVars_0__Lean_Elab_Term_withSynthesizeImp(lean_box(0), v___x_26_, v___x_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runTactic___lam__1___boxed(lean_object* v___x_37_, lean_object* v___x_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_){
_start:
{
uint8_t v___x_3946__boxed_46_; lean_object* v_res_47_; 
v___x_3946__boxed_46_ = lean_unbox(v___x_38_);
{
struct lean_results_1 _res = l_Lean_Elab_runTactic___lam__1(v___x_37_, v___x_3946__boxed_46_, v___y_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_);
v_res_47_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_47_, 0, _res.v0);
}
lean_dec(v___y_44_);
lean_dec_ref(v___y_43_);
lean_dec(v___y_42_);
lean_dec_ref(v___y_41_);
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
return v_res_47_;
}
}
static lean_object* _init_l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__0(void){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = l_instMonadEIO___redArg();
return v___x_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2(lean_object* v_msg_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v_toApplicative_61_; lean_object* v___x_63_; uint8_t v_isShared_64_; uint8_t v_isSharedCheck_122_; 
v___x_59_ = lean_obj_once(&l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__0, &l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__0_once, _init_l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__0);
v___x_60_ = l_StateRefT_x27_instMonad___redArg(v___x_59_);
v_toApplicative_61_ = lean_ctor_get(v___x_60_, 0);
v_isSharedCheck_122_ = !lean_is_exclusive(v___x_60_);
if (v_isSharedCheck_122_ == 0)
{
lean_object* v_unused_123_; 
v_unused_123_ = lean_ctor_get(v___x_60_, 1);
lean_dec(v_unused_123_);
v___x_63_ = v___x_60_;
v_isShared_64_ = v_isSharedCheck_122_;
goto v_resetjp_62_;
}
else
{
lean_inc(v_toApplicative_61_);
lean_dec(v___x_60_);
v___x_63_ = lean_box(0);
v_isShared_64_ = v_isSharedCheck_122_;
goto v_resetjp_62_;
}
v_resetjp_62_:
{
lean_object* v_toFunctor_65_; lean_object* v_toSeq_66_; lean_object* v_toSeqLeft_67_; lean_object* v_toSeqRight_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_120_; 
v_toFunctor_65_ = lean_ctor_get(v_toApplicative_61_, 0);
v_toSeq_66_ = lean_ctor_get(v_toApplicative_61_, 2);
v_toSeqLeft_67_ = lean_ctor_get(v_toApplicative_61_, 3);
v_toSeqRight_68_ = lean_ctor_get(v_toApplicative_61_, 4);
v_isSharedCheck_120_ = !lean_is_exclusive(v_toApplicative_61_);
if (v_isSharedCheck_120_ == 0)
{
lean_object* v_unused_121_; 
v_unused_121_ = lean_ctor_get(v_toApplicative_61_, 1);
lean_dec(v_unused_121_);
v___x_70_ = v_toApplicative_61_;
v_isShared_71_ = v_isSharedCheck_120_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_toSeqRight_68_);
lean_inc(v_toSeqLeft_67_);
lean_inc(v_toSeq_66_);
lean_inc(v_toFunctor_65_);
lean_dec(v_toApplicative_61_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_120_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
lean_object* v___f_72_; lean_object* v___f_73_; lean_object* v___f_74_; lean_object* v___f_75_; lean_object* v___x_76_; lean_object* v___f_77_; lean_object* v___f_78_; lean_object* v___f_79_; lean_object* v___x_81_; 
v___f_72_ = ((lean_object*)(l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__1));
v___f_73_ = ((lean_object*)(l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__2));
lean_inc_ref(v_toFunctor_65_);
v___f_74_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_74_, 0, v_toFunctor_65_);
v___f_75_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_75_, 0, v_toFunctor_65_);
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v___f_74_);
lean_ctor_set(v___x_76_, 1, v___f_75_);
v___f_77_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_77_, 0, v_toSeqRight_68_);
v___f_78_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_78_, 0, v_toSeqLeft_67_);
v___f_79_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_79_, 0, v_toSeq_66_);
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 4, v___f_77_);
lean_ctor_set(v___x_70_, 3, v___f_78_);
lean_ctor_set(v___x_70_, 2, v___f_79_);
lean_ctor_set(v___x_70_, 1, v___f_72_);
lean_ctor_set(v___x_70_, 0, v___x_76_);
v___x_81_ = v___x_70_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v___x_76_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v___f_72_);
lean_ctor_set(v_reuseFailAlloc_119_, 2, v___f_79_);
lean_ctor_set(v_reuseFailAlloc_119_, 3, v___f_78_);
lean_ctor_set(v_reuseFailAlloc_119_, 4, v___f_77_);
v___x_81_ = v_reuseFailAlloc_119_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
lean_object* v___x_83_; 
if (v_isShared_64_ == 0)
{
lean_ctor_set(v___x_63_, 1, v___f_73_);
lean_ctor_set(v___x_63_, 0, v___x_81_);
v___x_83_ = v___x_63_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_118_; 
v_reuseFailAlloc_118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_118_, 0, v___x_81_);
lean_ctor_set(v_reuseFailAlloc_118_, 1, v___f_73_);
v___x_83_ = v_reuseFailAlloc_118_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
lean_object* v___x_84_; lean_object* v_toApplicative_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_116_; 
v___x_84_ = l_StateRefT_x27_instMonad___redArg(v___x_83_);
v_toApplicative_85_ = lean_ctor_get(v___x_84_, 0);
v_isSharedCheck_116_ = !lean_is_exclusive(v___x_84_);
if (v_isSharedCheck_116_ == 0)
{
lean_object* v_unused_117_; 
v_unused_117_ = lean_ctor_get(v___x_84_, 1);
lean_dec(v_unused_117_);
v___x_87_ = v___x_84_;
v_isShared_88_ = v_isSharedCheck_116_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_toApplicative_85_);
lean_dec(v___x_84_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_116_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v_toFunctor_89_; lean_object* v_toSeq_90_; lean_object* v_toSeqLeft_91_; lean_object* v_toSeqRight_92_; lean_object* v___x_94_; uint8_t v_isShared_95_; uint8_t v_isSharedCheck_114_; 
v_toFunctor_89_ = lean_ctor_get(v_toApplicative_85_, 0);
v_toSeq_90_ = lean_ctor_get(v_toApplicative_85_, 2);
v_toSeqLeft_91_ = lean_ctor_get(v_toApplicative_85_, 3);
v_toSeqRight_92_ = lean_ctor_get(v_toApplicative_85_, 4);
v_isSharedCheck_114_ = !lean_is_exclusive(v_toApplicative_85_);
if (v_isSharedCheck_114_ == 0)
{
lean_object* v_unused_115_; 
v_unused_115_ = lean_ctor_get(v_toApplicative_85_, 1);
lean_dec(v_unused_115_);
v___x_94_ = v_toApplicative_85_;
v_isShared_95_ = v_isSharedCheck_114_;
goto v_resetjp_93_;
}
else
{
lean_inc(v_toSeqRight_92_);
lean_inc(v_toSeqLeft_91_);
lean_inc(v_toSeq_90_);
lean_inc(v_toFunctor_89_);
lean_dec(v_toApplicative_85_);
v___x_94_ = lean_box(0);
v_isShared_95_ = v_isSharedCheck_114_;
goto v_resetjp_93_;
}
v_resetjp_93_:
{
lean_object* v___f_96_; lean_object* v___f_97_; lean_object* v___f_98_; lean_object* v___f_99_; lean_object* v___x_100_; lean_object* v___f_101_; lean_object* v___f_102_; lean_object* v___f_103_; lean_object* v___x_105_; 
v___f_96_ = ((lean_object*)(l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__3));
v___f_97_ = ((lean_object*)(l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___closed__4));
lean_inc_ref(v_toFunctor_89_);
v___f_98_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_98_, 0, v_toFunctor_89_);
v___f_99_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_99_, 0, v_toFunctor_89_);
v___x_100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_100_, 0, v___f_98_);
lean_ctor_set(v___x_100_, 1, v___f_99_);
v___f_101_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_101_, 0, v_toSeqRight_92_);
v___f_102_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_102_, 0, v_toSeqLeft_91_);
v___f_103_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_103_, 0, v_toSeq_90_);
if (v_isShared_95_ == 0)
{
lean_ctor_set(v___x_94_, 4, v___f_101_);
lean_ctor_set(v___x_94_, 3, v___f_102_);
lean_ctor_set(v___x_94_, 2, v___f_103_);
lean_ctor_set(v___x_94_, 1, v___f_96_);
lean_ctor_set(v___x_94_, 0, v___x_100_);
v___x_105_ = v___x_94_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v___x_100_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v___f_96_);
lean_ctor_set(v_reuseFailAlloc_113_, 2, v___f_103_);
lean_ctor_set(v_reuseFailAlloc_113_, 3, v___f_102_);
lean_ctor_set(v_reuseFailAlloc_113_, 4, v___f_101_);
v___x_105_ = v_reuseFailAlloc_113_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
lean_object* v___x_107_; 
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 1, v___f_97_);
lean_ctor_set(v___x_87_, 0, v___x_105_);
v___x_107_ = v___x_87_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v___x_105_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v___f_97_);
v___x_107_ = v_reuseFailAlloc_112_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_2010__overap_110_; lean_object* v___x_111_; 
v___x_108_ = l_Lean_instInhabitedLocalContext_default;
v___x_109_ = l_instInhabitedOfMonad___redArg(v___x_107_, v___x_108_);
v___x_2010__overap_110_ = lean_panic_fn_borrowed(v___x_109_, v_msg_53_);
lean_dec(v___x_109_);
lean_inc(v___y_57_);
lean_inc_ref(v___y_56_);
lean_inc(v___y_55_);
lean_inc_ref(v___y_54_);
v___x_111_ = lean_apply_5(v___x_2010__overap_110_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_111_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_111_);
lean_dec_ref(v___x_111_);
return _res;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2___boxed(lean_object* v_msg_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2(v_msg_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
return v_res_130_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg(lean_object* v_e_131_, lean_object* v___y_132_){
_start:
{
uint8_t v___x_134_; 
v___x_134_ = l_Lean_Expr_hasMVar(v_e_131_);
if (v___x_134_ == 0)
{
uint8_t v_tag_135_; 
v_tag_135_ = 0;
struct lean_results_1 _res = {v_e_131_, v_tag_135_};
return _res;
}
else
{
lean_object* v___x_136_; lean_object* v_mctx_137_; lean_object* v___x_138_; lean_object* v_fst_139_; lean_object* v_snd_140_; lean_object* v___x_141_; lean_object* v_cache_142_; lean_object* v_zetaDeltaFVarIds_143_; lean_object* v_postponed_144_; lean_object* v_diag_145_; lean_object* v___x_147_; uint8_t v_isShared_148_; uint8_t v_isSharedCheck_154_; 
v___x_136_ = lean_st_ref_get(v___y_132_);
v_mctx_137_ = lean_ctor_get(v___x_136_, 0);
lean_inc_ref(v_mctx_137_);
lean_dec(v___x_136_);
v___x_138_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_131_, v_mctx_137_);
v_fst_139_ = lean_ctor_get(v___x_138_, 0);
lean_inc(v_fst_139_);
v_snd_140_ = lean_ctor_get(v___x_138_, 1);
lean_inc(v_snd_140_);
lean_dec_ref(v___x_138_);
v___x_141_ = lean_st_ref_take(v___y_132_);
v_cache_142_ = lean_ctor_get(v___x_141_, 1);
v_zetaDeltaFVarIds_143_ = lean_ctor_get(v___x_141_, 2);
v_postponed_144_ = lean_ctor_get(v___x_141_, 3);
v_diag_145_ = lean_ctor_get(v___x_141_, 4);
v_isSharedCheck_154_ = !lean_is_exclusive(v___x_141_);
if (v_isSharedCheck_154_ == 0)
{
lean_object* v_unused_155_; 
v_unused_155_ = lean_ctor_get(v___x_141_, 0);
lean_dec(v_unused_155_);
v___x_147_ = v___x_141_;
v_isShared_148_ = v_isSharedCheck_154_;
goto v_resetjp_146_;
}
else
{
lean_inc(v_diag_145_);
lean_inc(v_postponed_144_);
lean_inc(v_zetaDeltaFVarIds_143_);
lean_inc(v_cache_142_);
lean_dec(v___x_141_);
v___x_147_ = lean_box(0);
v_isShared_148_ = v_isSharedCheck_154_;
goto v_resetjp_146_;
}
v_resetjp_146_:
{
lean_object* v___x_150_; 
if (v_isShared_148_ == 0)
{
lean_ctor_set(v___x_147_, 0, v_snd_140_);
v___x_150_ = v___x_147_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v_snd_140_);
lean_ctor_set(v_reuseFailAlloc_153_, 1, v_cache_142_);
lean_ctor_set(v_reuseFailAlloc_153_, 2, v_zetaDeltaFVarIds_143_);
lean_ctor_set(v_reuseFailAlloc_153_, 3, v_postponed_144_);
lean_ctor_set(v_reuseFailAlloc_153_, 4, v_diag_145_);
v___x_150_ = v_reuseFailAlloc_153_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
lean_object* v___x_151_; uint8_t v_tag_152_; 
v___x_151_ = lean_st_ref_put(v___y_132_, v___x_150_);
v_tag_152_ = 0;
struct lean_results_1 _res = {v_fst_139_, v_tag_152_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg___boxed(lean_object* v_e_156_, lean_object* v___y_157_, lean_object* v___y_158_){
_start:
{
lean_object* v_res_159_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg(v_e_156_, v___y_157_);
v_res_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_159_, 0, _res.v0);
}
lean_dec(v___y_157_);
return v_res_159_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1___redArg(lean_object* v_t_160_, lean_object* v_k_161_){
_start:
{
if (!lean_is_scalar(v_t_160_))
{
lean_object* v_k_162_; lean_object* v_v_163_; lean_object* v_l_164_; lean_object* v_r_165_; uint8_t v___x_166_; 
v_k_162_ = lean_ctor_get(v_t_160_, 1);
v_v_163_ = lean_ctor_get(v_t_160_, 2);
v_l_164_ = lean_ctor_get(v_t_160_, 3);
v_r_165_ = lean_ctor_get(v_t_160_, 4);
v___x_166_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_161_, v_k_162_);
switch(v___x_166_)
{
case 0:
{
v_t_160_ = v_l_164_;
goto _start;
}
case 1:
{
lean_object* v___x_168_; 
lean_inc(v_v_163_);
v___x_168_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_168_, 0, v_v_163_);
return v___x_168_;
}
case 2:
{
v_t_160_ = v_r_165_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_170_; 
v___x_170_ = lean_box(0);
return v___x_170_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_t_171_, lean_object* v_k_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1___redArg(v_t_171_, v_k_172_);
lean_dec(v_k_172_);
lean_dec(v_t_171_);
return v_res_173_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8(lean_object* v_auxDeclToFullName_178_, lean_object* v_as_179_, size_t v_i_180_, size_t v_stop_181_, lean_object* v_b_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_){
_start:
{
lean_object* v_a_189_; uint8_t v___x_194_; 
v___x_194_ = lean_usize_dec_eq(v_i_180_, v_stop_181_);
if (v___x_194_ == 0)
{
lean_object* v___x_195_; 
v___x_195_ = lean_array_uget_borrowed(v_as_179_, v_i_180_);
if (!lean_is_scalar(v___x_195_))
{
lean_object* v_val_196_; 
v_val_196_ = lean_ctor_get(v___x_195_, 0);
if (lean_obj_tag(v_val_196_) == 0)
{
uint8_t v_kind_197_; 
v_kind_197_ = lean_ctor_get_uint8(v_val_196_, sizeof(void*)*4 + 1);
if (v_kind_197_ == 2)
{
lean_object* v_fvarId_198_; lean_object* v_userName_199_; lean_object* v_type_200_; lean_object* v___y_201_; uint8_t v___y_202_; 
v_fvarId_198_ = lean_ctor_get(v_val_196_, 1);
v_userName_199_ = lean_ctor_get(v_val_196_, 2);
v_type_200_ = lean_ctor_get(v_val_196_, 3);
lean_inc_ref(v_type_200_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg(v_type_200_, v___y_184_);
v___y_201_ = _res.v0;
v___y_202_ = _res.v1;
}
if (v___y_202_ == 0)
{
lean_object* v___x_203_; 
v___x_203_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1___redArg(v_auxDeclToFullName_178_, v_fvarId_198_);
if (lean_obj_tag(v___x_203_) == 1)
{
lean_object* v_val_204_; lean_object* v___x_205_; 
v_val_204_ = lean_ctor_get(v___x_203_, 0);
lean_inc(v_val_204_);
lean_dec_ref_known(v___x_203_, 1);
lean_inc(v_userName_199_);
lean_inc(v_fvarId_198_);
v___x_205_ = l_Lean_LocalContext_mkAuxDecl(v_b_182_, v_fvarId_198_, v_userName_199_, v___y_201_, v_val_204_);
v_a_189_ = v___x_205_;
goto v___jp_188_;
}
else
{
lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; uint8_t v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___y_217_; uint8_t v___y_218_; 
lean_dec(v___x_203_);
lean_dec(v___y_201_);
lean_dec_ref(v_b_182_);
v___x_206_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__0));
v___x_207_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__1));
v___x_208_ = lean_unsigned_to_nat(675u);
v___x_209_ = lean_unsigned_to_nat(12u);
v___x_210_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__2));
v___x_211_ = 1;
lean_inc(v_userName_199_);
v___x_212_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_userName_199_, v___x_211_);
v___x_213_ = lean_string_append(v___x_210_, v___x_212_);
lean_dec_ref(v___x_212_);
v___x_214_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___closed__3));
v___x_215_ = lean_string_append(v___x_213_, v___x_214_);
v___x_216_ = l_mkPanicMessageWithDecl(v___x_206_, v___x_207_, v___x_208_, v___x_209_, v___x_215_);
lean_dec_ref(v___x_215_);
{
struct lean_results_1 _res = l_panic___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__2(v___x_216_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
v_a_189_ = v___y_217_;
goto v___jp_188_;
}
else
{
struct lean_results_1 _res = {v___y_217_, v___y_218_};
return _res;
}
}
}
else
{
uint8_t v_tag_219_; 
lean_dec_ref(v_b_182_);
v_tag_219_ = 1;
struct lean_results_1 _res = {v___y_201_, v_tag_219_};
return _res;
}
}
else
{
lean_object* v_fvarId_220_; lean_object* v_userName_221_; lean_object* v_type_222_; uint8_t v_bi_223_; lean_object* v___y_224_; uint8_t v___y_225_; 
v_fvarId_220_ = lean_ctor_get(v_val_196_, 1);
v_userName_221_ = lean_ctor_get(v_val_196_, 2);
v_type_222_ = lean_ctor_get(v_val_196_, 3);
v_bi_223_ = lean_ctor_get_uint8(v_val_196_, sizeof(void*)*4);
lean_inc_ref(v_type_222_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg(v_type_222_, v___y_184_);
v___y_224_ = _res.v0;
v___y_225_ = _res.v1;
}
if (v___y_225_ == 0)
{
lean_object* v___x_226_; 
lean_inc(v_userName_221_);
lean_inc(v_fvarId_220_);
v___x_226_ = l_Lean_LocalContext_mkLocalDecl(v_b_182_, v_fvarId_220_, v_userName_221_, v___y_224_, v_bi_223_, v_kind_197_);
v_a_189_ = v___x_226_;
goto v___jp_188_;
}
else
{
uint8_t v_tag_227_; 
lean_dec_ref(v_b_182_);
v_tag_227_ = 1;
struct lean_results_1 _res = {v___y_224_, v_tag_227_};
return _res;
}
}
}
else
{
lean_object* v_fvarId_228_; lean_object* v_userName_229_; lean_object* v_type_230_; lean_object* v_value_231_; uint8_t v_nondep_232_; uint8_t v_kind_233_; lean_object* v___y_234_; uint8_t v___y_235_; 
v_fvarId_228_ = lean_ctor_get(v_val_196_, 1);
v_userName_229_ = lean_ctor_get(v_val_196_, 2);
v_type_230_ = lean_ctor_get(v_val_196_, 3);
v_value_231_ = lean_ctor_get(v_val_196_, 4);
v_nondep_232_ = lean_ctor_get_uint8(v_val_196_, sizeof(void*)*5);
v_kind_233_ = lean_ctor_get_uint8(v_val_196_, sizeof(void*)*5 + 1);
lean_inc_ref(v_type_230_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg(v_type_230_, v___y_184_);
v___y_234_ = _res.v0;
v___y_235_ = _res.v1;
}
if (v___y_235_ == 0)
{
lean_object* v___y_236_; uint8_t v___y_237_; 
lean_inc_ref(v_value_231_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg(v_value_231_, v___y_184_);
v___y_236_ = _res.v0;
v___y_237_ = _res.v1;
}
if (v___y_237_ == 0)
{
lean_object* v___x_238_; 
lean_inc(v_userName_229_);
lean_inc(v_fvarId_228_);
v___x_238_ = l_Lean_LocalContext_mkLetDecl(v_b_182_, v_fvarId_228_, v_userName_229_, v___y_234_, v___y_236_, v_nondep_232_, v_kind_233_);
v_a_189_ = v___x_238_;
goto v___jp_188_;
}
else
{
uint8_t v_tag_239_; 
lean_dec(v___y_234_);
lean_dec_ref(v_b_182_);
v_tag_239_ = 1;
struct lean_results_1 _res = {v___y_236_, v_tag_239_};
return _res;
}
}
else
{
uint8_t v_tag_240_; 
lean_dec_ref(v_b_182_);
v_tag_240_ = 1;
struct lean_results_1 _res = {v___y_234_, v_tag_240_};
return _res;
}
}
}
else
{
v_a_189_ = v_b_182_;
goto v___jp_188_;
}
}
else
{
uint8_t v_tag_241_; 
v_tag_241_ = 0;
struct lean_results_1 _res = {v_b_182_, v_tag_241_};
return _res;
}
v___jp_188_:
{
size_t v___x_190_; size_t v___x_191_; 
v___x_190_ = ((size_t)1ULL);
v___x_191_ = lean_usize_add(v_i_180_, v___x_190_);
v_i_180_ = v___x_191_;
v_b_182_ = v_a_189_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8___boxed(lean_object* v_auxDeclToFullName_242_, lean_object* v_as_243_, lean_object* v_i_244_, lean_object* v_stop_245_, lean_object* v_b_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_){
_start:
{
size_t v_i_boxed_252_; size_t v_stop_boxed_253_; lean_object* v_res_254_; 
v_i_boxed_252_ = lean_unbox_usize(v_i_244_);
lean_dec(v_i_244_);
v_stop_boxed_253_ = lean_unbox_usize(v_stop_245_);
lean_dec(v_stop_245_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8(v_auxDeclToFullName_242_, v_as_243_, v_i_boxed_252_, v_stop_boxed_253_, v_b_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_);
v_res_254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_254_, 0, _res.v0);
}
lean_dec(v___y_250_);
lean_dec_ref(v___y_249_);
lean_dec(v___y_248_);
lean_dec_ref(v___y_247_);
lean_dec_ref(v_as_243_);
lean_dec(v_auxDeclToFullName_242_);
return v_res_254_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__9(lean_object* v_auxDeclToFullName_255_, lean_object* v_x_256_, lean_object* v_x_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_){
_start:
{
if (lean_ptr_tag(v_x_256_) == 0)
{
lean_object* v_cs_263_; lean_object* v___x_264_; lean_object* v___x_265_; uint8_t v___x_266_; 
v_cs_263_ = lean_ctor_get(v_x_256_, 0);
v___x_264_ = lean_unsigned_to_nat(0u);
v___x_265_ = lean_array_get_size(v_cs_263_);
v___x_266_ = lean_nat_dec_lt(v___x_264_, v___x_265_);
if (v___x_266_ == 0)
{
uint8_t v_tag_267_; 
v_tag_267_ = 0;
struct lean_results_1 _res = {v_x_257_, v_tag_267_};
return _res;
}
else
{
size_t v___x_268_; size_t v___x_269_; 
v___x_268_ = ((size_t)0ULL);
v___x_269_ = lean_usize_of_nat(v___x_265_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7_spec__9(v_auxDeclToFullName_255_, v_cs_263_, v___x_268_, v___x_269_, v_x_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_);
}
}
else
{
lean_object* v_vs_272_; lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v___x_275_; 
v_vs_272_ = lean_ctor_get(v_x_256_, 0);
v___x_273_ = lean_unsigned_to_nat(0u);
v___x_274_ = lean_array_get_size(v_vs_272_);
v___x_275_ = lean_nat_dec_lt(v___x_273_, v___x_274_);
if (v___x_275_ == 0)
{
uint8_t v_tag_276_; 
v_tag_276_ = 0;
struct lean_results_1 _res = {v_x_257_, v_tag_276_};
return _res;
}
else
{
size_t v___x_277_; size_t v___x_278_; 
v___x_277_ = ((size_t)0ULL);
v___x_278_ = lean_usize_of_nat(v___x_274_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8(v_auxDeclToFullName_255_, v_vs_272_, v___x_277_, v___x_278_, v_x_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7_spec__9(lean_object* v_auxDeclToFullName_281_, lean_object* v_as_282_, size_t v_i_283_, size_t v_stop_284_, lean_object* v_b_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
uint8_t v___x_291_; 
v___x_291_ = lean_usize_dec_eq(v_i_283_, v_stop_284_);
if (v___x_291_ == 0)
{
lean_object* v___x_292_; lean_object* v___y_293_; uint8_t v___y_294_; 
v___x_292_ = lean_array_uget_borrowed(v_as_282_, v_i_283_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__9(v_auxDeclToFullName_281_, v___x_292_, v_b_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_);
v___y_293_ = _res.v0;
v___y_294_ = _res.v1;
}
if (v___y_294_ == 0)
{
size_t v___x_295_; size_t v___x_296_; 
v___x_295_ = ((size_t)1ULL);
v___x_296_ = lean_usize_add(v_i_283_, v___x_295_);
v_i_283_ = v___x_296_;
v_b_285_ = v___y_293_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_293_, v___y_294_};
return _res;
}
}
else
{
uint8_t v_tag_299_; 
v_tag_299_ = 0;
struct lean_results_1 _res = {v_b_285_, v_tag_299_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7_spec__9___boxed(lean_object* v_auxDeclToFullName_300_, lean_object* v_as_301_, lean_object* v_i_302_, lean_object* v_stop_303_, lean_object* v_b_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_){
_start:
{
size_t v_i_boxed_310_; size_t v_stop_boxed_311_; lean_object* v_res_312_; 
v_i_boxed_310_ = lean_unbox_usize(v_i_302_);
lean_dec(v_i_302_);
v_stop_boxed_311_ = lean_unbox_usize(v_stop_303_);
lean_dec(v_stop_303_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7_spec__9(v_auxDeclToFullName_300_, v_as_301_, v_i_boxed_310_, v_stop_boxed_311_, v_b_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec_ref(v_as_301_);
lean_dec(v_auxDeclToFullName_300_);
return v_res_312_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__9___boxed(lean_object* v_auxDeclToFullName_313_, lean_object* v_x_314_, lean_object* v_x_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
lean_object* v_res_321_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__9(v_auxDeclToFullName_313_, v_x_314_, v_x_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_);
v_res_321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_321_, 0, _res.v0);
}
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
lean_dec(v___y_317_);
lean_dec_ref(v___y_316_);
lean_dec_ref(v_x_314_);
lean_dec(v_auxDeclToFullName_313_);
return v_res_321_;
}
}
static lean_object* _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7___closed__0(void){
_start:
{
lean_object* v___x_322_; 
v___x_322_ = l_Lean_instInhabitedPersistentArrayNode_default___redArg();
return v___x_322_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7(lean_object* v_auxDeclToFullName_323_, lean_object* v_x_324_, size_t v_x_325_, size_t v_x_326_, lean_object* v_x_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
if (lean_ptr_tag(v_x_324_) == 0)
{
lean_object* v_cs_333_; lean_object* v___x_334_; size_t v___x_335_; lean_object* v_j_336_; lean_object* v___x_337_; size_t v___x_338_; size_t v___x_339_; size_t v___x_340_; size_t v___x_341_; size_t v___x_342_; size_t v___x_343_; lean_object* v___y_344_; uint8_t v___y_345_; 
v_cs_333_ = lean_ctor_get(v_x_324_, 0);
v___x_334_ = lean_obj_once(&l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7___closed__0, &l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7___closed__0_once, _init_l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7___closed__0);
v___x_335_ = lean_usize_shift_right(v_x_325_, v_x_326_);
v_j_336_ = lean_usize_to_nat(v___x_335_);
v___x_337_ = lean_array_get_borrowed(v___x_334_, v_cs_333_, v_j_336_);
v___x_338_ = ((size_t)1ULL);
v___x_339_ = lean_usize_shift_left(v___x_338_, v_x_326_);
v___x_340_ = lean_usize_sub(v___x_339_, v___x_338_);
v___x_341_ = lean_usize_land(v_x_325_, v___x_340_);
v___x_342_ = ((size_t)5ULL);
v___x_343_ = lean_usize_sub(v_x_326_, v___x_342_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7(v_auxDeclToFullName_323_, v___x_337_, v___x_341_, v___x_343_, v_x_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_);
v___y_344_ = _res.v0;
v___y_345_ = _res.v1;
}
if (v___y_345_ == 0)
{
lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; uint8_t v___x_349_; 
v___x_346_ = lean_unsigned_to_nat(1u);
v___x_347_ = lean_nat_add(v_j_336_, v___x_346_);
lean_dec(v_j_336_);
v___x_348_ = lean_array_get_size(v_cs_333_);
v___x_349_ = lean_nat_dec_lt(v___x_347_, v___x_348_);
if (v___x_349_ == 0)
{
lean_dec(v___x_347_);
struct lean_results_1 _res = {v___y_344_, v___y_345_};
return _res;
}
else
{
size_t v___x_350_; size_t v___x_351_; 
v___x_350_ = lean_usize_of_nat(v___x_347_);
lean_dec(v___x_347_);
v___x_351_ = lean_usize_of_nat(v___x_348_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7_spec__9(v_auxDeclToFullName_323_, v_cs_333_, v___x_350_, v___x_351_, v___y_344_, v___y_328_, v___y_329_, v___y_330_, v___y_331_);
}
}
else
{
lean_dec(v_j_336_);
struct lean_results_1 _res = {v___y_344_, v___y_345_};
return _res;
}
}
else
{
lean_object* v_vs_354_; lean_object* v___x_355_; lean_object* v___x_356_; uint8_t v___x_357_; 
v_vs_354_ = lean_ctor_get(v_x_324_, 0);
v___x_355_ = lean_usize_to_nat(v_x_325_);
v___x_356_ = lean_array_get_size(v_vs_354_);
v___x_357_ = lean_nat_dec_lt(v___x_355_, v___x_356_);
if (v___x_357_ == 0)
{
uint8_t v_tag_358_; 
lean_dec(v___x_355_);
v_tag_358_ = 0;
struct lean_results_1 _res = {v_x_327_, v_tag_358_};
return _res;
}
else
{
size_t v___x_359_; size_t v___x_360_; 
v___x_359_ = lean_usize_of_nat(v___x_355_);
lean_dec(v___x_355_);
v___x_360_ = lean_usize_of_nat(v___x_356_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8(v_auxDeclToFullName_323_, v_vs_354_, v___x_359_, v___x_360_, v_x_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7___boxed(lean_object* v_auxDeclToFullName_363_, lean_object* v_x_364_, lean_object* v_x_365_, lean_object* v_x_366_, lean_object* v_x_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_){
_start:
{
size_t v_x_4439__boxed_373_; size_t v_x_4440__boxed_374_; lean_object* v_res_375_; 
v_x_4439__boxed_373_ = lean_unbox_usize(v_x_365_);
lean_dec(v_x_365_);
v_x_4440__boxed_374_ = lean_unbox_usize(v_x_366_);
lean_dec(v_x_366_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7(v_auxDeclToFullName_363_, v_x_364_, v_x_4439__boxed_373_, v_x_4440__boxed_374_, v_x_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_);
v_res_375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_375_, 0, _res.v0);
}
lean_dec(v___y_371_);
lean_dec_ref(v___y_370_);
lean_dec(v___y_369_);
lean_dec_ref(v___y_368_);
lean_dec_ref(v_x_364_);
lean_dec(v_auxDeclToFullName_363_);
return v_res_375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5(lean_object* v_auxDeclToFullName_376_, lean_object* v_t_377_, lean_object* v_init_378_, lean_object* v_start_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_385_ = lean_unsigned_to_nat(0u);
v___x_386_ = lean_nat_dec_eq(v_start_379_, v___x_385_);
if (v___x_386_ == 0)
{
lean_object* v_root_387_; lean_object* v_tail_388_; size_t v_shift_389_; lean_object* v_tailOff_390_; uint8_t v___x_391_; 
v_root_387_ = lean_ctor_get(v_t_377_, 0);
v_tail_388_ = lean_ctor_get(v_t_377_, 1);
v_shift_389_ = lean_ctor_get_usize(v_t_377_, 4);
v_tailOff_390_ = lean_ctor_get(v_t_377_, 3);
v___x_391_ = lean_nat_dec_le(v_tailOff_390_, v_start_379_);
if (v___x_391_ == 0)
{
size_t v___x_392_; lean_object* v___y_393_; uint8_t v___y_394_; 
v___x_392_ = lean_usize_of_nat(v_start_379_);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlFromMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__7(v_auxDeclToFullName_376_, v_root_387_, v___x_392_, v_shift_389_, v_init_378_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v___y_393_ = _res.v0;
v___y_394_ = _res.v1;
}
if (v___y_394_ == 0)
{
lean_object* v___x_395_; uint8_t v___x_396_; 
v___x_395_ = lean_array_get_size(v_tail_388_);
v___x_396_ = lean_nat_dec_lt(v___x_385_, v___x_395_);
if (v___x_396_ == 0)
{
struct lean_results_1 _res = {v___y_393_, v___y_394_};
return _res;
}
else
{
size_t v___x_397_; size_t v___x_398_; 
v___x_397_ = ((size_t)0ULL);
v___x_398_ = lean_usize_of_nat(v___x_395_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8(v_auxDeclToFullName_376_, v_tail_388_, v___x_397_, v___x_398_, v___y_393_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
}
}
else
{
struct lean_results_1 _res = {v___y_393_, v___y_394_};
return _res;
}
}
else
{
lean_object* v___x_401_; lean_object* v___x_402_; uint8_t v___x_403_; 
v___x_401_ = lean_nat_sub(v_start_379_, v_tailOff_390_);
v___x_402_ = lean_array_get_size(v_tail_388_);
v___x_403_ = lean_nat_dec_lt(v___x_401_, v___x_402_);
if (v___x_403_ == 0)
{
uint8_t v_tag_404_; 
lean_dec(v___x_401_);
v_tag_404_ = 0;
struct lean_results_1 _res = {v_init_378_, v_tag_404_};
return _res;
}
else
{
size_t v___x_405_; size_t v___x_406_; 
v___x_405_ = lean_usize_of_nat(v___x_401_);
lean_dec(v___x_401_);
v___x_406_ = lean_usize_of_nat(v___x_402_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8(v_auxDeclToFullName_376_, v_tail_388_, v___x_405_, v___x_406_, v_init_378_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
}
}
}
else
{
lean_object* v_root_409_; lean_object* v_tail_410_; lean_object* v___y_411_; uint8_t v___y_412_; 
v_root_409_ = lean_ctor_get(v_t_377_, 0);
v_tail_410_ = lean_ctor_get(v_t_377_, 1);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentArray_0__Lean_PersistentArray_foldlMAux___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__9(v_auxDeclToFullName_376_, v_root_409_, v_init_378_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
if (v___y_412_ == 0)
{
lean_object* v___x_413_; uint8_t v___x_414_; 
v___x_413_ = lean_array_get_size(v_tail_410_);
v___x_414_ = lean_nat_dec_lt(v___x_385_, v___x_413_);
if (v___x_414_ == 0)
{
struct lean_results_1 _res = {v___y_411_, v___y_412_};
return _res;
}
else
{
size_t v___x_415_; size_t v___x_416_; 
v___x_415_ = ((size_t)0ULL);
v___x_416_ = lean_usize_of_nat(v___x_413_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5_spec__8(v_auxDeclToFullName_376_, v_tail_410_, v___x_415_, v___x_416_, v___y_411_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
}
}
else
{
struct lean_results_1 _res = {v___y_411_, v___y_412_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5___boxed(lean_object* v_auxDeclToFullName_419_, lean_object* v_t_420_, lean_object* v_init_421_, lean_object* v_start_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
lean_object* v_res_428_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5(v_auxDeclToFullName_419_, v_t_420_, v_init_421_, v_start_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_);
v_res_428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_428_, 0, _res.v0);
}
lean_dec(v___y_426_);
lean_dec_ref(v___y_425_);
lean_dec(v___y_424_);
lean_dec_ref(v___y_423_);
lean_dec(v_start_422_);
lean_dec_ref(v_t_420_);
lean_dec(v_auxDeclToFullName_419_);
return v_res_428_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3(lean_object* v_auxDeclToFullName_429_, lean_object* v_lctx_430_, lean_object* v_init_431_, lean_object* v_start_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_){
_start:
{
lean_object* v_decls_438_; 
v_decls_438_ = lean_ctor_get(v_lctx_430_, 1);
return l_Lean_PersistentArray_foldlM___at___00Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3_spec__5(v_auxDeclToFullName_429_, v_decls_438_, v_init_431_, v_start_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
}
}
LEAN_EXPORT lean_object* l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3___boxed(lean_object* v_auxDeclToFullName_441_, lean_object* v_lctx_442_, lean_object* v_init_443_, lean_object* v_start_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
lean_object* v_res_450_; 
{
struct lean_results_1 _res = l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3(v_auxDeclToFullName_441_, v_lctx_442_, v_init_443_, v_start_444_, v___y_445_, v___y_446_, v___y_447_, v___y_448_);
v_res_450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_450_, 0, _res.v0);
}
lean_dec(v___y_448_);
lean_dec_ref(v___y_447_);
lean_dec(v___y_446_);
lean_dec_ref(v___y_445_);
lean_dec(v_start_444_);
lean_dec_ref(v_lctx_442_);
lean_dec(v_auxDeclToFullName_441_);
return v_res_450_;
}
}
static lean_object* _init_l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_451_; 
v___x_451_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_451_;
}
}
static lean_object* _init_l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_452_ = lean_obj_once(&l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__0, &l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__0_once, _init_l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__0);
v___x_453_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_453_, 0, v___x_452_);
return v___x_453_;
}
}
static lean_object* _init_l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
v___x_454_ = lean_unsigned_to_nat(32u);
v___x_455_ = lean_mk_empty_array_with_capacity(v___x_454_);
v___x_456_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_456_, 0, v___x_455_);
return v___x_456_;
}
}
static lean_object* _init_l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__3(void){
_start:
{
size_t v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; 
v___x_457_ = ((size_t)5ULL);
v___x_458_ = lean_unsigned_to_nat(0u);
v___x_459_ = lean_unsigned_to_nat(32u);
v___x_460_ = lean_mk_empty_array_with_capacity(v___x_459_);
v___x_461_ = lean_obj_once(&l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__2, &l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__2_once, _init_l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__2);
v___x_462_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_462_, 0, v___x_461_);
lean_ctor_set(v___x_462_, 1, v___x_460_);
lean_ctor_set(v___x_462_, 2, v___x_458_);
lean_ctor_set(v___x_462_, 3, v___x_458_);
lean_ctor_set_usize(v___x_462_, 4, v___x_457_);
return v___x_462_;
}
}
static lean_object* _init_l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_463_ = lean_box(1);
v___x_464_ = lean_obj_once(&l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__3, &l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__3_once, _init_l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__3);
v___x_465_ = lean_obj_once(&l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__1, &l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__1_once, _init_l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__1);
v___x_466_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_466_, 0, v___x_465_);
lean_ctor_set(v___x_466_, 1, v___x_464_);
lean_ctor_set(v___x_466_, 2, v___x_463_);
return v___x_466_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0(lean_object* v_lctx_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_){
_start:
{
lean_object* v_auxDeclToFullName_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v_auxDeclToFullName_473_ = lean_ctor_get(v_lctx_467_, 2);
v___x_474_ = lean_unsigned_to_nat(0u);
v___x_475_ = lean_obj_once(&l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__4, &l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__4_once, _init_l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___closed__4);
return l_Lean_LocalContext_foldlM___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__3(v_auxDeclToFullName_473_, v_lctx_467_, v___x_475_, v___x_474_, v___y_468_, v___y_469_, v___y_470_, v___y_471_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0___boxed(lean_object* v_lctx_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_){
_start:
{
lean_object* v_res_484_; 
{
struct lean_results_1 _res = l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0(v_lctx_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_);
v_res_484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_484_, 0, _res.v0);
}
lean_dec(v___y_482_);
lean_dec_ref(v___y_481_);
lean_dec(v___y_480_);
lean_dec_ref(v___y_479_);
lean_dec_ref(v_lctx_478_);
return v_res_484_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8_spec__12___redArg(lean_object* v_x_485_, lean_object* v_x_486_, lean_object* v_x_487_, lean_object* v_x_488_){
_start:
{
lean_object* v_ks_489_; lean_object* v_vs_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_514_; 
v_ks_489_ = lean_ctor_get(v_x_485_, 0);
v_vs_490_ = lean_ctor_get(v_x_485_, 1);
v_isSharedCheck_514_ = !lean_is_exclusive(v_x_485_);
if (v_isSharedCheck_514_ == 0)
{
v___x_492_ = v_x_485_;
v_isShared_493_ = v_isSharedCheck_514_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_vs_490_);
lean_inc(v_ks_489_);
lean_dec(v_x_485_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_514_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v___x_494_; uint8_t v___x_495_; 
v___x_494_ = lean_array_get_size(v_ks_489_);
v___x_495_ = lean_nat_dec_lt(v_x_486_, v___x_494_);
if (v___x_495_ == 0)
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_499_; 
lean_dec(v_x_486_);
v___x_496_ = lean_array_push(v_ks_489_, v_x_487_);
v___x_497_ = lean_array_push(v_vs_490_, v_x_488_);
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 1, v___x_497_);
lean_ctor_set(v___x_492_, 0, v___x_496_);
v___x_499_ = v___x_492_;
goto v_reusejp_498_;
}
else
{
lean_object* v_reuseFailAlloc_500_; 
v_reuseFailAlloc_500_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_500_, 0, v___x_496_);
lean_ctor_set(v_reuseFailAlloc_500_, 1, v___x_497_);
v___x_499_ = v_reuseFailAlloc_500_;
goto v_reusejp_498_;
}
v_reusejp_498_:
{
return v___x_499_;
}
}
else
{
lean_object* v_k_x27_501_; uint8_t v___x_502_; 
v_k_x27_501_ = lean_array_fget_borrowed(v_ks_489_, v_x_486_);
v___x_502_ = l_Lean_instBEqMVarId_beq(v_x_487_, v_k_x27_501_);
if (v___x_502_ == 0)
{
lean_object* v___x_504_; 
if (v_isShared_493_ == 0)
{
v___x_504_ = v___x_492_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v_ks_489_);
lean_ctor_set(v_reuseFailAlloc_508_, 1, v_vs_490_);
v___x_504_ = v_reuseFailAlloc_508_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = lean_unsigned_to_nat(1u);
v___x_506_ = lean_nat_add(v_x_486_, v___x_505_);
lean_dec(v_x_486_);
v_x_485_ = v___x_504_;
v_x_486_ = v___x_506_;
goto _start;
}
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_512_; 
v___x_509_ = lean_array_fset(v_ks_489_, v_x_486_, v_x_487_);
v___x_510_ = lean_array_fset(v_vs_490_, v_x_486_, v_x_488_);
lean_dec(v_x_486_);
if (v_isShared_493_ == 0)
{
lean_ctor_set(v___x_492_, 1, v___x_510_);
lean_ctor_set(v___x_492_, 0, v___x_509_);
v___x_512_ = v___x_492_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v___x_509_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v___x_510_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
return v___x_512_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8___redArg(lean_object* v_n_515_, lean_object* v_k_516_, lean_object* v_v_517_){
_start:
{
lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_518_ = lean_unsigned_to_nat(0u);
v___x_519_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8_spec__12___redArg(v_n_515_, v___x_518_, v_k_516_, v_v_517_);
return v___x_519_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_520_; 
v___x_520_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_520_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg(lean_object* v_x_521_, size_t v_x_522_, size_t v_x_523_, lean_object* v_x_524_, lean_object* v_x_525_){
_start:
{
if (lean_ptr_tag(v_x_521_) == 0)
{
lean_object* v_es_526_; size_t v___x_527_; size_t v___x_528_; lean_object* v_j_529_; lean_object* v___x_530_; uint8_t v___x_531_; 
v_es_526_ = lean_ctor_get(v_x_521_, 0);
v___x_527_ = ((size_t)31ULL);
v___x_528_ = lean_usize_land(v_x_522_, v___x_527_);
v_j_529_ = lean_usize_to_nat(v___x_528_);
v___x_530_ = lean_array_get_size(v_es_526_);
v___x_531_ = lean_nat_dec_lt(v_j_529_, v___x_530_);
if (v___x_531_ == 0)
{
lean_dec(v_j_529_);
lean_dec(v_x_525_);
lean_dec(v_x_524_);
return v_x_521_;
}
else
{
lean_object* v___x_533_; uint8_t v_isShared_534_; uint8_t v_isSharedCheck_571_; 
lean_inc_ref(v_es_526_);
v_isSharedCheck_571_ = !lean_is_exclusive(v_x_521_);
if (v_isSharedCheck_571_ == 0)
{
lean_object* v_unused_572_; 
v_unused_572_ = lean_ctor_get(v_x_521_, 0);
lean_dec(v_unused_572_);
v___x_533_ = v_x_521_;
v_isShared_534_ = v_isSharedCheck_571_;
goto v_resetjp_532_;
}
else
{
lean_dec(v_x_521_);
v___x_533_ = lean_box(0);
v_isShared_534_ = v_isSharedCheck_571_;
goto v_resetjp_532_;
}
v_resetjp_532_:
{
lean_object* v_xs_535_; lean_object* v_v_536_; lean_object* v___x_537_; lean_object* v_xs_x27_538_; lean_object* v___y_540_; 
v_xs_535_ = lean_ensure_exclusive_array(v_es_526_);
v_v_536_ = lean_array_fget_borrowed(v_xs_535_, v_j_529_);
v___x_537_ = lean_box(0);
v_xs_x27_538_ = lean_array_fset_exclusive_no_dec(v_xs_535_, v_j_529_, v___x_537_);
switch(lean_obj_tag(v_v_536_))
{
case 0:
{
lean_object* v_key_545_; lean_object* v_val_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_556_; 
v_key_545_ = lean_ctor_get(v_v_536_, 0);
v_val_546_ = lean_ctor_get(v_v_536_, 1);
v_isSharedCheck_556_ = !lean_is_exclusive(v_v_536_);
if (v_isSharedCheck_556_ == 0)
{
v___x_548_ = v_v_536_;
v_isShared_549_ = v_isSharedCheck_556_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_val_546_);
lean_inc(v_key_545_);
lean_dec(v_v_536_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_556_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
uint8_t v___x_550_; 
v___x_550_ = l_Lean_instBEqMVarId_beq(v_x_524_, v_key_545_);
if (v___x_550_ == 0)
{
lean_object* v___x_551_; lean_object* v___x_552_; 
lean_del_object(v___x_548_);
v___x_551_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_545_, v_val_546_, v_x_524_, v_x_525_);
v___x_552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_552_, 0, v___x_551_);
v___y_540_ = v___x_552_;
goto v___jp_539_;
}
else
{
lean_object* v___x_554_; 
lean_dec(v_val_546_);
lean_dec(v_key_545_);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 1, v_x_525_);
lean_ctor_set(v___x_548_, 0, v_x_524_);
v___x_554_ = v___x_548_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v_x_524_);
lean_ctor_set(v_reuseFailAlloc_555_, 1, v_x_525_);
v___x_554_ = v_reuseFailAlloc_555_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
v___y_540_ = v___x_554_;
goto v___jp_539_;
}
}
}
}
case 1:
{
lean_object* v_node_557_; lean_object* v___x_559_; uint8_t v_isShared_560_; uint8_t v_isSharedCheck_569_; 
v_node_557_ = lean_ctor_get(v_v_536_, 0);
v_isSharedCheck_569_ = !lean_is_exclusive(v_v_536_);
if (v_isSharedCheck_569_ == 0)
{
v___x_559_ = v_v_536_;
v_isShared_560_ = v_isSharedCheck_569_;
goto v_resetjp_558_;
}
else
{
lean_inc(v_node_557_);
lean_dec(v_v_536_);
v___x_559_ = lean_box(0);
v_isShared_560_ = v_isSharedCheck_569_;
goto v_resetjp_558_;
}
v_resetjp_558_:
{
size_t v___x_561_; size_t v___x_562_; size_t v___x_563_; size_t v___x_564_; lean_object* v___x_565_; lean_object* v___x_567_; 
v___x_561_ = ((size_t)5ULL);
v___x_562_ = lean_usize_shift_right(v_x_522_, v___x_561_);
v___x_563_ = ((size_t)1ULL);
v___x_564_ = lean_usize_add(v_x_523_, v___x_563_);
v___x_565_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg(v_node_557_, v___x_562_, v___x_564_, v_x_524_, v_x_525_);
if (v_isShared_560_ == 0)
{
lean_ctor_set(v___x_559_, 0, v___x_565_);
v___x_567_ = v___x_559_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v___x_565_);
v___x_567_ = v_reuseFailAlloc_568_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
v___y_540_ = v___x_567_;
goto v___jp_539_;
}
}
}
case 2:
{
lean_object* v___x_570_; 
v___x_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_570_, 0, v_x_524_);
lean_ctor_set(v___x_570_, 1, v_x_525_);
v___y_540_ = v___x_570_;
goto v___jp_539_;
}
default: LEAN_UNREACHABLE();
}
v___jp_539_:
{
lean_object* v___x_541_; lean_object* v___x_543_; 
v___x_541_ = lean_array_fset(v_xs_x27_538_, v_j_529_, v___y_540_);
lean_dec(v_j_529_);
if (v_isShared_534_ == 0)
{
lean_ctor_set(v___x_533_, 0, v___x_541_);
v___x_543_ = v___x_533_;
goto v_reusejp_542_;
}
else
{
lean_object* v_reuseFailAlloc_544_; 
v_reuseFailAlloc_544_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_544_, 0, v___x_541_);
v___x_543_ = v_reuseFailAlloc_544_;
goto v_reusejp_542_;
}
v_reusejp_542_:
{
return v___x_543_;
}
}
}
}
}
else
{
lean_object* v_ks_573_; lean_object* v_vs_574_; lean_object* v___x_576_; uint8_t v_isShared_577_; uint8_t v_isSharedCheck_592_; 
v_ks_573_ = lean_ctor_get(v_x_521_, 0);
v_vs_574_ = lean_ctor_get(v_x_521_, 1);
v_isSharedCheck_592_ = !lean_is_exclusive(v_x_521_);
if (v_isSharedCheck_592_ == 0)
{
v___x_576_ = v_x_521_;
v_isShared_577_ = v_isSharedCheck_592_;
goto v_resetjp_575_;
}
else
{
lean_inc(v_vs_574_);
lean_inc(v_ks_573_);
lean_dec(v_x_521_);
v___x_576_ = lean_box(0);
v_isShared_577_ = v_isSharedCheck_592_;
goto v_resetjp_575_;
}
v_resetjp_575_:
{
lean_object* v___x_579_; 
if (v_isShared_577_ == 0)
{
v___x_579_ = v___x_576_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_591_; 
v_reuseFailAlloc_591_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_591_, 0, v_ks_573_);
lean_ctor_set(v_reuseFailAlloc_591_, 1, v_vs_574_);
v___x_579_ = v_reuseFailAlloc_591_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
lean_object* v_newNode_580_; size_t v___x_581_; uint8_t v___x_582_; 
v_newNode_580_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8___redArg(v___x_579_, v_x_524_, v_x_525_);
v___x_581_ = ((size_t)7ULL);
v___x_582_ = lean_usize_dec_le(v___x_581_, v_x_523_);
if (v___x_582_ == 0)
{
lean_object* v___x_583_; lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_583_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_580_);
v___x_584_ = lean_unsigned_to_nat(4u);
v___x_585_ = lean_nat_dec_lt(v___x_583_, v___x_584_);
lean_dec(v___x_583_);
if (v___x_585_ == 0)
{
lean_object* v_ks_586_; lean_object* v_vs_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
v_ks_586_ = lean_ctor_get(v_newNode_580_, 0);
lean_inc_ref(v_ks_586_);
v_vs_587_ = lean_ctor_get(v_newNode_580_, 1);
lean_inc_ref(v_vs_587_);
lean_dec_ref(v_newNode_580_);
v___x_588_ = lean_unsigned_to_nat(0u);
v___x_589_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg___closed__0);
v___x_590_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9___redArg(v_x_523_, v_ks_586_, v_vs_587_, v___x_588_, v___x_589_);
lean_dec_ref(v_vs_587_);
lean_dec_ref(v_ks_586_);
return v___x_590_;
}
else
{
return v_newNode_580_;
}
}
else
{
return v_newNode_580_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9___redArg(size_t v_depth_593_, lean_object* v_keys_594_, lean_object* v_vals_595_, lean_object* v_i_596_, lean_object* v_entries_597_){
_start:
{
lean_object* v___x_598_; uint8_t v___x_599_; 
v___x_598_ = lean_array_get_size(v_keys_594_);
v___x_599_ = lean_nat_dec_lt(v_i_596_, v___x_598_);
if (v___x_599_ == 0)
{
lean_dec(v_i_596_);
return v_entries_597_;
}
else
{
lean_object* v_k_600_; lean_object* v_v_601_; uint64_t v___x_602_; size_t v_h_603_; size_t v___x_604_; lean_object* v___x_605_; size_t v___x_606_; size_t v___x_607_; size_t v___x_608_; size_t v_h_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
v_k_600_ = lean_array_fget_borrowed(v_keys_594_, v_i_596_);
v_v_601_ = lean_array_fget_borrowed(v_vals_595_, v_i_596_);
v___x_602_ = l_Lean_instHashableMVarId_hash(v_k_600_);
v_h_603_ = lean_uint64_to_usize(v___x_602_);
v___x_604_ = ((size_t)5ULL);
v___x_605_ = lean_unsigned_to_nat(1u);
v___x_606_ = ((size_t)1ULL);
v___x_607_ = lean_usize_sub(v_depth_593_, v___x_606_);
v___x_608_ = lean_usize_mul(v___x_604_, v___x_607_);
v_h_609_ = lean_usize_shift_right(v_h_603_, v___x_608_);
v___x_610_ = lean_nat_add(v_i_596_, v___x_605_);
lean_dec(v_i_596_);
lean_inc(v_v_601_);
lean_inc(v_k_600_);
v___x_611_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg(v_entries_597_, v_h_609_, v_depth_593_, v_k_600_, v_v_601_);
v_i_596_ = v___x_610_;
v_entries_597_ = v___x_611_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9___redArg___boxed(lean_object* v_depth_613_, lean_object* v_keys_614_, lean_object* v_vals_615_, lean_object* v_i_616_, lean_object* v_entries_617_){
_start:
{
size_t v_depth_boxed_618_; lean_object* v_res_619_; 
v_depth_boxed_618_ = lean_unbox_usize(v_depth_613_);
lean_dec(v_depth_613_);
v_res_619_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9___redArg(v_depth_boxed_618_, v_keys_614_, v_vals_615_, v_i_616_, v_entries_617_);
lean_dec_ref(v_vals_615_);
lean_dec_ref(v_keys_614_);
return v_res_619_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg___boxed(lean_object* v_x_620_, lean_object* v_x_621_, lean_object* v_x_622_, lean_object* v_x_623_, lean_object* v_x_624_){
_start:
{
size_t v_x_4779__boxed_625_; size_t v_x_4780__boxed_626_; lean_object* v_res_627_; 
v_x_4779__boxed_625_ = lean_unbox_usize(v_x_621_);
lean_dec(v_x_621_);
v_x_4780__boxed_626_ = lean_unbox_usize(v_x_622_);
lean_dec(v_x_622_);
v_res_627_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg(v_x_620_, v_x_4779__boxed_625_, v_x_4780__boxed_626_, v_x_623_, v_x_624_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2___redArg(lean_object* v_x_628_, lean_object* v_x_629_, lean_object* v_x_630_){
_start:
{
uint64_t v___x_631_; size_t v___x_632_; size_t v___x_633_; lean_object* v___x_634_; 
v___x_631_ = l_Lean_instHashableMVarId_hash(v_x_629_);
v___x_632_ = lean_uint64_to_usize(v___x_631_);
v___x_633_ = ((size_t)1ULL);
v___x_634_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg(v_x_628_, v___x_632_, v___x_633_, v_x_629_, v_x_630_);
return v___x_634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0(lean_object* v_mvarId_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_){
_start:
{
lean_object* v___x_641_; lean_object* v_mctx_642_; lean_object* v_mvarDecl_643_; lean_object* v_userName_644_; lean_object* v_lctx_645_; lean_object* v_type_646_; lean_object* v_depth_647_; lean_object* v_localInstances_648_; uint8_t v_kind_649_; lean_object* v_numScopeArgs_650_; lean_object* v_index_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_702_; 
v___x_641_ = lean_st_ref_get(v___y_637_);
v_mctx_642_ = lean_ctor_get(v___x_641_, 0);
lean_inc_ref(v_mctx_642_);
lean_dec(v___x_641_);
lean_inc(v_mvarId_635_);
v_mvarDecl_643_ = l_Lean_MetavarContext_getDecl(v_mctx_642_, v_mvarId_635_);
lean_dec_ref(v_mctx_642_);
v_userName_644_ = lean_ctor_get(v_mvarDecl_643_, 0);
v_lctx_645_ = lean_ctor_get(v_mvarDecl_643_, 1);
v_type_646_ = lean_ctor_get(v_mvarDecl_643_, 2);
v_depth_647_ = lean_ctor_get(v_mvarDecl_643_, 3);
v_localInstances_648_ = lean_ctor_get(v_mvarDecl_643_, 4);
v_kind_649_ = lean_ctor_get_uint8(v_mvarDecl_643_, sizeof(void*)*7);
v_numScopeArgs_650_ = lean_ctor_get(v_mvarDecl_643_, 5);
v_index_651_ = lean_ctor_get(v_mvarDecl_643_, 6);
v_isSharedCheck_702_ = !lean_is_exclusive(v_mvarDecl_643_);
if (v_isSharedCheck_702_ == 0)
{
v___x_653_ = v_mvarDecl_643_;
v_isShared_654_ = v_isSharedCheck_702_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_index_651_);
lean_inc(v_numScopeArgs_650_);
lean_inc(v_localInstances_648_);
lean_inc(v_depth_647_);
lean_inc(v_type_646_);
lean_inc(v_lctx_645_);
lean_inc(v_userName_644_);
lean_dec(v_mvarDecl_643_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_702_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v___y_655_; uint8_t v___y_656_; 
{
struct lean_results_1 _res = l_Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0(v_lctx_645_, v___y_636_, v___y_637_, v___y_638_, v___y_639_);
v___y_655_ = _res.v0;
v___y_656_ = _res.v1;
}
lean_dec_ref(v_lctx_645_);
if (v___y_656_ == 0)
{
lean_object* v___y_657_; uint8_t v___y_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v_fst_661_; lean_object* v_snd_662_; lean_object* v___x_663_; lean_object* v_mctx_664_; lean_object* v_cache_665_; lean_object* v_zetaDeltaFVarIds_666_; lean_object* v_postponed_667_; lean_object* v_diag_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_700_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg(v_type_646_, v___y_637_);
v___y_657_ = _res.v0;
v___y_658_ = _res.v1;
}
v___x_659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_659_, 0, v___y_655_);
lean_ctor_set(v___x_659_, 1, v___y_657_);
v___x_660_ = lean_sharecommon_quick(v___x_659_);
lean_dec_ref_known(v___x_659_, 2);
v_fst_661_ = lean_ctor_get(v___x_660_, 0);
lean_inc(v_fst_661_);
v_snd_662_ = lean_ctor_get(v___x_660_, 1);
lean_inc(v_snd_662_);
lean_dec(v___x_660_);
v___x_663_ = lean_st_ref_take(v___y_637_);
v_mctx_664_ = lean_ctor_get(v___x_663_, 0);
v_cache_665_ = lean_ctor_get(v___x_663_, 1);
v_zetaDeltaFVarIds_666_ = lean_ctor_get(v___x_663_, 2);
v_postponed_667_ = lean_ctor_get(v___x_663_, 3);
v_diag_668_ = lean_ctor_get(v___x_663_, 4);
v_isSharedCheck_700_ = !lean_is_exclusive(v___x_663_);
if (v_isSharedCheck_700_ == 0)
{
v___x_670_ = v___x_663_;
v_isShared_671_ = v_isSharedCheck_700_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_diag_668_);
lean_inc(v_postponed_667_);
lean_inc(v_zetaDeltaFVarIds_666_);
lean_inc(v_cache_665_);
lean_inc(v_mctx_664_);
lean_dec(v___x_663_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_700_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v_depth_672_; lean_object* v_levelAssignDepth_673_; lean_object* v_lmvarCounter_674_; lean_object* v_mvarCounter_675_; lean_object* v_lDecls_676_; lean_object* v_decls_677_; lean_object* v_userNames_678_; lean_object* v_lAssignment_679_; lean_object* v_eAssignment_680_; lean_object* v_dAssignment_681_; lean_object* v_instanceTypedMVars_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_699_; 
v_depth_672_ = lean_ctor_get(v_mctx_664_, 0);
v_levelAssignDepth_673_ = lean_ctor_get(v_mctx_664_, 1);
v_lmvarCounter_674_ = lean_ctor_get(v_mctx_664_, 2);
v_mvarCounter_675_ = lean_ctor_get(v_mctx_664_, 3);
v_lDecls_676_ = lean_ctor_get(v_mctx_664_, 4);
v_decls_677_ = lean_ctor_get(v_mctx_664_, 5);
v_userNames_678_ = lean_ctor_get(v_mctx_664_, 6);
v_lAssignment_679_ = lean_ctor_get(v_mctx_664_, 7);
v_eAssignment_680_ = lean_ctor_get(v_mctx_664_, 8);
v_dAssignment_681_ = lean_ctor_get(v_mctx_664_, 9);
v_instanceTypedMVars_682_ = lean_ctor_get(v_mctx_664_, 10);
v_isSharedCheck_699_ = !lean_is_exclusive(v_mctx_664_);
if (v_isSharedCheck_699_ == 0)
{
v___x_684_ = v_mctx_664_;
v_isShared_685_ = v_isSharedCheck_699_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_instanceTypedMVars_682_);
lean_inc(v_dAssignment_681_);
lean_inc(v_eAssignment_680_);
lean_inc(v_lAssignment_679_);
lean_inc(v_userNames_678_);
lean_inc(v_decls_677_);
lean_inc(v_lDecls_676_);
lean_inc(v_mvarCounter_675_);
lean_inc(v_lmvarCounter_674_);
lean_inc(v_levelAssignDepth_673_);
lean_inc(v_depth_672_);
lean_dec(v_mctx_664_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_699_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___x_686_; lean_object* v___x_688_; 
v___x_686_ = lean_box(0);
if (v_isShared_654_ == 0)
{
lean_ctor_set(v___x_653_, 2, v_snd_662_);
lean_ctor_set(v___x_653_, 1, v_fst_661_);
v___x_688_ = v___x_653_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v_userName_644_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v_fst_661_);
lean_ctor_set(v_reuseFailAlloc_698_, 2, v_snd_662_);
lean_ctor_set(v_reuseFailAlloc_698_, 3, v_depth_647_);
lean_ctor_set(v_reuseFailAlloc_698_, 4, v_localInstances_648_);
lean_ctor_set(v_reuseFailAlloc_698_, 5, v_numScopeArgs_650_);
lean_ctor_set(v_reuseFailAlloc_698_, 6, v_index_651_);
lean_ctor_set_uint8(v_reuseFailAlloc_698_, sizeof(void*)*7, v_kind_649_);
v___x_688_ = v_reuseFailAlloc_698_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
lean_object* v___x_689_; lean_object* v___x_691_; 
v___x_689_ = l_Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2___redArg(v_decls_677_, v_mvarId_635_, v___x_688_);
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 5, v___x_689_);
v___x_691_ = v___x_684_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_depth_672_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v_levelAssignDepth_673_);
lean_ctor_set(v_reuseFailAlloc_697_, 2, v_lmvarCounter_674_);
lean_ctor_set(v_reuseFailAlloc_697_, 3, v_mvarCounter_675_);
lean_ctor_set(v_reuseFailAlloc_697_, 4, v_lDecls_676_);
lean_ctor_set(v_reuseFailAlloc_697_, 5, v___x_689_);
lean_ctor_set(v_reuseFailAlloc_697_, 6, v_userNames_678_);
lean_ctor_set(v_reuseFailAlloc_697_, 7, v_lAssignment_679_);
lean_ctor_set(v_reuseFailAlloc_697_, 8, v_eAssignment_680_);
lean_ctor_set(v_reuseFailAlloc_697_, 9, v_dAssignment_681_);
lean_ctor_set(v_reuseFailAlloc_697_, 10, v_instanceTypedMVars_682_);
v___x_691_ = v_reuseFailAlloc_697_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
lean_object* v___x_693_; 
if (v_isShared_671_ == 0)
{
lean_ctor_set(v___x_670_, 0, v___x_691_);
v___x_693_ = v___x_670_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v___x_691_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_cache_665_);
lean_ctor_set(v_reuseFailAlloc_696_, 2, v_zetaDeltaFVarIds_666_);
lean_ctor_set(v_reuseFailAlloc_696_, 3, v_postponed_667_);
lean_ctor_set(v_reuseFailAlloc_696_, 4, v_diag_668_);
v___x_693_ = v_reuseFailAlloc_696_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_694_; uint8_t v_tag_695_; 
v___x_694_ = lean_st_ref_put(v___y_637_, v___x_693_);
v_tag_695_ = 0;
struct lean_results_1 _res = {v___x_686_, v_tag_695_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_701_; 
lean_del_object(v___x_653_);
lean_dec(v_index_651_);
lean_dec(v_numScopeArgs_650_);
lean_dec_ref(v_localInstances_648_);
lean_dec(v_depth_647_);
lean_dec_ref(v_type_646_);
lean_dec(v_userName_644_);
lean_dec(v_mvarId_635_);
v_tag_701_ = 1;
struct lean_results_1 _res = {v___y_655_, v_tag_701_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0___boxed(lean_object* v_mvarId_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
lean_object* v_res_709_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0(v_mvarId_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_);
v_res_709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_709_, 0, _res.v0);
}
lean_dec(v___y_707_);
lean_dec_ref(v___y_706_);
lean_dec(v___y_705_);
lean_dec_ref(v___y_704_);
return v_res_709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_runTactic(lean_object* v_mvarId_710_, lean_object* v_tacticCode_711_, lean_object* v_ctx_712_, lean_object* v_s_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_){
_start:
{
lean_object* v___f_719_; lean_object* v___y_720_; uint8_t v___y_721_; 
v___f_719_ = lean_alloc_closure((void*)(l_Lean_Elab_runTactic___lam__0___boxed), 10, 1);
lean_closure_set(v___f_719_, 0, v_tacticCode_711_);
lean_inc(v_mvarId_710_);
{
struct lean_results_1 _res = l_Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0(v_mvarId_710_, v_a_714_, v_a_715_, v_a_716_, v_a_717_);
v___y_720_ = _res.v0;
v___y_721_ = _res.v1;
}
if (v___y_721_ == 0)
{
lean_object* v___x_722_; uint8_t v___x_723_; lean_object* v___x_724_; lean_object* v___f_725_; 
lean_dec(v___y_720_);
v___x_722_ = lean_alloc_closure((void*)(l_Lean_Elab_Tactic_run___boxed), 9, 2);
lean_closure_set(v___x_722_, 0, v_mvarId_710_);
lean_closure_set(v___x_722_, 1, v___f_719_);
v___x_723_ = 1;
v___x_724_ = lean_box(v___x_723_);
v___f_725_ = lean_alloc_closure((void*)(l_Lean_Elab_runTactic___lam__1___boxed), 9, 2);
lean_closure_set(v___f_725_, 0, v___x_722_);
lean_closure_set(v___f_725_, 1, v___x_724_);
return l_Lean_Elab_Term_TermElabM_run___redArg(v___f_725_, v_ctx_712_, v_s_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_);
}
else
{
uint8_t v_tag_728_; 
lean_dec_ref(v___f_719_);
lean_dec_ref(v_s_713_);
lean_dec_ref(v_ctx_712_);
lean_dec(v_mvarId_710_);
v_tag_728_ = 1;
struct lean_results_1 _res = {v___y_720_, v_tag_728_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_runTactic___boxed(lean_object* v_mvarId_729_, lean_object* v_tacticCode_730_, lean_object* v_ctx_731_, lean_object* v_s_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_){
_start:
{
lean_object* v_res_738_; 
{
struct lean_results_1 _res = l_Lean_Elab_runTactic(v_mvarId_729_, v_tacticCode_730_, v_ctx_731_, v_s_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_);
v_res_738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_738_, 0, _res.v0);
}
lean_dec(v_a_736_);
lean_dec_ref(v_a_735_);
lean_dec(v_a_734_);
lean_dec_ref(v_a_733_);
return v_res_738_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1(lean_object* v_e_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___redArg(v_e_739_, v___y_741_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1___boxed(lean_object* v_e_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_){
_start:
{
lean_object* v_res_753_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__1(v_e_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_);
v_res_753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_753_, 0, _res.v0);
}
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2(lean_object* v_00_u03b2_754_, lean_object* v_x_755_, lean_object* v_x_756_, lean_object* v_x_757_){
_start:
{
lean_object* v___x_758_; 
v___x_758_ = l_Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2___redArg(v_x_755_, v_x_756_, v_x_757_);
return v___x_758_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1(lean_object* v_00_u03b4_759_, lean_object* v_t_760_, lean_object* v_k_761_){
_start:
{
lean_object* v___x_762_; 
v___x_762_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1___redArg(v_t_760_, v_k_761_);
return v___x_762_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b4_763_, lean_object* v_t_764_, lean_object* v_k_765_){
_start:
{
lean_object* v_res_766_; 
v_res_766_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_instantiateLCtxMVars___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__0_spec__1(v_00_u03b4_763_, v_t_764_, v_k_765_);
lean_dec(v_k_765_);
lean_dec(v_t_764_);
return v_res_766_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6(lean_object* v_00_u03b2_767_, lean_object* v_x_768_, size_t v_x_769_, size_t v_x_770_, lean_object* v_x_771_, lean_object* v_x_772_){
_start:
{
lean_object* v___x_773_; 
v___x_773_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___redArg(v_x_768_, v_x_769_, v_x_770_, v_x_771_, v_x_772_);
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6___boxed(lean_object* v_00_u03b2_774_, lean_object* v_x_775_, lean_object* v_x_776_, lean_object* v_x_777_, lean_object* v_x_778_, lean_object* v_x_779_){
_start:
{
size_t v_x_5099__boxed_780_; size_t v_x_5100__boxed_781_; lean_object* v_res_782_; 
v_x_5099__boxed_780_ = lean_unbox_usize(v_x_776_);
lean_dec(v_x_776_);
v_x_5100__boxed_781_ = lean_unbox_usize(v_x_777_);
lean_dec(v_x_777_);
v_res_782_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6(v_00_u03b2_774_, v_x_775_, v_x_5099__boxed_780_, v_x_5100__boxed_781_, v_x_778_, v_x_779_);
return v_res_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8(lean_object* v_00_u03b2_783_, lean_object* v_n_784_, lean_object* v_k_785_, lean_object* v_v_786_){
_start:
{
lean_object* v___x_787_; 
v___x_787_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8___redArg(v_n_784_, v_k_785_, v_v_786_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9(lean_object* v_00_u03b2_788_, size_t v_depth_789_, lean_object* v_keys_790_, lean_object* v_vals_791_, lean_object* v_heq_792_, lean_object* v_i_793_, lean_object* v_entries_794_){
_start:
{
lean_object* v___x_795_; 
v___x_795_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9___redArg(v_depth_789_, v_keys_790_, v_vals_791_, v_i_793_, v_entries_794_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9___boxed(lean_object* v_00_u03b2_796_, lean_object* v_depth_797_, lean_object* v_keys_798_, lean_object* v_vals_799_, lean_object* v_heq_800_, lean_object* v_i_801_, lean_object* v_entries_802_){
_start:
{
size_t v_depth_boxed_803_; lean_object* v_res_804_; 
v_depth_boxed_803_ = lean_unbox_usize(v_depth_797_);
lean_dec(v_depth_797_);
v_res_804_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__9(v_00_u03b2_796_, v_depth_boxed_803_, v_keys_798_, v_vals_799_, v_heq_800_, v_i_801_, v_entries_802_);
lean_dec_ref(v_vals_799_);
lean_dec_ref(v_keys_798_);
return v_res_804_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8_spec__12(lean_object* v_00_u03b2_805_, lean_object* v_x_806_, lean_object* v_x_807_, lean_object* v_x_808_, lean_object* v_x_809_){
_start:
{
lean_object* v___x_810_; 
v___x_810_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_instantiateMVarDeclMVars___at___00Lean_Elab_runTactic_spec__0_spec__2_spec__6_spec__8_spec__12___redArg(v_x_806_, v_x_807_, v_x_808_, v_x_809_);
return v___x_810_;
}
}
lean_object* runtime_initialize_Lean_Elab_SyntheticMVars(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Meta(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_SyntheticMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Meta(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_SyntheticMVars(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Meta(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_SyntheticMVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Meta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Meta(builtin);
}
#ifdef __cplusplus
}
#endif
