// Lean compiler output
// Module: Lean.Meta.ACLt
// Imports: public import Lean.Meta.DiscrTree.Main import Init.Data.Range.Polymorphic.Iterators import Lean.Meta.FunInfo import Lean.Meta.Sym.ExprPtr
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
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instInhabitedParamInfo_default;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isMData(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Meta_Config_toConfigWithKey(lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
struct lean_results_1 l_Lean_Meta_DiscrTree_reduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t lean_uint8_dec_lt(uint8_t, uint8_t);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* l_Lean_Expr_bvarIdx_x21(lean_object*);
struct lean_results_1 l_Lean_FVarId_findDecl_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_LocalDecl_index(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedLocalDecl_default;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
lean_object* l_Lean_Expr_sortLevel_x21(lean_object*);
uint8_t l_Lean_Level_normLt(lean_object*, lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* l_Lean_Expr_letValue_x21(lean_object*);
lean_object* l_Lean_Expr_letBody_x21(lean_object*);
lean_object* l_Lean_Expr_litValue_x21(lean_object*);
uint8_t l_Lean_Literal_lt(lean_object*, lean_object*);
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
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_projIdx_x21(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_projExpr_x21(lean_object*);
lean_object* l_Lean_Expr_mdataExpr_x21(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_ctorWeight(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_ctorWeight___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduce_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduce_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduce_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduce_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduceSimpleOnly_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduceSimpleOnly_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduceSimpleOnly_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduceSimpleOnly_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_none_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_none_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_none_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_none_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 2, 0, 1, 0, 1, 0, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config___closed__0 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo___closed__0 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__0;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__1 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__1_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__2 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__2_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__3 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__3_value;
static const lean_closure_object l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__4 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__2(lean_object*);
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Meta.acLt"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___closed__0 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__2 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__2_value;
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__1 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__1_value;
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__0 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__6 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__6_value;
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "_private.Lean.Meta.ACLt.0.Lean.Meta.ACLt.main.lexSameCtor"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__5 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__5_value;
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Meta.ACLt"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__4 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_ACLt_main___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ACLt_main___closed__0;
static lean_once_cell_t l_Lean_Meta_ACLt_main___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ACLt_main___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ACLt_main(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_main___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_acLt(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_acLt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_ctorWeight(lean_object* v_x_1_){
_start:
{
switch(lean_ptr_tag(v_x_1_))
{
case 0:
{
uint8_t v___x_2_; 
v___x_2_ = 0;
return v___x_2_;
}
case 1:
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
case 2:
{
uint8_t v___x_4_; 
v___x_4_ = 2;
return v___x_4_;
}
case 3:
{
uint8_t v___x_5_; 
v___x_5_ = 3;
return v___x_5_;
}
case 4:
{
uint8_t v___x_6_; 
v___x_6_ = 4;
return v___x_6_;
}
case 5:
{
uint8_t v___x_7_; 
v___x_7_ = 8;
return v___x_7_;
}
case 6:
{
uint8_t v___x_8_; 
v___x_8_ = 9;
return v___x_8_;
}
case 7:
{
uint8_t v___x_9_; 
v___x_9_ = 10;
return v___x_9_;
}
case 8:
{
uint8_t v___x_10_; 
v___x_10_ = 11;
return v___x_10_;
}
case 9:
{
uint8_t v___x_11_; 
v___x_11_ = 5;
return v___x_11_;
}
case 10:
{
uint8_t v___x_12_; 
v___x_12_ = 6;
return v___x_12_;
}
case 11:
{
uint8_t v___x_13_; 
v___x_13_ = 7;
return v___x_13_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_ctorWeight___boxed(lean_object* v_x_14_){
_start:
{
uint8_t v_res_15_; lean_object* v_r_16_; 
v_res_15_ = l_Lean_Expr_ctorWeight(v_x_14_);
lean_dec_ref(v_x_14_);
v_r_16_ = lean_box(v_res_15_);
return v_r_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorIdx___impl(uint8_t v_x_17_){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_18_ = lean_box(v_x_17_);
v___x_19_ = lean_obj_tag_nat(v___x_18_);
lean_dec(v___x_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorIdx___impl___boxed(lean_object* v_x_20_){
_start:
{
uint8_t v_x_4__boxed_21_; lean_object* v_res_22_; 
v_x_4__boxed_21_ = lean_unbox(v_x_20_);
v_res_22_ = l_Lean_Meta_ACLt_ReduceMode_ctorIdx___impl(v_x_4__boxed_21_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorElim___redArg(lean_object* v_k_23_){
_start:
{
lean_inc(v_k_23_);
return v_k_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorElim___redArg___boxed(lean_object* v_k_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = l_Lean_Meta_ACLt_ReduceMode_ctorElim___redArg(v_k_24_);
lean_dec(v_k_24_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorElim(lean_object* v_motive_26_, lean_object* v_ctorIdx_27_, uint8_t v_t_28_, lean_object* v_h_29_, lean_object* v_k_30_){
_start:
{
lean_inc(v_k_30_);
return v_k_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_ctorElim___boxed(lean_object* v_motive_31_, lean_object* v_ctorIdx_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_k_35_){
_start:
{
uint8_t v_t_boxed_36_; lean_object* v_res_37_; 
v_t_boxed_36_ = lean_unbox(v_t_33_);
v_res_37_ = l_Lean_Meta_ACLt_ReduceMode_ctorElim(v_motive_31_, v_ctorIdx_32_, v_t_boxed_36_, v_h_34_, v_k_35_);
lean_dec(v_k_35_);
lean_dec(v_ctorIdx_32_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduce_elim___redArg(lean_object* v_reduce_38_){
_start:
{
lean_inc(v_reduce_38_);
return v_reduce_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduce_elim___redArg___boxed(lean_object* v_reduce_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = l_Lean_Meta_ACLt_ReduceMode_reduce_elim___redArg(v_reduce_39_);
lean_dec(v_reduce_39_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduce_elim(lean_object* v_motive_41_, uint8_t v_t_42_, lean_object* v_h_43_, lean_object* v_reduce_44_){
_start:
{
lean_inc(v_reduce_44_);
return v_reduce_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduce_elim___boxed(lean_object* v_motive_45_, lean_object* v_t_46_, lean_object* v_h_47_, lean_object* v_reduce_48_){
_start:
{
uint8_t v_t_boxed_49_; lean_object* v_res_50_; 
v_t_boxed_49_ = lean_unbox(v_t_46_);
v_res_50_ = l_Lean_Meta_ACLt_ReduceMode_reduce_elim(v_motive_45_, v_t_boxed_49_, v_h_47_, v_reduce_48_);
lean_dec(v_reduce_48_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduceSimpleOnly_elim___redArg(lean_object* v_reduceSimpleOnly_51_){
_start:
{
lean_inc(v_reduceSimpleOnly_51_);
return v_reduceSimpleOnly_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduceSimpleOnly_elim___redArg___boxed(lean_object* v_reduceSimpleOnly_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = l_Lean_Meta_ACLt_ReduceMode_reduceSimpleOnly_elim___redArg(v_reduceSimpleOnly_52_);
lean_dec(v_reduceSimpleOnly_52_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduceSimpleOnly_elim(lean_object* v_motive_54_, uint8_t v_t_55_, lean_object* v_h_56_, lean_object* v_reduceSimpleOnly_57_){
_start:
{
lean_inc(v_reduceSimpleOnly_57_);
return v_reduceSimpleOnly_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_reduceSimpleOnly_elim___boxed(lean_object* v_motive_58_, lean_object* v_t_59_, lean_object* v_h_60_, lean_object* v_reduceSimpleOnly_61_){
_start:
{
uint8_t v_t_boxed_62_; lean_object* v_res_63_; 
v_t_boxed_62_ = lean_unbox(v_t_59_);
v_res_63_ = l_Lean_Meta_ACLt_ReduceMode_reduceSimpleOnly_elim(v_motive_58_, v_t_boxed_62_, v_h_60_, v_reduceSimpleOnly_61_);
lean_dec(v_reduceSimpleOnly_61_);
return v_res_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_none_elim___redArg(lean_object* v_none_64_){
_start:
{
lean_inc(v_none_64_);
return v_none_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_none_elim___redArg___boxed(lean_object* v_none_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l_Lean_Meta_ACLt_ReduceMode_none_elim___redArg(v_none_65_);
lean_dec(v_none_65_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_none_elim(lean_object* v_motive_67_, uint8_t v_t_68_, lean_object* v_h_69_, lean_object* v_none_70_){
_start:
{
lean_inc(v_none_70_);
return v_none_70_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_ReduceMode_none_elim___boxed(lean_object* v_motive_71_, lean_object* v_t_72_, lean_object* v_h_73_, lean_object* v_none_74_){
_start:
{
uint8_t v_t_boxed_75_; lean_object* v_res_76_; 
v_t_boxed_75_ = lean_unbox(v_t_72_);
v_res_76_ = l_Lean_Meta_ACLt_ReduceMode_none_elim(v_motive_71_, v_t_boxed_75_, v_h_73_, v_none_74_);
lean_dec(v_none_74_);
return v_res_76_;
}
}
static lean_object* _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config___closed__1(void){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_83_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config___closed__0));
v___x_84_ = l_Lean_Meta_Config_toConfigWithKey(v___x_83_);
return v___x_84_;
}
}
static lean_object* _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config(void){
_start:
{
lean_object* v___x_85_; 
v___x_85_ = lean_obj_once(&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config___closed__1, &l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config___closed__1_once, _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config___closed__1);
return v___x_85_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___redArg(lean_object* v_a_86_, lean_object* v_x_87_){
_start:
{
if (!lean_is_scalar(v_x_87_))
{
lean_object* v_key_89_; lean_object* v_value_90_; lean_object* v_tail_91_; size_t v___x_92_; size_t v___x_93_; uint8_t v___x_94_; 
v_key_89_ = lean_ctor_get(v_x_87_, 0);
v_value_90_ = lean_ctor_get(v_x_87_, 1);
v_tail_91_ = lean_ctor_get(v_x_87_, 2);
v___x_92_ = lean_ptr_addr(v_key_89_);
v___x_93_ = lean_ptr_addr(v_a_86_);
v___x_94_ = lean_usize_dec_eq(v___x_92_, v___x_93_);
if (v___x_94_ == 0)
{
v_x_87_ = v_tail_91_;
goto _start;
}
else
{
lean_object* v___x_96_; 
lean_inc(v_value_90_);
v___x_96_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_96_, 0, v_value_90_);
return v___x_96_;
}
}
else
{
lean_object* v___x_88_; 
v___x_88_ = lean_box(0);
return v___x_88_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___redArg___boxed(lean_object* v_a_97_, lean_object* v_x_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___redArg(v_a_97_, v_x_98_);
lean_dec(v_x_98_);
lean_dec_ref(v_a_97_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___redArg(lean_object* v_m_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_buckets_102_; lean_object* v___x_103_; size_t v___x_104_; size_t v___x_105_; size_t v___x_106_; uint64_t v___x_107_; uint64_t v___x_108_; uint64_t v___x_109_; uint64_t v_fold_110_; uint64_t v___x_111_; uint64_t v___x_112_; uint64_t v___x_113_; size_t v___x_114_; size_t v___x_115_; size_t v___x_116_; size_t v___x_117_; size_t v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v_buckets_102_ = lean_ctor_get(v_m_100_, 1);
v___x_103_ = lean_array_get_size(v_buckets_102_);
v___x_104_ = lean_ptr_addr(v_a_101_);
v___x_105_ = ((size_t)3ULL);
v___x_106_ = lean_usize_shift_right(v___x_104_, v___x_105_);
v___x_107_ = lean_usize_to_uint64(v___x_106_);
v___x_108_ = 32ULL;
v___x_109_ = lean_uint64_shift_right(v___x_107_, v___x_108_);
v_fold_110_ = lean_uint64_xor(v___x_107_, v___x_109_);
v___x_111_ = 16ULL;
v___x_112_ = lean_uint64_shift_right(v_fold_110_, v___x_111_);
v___x_113_ = lean_uint64_xor(v_fold_110_, v___x_112_);
v___x_114_ = lean_uint64_to_usize(v___x_113_);
v___x_115_ = lean_usize_of_nat(v___x_103_);
v___x_116_ = ((size_t)1ULL);
v___x_117_ = lean_usize_sub(v___x_115_, v___x_116_);
v___x_118_ = lean_usize_land(v___x_114_, v___x_117_);
v___x_119_ = lean_array_uget_borrowed(v_buckets_102_, v___x_118_);
v___x_120_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___redArg(v_a_101_, v___x_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___redArg___boxed(lean_object* v_m_121_, lean_object* v_a_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___redArg(v_m_121_, v_a_122_);
lean_dec_ref(v_a_122_);
lean_dec_ref(v_m_121_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_124_, lean_object* v_x_125_){
_start:
{
if (!lean_is_scalar(v_x_125_))
{
lean_object* v_key_126_; lean_object* v_value_127_; lean_object* v_tail_128_; lean_object* v___x_130_; uint8_t v_isShared_131_; uint8_t v_isSharedCheck_154_; 
v_key_126_ = lean_ctor_get(v_x_125_, 0);
v_value_127_ = lean_ctor_get(v_x_125_, 1);
v_tail_128_ = lean_ctor_get(v_x_125_, 2);
v_isSharedCheck_154_ = !lean_is_exclusive(v_x_125_);
if (v_isSharedCheck_154_ == 0)
{
v___x_130_ = v_x_125_;
v_isShared_131_ = v_isSharedCheck_154_;
goto v_resetjp_129_;
}
else
{
lean_inc(v_tail_128_);
lean_inc(v_value_127_);
lean_inc(v_key_126_);
lean_dec(v_x_125_);
v___x_130_ = lean_box(0);
v_isShared_131_ = v_isSharedCheck_154_;
goto v_resetjp_129_;
}
v_resetjp_129_:
{
lean_object* v___x_132_; size_t v___x_133_; size_t v___x_134_; size_t v___x_135_; uint64_t v___x_136_; uint64_t v___x_137_; uint64_t v___x_138_; uint64_t v_fold_139_; uint64_t v___x_140_; uint64_t v___x_141_; uint64_t v___x_142_; size_t v___x_143_; size_t v___x_144_; size_t v___x_145_; size_t v___x_146_; size_t v___x_147_; lean_object* v___x_148_; lean_object* v___x_150_; 
v___x_132_ = lean_array_get_size(v_x_124_);
v___x_133_ = lean_ptr_addr(v_key_126_);
v___x_134_ = ((size_t)3ULL);
v___x_135_ = lean_usize_shift_right(v___x_133_, v___x_134_);
v___x_136_ = lean_usize_to_uint64(v___x_135_);
v___x_137_ = 32ULL;
v___x_138_ = lean_uint64_shift_right(v___x_136_, v___x_137_);
v_fold_139_ = lean_uint64_xor(v___x_136_, v___x_138_);
v___x_140_ = 16ULL;
v___x_141_ = lean_uint64_shift_right(v_fold_139_, v___x_140_);
v___x_142_ = lean_uint64_xor(v_fold_139_, v___x_141_);
v___x_143_ = lean_uint64_to_usize(v___x_142_);
v___x_144_ = lean_usize_of_nat(v___x_132_);
v___x_145_ = ((size_t)1ULL);
v___x_146_ = lean_usize_sub(v___x_144_, v___x_145_);
v___x_147_ = lean_usize_land(v___x_143_, v___x_146_);
v___x_148_ = lean_array_uget_borrowed(v_x_124_, v___x_147_);
lean_inc(v___x_148_);
if (v_isShared_131_ == 0)
{
lean_ctor_set(v___x_130_, 2, v___x_148_);
v___x_150_ = v___x_130_;
goto v_reusejp_149_;
}
else
{
lean_object* v_reuseFailAlloc_153_; 
v_reuseFailAlloc_153_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_153_, 0, v_key_126_);
lean_ctor_set(v_reuseFailAlloc_153_, 1, v_value_127_);
lean_ctor_set(v_reuseFailAlloc_153_, 2, v___x_148_);
v___x_150_ = v_reuseFailAlloc_153_;
goto v_reusejp_149_;
}
v_reusejp_149_:
{
lean_object* v___x_151_; 
v___x_151_ = lean_array_uset(v_x_124_, v___x_147_, v___x_150_);
v_x_124_ = v___x_151_;
v_x_125_ = v_tail_128_;
goto _start;
}
}
}
else
{
return v_x_124_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2___redArg(lean_object* v_i_155_, lean_object* v_source_156_, lean_object* v_target_157_){
_start:
{
lean_object* v___x_158_; uint8_t v___x_159_; 
v___x_158_ = lean_array_get_size(v_source_156_);
v___x_159_ = lean_nat_dec_lt(v_i_155_, v___x_158_);
if (v___x_159_ == 0)
{
lean_dec_ref(v_source_156_);
lean_dec(v_i_155_);
return v_target_157_;
}
else
{
lean_object* v_xs_160_; lean_object* v_es_161_; lean_object* v___x_162_; lean_object* v_source_163_; lean_object* v_target_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v_xs_160_ = lean_ensure_exclusive_array(v_source_156_);
v_es_161_ = lean_array_fget_borrowed(v_xs_160_, v_i_155_);
v___x_162_ = lean_box(0);
v_source_163_ = lean_array_fset_exclusive_no_dec(v_xs_160_, v_i_155_, v___x_162_);
v_target_164_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2_spec__4___redArg(v_target_157_, v_es_161_);
v___x_165_ = lean_unsigned_to_nat(1u);
v___x_166_ = lean_nat_add(v_i_155_, v___x_165_);
lean_dec(v_i_155_);
v_i_155_ = v___x_166_;
v_source_156_ = v_source_163_;
v_target_157_ = v_target_164_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1___redArg(lean_object* v_data_168_){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v_nbuckets_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_169_ = lean_array_get_size(v_data_168_);
v___x_170_ = lean_unsigned_to_nat(2u);
v_nbuckets_171_ = lean_nat_mul(v___x_169_, v___x_170_);
v___x_172_ = lean_unsigned_to_nat(0u);
v___x_173_ = lean_box(0);
v___x_174_ = lean_mk_array(v_nbuckets_171_, v___x_173_);
v___x_175_ = lean_array_propagate_mark(v_data_168_, v___x_174_);
v___x_176_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2___redArg(v___x_172_, v_data_168_, v___x_175_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__2___redArg(lean_object* v_a_177_, lean_object* v_b_178_, lean_object* v_x_179_){
_start:
{
if (!lean_is_scalar(v_x_179_))
{
lean_object* v_key_180_; lean_object* v_value_181_; lean_object* v_tail_182_; lean_object* v___x_184_; uint8_t v_isShared_185_; uint8_t v_isSharedCheck_196_; 
v_key_180_ = lean_ctor_get(v_x_179_, 0);
v_value_181_ = lean_ctor_get(v_x_179_, 1);
v_tail_182_ = lean_ctor_get(v_x_179_, 2);
v_isSharedCheck_196_ = !lean_is_exclusive(v_x_179_);
if (v_isSharedCheck_196_ == 0)
{
v___x_184_ = v_x_179_;
v_isShared_185_ = v_isSharedCheck_196_;
goto v_resetjp_183_;
}
else
{
lean_inc(v_tail_182_);
lean_inc(v_value_181_);
lean_inc(v_key_180_);
lean_dec(v_x_179_);
v___x_184_ = lean_box(0);
v_isShared_185_ = v_isSharedCheck_196_;
goto v_resetjp_183_;
}
v_resetjp_183_:
{
size_t v___x_186_; size_t v___x_187_; uint8_t v___x_188_; 
v___x_186_ = lean_ptr_addr(v_key_180_);
v___x_187_ = lean_ptr_addr(v_a_177_);
v___x_188_ = lean_usize_dec_eq(v___x_186_, v___x_187_);
if (v___x_188_ == 0)
{
lean_object* v___x_189_; lean_object* v___x_191_; 
v___x_189_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__2___redArg(v_a_177_, v_b_178_, v_tail_182_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 2, v___x_189_);
v___x_191_ = v___x_184_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v_key_180_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v_value_181_);
lean_ctor_set(v_reuseFailAlloc_192_, 2, v___x_189_);
v___x_191_ = v_reuseFailAlloc_192_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
return v___x_191_;
}
}
else
{
lean_object* v___x_194_; 
lean_dec(v_value_181_);
lean_dec(v_key_180_);
if (v_isShared_185_ == 0)
{
lean_ctor_set(v___x_184_, 1, v_b_178_);
lean_ctor_set(v___x_184_, 0, v_a_177_);
v___x_194_ = v___x_184_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_a_177_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_b_178_);
lean_ctor_set(v_reuseFailAlloc_195_, 2, v_tail_182_);
v___x_194_ = v_reuseFailAlloc_195_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
return v___x_194_;
}
}
}
}
else
{
lean_dec(v_b_178_);
lean_dec_ref(v_a_177_);
return v_x_179_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___redArg(lean_object* v_a_197_, lean_object* v_x_198_){
_start:
{
if (!lean_is_scalar(v_x_198_))
{
lean_object* v_key_200_; lean_object* v_tail_201_; size_t v___x_202_; size_t v___x_203_; uint8_t v___x_204_; 
v_key_200_ = lean_ctor_get(v_x_198_, 0);
v_tail_201_ = lean_ctor_get(v_x_198_, 2);
v___x_202_ = lean_ptr_addr(v_key_200_);
v___x_203_ = lean_ptr_addr(v_a_197_);
v___x_204_ = lean_usize_dec_eq(v___x_202_, v___x_203_);
if (v___x_204_ == 0)
{
v_x_198_ = v_tail_201_;
goto _start;
}
else
{
return v___x_204_;
}
}
else
{
uint8_t v___x_199_; 
v___x_199_ = 0;
return v___x_199_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___redArg___boxed(lean_object* v_a_206_, lean_object* v_x_207_){
_start:
{
uint8_t v_res_208_; lean_object* v_r_209_; 
v_res_208_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___redArg(v_a_206_, v_x_207_);
lean_dec(v_x_207_);
lean_dec_ref(v_a_206_);
v_r_209_ = lean_box(v_res_208_);
return v_r_209_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0___redArg(lean_object* v_m_210_, lean_object* v_a_211_, lean_object* v_b_212_){
_start:
{
lean_object* v_size_213_; lean_object* v_buckets_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_260_; 
v_size_213_ = lean_ctor_get(v_m_210_, 0);
v_buckets_214_ = lean_ctor_get(v_m_210_, 1);
v_isSharedCheck_260_ = !lean_is_exclusive(v_m_210_);
if (v_isSharedCheck_260_ == 0)
{
v___x_216_ = v_m_210_;
v_isShared_217_ = v_isSharedCheck_260_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_buckets_214_);
lean_inc(v_size_213_);
lean_dec(v_m_210_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_260_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_218_; size_t v___x_219_; size_t v___x_220_; size_t v___x_221_; uint64_t v___x_222_; uint64_t v___x_223_; uint64_t v___x_224_; uint64_t v_fold_225_; uint64_t v___x_226_; uint64_t v___x_227_; uint64_t v___x_228_; size_t v___x_229_; size_t v___x_230_; size_t v___x_231_; size_t v___x_232_; size_t v___x_233_; lean_object* v_bkt_234_; uint8_t v___x_235_; 
v___x_218_ = lean_array_get_size(v_buckets_214_);
v___x_219_ = lean_ptr_addr(v_a_211_);
v___x_220_ = ((size_t)3ULL);
v___x_221_ = lean_usize_shift_right(v___x_219_, v___x_220_);
v___x_222_ = lean_usize_to_uint64(v___x_221_);
v___x_223_ = 32ULL;
v___x_224_ = lean_uint64_shift_right(v___x_222_, v___x_223_);
v_fold_225_ = lean_uint64_xor(v___x_222_, v___x_224_);
v___x_226_ = 16ULL;
v___x_227_ = lean_uint64_shift_right(v_fold_225_, v___x_226_);
v___x_228_ = lean_uint64_xor(v_fold_225_, v___x_227_);
v___x_229_ = lean_uint64_to_usize(v___x_228_);
v___x_230_ = lean_usize_of_nat(v___x_218_);
v___x_231_ = ((size_t)1ULL);
v___x_232_ = lean_usize_sub(v___x_230_, v___x_231_);
v___x_233_ = lean_usize_land(v___x_229_, v___x_232_);
v_bkt_234_ = lean_array_uget_borrowed(v_buckets_214_, v___x_233_);
v___x_235_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___redArg(v_a_211_, v_bkt_234_);
if (v___x_235_ == 0)
{
lean_object* v___x_236_; lean_object* v_size_x27_237_; lean_object* v___x_238_; lean_object* v_buckets_x27_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v___x_236_ = lean_unsigned_to_nat(1u);
v_size_x27_237_ = lean_nat_add(v_size_213_, v___x_236_);
lean_dec(v_size_213_);
lean_inc(v_bkt_234_);
v___x_238_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_238_, 0, v_a_211_);
lean_ctor_set(v___x_238_, 1, v_b_212_);
lean_ctor_set(v___x_238_, 2, v_bkt_234_);
v_buckets_x27_239_ = lean_array_uset(v_buckets_214_, v___x_233_, v___x_238_);
v___x_240_ = lean_unsigned_to_nat(4u);
v___x_241_ = lean_nat_mul(v_size_x27_237_, v___x_240_);
v___x_242_ = lean_unsigned_to_nat(3u);
v___x_243_ = lean_nat_div(v___x_241_, v___x_242_);
lean_dec(v___x_241_);
v___x_244_ = lean_array_get_size(v_buckets_x27_239_);
v___x_245_ = lean_nat_dec_le(v___x_243_, v___x_244_);
lean_dec(v___x_243_);
if (v___x_245_ == 0)
{
lean_object* v_val_246_; lean_object* v___x_248_; 
v_val_246_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1___redArg(v_buckets_x27_239_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 1, v_val_246_);
lean_ctor_set(v___x_216_, 0, v_size_x27_237_);
v___x_248_ = v___x_216_;
goto v_reusejp_247_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_size_x27_237_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_val_246_);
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
lean_object* v___x_251_; 
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 1, v_buckets_x27_239_);
lean_ctor_set(v___x_216_, 0, v_size_x27_237_);
v___x_251_ = v___x_216_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_size_x27_237_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_buckets_x27_239_);
v___x_251_ = v_reuseFailAlloc_252_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
return v___x_251_;
}
}
}
else
{
lean_object* v___x_253_; lean_object* v_buckets_x27_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_258_; 
lean_inc(v_bkt_234_);
v___x_253_ = lean_box(0);
v_buckets_x27_254_ = lean_array_uset(v_buckets_214_, v___x_233_, v___x_253_);
v___x_255_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__2___redArg(v_a_211_, v_b_212_, v_bkt_234_);
v___x_256_ = lean_array_uset(v_buckets_x27_254_, v___x_233_, v___x_255_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 1, v___x_256_);
v___x_258_ = v___x_216_;
goto v_reusejp_257_;
}
else
{
lean_object* v_reuseFailAlloc_259_; 
v_reuseFailAlloc_259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_259_, 0, v_size_213_);
lean_ctor_set(v_reuseFailAlloc_259_, 1, v___x_256_);
v___x_258_ = v_reuseFailAlloc_259_;
goto v_reusejp_257_;
}
v_reusejp_257_:
{
return v___x_258_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce(uint8_t v_mode_261_, lean_object* v_e_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
lean_object* v_r_270_; lean_object* v___y_271_; uint8_t v___x_276_; 
v___x_276_ = l_Lean_Expr_hasLooseBVars(v_e_262_);
if (v___x_276_ == 0)
{
if (v_mode_261_ == 2)
{
uint8_t v_tag_277_; 
v_tag_277_ = 0;
struct lean_results_1 _res = {v_e_262_, v_tag_277_};
return _res;
}
else
{
lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_278_ = lean_st_ref_get(v_a_263_);
v___x_279_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___redArg(v___x_278_, v_e_262_);
lean_dec(v___x_278_);
if (lean_obj_tag(v___x_279_) == 1)
{
lean_object* v_val_280_; uint8_t v_tag_281_; 
lean_dec_ref(v_e_262_);
v_val_280_ = lean_ctor_get(v___x_279_, 0);
lean_inc(v_val_280_);
lean_dec_ref_known(v___x_279_, 1);
v_tag_281_ = 0;
struct lean_results_1 _res = {v_val_280_, v_tag_281_};
return _res;
}
else
{
lean_dec(v___x_279_);
if (v_mode_261_ == 1)
{
lean_object* v___x_282_; lean_object* v_config_283_; uint8_t v_trackZetaDelta_284_; lean_object* v_zetaDeltaSet_285_; lean_object* v_lctx_286_; lean_object* v_localInstances_287_; lean_object* v_defEqCtx_x3f_288_; lean_object* v_synthPendingDepth_289_; lean_object* v_customCanUnfoldPredicate_x3f_290_; uint8_t v_univApprox_291_; uint8_t v_inTypeClassResolution_292_; uint8_t v_cacheInferType_293_; uint64_t v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___y_297_; uint8_t v___y_298_; 
v___x_282_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config;
v_config_283_ = lean_ctor_get(v___x_282_, 0);
v_trackZetaDelta_284_ = lean_ctor_get_uint8(v_a_264_, sizeof(void*)*7);
v_zetaDeltaSet_285_ = lean_ctor_get(v_a_264_, 1);
v_lctx_286_ = lean_ctor_get(v_a_264_, 2);
v_localInstances_287_ = lean_ctor_get(v_a_264_, 3);
v_defEqCtx_x3f_288_ = lean_ctor_get(v_a_264_, 4);
v_synthPendingDepth_289_ = lean_ctor_get(v_a_264_, 5);
v_customCanUnfoldPredicate_x3f_290_ = lean_ctor_get(v_a_264_, 6);
v_univApprox_291_ = lean_ctor_get_uint8(v_a_264_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_292_ = lean_ctor_get_uint8(v_a_264_, sizeof(void*)*7 + 2);
v_cacheInferType_293_ = lean_ctor_get_uint8(v_a_264_, sizeof(void*)*7 + 3);
v___x_294_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v_config_283_);
lean_inc_ref(v_config_283_);
v___x_295_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_295_, 0, v_config_283_);
lean_ctor_set_uint64(v___x_295_, sizeof(void*)*1, v___x_294_);
lean_inc(v_customCanUnfoldPredicate_x3f_290_);
lean_inc(v_synthPendingDepth_289_);
lean_inc(v_defEqCtx_x3f_288_);
lean_inc_ref(v_localInstances_287_);
lean_inc_ref(v_lctx_286_);
lean_inc(v_zetaDeltaSet_285_);
v___x_296_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_296_, 0, v___x_295_);
lean_ctor_set(v___x_296_, 1, v_zetaDeltaSet_285_);
lean_ctor_set(v___x_296_, 2, v_lctx_286_);
lean_ctor_set(v___x_296_, 3, v_localInstances_287_);
lean_ctor_set(v___x_296_, 4, v_defEqCtx_x3f_288_);
lean_ctor_set(v___x_296_, 5, v_synthPendingDepth_289_);
lean_ctor_set(v___x_296_, 6, v_customCanUnfoldPredicate_x3f_290_);
lean_ctor_set_uint8(v___x_296_, sizeof(void*)*7, v_trackZetaDelta_284_);
lean_ctor_set_uint8(v___x_296_, sizeof(void*)*7 + 1, v_univApprox_291_);
lean_ctor_set_uint8(v___x_296_, sizeof(void*)*7 + 2, v_inTypeClassResolution_292_);
lean_ctor_set_uint8(v___x_296_, sizeof(void*)*7 + 3, v_cacheInferType_293_);
lean_inc_ref(v_e_262_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_reduce(v_e_262_, v___x_296_, v_a_265_, v_a_266_, v_a_267_);
v___y_297_ = _res.v0;
v___y_298_ = _res.v1;
}
lean_dec_ref_known(v___x_296_, 7);
if (v___y_298_ == 0)
{
v_r_270_ = v___y_297_;
v___y_271_ = v_a_263_;
goto v___jp_269_;
}
else
{
lean_dec_ref(v_e_262_);
struct lean_results_1 _res = {v___y_297_, v___y_298_};
return _res;
}
}
else
{
lean_object* v___y_299_; uint8_t v___y_300_; 
lean_inc_ref(v_e_262_);
{
struct lean_results_1 _res = l_Lean_Meta_DiscrTree_reduce(v_e_262_, v_a_264_, v_a_265_, v_a_266_, v_a_267_);
v___y_299_ = _res.v0;
v___y_300_ = _res.v1;
}
if (v___y_300_ == 0)
{
v_r_270_ = v___y_299_;
v___y_271_ = v_a_263_;
goto v___jp_269_;
}
else
{
lean_dec_ref(v_e_262_);
struct lean_results_1 _res = {v___y_299_, v___y_300_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_301_; 
v_tag_301_ = 0;
struct lean_results_1 _res = {v_e_262_, v_tag_301_};
return _res;
}
v___jp_269_:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v_tag_275_; 
v___x_272_ = lean_st_ref_take(v___y_271_);
lean_inc_ref(v_r_270_);
v___x_273_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0___redArg(v___x_272_, v_e_262_, v_r_270_);
v___x_274_ = lean_st_ref_put(v___y_271_, v___x_273_);
v_tag_275_ = 0;
struct lean_results_1 _res = {v_r_270_, v_tag_275_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce___boxed(lean_object* v_mode_302_, lean_object* v_e_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
uint8_t v_mode_boxed_310_; lean_object* v_res_311_; 
v_mode_boxed_310_ = lean_unbox(v_mode_302_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce(v_mode_boxed_310_, v_e_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
v_res_311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_311_, 0, _res.v0);
}
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
lean_dec(v_a_306_);
lean_dec_ref(v_a_305_);
lean_dec(v_a_304_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0(lean_object* v_00_u03b2_312_, lean_object* v_m_313_, lean_object* v_a_314_, lean_object* v_b_315_){
_start:
{
lean_object* v___x_316_; 
v___x_316_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0___redArg(v_m_313_, v_a_314_, v_b_315_);
return v___x_316_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1(lean_object* v_00_u03b2_317_, lean_object* v_m_318_, lean_object* v_a_319_){
_start:
{
lean_object* v___x_320_; 
v___x_320_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___redArg(v_m_318_, v_a_319_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___boxed(lean_object* v_00_u03b2_321_, lean_object* v_m_322_, lean_object* v_a_323_){
_start:
{
lean_object* v_res_324_; 
v_res_324_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1(v_00_u03b2_321_, v_m_322_, v_a_323_);
lean_dec_ref(v_a_323_);
lean_dec_ref(v_m_322_);
return v_res_324_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0(lean_object* v_00_u03b2_325_, lean_object* v_a_326_, lean_object* v_x_327_){
_start:
{
uint8_t v___x_328_; 
v___x_328_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___redArg(v_a_326_, v_x_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___boxed(lean_object* v_00_u03b2_329_, lean_object* v_a_330_, lean_object* v_x_331_){
_start:
{
uint8_t v_res_332_; lean_object* v_r_333_; 
v_res_332_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0(v_00_u03b2_329_, v_a_330_, v_x_331_);
lean_dec(v_x_331_);
lean_dec_ref(v_a_330_);
v_r_333_ = lean_box(v_res_332_);
return v_r_333_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1(lean_object* v_00_u03b2_334_, lean_object* v_data_335_){
_start:
{
lean_object* v___x_336_; 
v___x_336_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1___redArg(v_data_335_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__2(lean_object* v_00_u03b2_337_, lean_object* v_a_338_, lean_object* v_b_339_, lean_object* v_x_340_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__2___redArg(v_a_338_, v_b_339_, v_x_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4(lean_object* v_00_u03b2_342_, lean_object* v_a_343_, lean_object* v_x_344_){
_start:
{
lean_object* v___x_345_; 
v___x_345_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___redArg(v_a_343_, v_x_344_);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___boxed(lean_object* v_00_u03b2_346_, lean_object* v_a_347_, lean_object* v_x_348_){
_start:
{
lean_object* v_res_349_; 
v_res_349_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4(v_00_u03b2_346_, v_a_347_, v_x_348_);
lean_dec(v_x_348_);
lean_dec_ref(v_a_347_);
return v_res_349_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_350_, lean_object* v_i_351_, lean_object* v_source_352_, lean_object* v_target_353_){
_start:
{
lean_object* v___x_354_; 
v___x_354_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2___redArg(v_i_351_, v_source_352_, v_target_353_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_355_, lean_object* v_x_356_, lean_object* v_x_357_){
_start:
{
lean_object* v___x_358_; 
v___x_358_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2_spec__4___redArg(v_x_356_, v_x_357_);
return v___x_358_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo(lean_object* v_f_361_, lean_object* v_numArgs_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
uint8_t v___x_368_; 
v___x_368_ = l_Lean_Expr_hasLooseBVars(v_f_361_);
if (v___x_368_ == 0)
{
lean_object* v___y_369_; uint8_t v___y_370_; 
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_361_, v_numArgs_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_);
v___y_369_ = _res.v0;
v___y_370_ = _res.v1;
}
if (v___y_370_ == 0)
{
lean_object* v_paramInfo_371_; uint8_t v_tag_372_; 
v_paramInfo_371_ = lean_ctor_get(v___y_369_, 0);
lean_inc_ref(v_paramInfo_371_);
lean_dec(v___y_369_);
v_tag_372_ = 0;
struct lean_results_1 _res = {v_paramInfo_371_, v_tag_372_};
return _res;
}
else
{
uint8_t v_tag_373_; 
v_tag_373_ = 1;
struct lean_results_1 _res = {v___y_369_, v_tag_373_};
return _res;
}
}
else
{
lean_object* v___x_374_; uint8_t v_tag_375_; 
lean_dec(v_numArgs_362_);
lean_dec_ref(v_f_361_);
v___x_374_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo___closed__0));
v_tag_375_ = 0;
struct lean_results_1 _res = {v___x_374_, v_tag_375_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo___boxed(lean_object* v_f_376_, lean_object* v_numArgs_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo(v_f_376_, v_numArgs_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
v_res_383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_383_, 0, _res.v0);
}
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
return v_res_383_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__0(void){
_start:
{
lean_object* v___x_384_; 
v___x_384_ = l_instMonadEIO___redArg();
return v___x_384_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3(lean_object* v_msg_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v_toApplicative_398_; lean_object* v___x_400_; uint8_t v_isShared_401_; uint8_t v_isSharedCheck_461_; 
v___x_396_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__0, &l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__0);
v___x_397_ = l_StateRefT_x27_instMonad___redArg(v___x_396_);
v_toApplicative_398_ = lean_ctor_get(v___x_397_, 0);
v_isSharedCheck_461_ = !lean_is_exclusive(v___x_397_);
if (v_isSharedCheck_461_ == 0)
{
lean_object* v_unused_462_; 
v_unused_462_ = lean_ctor_get(v___x_397_, 1);
lean_dec(v_unused_462_);
v___x_400_ = v___x_397_;
v_isShared_401_ = v_isSharedCheck_461_;
goto v_resetjp_399_;
}
else
{
lean_inc(v_toApplicative_398_);
lean_dec(v___x_397_);
v___x_400_ = lean_box(0);
v_isShared_401_ = v_isSharedCheck_461_;
goto v_resetjp_399_;
}
v_resetjp_399_:
{
lean_object* v_toFunctor_402_; lean_object* v_toSeq_403_; lean_object* v_toSeqLeft_404_; lean_object* v_toSeqRight_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_459_; 
v_toFunctor_402_ = lean_ctor_get(v_toApplicative_398_, 0);
v_toSeq_403_ = lean_ctor_get(v_toApplicative_398_, 2);
v_toSeqLeft_404_ = lean_ctor_get(v_toApplicative_398_, 3);
v_toSeqRight_405_ = lean_ctor_get(v_toApplicative_398_, 4);
v_isSharedCheck_459_ = !lean_is_exclusive(v_toApplicative_398_);
if (v_isSharedCheck_459_ == 0)
{
lean_object* v_unused_460_; 
v_unused_460_ = lean_ctor_get(v_toApplicative_398_, 1);
lean_dec(v_unused_460_);
v___x_407_ = v_toApplicative_398_;
v_isShared_408_ = v_isSharedCheck_459_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_toSeqRight_405_);
lean_inc(v_toSeqLeft_404_);
lean_inc(v_toSeq_403_);
lean_inc(v_toFunctor_402_);
lean_dec(v_toApplicative_398_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_459_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v___f_409_; lean_object* v___f_410_; lean_object* v___f_411_; lean_object* v___f_412_; lean_object* v___x_413_; lean_object* v___f_414_; lean_object* v___f_415_; lean_object* v___f_416_; lean_object* v___x_418_; 
v___f_409_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__1));
v___f_410_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__2));
lean_inc_ref(v_toFunctor_402_);
v___f_411_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_411_, 0, v_toFunctor_402_);
v___f_412_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_412_, 0, v_toFunctor_402_);
v___x_413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_413_, 0, v___f_411_);
lean_ctor_set(v___x_413_, 1, v___f_412_);
v___f_414_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_414_, 0, v_toSeqRight_405_);
v___f_415_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_415_, 0, v_toSeqLeft_404_);
v___f_416_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_416_, 0, v_toSeq_403_);
if (v_isShared_408_ == 0)
{
lean_ctor_set(v___x_407_, 4, v___f_414_);
lean_ctor_set(v___x_407_, 3, v___f_415_);
lean_ctor_set(v___x_407_, 2, v___f_416_);
lean_ctor_set(v___x_407_, 1, v___f_409_);
lean_ctor_set(v___x_407_, 0, v___x_413_);
v___x_418_ = v___x_407_;
goto v_reusejp_417_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v___x_413_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v___f_409_);
lean_ctor_set(v_reuseFailAlloc_458_, 2, v___f_416_);
lean_ctor_set(v_reuseFailAlloc_458_, 3, v___f_415_);
lean_ctor_set(v_reuseFailAlloc_458_, 4, v___f_414_);
v___x_418_ = v_reuseFailAlloc_458_;
goto v_reusejp_417_;
}
v_reusejp_417_:
{
lean_object* v___x_420_; 
if (v_isShared_401_ == 0)
{
lean_ctor_set(v___x_400_, 1, v___f_410_);
lean_ctor_set(v___x_400_, 0, v___x_418_);
v___x_420_ = v___x_400_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v___x_418_);
lean_ctor_set(v_reuseFailAlloc_457_, 1, v___f_410_);
v___x_420_ = v_reuseFailAlloc_457_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
lean_object* v___x_421_; lean_object* v_toApplicative_422_; lean_object* v___x_424_; uint8_t v_isShared_425_; uint8_t v_isSharedCheck_455_; 
v___x_421_ = l_StateRefT_x27_instMonad___redArg(v___x_420_);
v_toApplicative_422_ = lean_ctor_get(v___x_421_, 0);
v_isSharedCheck_455_ = !lean_is_exclusive(v___x_421_);
if (v_isSharedCheck_455_ == 0)
{
lean_object* v_unused_456_; 
v_unused_456_ = lean_ctor_get(v___x_421_, 1);
lean_dec(v_unused_456_);
v___x_424_ = v___x_421_;
v_isShared_425_ = v_isSharedCheck_455_;
goto v_resetjp_423_;
}
else
{
lean_inc(v_toApplicative_422_);
lean_dec(v___x_421_);
v___x_424_ = lean_box(0);
v_isShared_425_ = v_isSharedCheck_455_;
goto v_resetjp_423_;
}
v_resetjp_423_:
{
lean_object* v_toFunctor_426_; lean_object* v_toSeq_427_; lean_object* v_toSeqLeft_428_; lean_object* v_toSeqRight_429_; lean_object* v___x_431_; uint8_t v_isShared_432_; uint8_t v_isSharedCheck_453_; 
v_toFunctor_426_ = lean_ctor_get(v_toApplicative_422_, 0);
v_toSeq_427_ = lean_ctor_get(v_toApplicative_422_, 2);
v_toSeqLeft_428_ = lean_ctor_get(v_toApplicative_422_, 3);
v_toSeqRight_429_ = lean_ctor_get(v_toApplicative_422_, 4);
v_isSharedCheck_453_ = !lean_is_exclusive(v_toApplicative_422_);
if (v_isSharedCheck_453_ == 0)
{
lean_object* v_unused_454_; 
v_unused_454_ = lean_ctor_get(v_toApplicative_422_, 1);
lean_dec(v_unused_454_);
v___x_431_ = v_toApplicative_422_;
v_isShared_432_ = v_isSharedCheck_453_;
goto v_resetjp_430_;
}
else
{
lean_inc(v_toSeqRight_429_);
lean_inc(v_toSeqLeft_428_);
lean_inc(v_toSeq_427_);
lean_inc(v_toFunctor_426_);
lean_dec(v_toApplicative_422_);
v___x_431_ = lean_box(0);
v_isShared_432_ = v_isSharedCheck_453_;
goto v_resetjp_430_;
}
v_resetjp_430_:
{
lean_object* v___f_433_; lean_object* v___f_434_; lean_object* v___f_435_; lean_object* v___f_436_; lean_object* v___x_437_; lean_object* v___f_438_; lean_object* v___f_439_; lean_object* v___f_440_; lean_object* v___x_442_; 
v___f_433_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__3));
v___f_434_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__4));
lean_inc_ref(v_toFunctor_426_);
v___f_435_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_435_, 0, v_toFunctor_426_);
v___f_436_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_436_, 0, v_toFunctor_426_);
v___x_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_437_, 0, v___f_435_);
lean_ctor_set(v___x_437_, 1, v___f_436_);
v___f_438_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_438_, 0, v_toSeqRight_429_);
v___f_439_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_439_, 0, v_toSeqLeft_428_);
v___f_440_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_440_, 0, v_toSeq_427_);
if (v_isShared_432_ == 0)
{
lean_ctor_set(v___x_431_, 4, v___f_438_);
lean_ctor_set(v___x_431_, 3, v___f_439_);
lean_ctor_set(v___x_431_, 2, v___f_440_);
lean_ctor_set(v___x_431_, 1, v___f_433_);
lean_ctor_set(v___x_431_, 0, v___x_437_);
v___x_442_ = v___x_431_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_452_; 
v_reuseFailAlloc_452_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_452_, 0, v___x_437_);
lean_ctor_set(v_reuseFailAlloc_452_, 1, v___f_433_);
lean_ctor_set(v_reuseFailAlloc_452_, 2, v___f_440_);
lean_ctor_set(v_reuseFailAlloc_452_, 3, v___f_439_);
lean_ctor_set(v_reuseFailAlloc_452_, 4, v___f_438_);
v___x_442_ = v_reuseFailAlloc_452_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
lean_object* v___x_444_; 
if (v_isShared_425_ == 0)
{
lean_ctor_set(v___x_424_, 1, v___f_434_);
lean_ctor_set(v___x_424_, 0, v___x_442_);
v___x_444_ = v___x_424_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_451_; 
v_reuseFailAlloc_451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_451_, 0, v___x_442_);
lean_ctor_set(v_reuseFailAlloc_451_, 1, v___f_434_);
v___x_444_ = v_reuseFailAlloc_451_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
lean_object* v___x_445_; uint8_t v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_14461__overap_449_; lean_object* v___x_450_; 
v___x_445_ = l_StateRefT_x27_instMonad___redArg(v___x_444_);
v___x_446_ = 0;
v___x_447_ = lean_box(v___x_446_);
v___x_448_ = l_instInhabitedOfMonad___redArg(v___x_445_, v___x_447_);
v___x_14461__overap_449_ = lean_panic_fn_borrowed(v___x_448_, v_msg_389_);
lean_dec(v___x_448_);
lean_inc(v___y_394_);
lean_inc_ref(v___y_393_);
lean_inc(v___y_392_);
lean_inc_ref(v___y_391_);
lean_inc(v___y_390_);
v___x_450_ = lean_apply_6(v___x_14461__overap_449_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_450_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_450_);
lean_dec_ref(v___x_450_);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___boxed(lean_object* v_msg_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_){
_start:
{
lean_object* v_res_470_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3(v_msg_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_);
v_res_470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_470_, 0, _res.v0);
}
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
lean_dec(v___y_466_);
lean_dec_ref(v___y_465_);
lean_dec(v___y_464_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__2(lean_object* v_msg_471_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = l_Lean_instInhabitedLocalDecl_default;
v___x_473_ = lean_panic_fn_borrowed(v___x_472_, v_msg_471_);
return v___x_473_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair(uint8_t v_mode_475_, lean_object* v_a_u2081_476_, lean_object* v_a_u2082_477_, lean_object* v_b_u2081_478_, lean_object* v_b_u2082_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_){
_start:
{
lean_object* v___y_486_; uint8_t v___y_487_; 
lean_inc_ref(v_b_u2081_478_);
lean_inc_ref(v_a_u2081_476_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_475_, v_a_u2081_476_, v_b_u2081_478_, v_a_480_, v_a_481_, v_a_482_, v_a_483_, v_a_484_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
if (v___y_487_ == 0)
{
uint8_t v___x_488_; 
v___x_488_ = lean_unbox(v___y_486_);
if (v___x_488_ == 0)
{
lean_object* v___y_489_; uint8_t v___y_490_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_475_, v_b_u2081_478_, v_a_u2081_476_, v_a_480_, v_a_481_, v_a_482_, v_a_483_, v_a_484_);
v___y_489_ = _res.v0;
v___y_490_ = _res.v1;
}
if (v___y_490_ == 0)
{
uint8_t v___x_491_; 
v___x_491_ = lean_unbox(v___y_489_);
lean_dec(v___y_489_);
if (v___x_491_ == 0)
{
lean_dec(v___y_486_);
return l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_475_, v_a_u2082_477_, v_b_u2082_479_, v_a_480_, v_a_481_, v_a_482_, v_a_483_, v_a_484_);
}
else
{
uint8_t v_tag_494_; 
lean_dec_ref(v_b_u2082_479_);
lean_dec_ref(v_a_u2082_477_);
v_tag_494_ = 0;
struct lean_results_1 _res = {v___y_486_, v_tag_494_};
return _res;
}
}
else
{
lean_dec(v___y_486_);
lean_dec_ref(v_b_u2082_479_);
lean_dec_ref(v_a_u2082_477_);
struct lean_results_1 _res = {v___y_489_, v___y_490_};
return _res;
}
}
else
{
lean_dec_ref(v_b_u2082_479_);
lean_dec_ref(v_b_u2081_478_);
lean_dec_ref(v_a_u2082_477_);
lean_dec_ref(v_a_u2081_476_);
struct lean_results_1 _res = {v___y_486_, v___y_487_};
return _res;
}
}
else
{
lean_dec_ref(v_b_u2082_479_);
lean_dec_ref(v_b_u2081_478_);
lean_dec_ref(v_a_u2082_477_);
lean_dec_ref(v_a_u2081_476_);
struct lean_results_1 _res = {v___y_486_, v___y_487_};
return _res;
}
}
}
static lean_object* _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3(void){
_start:
{
lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_498_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__2));
v___x_499_ = lean_unsigned_to_nat(14u);
v___x_500_ = lean_unsigned_to_nat(22u);
v___x_501_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__1));
v___x_502_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__0));
v___x_503_ = l_mkPanicMessageWithDecl(v___x_502_, v___x_501_, v___x_500_, v___x_499_, v___x_498_);
return v___x_503_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg(lean_object* v_upperBound_507_, lean_object* v_a_508_, lean_object* v___y_509_, lean_object* v___y_510_, uint8_t v_mode_511_, lean_object* v_a_512_, lean_object* v_b_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_){
_start:
{
lean_object* v_a_521_; uint8_t v___x_526_; 
v___x_526_ = lean_nat_dec_lt(v_a_512_, v_upperBound_507_);
if (v___x_526_ == 0)
{
uint8_t v_tag_527_; 
lean_dec(v_a_512_);
v_tag_527_ = 0;
struct lean_results_1 _res = {v_b_513_, v_tag_527_};
return _res;
}
else
{
lean_object* v___x_528_; lean_object* v___x_529_; uint8_t v_isInstance_530_; lean_object* v___x_531_; lean_object* v___x_532_; 
lean_dec_ref(v_b_513_);
v___x_528_ = l_Lean_Meta_instInhabitedParamInfo_default;
v___x_529_ = lean_array_get_borrowed(v___x_528_, v_a_508_, v_a_512_);
v_isInstance_530_ = lean_ctor_get_uint8(v___x_529_, sizeof(void*)*1 + 4);
v___x_531_ = lean_box(0);
v___x_532_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
if (v_isInstance_530_ == 0)
{
lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___y_536_; uint8_t v___y_537_; 
v___x_533_ = l_Lean_instInhabitedExpr;
v___x_534_ = lean_array_get_borrowed(v___x_533_, v___y_509_, v_a_512_);
v___x_535_ = lean_array_get_borrowed(v___x_533_, v___y_510_, v_a_512_);
lean_inc(v___x_535_);
lean_inc(v___x_534_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_511_, v___x_534_, v___x_535_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
v___y_536_ = _res.v0;
v___y_537_ = _res.v1;
}
if (v___y_537_ == 0)
{
uint8_t v___x_538_; 
v___x_538_ = lean_unbox(v___y_536_);
if (v___x_538_ == 0)
{
lean_object* v___y_539_; uint8_t v___y_540_; 
lean_inc(v___x_534_);
lean_inc(v___x_535_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_511_, v___x_535_, v___x_534_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
v___y_539_ = _res.v0;
v___y_540_ = _res.v1;
}
if (v___y_540_ == 0)
{
uint8_t v___x_541_; 
v___x_541_ = lean_unbox(v___y_539_);
lean_dec(v___y_539_);
if (v___x_541_ == 0)
{
lean_dec(v___y_536_);
v_a_521_ = v___x_532_;
goto v___jp_520_;
}
else
{
lean_object* v___x_542_; lean_object* v___x_543_; uint8_t v_tag_544_; 
lean_dec(v_a_512_);
v___x_542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_542_, 0, v___y_536_);
v___x_543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_543_, 0, v___x_542_);
lean_ctor_set(v___x_543_, 1, v___x_531_);
v_tag_544_ = 0;
struct lean_results_1 _res = {v___x_543_, v_tag_544_};
return _res;
}
}
else
{
uint8_t v_tag_545_; 
lean_dec(v___y_536_);
lean_dec(v_a_512_);
v_tag_545_ = 1;
struct lean_results_1 _res = {v___y_539_, v_tag_545_};
return _res;
}
}
else
{
lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; uint8_t v_tag_549_; 
lean_dec(v___y_536_);
lean_dec(v_a_512_);
v___x_546_ = lean_box(v___x_526_);
v___x_547_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_547_, 0, v___x_546_);
v___x_548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
lean_ctor_set(v___x_548_, 1, v___x_531_);
v_tag_549_ = 0;
struct lean_results_1 _res = {v___x_548_, v_tag_549_};
return _res;
}
}
else
{
uint8_t v_tag_550_; 
lean_dec(v_a_512_);
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_536_, v_tag_550_};
return _res;
}
}
else
{
v_a_521_ = v___x_532_;
goto v___jp_520_;
}
}
v___jp_520_:
{
lean_object* v___x_522_; lean_object* v___x_523_; 
v___x_522_ = lean_unsigned_to_nat(1u);
v___x_523_ = lean_nat_add(v_a_512_, v___x_522_);
lean_dec(v_a_512_);
lean_inc_ref(v_a_521_);
v_a_512_ = v___x_523_;
v_b_513_ = v_a_521_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg(lean_object* v_upperBound_551_, lean_object* v___y_552_, lean_object* v___y_553_, uint8_t v_mode_554_, lean_object* v_a_555_, lean_object* v_b_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
uint8_t v___x_563_; 
v___x_563_ = lean_nat_dec_lt(v_a_555_, v_upperBound_551_);
if (v___x_563_ == 0)
{
uint8_t v_tag_564_; 
lean_dec(v_a_555_);
v_tag_564_ = 0;
struct lean_results_1 _res = {v_b_556_, v_tag_564_};
return _res;
}
else
{
lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___y_570_; uint8_t v___y_571_; 
lean_dec_ref(v_b_556_);
v___x_565_ = l_Lean_instInhabitedExpr;
v___x_566_ = lean_box(0);
v___x_567_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
v___x_568_ = lean_array_get_borrowed(v___x_565_, v___y_552_, v_a_555_);
v___x_569_ = lean_array_get_borrowed(v___x_565_, v___y_553_, v_a_555_);
lean_inc(v___x_569_);
lean_inc(v___x_568_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_554_, v___x_568_, v___x_569_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_);
v___y_570_ = _res.v0;
v___y_571_ = _res.v1;
}
if (v___y_571_ == 0)
{
uint8_t v___x_572_; 
v___x_572_ = lean_unbox(v___y_570_);
if (v___x_572_ == 0)
{
lean_object* v___y_573_; uint8_t v___y_574_; 
lean_inc(v___x_568_);
lean_inc(v___x_569_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_554_, v___x_569_, v___x_568_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_);
v___y_573_ = _res.v0;
v___y_574_ = _res.v1;
}
if (v___y_574_ == 0)
{
uint8_t v___x_575_; 
v___x_575_ = lean_unbox(v___y_573_);
lean_dec(v___y_573_);
if (v___x_575_ == 0)
{
lean_object* v___x_576_; lean_object* v___x_577_; 
lean_dec(v___y_570_);
v___x_576_ = lean_unsigned_to_nat(1u);
v___x_577_ = lean_nat_add(v_a_555_, v___x_576_);
lean_dec(v_a_555_);
v_a_555_ = v___x_577_;
v_b_556_ = v___x_567_;
goto _start;
}
else
{
lean_object* v___x_580_; lean_object* v___x_581_; uint8_t v_tag_582_; 
lean_dec(v_a_555_);
v___x_580_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_580_, 0, v___y_570_);
v___x_581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_581_, 0, v___x_580_);
lean_ctor_set(v___x_581_, 1, v___x_566_);
v_tag_582_ = 0;
struct lean_results_1 _res = {v___x_581_, v_tag_582_};
return _res;
}
}
else
{
uint8_t v_tag_583_; 
lean_dec(v___y_570_);
lean_dec(v_a_555_);
v_tag_583_ = 1;
struct lean_results_1 _res = {v___y_573_, v_tag_583_};
return _res;
}
}
else
{
lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; uint8_t v_tag_587_; 
lean_dec(v___y_570_);
lean_dec(v_a_555_);
v___x_584_ = lean_box(v___x_563_);
v___x_585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_585_, 0, v___x_584_);
v___x_586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_586_, 0, v___x_585_);
lean_ctor_set(v___x_586_, 1, v___x_566_);
v_tag_587_ = 0;
struct lean_results_1 _res = {v___x_586_, v_tag_587_};
return _res;
}
}
else
{
uint8_t v_tag_588_; 
lean_dec(v_a_555_);
v_tag_588_ = 1;
struct lean_results_1 _res = {v___y_570_, v_tag_588_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp(uint8_t v_mode_591_, lean_object* v_a_592_, lean_object* v_b_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_, lean_object* v_a_597_, lean_object* v_a_598_){
_start:
{
lean_object* v_aFn_600_; lean_object* v_bFn_601_; lean_object* v___y_602_; uint8_t v___y_603_; 
v_aFn_600_ = l_Lean_Expr_getAppFn(v_a_592_);
v_bFn_601_ = l_Lean_Expr_getAppFn(v_b_593_);
lean_inc_ref(v_bFn_601_);
lean_inc_ref(v_aFn_600_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_591_, v_aFn_600_, v_bFn_601_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
v___y_602_ = _res.v0;
v___y_603_ = _res.v1;
}
if (v___y_603_ == 0)
{
uint8_t v___x_604_; uint8_t v___x_605_; 
v___x_604_ = 1;
v___x_605_ = lean_unbox(v___y_602_);
if (v___x_605_ == 0)
{
lean_object* v___y_606_; uint8_t v___y_607_; 
lean_inc_ref(v_aFn_600_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_591_, v_bFn_601_, v_aFn_600_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
v___y_606_ = _res.v0;
v___y_607_ = _res.v1;
}
if (v___y_607_ == 0)
{
lean_object* v___y_609_; lean_object* v___y_610_; lean_object* v___y_640_; uint8_t v___x_645_; 
v___x_645_ = lean_unbox(v___y_606_);
lean_dec(v___y_606_);
if (v___x_645_ == 0)
{
uint8_t v___x_646_; 
lean_dec(v___y_602_);
v___x_646_ = l_Lean_Expr_isApp(v_a_592_);
if (v___x_646_ == 0)
{
lean_object* v___x_647_; 
v___x_647_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0));
v___y_640_ = v___x_647_;
goto v___jp_639_;
}
else
{
lean_object* v___x_648_; lean_object* v___x_649_; 
v___x_648_ = l_Lean_Expr_getAppNumArgs(v_a_592_);
v___x_649_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_648_, v_a_592_);
lean_dec(v___x_648_);
v___y_640_ = v___x_649_;
goto v___jp_639_;
}
}
else
{
uint8_t v_tag_650_; 
lean_dec_ref(v_aFn_600_);
v_tag_650_ = 0;
struct lean_results_1 _res = {v___y_602_, v_tag_650_};
return _res;
}
v___jp_608_:
{
lean_object* v___x_611_; lean_object* v___x_612_; uint8_t v___x_613_; 
v___x_611_ = lean_array_get_size(v___y_609_);
v___x_612_ = lean_array_get_size(v___y_610_);
v___x_613_ = lean_nat_dec_lt(v___x_611_, v___x_612_);
if (v___x_613_ == 0)
{
uint8_t v___x_614_; 
v___x_614_ = lean_nat_dec_lt(v___x_612_, v___x_611_);
if (v___x_614_ == 0)
{
lean_object* v___y_615_; uint8_t v___y_616_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo(v_aFn_600_, v___x_611_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
if (v___y_616_ == 0)
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___y_620_; uint8_t v___y_621_; 
v___x_617_ = lean_array_get_size(v___y_615_);
v___x_618_ = lean_unsigned_to_nat(0u);
v___x_619_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg(v___x_617_, v___y_615_, v___y_609_, v___y_610_, v_mode_591_, v___x_618_, v___x_619_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
v___y_620_ = _res.v0;
v___y_621_ = _res.v1;
}
lean_dec(v___y_615_);
if (v___y_621_ == 0)
{
lean_object* v_fst_622_; 
v_fst_622_ = lean_ctor_get(v___y_620_, 0);
lean_inc(v_fst_622_);
lean_dec(v___y_620_);
if (!lean_is_scalar(v_fst_622_))
{
lean_object* v_val_631_; uint8_t v_tag_632_; 
lean_dec_ref(v___y_610_);
lean_dec_ref(v___y_609_);
v_val_631_ = lean_ctor_get(v_fst_622_, 0);
lean_inc(v_val_631_);
lean_dec_ref_known(v_fst_622_, 1);
v_tag_632_ = 0;
struct lean_results_1 _res = {v_val_631_, v_tag_632_};
return _res;
}
else
{
lean_object* v___y_623_; uint8_t v___y_624_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg(v___x_611_, v___y_609_, v___y_610_, v_mode_591_, v___x_617_, v___x_619_, v_a_594_, v_a_595_, v_a_596_, v_a_597_, v_a_598_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
lean_dec_ref(v___y_610_);
lean_dec_ref(v___y_609_);
if (v___y_624_ == 0)
{
lean_object* v_fst_625_; 
v_fst_625_ = lean_ctor_get(v___y_623_, 0);
lean_inc(v_fst_625_);
lean_dec(v___y_623_);
if (!lean_is_scalar(v_fst_625_))
{
lean_object* v_val_628_; uint8_t v_tag_629_; 
v_val_628_ = lean_ctor_get(v_fst_625_, 0);
lean_inc(v_val_628_);
lean_dec_ref_known(v_fst_625_, 1);
v_tag_629_ = 0;
struct lean_results_1 _res = {v_val_628_, v_tag_629_};
return _res;
}
else
{
uint8_t v_tag_626_; lean_object* v___x_627_; 
v_tag_626_ = 0;
v___x_627_ = lean_box(v___x_614_);
struct lean_results_1 _res = {v___x_627_, v_tag_626_};
return _res;
}
}
else
{
uint8_t v_tag_630_; 
v_tag_630_ = 1;
struct lean_results_1 _res = {v___y_623_, v_tag_630_};
return _res;
}
}
}
else
{
uint8_t v_tag_633_; 
lean_dec_ref(v___y_610_);
lean_dec_ref(v___y_609_);
v_tag_633_ = 1;
struct lean_results_1 _res = {v___y_620_, v_tag_633_};
return _res;
}
}
else
{
uint8_t v_tag_634_; 
lean_dec_ref(v___y_610_);
lean_dec_ref(v___y_609_);
v_tag_634_ = 1;
struct lean_results_1 _res = {v___y_615_, v_tag_634_};
return _res;
}
}
else
{
uint8_t v_tag_635_; lean_object* v___x_636_; 
lean_dec_ref(v___y_610_);
lean_dec_ref(v___y_609_);
lean_dec_ref(v_aFn_600_);
v_tag_635_ = 0;
v___x_636_ = lean_box(v___x_613_);
struct lean_results_1 _res = {v___x_636_, v_tag_635_};
return _res;
}
}
else
{
uint8_t v_tag_637_; lean_object* v___x_638_; 
lean_dec_ref(v___y_610_);
lean_dec_ref(v___y_609_);
lean_dec_ref(v_aFn_600_);
v_tag_637_ = 0;
v___x_638_ = lean_box(v___x_604_);
struct lean_results_1 _res = {v___x_638_, v_tag_637_};
return _res;
}
}
v___jp_639_:
{
uint8_t v___x_641_; 
v___x_641_ = l_Lean_Expr_isApp(v_b_593_);
if (v___x_641_ == 0)
{
lean_object* v___x_642_; 
v___x_642_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0));
v___y_609_ = v___y_640_;
v___y_610_ = v___x_642_;
goto v___jp_608_;
}
else
{
lean_object* v___x_643_; lean_object* v___x_644_; 
v___x_643_ = l_Lean_Expr_getAppNumArgs(v_b_593_);
v___x_644_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_643_, v_b_593_);
lean_dec(v___x_643_);
v___y_609_ = v___y_640_;
v___y_610_ = v___x_644_;
goto v___jp_608_;
}
}
}
else
{
lean_dec(v___y_602_);
lean_dec_ref(v_aFn_600_);
struct lean_results_1 _res = {v___y_606_, v___y_607_};
return _res;
}
}
else
{
uint8_t v_tag_651_; lean_object* v___x_652_; 
lean_dec(v___y_602_);
lean_dec_ref(v_bFn_601_);
lean_dec_ref(v_aFn_600_);
v_tag_651_ = 0;
v___x_652_ = lean_box(v___x_604_);
struct lean_results_1 _res = {v___x_652_, v_tag_651_};
return _res;
}
}
else
{
lean_dec_ref(v_bFn_601_);
lean_dec_ref(v_aFn_600_);
struct lean_results_1 _res = {v___y_602_, v___y_603_};
return _res;
}
}
}
static lean_object* _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7(void){
_start:
{
lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v___x_656_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__6));
v___x_657_ = lean_unsigned_to_nat(27u);
v___x_658_ = lean_unsigned_to_nat(161u);
v___x_659_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__5));
v___x_660_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__4));
v___x_661_ = l_mkPanicMessageWithDecl(v___x_660_, v___x_659_, v___x_658_, v___x_657_, v___x_656_);
return v___x_661_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor(uint8_t v_mode_662_, lean_object* v_a_663_, lean_object* v_b_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_){
_start:
{
lean_object* v_d_672_; lean_object* v_e_673_; lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; 
switch(lean_ptr_tag(v_a_663_))
{
case 0:
{
lean_object* v_deBruijnIndex_683_; lean_object* v___x_684_; uint8_t v___x_685_; uint8_t v_tag_686_; lean_object* v___x_687_; 
v_deBruijnIndex_683_ = lean_ctor_get(v_a_663_, 0);
lean_inc(v_deBruijnIndex_683_);
lean_dec_ref_known(v_a_663_, 1);
v___x_684_ = l_Lean_Expr_bvarIdx_x21(v_b_664_);
v___x_685_ = lean_nat_dec_lt(v_deBruijnIndex_683_, v___x_684_);
lean_dec(v___x_684_);
lean_dec(v_deBruijnIndex_683_);
v_tag_686_ = 0;
v___x_687_ = lean_box(v___x_685_);
struct lean_results_1 _res = {v___x_687_, v_tag_686_};
return _res;
}
case 1:
{
lean_object* v_fvarId_688_; lean_object* v___y_689_; uint8_t v___y_690_; 
v_fvarId_688_ = lean_ctor_get(v_a_663_, 0);
lean_inc(v_fvarId_688_);
lean_dec_ref_known(v_a_663_, 1);
{
struct lean_results_1 _res = l_Lean_FVarId_findDecl_x3f___redArg(v_fvarId_688_, v_a_666_);
v___y_689_ = _res.v0;
v___y_690_ = _res.v1;
}
lean_dec(v_fvarId_688_);
if (v___y_690_ == 0)
{
lean_object* v___x_691_; lean_object* v___y_692_; uint8_t v___y_693_; 
v___x_691_ = l_Lean_Expr_fvarId_x21(v_b_664_);
{
struct lean_results_1 _res = l_Lean_FVarId_findDecl_x3f___redArg(v___x_691_, v_a_666_);
v___y_692_ = _res.v0;
v___y_693_ = _res.v1;
}
lean_dec(v___x_691_);
if (v___y_693_ == 0)
{
lean_object* v___y_695_; lean_object* v___y_696_; lean_object* v___y_702_; 
if (!lean_is_scalar(v___y_689_))
{
lean_object* v_val_709_; 
v_val_709_ = lean_ctor_get(v___y_689_, 0);
lean_inc(v_val_709_);
lean_dec_ref_known(v___y_689_, 1);
v___y_702_ = v_val_709_;
goto v___jp_701_;
}
else
{
lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_707_ = lean_obj_once(&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3, &l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3_once, _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3);
v___x_708_ = l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__2(v___x_707_);
v___y_702_ = v___x_708_;
goto v___jp_701_;
}
v___jp_694_:
{
lean_object* v___x_697_; uint8_t v___x_698_; uint8_t v_tag_699_; lean_object* v___x_700_; 
v___x_697_ = l_Lean_LocalDecl_index(v___y_696_);
lean_dec_ref(v___y_696_);
v___x_698_ = lean_nat_dec_lt(v___y_695_, v___x_697_);
lean_dec(v___x_697_);
lean_dec(v___y_695_);
v_tag_699_ = 0;
v___x_700_ = lean_box(v___x_698_);
struct lean_results_1 _res = {v___x_700_, v_tag_699_};
return _res;
}
v___jp_701_:
{
lean_object* v___x_703_; 
v___x_703_ = l_Lean_LocalDecl_index(v___y_702_);
lean_dec_ref(v___y_702_);
if (!lean_is_scalar(v___y_692_))
{
lean_object* v_val_706_; 
v_val_706_ = lean_ctor_get(v___y_692_, 0);
lean_inc(v_val_706_);
lean_dec_ref_known(v___y_692_, 1);
v___y_695_ = v___x_703_;
v___y_696_ = v_val_706_;
goto v___jp_694_;
}
else
{
lean_object* v___x_704_; lean_object* v___x_705_; 
v___x_704_ = lean_obj_once(&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3, &l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3_once, _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3);
v___x_705_ = l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__2(v___x_704_);
v___y_695_ = v___x_703_;
v___y_696_ = v___x_705_;
goto v___jp_694_;
}
}
}
else
{
uint8_t v_tag_710_; 
lean_dec(v___y_689_);
v_tag_710_ = 1;
struct lean_results_1 _res = {v___y_692_, v_tag_710_};
return _res;
}
}
else
{
uint8_t v_tag_711_; 
v_tag_711_ = 1;
struct lean_results_1 _res = {v___y_689_, v_tag_711_};
return _res;
}
}
case 2:
{
lean_object* v_mvarId_712_; lean_object* v___x_713_; uint8_t v___x_714_; uint8_t v_tag_715_; lean_object* v___x_716_; 
v_mvarId_712_ = lean_ctor_get(v_a_663_, 0);
lean_inc(v_mvarId_712_);
lean_dec_ref_known(v_a_663_, 1);
v___x_713_ = l_Lean_Expr_mvarId_x21(v_b_664_);
v___x_714_ = l_Lean_Name_lt(v_mvarId_712_, v___x_713_);
lean_dec(v___x_713_);
lean_dec(v_mvarId_712_);
v_tag_715_ = 0;
v___x_716_ = lean_box(v___x_714_);
struct lean_results_1 _res = {v___x_716_, v_tag_715_};
return _res;
}
case 3:
{
lean_object* v_u_717_; lean_object* v___x_718_; uint8_t v___x_719_; uint8_t v_tag_720_; lean_object* v___x_721_; 
v_u_717_ = lean_ctor_get(v_a_663_, 0);
lean_inc(v_u_717_);
lean_dec_ref_known(v_a_663_, 1);
v___x_718_ = l_Lean_Expr_sortLevel_x21(v_b_664_);
v___x_719_ = l_Lean_Level_normLt(v_u_717_, v___x_718_);
lean_dec(v___x_718_);
lean_dec(v_u_717_);
v_tag_720_ = 0;
v___x_721_ = lean_box(v___x_719_);
struct lean_results_1 _res = {v___x_721_, v_tag_720_};
return _res;
}
case 4:
{
lean_object* v_declName_722_; lean_object* v___x_723_; uint8_t v___x_724_; uint8_t v_tag_725_; lean_object* v___x_726_; 
v_declName_722_ = lean_ctor_get(v_a_663_, 0);
lean_inc(v_declName_722_);
lean_dec_ref_known(v_a_663_, 2);
v___x_723_ = l_Lean_Expr_constName_x21(v_b_664_);
v___x_724_ = l_Lean_Name_lt(v_declName_722_, v___x_723_);
lean_dec(v___x_723_);
lean_dec(v_declName_722_);
v_tag_725_ = 0;
v___x_726_ = lean_box(v___x_724_);
struct lean_results_1 _res = {v___x_726_, v_tag_725_};
return _res;
}
case 5:
{
lean_object* v___y_727_; uint8_t v___y_728_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp(v_mode_662_, v_a_663_, v_b_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_);
v___y_727_ = _res.v0;
v___y_728_ = _res.v1;
}
lean_dec_ref_known(v_a_663_, 2);
struct lean_results_1 _res = {v___y_727_, v___y_728_};
return _res;
}
case 8:
{
lean_object* v_value_729_; lean_object* v_body_730_; lean_object* v___x_731_; lean_object* v___x_732_; 
v_value_729_ = lean_ctor_get(v_a_663_, 2);
lean_inc_ref(v_value_729_);
v_body_730_ = lean_ctor_get(v_a_663_, 3);
lean_inc_ref(v_body_730_);
lean_dec_ref_known(v_a_663_, 4);
v___x_731_ = l_Lean_Expr_letValue_x21(v_b_664_);
v___x_732_ = l_Lean_Expr_letBody_x21(v_b_664_);
return l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair(v_mode_662_, v_value_729_, v_body_730_, v___x_731_, v___x_732_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_);
}
case 9:
{
lean_object* v_a_735_; lean_object* v___x_736_; uint8_t v___x_737_; uint8_t v_tag_738_; lean_object* v___x_739_; 
v_a_735_ = lean_ctor_get(v_a_663_, 0);
lean_inc_ref(v_a_735_);
lean_dec_ref_known(v_a_663_, 1);
v___x_736_ = l_Lean_Expr_litValue_x21(v_b_664_);
v___x_737_ = l_Lean_Literal_lt(v_a_735_, v___x_736_);
lean_dec_ref(v___x_736_);
lean_dec_ref(v_a_735_);
v_tag_738_ = 0;
v___x_739_ = lean_box(v___x_737_);
struct lean_results_1 _res = {v___x_739_, v_tag_738_};
return _res;
}
case 10:
{
lean_object* v___x_740_; 
lean_dec_ref_known(v_a_663_, 2);
v___x_740_ = lean_obj_once(&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7, &l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7_once, _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7);
return l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3(v___x_740_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_);
}
case 11:
{
lean_object* v_idx_743_; lean_object* v_struct_744_; lean_object* v___x_745_; uint8_t v___x_746_; 
v_idx_743_ = lean_ctor_get(v_a_663_, 1);
lean_inc(v_idx_743_);
v_struct_744_ = lean_ctor_get(v_a_663_, 2);
lean_inc_ref(v_struct_744_);
lean_dec_ref_known(v_a_663_, 3);
v___x_745_ = l_Lean_Expr_projIdx_x21(v_b_664_);
v___x_746_ = lean_nat_dec_eq(v_idx_743_, v___x_745_);
if (v___x_746_ == 0)
{
uint8_t v___x_747_; uint8_t v_tag_748_; lean_object* v___x_749_; 
lean_dec_ref(v_struct_744_);
v___x_747_ = lean_nat_dec_lt(v_idx_743_, v___x_745_);
lean_dec(v___x_745_);
lean_dec(v_idx_743_);
v_tag_748_ = 0;
v___x_749_ = lean_box(v___x_747_);
struct lean_results_1 _res = {v___x_749_, v_tag_748_};
return _res;
}
else
{
lean_object* v___x_750_; 
lean_dec(v___x_745_);
lean_dec(v_idx_743_);
v___x_750_ = l_Lean_Expr_projExpr_x21(v_b_664_);
return l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_662_, v_struct_744_, v___x_750_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_);
}
}
default: 
{
lean_object* v_binderType_753_; lean_object* v_body_754_; 
v_binderType_753_ = lean_ctor_get(v_a_663_, 1);
lean_inc_ref(v_binderType_753_);
v_body_754_ = lean_ctor_get(v_a_663_, 2);
lean_inc_ref(v_body_754_);
lean_dec_ref(v_a_663_);
v_d_672_ = v_binderType_753_;
v_e_673_ = v_body_754_;
v___y_674_ = v_a_665_;
v___y_675_ = v_a_666_;
v___y_676_ = v_a_667_;
v___y_677_ = v_a_668_;
v___y_678_ = v_a_669_;
goto v___jp_671_;
}
}
v___jp_671_:
{
lean_object* v___x_679_; lean_object* v___x_680_; 
v___x_679_ = l_Lean_Expr_bindingDomain_x21(v_b_664_);
v___x_680_ = l_Lean_Expr_bindingBody_x21(v_b_664_);
return l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair(v_mode_662_, v_d_672_, v_e_673_, v___x_679_, v___x_680_, v___y_674_, v___y_675_, v___y_676_, v___y_677_, v___y_678_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo(uint8_t v_mode_755_, lean_object* v_a_756_, lean_object* v_b_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_){
_start:
{
lean_object* v___x_764_; lean_object* v___y_765_; uint8_t v___y_766_; 
v___x_764_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_764_, v_a_761_, v_a_762_);
v___y_765_ = _res.v0;
v___y_766_ = _res.v1;
}
if (v___y_766_ == 0)
{
lean_object* v___y_767_; uint8_t v___y_768_; 
lean_dec(v___y_765_);
lean_inc_ref(v_a_756_);
lean_inc_ref(v_b_757_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe(v_mode_755_, v_b_757_, v_a_756_, v_a_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_);
v___y_767_ = _res.v0;
v___y_768_ = _res.v1;
}
if (v___y_768_ == 0)
{
uint8_t v___x_769_; uint8_t v___x_770_; 
v___x_769_ = 1;
v___x_770_ = lean_unbox(v___y_767_);
if (v___x_770_ == 0)
{
uint8_t v___x_771_; uint8_t v___x_772_; uint8_t v___x_773_; 
v___x_771_ = l_Lean_Expr_ctorWeight(v_b_757_);
v___x_772_ = l_Lean_Expr_ctorWeight(v_a_756_);
v___x_773_ = lean_uint8_dec_lt(v___x_771_, v___x_772_);
if (v___x_773_ == 0)
{
lean_object* v___y_774_; uint8_t v___y_775_; 
lean_dec(v___y_767_);
lean_inc_ref(v_b_757_);
lean_inc_ref(v_a_756_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt(v_mode_755_, v_a_756_, v_b_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_);
v___y_774_ = _res.v0;
v___y_775_ = _res.v1;
}
if (v___y_775_ == 0)
{
uint8_t v___x_776_; 
v___x_776_ = lean_unbox(v___y_774_);
lean_dec(v___y_774_);
if (v___x_776_ == 0)
{
uint8_t v_tag_777_; lean_object* v___x_778_; 
lean_dec_ref(v_b_757_);
lean_dec_ref(v_a_756_);
v_tag_777_ = 0;
v___x_778_ = lean_box(v___x_773_);
struct lean_results_1 _res = {v___x_778_, v_tag_777_};
return _res;
}
else
{
uint8_t v___x_779_; 
v___x_779_ = lean_uint8_dec_lt(v___x_772_, v___x_771_);
if (v___x_779_ == 0)
{
lean_object* v___y_780_; uint8_t v___y_781_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor(v_mode_755_, v_a_756_, v_b_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_);
v___y_780_ = _res.v0;
v___y_781_ = _res.v1;
}
lean_dec_ref(v_b_757_);
struct lean_results_1 _res = {v___y_780_, v___y_781_};
return _res;
}
else
{
uint8_t v_tag_782_; lean_object* v___x_783_; 
lean_dec_ref(v_b_757_);
lean_dec_ref(v_a_756_);
v_tag_782_ = 0;
v___x_783_ = lean_box(v___x_769_);
struct lean_results_1 _res = {v___x_783_, v_tag_782_};
return _res;
}
}
}
else
{
lean_dec_ref(v_b_757_);
lean_dec_ref(v_a_756_);
struct lean_results_1 _res = {v___y_774_, v___y_775_};
return _res;
}
}
else
{
lean_dec_ref(v_b_757_);
lean_dec_ref(v_a_756_);
struct lean_results_1 _res = {v___y_767_, v___y_768_};
return _res;
}
}
else
{
uint8_t v_tag_784_; lean_object* v___x_785_; 
lean_dec(v___y_767_);
lean_dec_ref(v_b_757_);
lean_dec_ref(v_a_756_);
v_tag_784_ = 0;
v___x_785_ = lean_box(v___x_769_);
struct lean_results_1 _res = {v___x_785_, v_tag_784_};
return _res;
}
}
else
{
lean_dec_ref(v_b_757_);
lean_dec_ref(v_a_756_);
struct lean_results_1 _res = {v___y_767_, v___y_768_};
return _res;
}
}
else
{
uint8_t v_tag_786_; 
lean_dec_ref(v_b_757_);
lean_dec_ref(v_a_756_);
v_tag_786_ = 1;
struct lean_results_1 _res = {v___y_765_, v_tag_786_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(uint8_t v_mode_787_, lean_object* v_a_788_, lean_object* v_b_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_){
_start:
{
uint8_t v___x_796_; 
v___x_796_ = lean_expr_eqv(v_a_788_, v_b_789_);
if (v___x_796_ == 0)
{
uint8_t v___x_797_; 
v___x_797_ = l_Lean_Expr_isMData(v_a_788_);
if (v___x_797_ == 0)
{
uint8_t v___x_798_; 
v___x_798_ = l_Lean_Expr_isMData(v_b_789_);
if (v___x_798_ == 0)
{
lean_object* v___y_799_; uint8_t v___y_800_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce(v_mode_787_, v_a_788_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
v___y_799_ = _res.v0;
v___y_800_ = _res.v1;
}
if (v___y_800_ == 0)
{
lean_object* v___y_801_; uint8_t v___y_802_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce(v_mode_787_, v_b_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
v___y_801_ = _res.v0;
v___y_802_ = _res.v1;
}
if (v___y_802_ == 0)
{
return l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo(v_mode_787_, v___y_799_, v___y_801_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
}
else
{
uint8_t v_tag_805_; 
lean_dec(v___y_799_);
v_tag_805_ = 1;
struct lean_results_1 _res = {v___y_801_, v_tag_805_};
return _res;
}
}
else
{
uint8_t v_tag_806_; 
lean_dec_ref(v_b_789_);
v_tag_806_ = 1;
struct lean_results_1 _res = {v___y_799_, v_tag_806_};
return _res;
}
}
else
{
lean_object* v___x_807_; 
v___x_807_ = l_Lean_Expr_mdataExpr_x21(v_b_789_);
lean_dec_ref(v_b_789_);
v_b_789_ = v___x_807_;
goto _start;
}
}
else
{
lean_object* v___x_810_; 
v___x_810_ = l_Lean_Expr_mdataExpr_x21(v_a_788_);
lean_dec_ref(v_a_788_);
v_a_788_ = v___x_810_;
goto _start;
}
}
else
{
uint8_t v___x_813_; uint8_t v_tag_814_; lean_object* v___x_815_; 
lean_dec_ref(v_b_789_);
lean_dec_ref(v_a_788_);
v___x_813_ = 0;
v_tag_814_ = 0;
v___x_815_ = lean_box(v___x_813_);
struct lean_results_1 _res = {v___x_815_, v_tag_814_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg(lean_object* v_upperBound_816_, lean_object* v_a_817_, lean_object* v_args_818_, uint8_t v_mode_819_, lean_object* v_b_820_, lean_object* v_a_821_, lean_object* v_b_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_){
_start:
{
lean_object* v_a_830_; uint8_t v___x_835_; 
v___x_835_ = lean_nat_dec_lt(v_a_821_, v_upperBound_816_);
if (v___x_835_ == 0)
{
uint8_t v_tag_836_; 
lean_dec(v_a_821_);
lean_dec_ref(v_b_820_);
v_tag_836_ = 0;
struct lean_results_1 _res = {v_b_822_, v_tag_836_};
return _res;
}
else
{
lean_object* v___x_837_; lean_object* v___x_838_; uint8_t v_isInstance_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
lean_dec_ref(v_b_822_);
v___x_837_ = l_Lean_Meta_instInhabitedParamInfo_default;
v___x_838_ = lean_array_get_borrowed(v___x_837_, v_a_817_, v_a_821_);
v_isInstance_839_ = lean_ctor_get_uint8(v___x_838_, sizeof(void*)*1 + 4);
v___x_840_ = lean_box(0);
v___x_841_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
if (v_isInstance_839_ == 0)
{
lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___y_844_; uint8_t v___y_845_; 
v___x_842_ = l_Lean_instInhabitedExpr;
v___x_843_ = lean_array_get_borrowed(v___x_842_, v_args_818_, v_a_821_);
lean_inc_ref(v_b_820_);
lean_inc(v___x_843_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_819_, v___x_843_, v_b_820_, v___y_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_);
v___y_844_ = _res.v0;
v___y_845_ = _res.v1;
}
if (v___y_845_ == 0)
{
uint8_t v___x_846_; 
v___x_846_ = lean_unbox(v___y_844_);
if (v___x_846_ == 0)
{
lean_object* v___x_847_; lean_object* v___x_848_; uint8_t v_tag_849_; 
lean_dec(v_a_821_);
lean_dec_ref(v_b_820_);
v___x_847_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_847_, 0, v___y_844_);
v___x_848_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_848_, 0, v___x_847_);
lean_ctor_set(v___x_848_, 1, v___x_840_);
v_tag_849_ = 0;
struct lean_results_1 _res = {v___x_848_, v_tag_849_};
return _res;
}
else
{
lean_dec(v___y_844_);
v_a_830_ = v___x_841_;
goto v___jp_829_;
}
}
else
{
uint8_t v_tag_850_; 
lean_dec(v_a_821_);
lean_dec_ref(v_b_820_);
v_tag_850_ = 1;
struct lean_results_1 _res = {v___y_844_, v_tag_850_};
return _res;
}
}
else
{
v_a_830_ = v___x_841_;
goto v___jp_829_;
}
}
v___jp_829_:
{
lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_831_ = lean_unsigned_to_nat(1u);
v___x_832_ = lean_nat_add(v_a_821_, v___x_831_);
lean_dec(v_a_821_);
lean_inc_ref(v_a_830_);
v_a_821_ = v___x_832_;
v_b_822_ = v_a_830_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg(lean_object* v_upperBound_851_, lean_object* v_args_852_, uint8_t v_mode_853_, lean_object* v_b_854_, lean_object* v_a_855_, lean_object* v_b_856_, lean_object* v___y_857_, lean_object* v___y_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_){
_start:
{
uint8_t v___x_863_; 
v___x_863_ = lean_nat_dec_lt(v_a_855_, v_upperBound_851_);
if (v___x_863_ == 0)
{
uint8_t v_tag_864_; 
lean_dec(v_a_855_);
lean_dec_ref(v_b_854_);
v_tag_864_ = 0;
struct lean_results_1 _res = {v_b_856_, v_tag_864_};
return _res;
}
else
{
lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___y_868_; uint8_t v___y_869_; 
lean_dec_ref(v_b_856_);
v___x_865_ = lean_box(0);
v___x_866_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
v___x_867_ = lean_array_fget_borrowed(v_args_852_, v_a_855_);
lean_inc_ref(v_b_854_);
lean_inc(v___x_867_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_853_, v___x_867_, v_b_854_, v___y_857_, v___y_858_, v___y_859_, v___y_860_, v___y_861_);
v___y_868_ = _res.v0;
v___y_869_ = _res.v1;
}
if (v___y_869_ == 0)
{
uint8_t v___x_870_; 
v___x_870_ = lean_unbox(v___y_868_);
if (v___x_870_ == 0)
{
lean_object* v___x_871_; lean_object* v___x_872_; uint8_t v_tag_873_; 
lean_dec(v_a_855_);
lean_dec_ref(v_b_854_);
v___x_871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_871_, 0, v___y_868_);
v___x_872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_872_, 0, v___x_871_);
lean_ctor_set(v___x_872_, 1, v___x_865_);
v_tag_873_ = 0;
struct lean_results_1 _res = {v___x_872_, v_tag_873_};
return _res;
}
else
{
lean_object* v___x_874_; lean_object* v___x_875_; 
lean_dec(v___y_868_);
v___x_874_ = lean_unsigned_to_nat(1u);
v___x_875_ = lean_nat_add(v_a_855_, v___x_874_);
lean_dec(v_a_855_);
v_a_855_ = v___x_875_;
v_b_856_ = v___x_866_;
goto _start;
}
}
else
{
uint8_t v_tag_878_; 
lean_dec(v_a_855_);
lean_dec_ref(v_b_854_);
v_tag_878_ = 1;
struct lean_results_1 _res = {v___y_868_, v_tag_878_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt(uint8_t v_mode_879_, lean_object* v_a_880_, lean_object* v_b_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_d_889_; lean_object* v_e_890_; lean_object* v___y_891_; lean_object* v___y_892_; lean_object* v___y_893_; lean_object* v___y_894_; lean_object* v___y_895_; lean_object* v_f_902_; lean_object* v_args_903_; lean_object* v___y_904_; lean_object* v___y_905_; lean_object* v___y_906_; lean_object* v___y_907_; lean_object* v___y_908_; 
switch(lean_ptr_tag(v_a_880_))
{
case 11:
{
lean_object* v_struct_931_; 
v_struct_931_ = lean_ctor_get(v_a_880_, 2);
lean_inc_ref(v_struct_931_);
lean_dec_ref_known(v_a_880_, 3);
return l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_879_, v_struct_931_, v_b_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_);
}
case 5:
{
lean_object* v___x_934_; uint8_t v___x_935_; 
v___x_934_ = l_Lean_Expr_getAppFn(v_a_880_);
v___x_935_ = l_Lean_Expr_isApp(v_a_880_);
if (v___x_935_ == 0)
{
lean_object* v___x_936_; 
lean_dec_ref_known(v_a_880_, 2);
v___x_936_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0));
v_f_902_ = v___x_934_;
v_args_903_ = v___x_936_;
v___y_904_ = v_a_882_;
v___y_905_ = v_a_883_;
v___y_906_ = v_a_884_;
v___y_907_ = v_a_885_;
v___y_908_ = v_a_886_;
goto v___jp_901_;
}
else
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = l_Lean_Expr_getAppNumArgs(v_a_880_);
v___x_938_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_937_, v_a_880_);
lean_dec_ref_known(v_a_880_, 2);
lean_dec(v___x_937_);
v_f_902_ = v___x_934_;
v_args_903_ = v___x_938_;
v___y_904_ = v_a_882_;
v___y_905_ = v_a_883_;
v___y_906_ = v_a_884_;
v___y_907_ = v_a_885_;
v___y_908_ = v_a_886_;
goto v___jp_901_;
}
}
case 6:
{
lean_object* v_binderType_939_; lean_object* v_body_940_; 
v_binderType_939_ = lean_ctor_get(v_a_880_, 1);
lean_inc_ref(v_binderType_939_);
v_body_940_ = lean_ctor_get(v_a_880_, 2);
lean_inc_ref(v_body_940_);
lean_dec_ref_known(v_a_880_, 3);
v_d_889_ = v_binderType_939_;
v_e_890_ = v_body_940_;
v___y_891_ = v_a_882_;
v___y_892_ = v_a_883_;
v___y_893_ = v_a_884_;
v___y_894_ = v_a_885_;
v___y_895_ = v_a_886_;
goto v___jp_888_;
}
case 7:
{
lean_object* v_binderType_941_; lean_object* v_body_942_; 
v_binderType_941_ = lean_ctor_get(v_a_880_, 1);
lean_inc_ref(v_binderType_941_);
v_body_942_ = lean_ctor_get(v_a_880_, 2);
lean_inc_ref(v_body_942_);
lean_dec_ref_known(v_a_880_, 3);
v_d_889_ = v_binderType_941_;
v_e_890_ = v_body_942_;
v___y_891_ = v_a_882_;
v___y_892_ = v_a_883_;
v___y_893_ = v_a_884_;
v___y_894_ = v_a_885_;
v___y_895_ = v_a_886_;
goto v___jp_888_;
}
case 8:
{
lean_object* v_value_943_; lean_object* v_body_944_; lean_object* v___y_945_; uint8_t v___y_946_; 
v_value_943_ = lean_ctor_get(v_a_880_, 2);
lean_inc_ref(v_value_943_);
v_body_944_ = lean_ctor_get(v_a_880_, 3);
lean_inc_ref(v_body_944_);
lean_dec_ref_known(v_a_880_, 4);
lean_inc_ref(v_b_881_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_879_, v_value_943_, v_b_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_);
v___y_945_ = _res.v0;
v___y_946_ = _res.v1;
}
if (v___y_946_ == 0)
{
uint8_t v___x_947_; 
v___x_947_ = lean_unbox(v___y_945_);
if (v___x_947_ == 0)
{
lean_dec_ref(v_body_944_);
lean_dec_ref(v_b_881_);
struct lean_results_1 _res = {v___y_945_, v___y_946_};
return _res;
}
else
{
lean_dec(v___y_945_);
return l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_879_, v_body_944_, v_b_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_);
}
}
else
{
lean_dec_ref(v_body_944_);
lean_dec_ref(v_b_881_);
struct lean_results_1 _res = {v___y_945_, v___y_946_};
return _res;
}
}
default: 
{
uint8_t v___x_950_; uint8_t v_tag_951_; lean_object* v___x_952_; 
lean_dec_ref(v_b_881_);
lean_dec_ref(v_a_880_);
v___x_950_ = 1;
v_tag_951_ = 0;
v___x_952_ = lean_box(v___x_950_);
struct lean_results_1 _res = {v___x_952_, v_tag_951_};
return _res;
}
}
v___jp_888_:
{
lean_object* v___y_896_; uint8_t v___y_897_; 
lean_inc_ref(v_b_881_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_879_, v_d_889_, v_b_881_, v___y_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_);
v___y_896_ = _res.v0;
v___y_897_ = _res.v1;
}
if (v___y_897_ == 0)
{
uint8_t v___x_898_; 
v___x_898_ = lean_unbox(v___y_896_);
if (v___x_898_ == 0)
{
lean_dec_ref(v_e_890_);
lean_dec_ref(v_b_881_);
struct lean_results_1 _res = {v___y_896_, v___y_897_};
return _res;
}
else
{
lean_dec(v___y_896_);
return l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_879_, v_e_890_, v_b_881_, v___y_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_);
}
}
else
{
lean_dec_ref(v_e_890_);
lean_dec_ref(v_b_881_);
struct lean_results_1 _res = {v___y_896_, v___y_897_};
return _res;
}
}
v___jp_901_:
{
lean_object* v___x_909_; lean_object* v___y_910_; uint8_t v___y_911_; 
v___x_909_ = lean_array_get_size(v_args_903_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo(v_f_902_, v___x_909_, v___y_905_, v___y_906_, v___y_907_, v___y_908_);
v___y_910_ = _res.v0;
v___y_911_ = _res.v1;
}
if (v___y_911_ == 0)
{
lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___y_915_; uint8_t v___y_916_; 
v___x_912_ = lean_array_get_size(v___y_910_);
v___x_913_ = lean_unsigned_to_nat(0u);
v___x_914_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
lean_inc_ref(v_b_881_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg(v___x_912_, v___y_910_, v_args_903_, v_mode_879_, v_b_881_, v___x_913_, v___x_914_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_);
v___y_915_ = _res.v0;
v___y_916_ = _res.v1;
}
lean_dec(v___y_910_);
if (v___y_916_ == 0)
{
lean_object* v_fst_917_; 
v_fst_917_ = lean_ctor_get(v___y_915_, 0);
lean_inc(v_fst_917_);
lean_dec(v___y_915_);
if (!lean_is_scalar(v_fst_917_))
{
lean_object* v_val_927_; uint8_t v_tag_928_; 
lean_dec_ref(v_args_903_);
lean_dec_ref(v_b_881_);
v_val_927_ = lean_ctor_get(v_fst_917_, 0);
lean_inc(v_val_927_);
lean_dec_ref_known(v_fst_917_, 1);
v_tag_928_ = 0;
struct lean_results_1 _res = {v_val_927_, v_tag_928_};
return _res;
}
else
{
lean_object* v___y_918_; uint8_t v___y_919_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg(v___x_909_, v_args_903_, v_mode_879_, v_b_881_, v___x_912_, v___x_914_, v___y_904_, v___y_905_, v___y_906_, v___y_907_, v___y_908_);
v___y_918_ = _res.v0;
v___y_919_ = _res.v1;
}
lean_dec_ref(v_args_903_);
if (v___y_919_ == 0)
{
lean_object* v_fst_920_; 
v_fst_920_ = lean_ctor_get(v___y_918_, 0);
lean_inc(v_fst_920_);
lean_dec(v___y_918_);
if (!lean_is_scalar(v_fst_920_))
{
lean_object* v_val_924_; uint8_t v_tag_925_; 
v_val_924_ = lean_ctor_get(v_fst_920_, 0);
lean_inc(v_val_924_);
lean_dec_ref_known(v_fst_920_, 1);
v_tag_925_ = 0;
struct lean_results_1 _res = {v_val_924_, v_tag_925_};
return _res;
}
else
{
uint8_t v___x_921_; uint8_t v_tag_922_; lean_object* v___x_923_; 
v___x_921_ = 1;
v_tag_922_ = 0;
v___x_923_ = lean_box(v___x_921_);
struct lean_results_1 _res = {v___x_923_, v_tag_922_};
return _res;
}
}
else
{
uint8_t v_tag_926_; 
v_tag_926_ = 1;
struct lean_results_1 _res = {v___y_918_, v_tag_926_};
return _res;
}
}
}
else
{
uint8_t v_tag_929_; 
lean_dec_ref(v_args_903_);
lean_dec_ref(v_b_881_);
v_tag_929_ = 1;
struct lean_results_1 _res = {v___y_915_, v_tag_929_};
return _res;
}
}
else
{
uint8_t v_tag_930_; 
lean_dec_ref(v_args_903_);
lean_dec_ref(v_b_881_);
v_tag_930_ = 1;
struct lean_results_1 _res = {v___y_910_, v_tag_930_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe(uint8_t v_mode_953_, lean_object* v_a_954_, lean_object* v_b_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_){
_start:
{
lean_object* v___y_962_; uint8_t v___y_963_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt(v_mode_953_, v_a_954_, v_b_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_);
v___y_962_ = _res.v0;
v___y_963_ = _res.v1;
}
if (v___y_963_ == 0)
{
uint8_t v___x_964_; 
v___x_964_ = lean_unbox(v___y_962_);
lean_dec(v___y_962_);
if (v___x_964_ == 0)
{
uint8_t v___x_965_; uint8_t v_tag_966_; lean_object* v___x_967_; 
v___x_965_ = 1;
v_tag_966_ = 0;
v___x_967_ = lean_box(v___x_965_);
struct lean_results_1 _res = {v___x_967_, v_tag_966_};
return _res;
}
else
{
uint8_t v___x_968_; uint8_t v_tag_969_; lean_object* v___x_970_; 
v___x_968_ = 0;
v_tag_969_ = 0;
v___x_970_ = lean_box(v___x_968_);
struct lean_results_1 _res = {v___x_970_, v_tag_969_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_962_, v___y_963_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe___boxed(lean_object* v_mode_971_, lean_object* v_a_972_, lean_object* v_b_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_){
_start:
{
uint8_t v_mode_boxed_980_; lean_object* v_res_981_; 
v_mode_boxed_980_ = lean_unbox(v_mode_971_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe(v_mode_boxed_980_, v_a_972_, v_b_973_, v_a_974_, v_a_975_, v_a_976_, v_a_977_, v_a_978_);
v_res_981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_981_, 0, _res.v0);
}
lean_dec(v_a_978_);
lean_dec_ref(v_a_977_);
lean_dec(v_a_976_);
lean_dec_ref(v_a_975_);
lean_dec(v_a_974_);
return v_res_981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair___boxed(lean_object* v_mode_982_, lean_object* v_a_u2081_983_, lean_object* v_a_u2082_984_, lean_object* v_b_u2081_985_, lean_object* v_b_u2082_986_, lean_object* v_a_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_){
_start:
{
uint8_t v_mode_boxed_993_; lean_object* v_res_994_; 
v_mode_boxed_993_ = lean_unbox(v_mode_982_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair(v_mode_boxed_993_, v_a_u2081_983_, v_a_u2082_984_, v_b_u2081_985_, v_b_u2082_986_, v_a_987_, v_a_988_, v_a_989_, v_a_990_, v_a_991_);
v_res_994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_994_, 0, _res.v0);
}
lean_dec(v_a_991_);
lean_dec_ref(v_a_990_);
lean_dec(v_a_989_);
lean_dec_ref(v_a_988_);
lean_dec(v_a_987_);
return v_res_994_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___boxed(lean_object* v_upperBound_995_, lean_object* v_args_996_, lean_object* v_mode_997_, lean_object* v_b_998_, lean_object* v_a_999_, lean_object* v_b_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_){
_start:
{
uint8_t v_mode_boxed_1007_; lean_object* v_res_1008_; 
v_mode_boxed_1007_ = lean_unbox(v_mode_997_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg(v_upperBound_995_, v_args_996_, v_mode_boxed_1007_, v_b_998_, v_a_999_, v_b_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_);
v_res_1008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1008_, 0, _res.v0);
}
lean_dec(v___y_1005_);
lean_dec_ref(v___y_1004_);
lean_dec(v___y_1003_);
lean_dec_ref(v___y_1002_);
lean_dec(v___y_1001_);
lean_dec_ref(v_args_996_);
lean_dec(v_upperBound_995_);
return v_res_1008_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt___boxed(lean_object* v_mode_1009_, lean_object* v_a_1010_, lean_object* v_b_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_){
_start:
{
uint8_t v_mode_boxed_1018_; lean_object* v_res_1019_; 
v_mode_boxed_1018_ = lean_unbox(v_mode_1009_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_boxed_1018_, v_a_1010_, v_b_1011_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_);
v_res_1019_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1019_, 0, _res.v0);
}
lean_dec(v_a_1016_);
lean_dec_ref(v_a_1015_);
lean_dec(v_a_1014_);
lean_dec_ref(v_a_1013_);
lean_dec(v_a_1012_);
return v_res_1019_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg___boxed(lean_object* v_upperBound_1020_, lean_object* v_a_1021_, lean_object* v_args_1022_, lean_object* v_mode_1023_, lean_object* v_b_1024_, lean_object* v_a_1025_, lean_object* v_b_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_){
_start:
{
uint8_t v_mode_boxed_1033_; lean_object* v_res_1034_; 
v_mode_boxed_1033_ = lean_unbox(v_mode_1023_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg(v_upperBound_1020_, v_a_1021_, v_args_1022_, v_mode_boxed_1033_, v_b_1024_, v_a_1025_, v_b_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_);
v_res_1034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1034_, 0, _res.v0);
}
lean_dec(v___y_1031_);
lean_dec_ref(v___y_1030_);
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
lean_dec(v___y_1027_);
lean_dec_ref(v_args_1022_);
lean_dec_ref(v_a_1021_);
lean_dec(v_upperBound_1020_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___boxed(lean_object* v_mode_1035_, lean_object* v_a_1036_, lean_object* v_b_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_){
_start:
{
uint8_t v_mode_boxed_1044_; lean_object* v_res_1045_; 
v_mode_boxed_1044_ = lean_unbox(v_mode_1035_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo(v_mode_boxed_1044_, v_a_1036_, v_b_1037_, v_a_1038_, v_a_1039_, v_a_1040_, v_a_1041_, v_a_1042_);
v_res_1045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1045_, 0, _res.v0);
}
lean_dec(v_a_1042_);
lean_dec_ref(v_a_1041_);
lean_dec(v_a_1040_);
lean_dec_ref(v_a_1039_);
lean_dec(v_a_1038_);
return v_res_1045_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg___boxed(lean_object* v_upperBound_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v_mode_1049_, lean_object* v_a_1050_, lean_object* v_b_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
uint8_t v_mode_boxed_1058_; lean_object* v_res_1059_; 
v_mode_boxed_1058_ = lean_unbox(v_mode_1049_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg(v_upperBound_1046_, v___y_1047_, v___y_1048_, v_mode_boxed_1058_, v_a_1050_, v_b_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_);
v_res_1059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1059_, 0, _res.v0);
}
lean_dec(v___y_1056_);
lean_dec_ref(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1048_);
lean_dec_ref(v___y_1047_);
lean_dec(v_upperBound_1046_);
return v_res_1059_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg___boxed(lean_object* v_upperBound_1060_, lean_object* v_a_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v_mode_1064_, lean_object* v_a_1065_, lean_object* v_b_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_){
_start:
{
uint8_t v_mode_boxed_1073_; lean_object* v_res_1074_; 
v_mode_boxed_1073_ = lean_unbox(v_mode_1064_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg(v_upperBound_1060_, v_a_1061_, v___y_1062_, v___y_1063_, v_mode_boxed_1073_, v_a_1065_, v_b_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_);
v_res_1074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1074_, 0, _res.v0);
}
lean_dec(v___y_1071_);
lean_dec_ref(v___y_1070_);
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1063_);
lean_dec_ref(v___y_1062_);
lean_dec_ref(v_a_1061_);
lean_dec(v_upperBound_1060_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___boxed(lean_object* v_mode_1075_, lean_object* v_a_1076_, lean_object* v_b_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_){
_start:
{
uint8_t v_mode_boxed_1084_; lean_object* v_res_1085_; 
v_mode_boxed_1084_ = lean_unbox(v_mode_1075_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt(v_mode_boxed_1084_, v_a_1076_, v_b_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_);
v_res_1085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1085_, 0, _res.v0);
}
lean_dec(v_a_1082_);
lean_dec_ref(v_a_1081_);
lean_dec(v_a_1080_);
lean_dec_ref(v_a_1079_);
lean_dec(v_a_1078_);
return v_res_1085_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp___boxed(lean_object* v_mode_1086_, lean_object* v_a_1087_, lean_object* v_b_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_){
_start:
{
uint8_t v_mode_boxed_1095_; lean_object* v_res_1096_; 
v_mode_boxed_1095_ = lean_unbox(v_mode_1086_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp(v_mode_boxed_1095_, v_a_1087_, v_b_1088_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_);
v_res_1096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1096_, 0, _res.v0);
}
lean_dec(v_a_1093_);
lean_dec_ref(v_a_1092_);
lean_dec(v_a_1091_);
lean_dec_ref(v_a_1090_);
lean_dec(v_a_1089_);
lean_dec_ref(v_b_1088_);
lean_dec_ref(v_a_1087_);
return v_res_1096_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___boxed(lean_object* v_mode_1097_, lean_object* v_a_1098_, lean_object* v_b_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_){
_start:
{
uint8_t v_mode_boxed_1106_; lean_object* v_res_1107_; 
v_mode_boxed_1106_ = lean_unbox(v_mode_1097_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor(v_mode_boxed_1106_, v_a_1098_, v_b_1099_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_);
v_res_1107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1107_, 0, _res.v0);
}
lean_dec(v_a_1104_);
lean_dec_ref(v_a_1103_);
lean_dec(v_a_1102_);
lean_dec_ref(v_a_1101_);
lean_dec(v_a_1100_);
lean_dec_ref(v_b_1099_);
return v_res_1107_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6(lean_object* v_upperBound_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, uint8_t v_mode_1111_, lean_object* v_inst_1112_, lean_object* v_R_1113_, lean_object* v_a_1114_, lean_object* v_b_1115_, lean_object* v_c_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg(v_upperBound_1108_, v___y_1109_, v___y_1110_, v_mode_1111_, v_a_1114_, v_b_1115_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___boxed(lean_object* v_upperBound_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v_mode_1128_, lean_object* v_inst_1129_, lean_object* v_R_1130_, lean_object* v_a_1131_, lean_object* v_b_1132_, lean_object* v_c_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
uint8_t v_mode_boxed_1140_; lean_object* v_res_1141_; 
v_mode_boxed_1140_ = lean_unbox(v_mode_1128_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6(v_upperBound_1125_, v___y_1126_, v___y_1127_, v_mode_boxed_1140_, v_inst_1129_, v_R_1130_, v_a_1131_, v_b_1132_, v_c_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v_res_1141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1141_, 0, _res.v0);
}
lean_dec(v___y_1138_);
lean_dec_ref(v___y_1137_);
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1127_);
lean_dec_ref(v___y_1126_);
lean_dec(v_upperBound_1125_);
return v_res_1141_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7(lean_object* v_upperBound_1142_, lean_object* v_a_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, uint8_t v_mode_1146_, lean_object* v_inst_1147_, lean_object* v_R_1148_, lean_object* v_a_1149_, lean_object* v_b_1150_, lean_object* v_c_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg(v_upperBound_1142_, v_a_1143_, v___y_1144_, v___y_1145_, v_mode_1146_, v_a_1149_, v_b_1150_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___boxed(lean_object* v_upperBound_1160_, lean_object* v_a_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v_mode_1164_, lean_object* v_inst_1165_, lean_object* v_R_1166_, lean_object* v_a_1167_, lean_object* v_b_1168_, lean_object* v_c_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_){
_start:
{
uint8_t v_mode_boxed_1176_; lean_object* v_res_1177_; 
v_mode_boxed_1176_ = lean_unbox(v_mode_1164_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7(v_upperBound_1160_, v_a_1161_, v___y_1162_, v___y_1163_, v_mode_boxed_1176_, v_inst_1165_, v_R_1166_, v_a_1167_, v_b_1168_, v_c_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
v_res_1177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1177_, 0, _res.v0);
}
lean_dec(v___y_1174_);
lean_dec_ref(v___y_1173_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1163_);
lean_dec_ref(v___y_1162_);
lean_dec_ref(v_a_1161_);
lean_dec(v_upperBound_1160_);
return v_res_1177_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9(lean_object* v_upperBound_1178_, lean_object* v_args_1179_, uint8_t v_mode_1180_, lean_object* v_b_1181_, lean_object* v_inst_1182_, lean_object* v_R_1183_, lean_object* v_a_1184_, lean_object* v_b_1185_, lean_object* v_c_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg(v_upperBound_1178_, v_args_1179_, v_mode_1180_, v_b_1181_, v_a_1184_, v_b_1185_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___boxed(lean_object* v_upperBound_1195_, lean_object* v_args_1196_, lean_object* v_mode_1197_, lean_object* v_b_1198_, lean_object* v_inst_1199_, lean_object* v_R_1200_, lean_object* v_a_1201_, lean_object* v_b_1202_, lean_object* v_c_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_){
_start:
{
uint8_t v_mode_boxed_1210_; lean_object* v_res_1211_; 
v_mode_boxed_1210_ = lean_unbox(v_mode_1197_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9(v_upperBound_1195_, v_args_1196_, v_mode_boxed_1210_, v_b_1198_, v_inst_1199_, v_R_1200_, v_a_1201_, v_b_1202_, v_c_1203_, v___y_1204_, v___y_1205_, v___y_1206_, v___y_1207_, v___y_1208_);
v_res_1211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1211_, 0, _res.v0);
}
lean_dec(v___y_1208_);
lean_dec_ref(v___y_1207_);
lean_dec(v___y_1206_);
lean_dec_ref(v___y_1205_);
lean_dec(v___y_1204_);
lean_dec_ref(v_args_1196_);
lean_dec(v_upperBound_1195_);
return v_res_1211_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10(lean_object* v_upperBound_1212_, lean_object* v_a_1213_, lean_object* v_args_1214_, uint8_t v_mode_1215_, lean_object* v_b_1216_, lean_object* v_inst_1217_, lean_object* v_R_1218_, lean_object* v_a_1219_, lean_object* v_b_1220_, lean_object* v_c_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg(v_upperBound_1212_, v_a_1213_, v_args_1214_, v_mode_1215_, v_b_1216_, v_a_1219_, v_b_1220_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___boxed(lean_object* v_upperBound_1230_, lean_object* v_a_1231_, lean_object* v_args_1232_, lean_object* v_mode_1233_, lean_object* v_b_1234_, lean_object* v_inst_1235_, lean_object* v_R_1236_, lean_object* v_a_1237_, lean_object* v_b_1238_, lean_object* v_c_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_){
_start:
{
uint8_t v_mode_boxed_1246_; lean_object* v_res_1247_; 
v_mode_boxed_1246_ = lean_unbox(v_mode_1233_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10(v_upperBound_1230_, v_a_1231_, v_args_1232_, v_mode_boxed_1246_, v_b_1234_, v_inst_1235_, v_R_1236_, v_a_1237_, v_b_1238_, v_c_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_);
v_res_1247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1247_, 0, _res.v0);
}
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
lean_dec(v___y_1240_);
lean_dec_ref(v_args_1232_);
lean_dec_ref(v_a_1231_);
lean_dec(v_upperBound_1230_);
return v_res_1247_;
}
}
static lean_object* _init_l_Lean_Meta_ACLt_main___closed__0(void){
_start:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; 
v___x_1248_ = lean_box(0);
v___x_1249_ = lean_unsigned_to_nat(16u);
v___x_1250_ = lean_mk_array(v___x_1249_, v___x_1248_);
return v___x_1250_;
}
}
static lean_object* _init_l_Lean_Meta_ACLt_main___closed__1(void){
_start:
{
lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1251_ = lean_obj_once(&l_Lean_Meta_ACLt_main___closed__0, &l_Lean_Meta_ACLt_main___closed__0_once, _init_l_Lean_Meta_ACLt_main___closed__0);
v___x_1252_ = lean_unsigned_to_nat(0u);
v___x_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1253_, 0, v___x_1252_);
lean_ctor_set(v___x_1253_, 1, v___x_1251_);
return v___x_1253_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ACLt_main(lean_object* v_a_1254_, lean_object* v_b_1255_, uint8_t v_mode_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_){
_start:
{
lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___y_1264_; uint8_t v___y_1265_; 
v___x_1262_ = lean_obj_once(&l_Lean_Meta_ACLt_main___closed__1, &l_Lean_Meta_ACLt_main___closed__1_once, _init_l_Lean_Meta_ACLt_main___closed__1);
v___x_1263_ = lean_st_mk_ref(v___x_1262_);
{
struct lean_results_1 _res = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_1256_, v_a_1254_, v_b_1255_, v___x_1263_, v_a_1257_, v_a_1258_, v_a_1259_, v_a_1260_);
v___y_1264_ = _res.v0;
v___y_1265_ = _res.v1;
}
if (v___y_1265_ == 0)
{
lean_object* v___x_1266_; uint8_t v_tag_1267_; 
v___x_1266_ = lean_st_ref_get(v___x_1263_);
lean_dec(v___x_1263_);
lean_dec(v___x_1266_);
v_tag_1267_ = 0;
struct lean_results_1 _res = {v___y_1264_, v_tag_1267_};
return _res;
}
else
{
lean_dec(v___x_1263_);
struct lean_results_1 _res = {v___y_1264_, v___y_1265_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_main___boxed(lean_object* v_a_1268_, lean_object* v_b_1269_, lean_object* v_mode_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_){
_start:
{
uint8_t v_mode_boxed_1276_; lean_object* v_res_1277_; 
v_mode_boxed_1276_ = lean_unbox(v_mode_1270_);
{
struct lean_results_1 _res = l_Lean_Meta_ACLt_main(v_a_1268_, v_b_1269_, v_mode_boxed_1276_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_);
v_res_1277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1277_, 0, _res.v0);
}
lean_dec(v_a_1274_);
lean_dec_ref(v_a_1273_);
lean_dec(v_a_1272_);
lean_dec_ref(v_a_1271_);
return v_res_1277_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_acLt(lean_object* v_a_1278_, lean_object* v_b_1279_, uint8_t v_mode_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_){
_start:
{
return l_Lean_Meta_ACLt_main(v_a_1278_, v_b_1279_, v_mode_1280_, v_a_1281_, v_a_1282_, v_a_1283_, v_a_1284_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_acLt___boxed(lean_object* v_a_1288_, lean_object* v_b_1289_, lean_object* v_mode_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_, lean_object* v_a_1295_){
_start:
{
uint8_t v_mode_boxed_1296_; lean_object* v_res_1297_; 
v_mode_boxed_1296_ = lean_unbox(v_mode_1290_);
{
struct lean_results_1 _res = l_Lean_Meta_acLt(v_a_1288_, v_b_1289_, v_mode_boxed_1296_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_);
v_res_1297_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1297_, 0, _res.v0);
}
lean_dec(v_a_1294_);
lean_dec_ref(v_a_1293_);
lean_dec(v_a_1292_);
lean_dec_ref(v_a_1291_);
return v_res_1297_;
}
}
lean_object* runtime_initialize_Lean_Meta_DiscrTree_Main(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_ACLt(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_DiscrTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config = _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config();
lean_mark_persistent(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_ACLt(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_DiscrTree_Main(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_ExprPtr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_ACLt(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_DiscrTree_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_ExprPtr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ACLt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_ACLt(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_ACLt(builtin);
}
#ifdef __cplusplus
}
#endif
