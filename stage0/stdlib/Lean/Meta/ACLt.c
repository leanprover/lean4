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
lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_DiscrTree_reduce(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t lean_uint8_dec_lt(uint8_t, uint8_t);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* l_Lean_Expr_bvarIdx_x21(lean_object*);
lean_object* l_Lean_FVarId_findDecl_x3f___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__2(lean_object*);
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Meta.acLt"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___closed__0 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__6 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__6_value;
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "_private.Lean.Meta.ACLt.0.Lean.Meta.ACLt.main.lexSameCtor"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__5 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__5_value;
static const lean_string_object l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Meta.ACLt"};
static const lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__4 = (const lean_object*)&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7;
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_ACLt_main___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ACLt_main___closed__0;
static lean_once_cell_t l_Lean_Meta_ACLt_main___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ACLt_main___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_main(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_main___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_acLt(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce(uint8_t v_mode_261_, lean_object* v_e_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
lean_object* v_r_270_; lean_object* v___y_271_; uint8_t v___x_276_; 
v___x_276_ = l_Lean_Expr_hasLooseBVars(v_e_262_);
if (v___x_276_ == 0)
{
if (v_mode_261_ == 2)
{
lean_object* v___x_277_; 
v___x_277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_277_, 0, v_e_262_);
return v___x_277_;
}
else
{
lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_278_ = lean_st_ref_get(v_a_263_);
v___x_279_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___redArg(v___x_278_, v_e_262_);
lean_dec(v___x_278_);
if (lean_obj_tag(v___x_279_) == 1)
{
lean_object* v_val_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_287_; 
lean_dec_ref(v_e_262_);
v_val_280_ = lean_ctor_get(v___x_279_, 0);
v_isSharedCheck_287_ = !lean_is_exclusive(v___x_279_);
if (v_isSharedCheck_287_ == 0)
{
v___x_282_ = v___x_279_;
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_val_280_);
lean_dec(v___x_279_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_287_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_285_; 
if (v_isShared_283_ == 0)
{
lean_ctor_set_tag(v___x_282_, 0);
v___x_285_ = v___x_282_;
goto v_reusejp_284_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v_val_280_);
v___x_285_ = v_reuseFailAlloc_286_;
goto v_reusejp_284_;
}
v_reusejp_284_:
{
return v___x_285_;
}
}
}
else
{
lean_dec(v___x_279_);
if (v_mode_261_ == 1)
{
lean_object* v___x_288_; lean_object* v_config_289_; uint8_t v_trackZetaDelta_290_; lean_object* v_zetaDeltaSet_291_; lean_object* v_lctx_292_; lean_object* v_localInstances_293_; lean_object* v_defEqCtx_x3f_294_; lean_object* v_synthPendingDepth_295_; lean_object* v_customCanUnfoldPredicate_x3f_296_; uint8_t v_univApprox_297_; uint8_t v_inTypeClassResolution_298_; uint8_t v_cacheInferType_299_; uint64_t v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_288_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config;
v_config_289_ = lean_ctor_get(v___x_288_, 0);
v_trackZetaDelta_290_ = lean_ctor_get_uint8(v_a_264_, sizeof(void*)*7);
v_zetaDeltaSet_291_ = lean_ctor_get(v_a_264_, 1);
v_lctx_292_ = lean_ctor_get(v_a_264_, 2);
v_localInstances_293_ = lean_ctor_get(v_a_264_, 3);
v_defEqCtx_x3f_294_ = lean_ctor_get(v_a_264_, 4);
v_synthPendingDepth_295_ = lean_ctor_get(v_a_264_, 5);
v_customCanUnfoldPredicate_x3f_296_ = lean_ctor_get(v_a_264_, 6);
v_univApprox_297_ = lean_ctor_get_uint8(v_a_264_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_298_ = lean_ctor_get_uint8(v_a_264_, sizeof(void*)*7 + 2);
v_cacheInferType_299_ = lean_ctor_get_uint8(v_a_264_, sizeof(void*)*7 + 3);
v___x_300_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v_config_289_);
lean_inc_ref(v_config_289_);
v___x_301_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_301_, 0, v_config_289_);
lean_ctor_set_uint64(v___x_301_, sizeof(void*)*1, v___x_300_);
lean_inc(v_customCanUnfoldPredicate_x3f_296_);
lean_inc(v_synthPendingDepth_295_);
lean_inc(v_defEqCtx_x3f_294_);
lean_inc_ref(v_localInstances_293_);
lean_inc_ref(v_lctx_292_);
lean_inc(v_zetaDeltaSet_291_);
v___x_302_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_302_, 0, v___x_301_);
lean_ctor_set(v___x_302_, 1, v_zetaDeltaSet_291_);
lean_ctor_set(v___x_302_, 2, v_lctx_292_);
lean_ctor_set(v___x_302_, 3, v_localInstances_293_);
lean_ctor_set(v___x_302_, 4, v_defEqCtx_x3f_294_);
lean_ctor_set(v___x_302_, 5, v_synthPendingDepth_295_);
lean_ctor_set(v___x_302_, 6, v_customCanUnfoldPredicate_x3f_296_);
lean_ctor_set_uint8(v___x_302_, sizeof(void*)*7, v_trackZetaDelta_290_);
lean_ctor_set_uint8(v___x_302_, sizeof(void*)*7 + 1, v_univApprox_297_);
lean_ctor_set_uint8(v___x_302_, sizeof(void*)*7 + 2, v_inTypeClassResolution_298_);
lean_ctor_set_uint8(v___x_302_, sizeof(void*)*7 + 3, v_cacheInferType_299_);
lean_inc_ref(v_e_262_);
v___x_303_ = l_Lean_Meta_DiscrTree_reduce(v_e_262_, v___x_302_, v_a_265_, v_a_266_, v_a_267_);
lean_dec_ref_known(v___x_302_, 7);
if (lean_ptr_tag(v___x_303_) == 0)
{
lean_object* v_a_304_; 
v_a_304_ = lean_ctor_get(v___x_303_, 0);
lean_inc(v_a_304_);
lean_dec_ref_known(v___x_303_, 1);
v_r_270_ = v_a_304_;
v___y_271_ = v_a_263_;
goto v___jp_269_;
}
else
{
lean_dec_ref(v_e_262_);
return v___x_303_;
}
}
else
{
lean_object* v___x_305_; 
lean_inc_ref(v_e_262_);
v___x_305_ = l_Lean_Meta_DiscrTree_reduce(v_e_262_, v_a_264_, v_a_265_, v_a_266_, v_a_267_);
if (lean_ptr_tag(v___x_305_) == 0)
{
lean_object* v_a_306_; 
v_a_306_ = lean_ctor_get(v___x_305_, 0);
lean_inc(v_a_306_);
lean_dec_ref_known(v___x_305_, 1);
v_r_270_ = v_a_306_;
v___y_271_ = v_a_263_;
goto v___jp_269_;
}
else
{
lean_dec_ref(v_e_262_);
return v___x_305_;
}
}
}
}
}
else
{
lean_object* v___x_307_; 
v___x_307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_307_, 0, v_e_262_);
return v___x_307_;
}
v___jp_269_:
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_272_ = lean_st_ref_take(v___y_271_);
lean_inc_ref(v_r_270_);
v___x_273_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0___redArg(v___x_272_, v_e_262_, v_r_270_);
v___x_274_ = lean_st_ref_put(v___y_271_, v___x_273_);
v___x_275_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_275_, 0, v_r_270_);
return v___x_275_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce___boxed(lean_object* v_mode_308_, lean_object* v_e_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_){
_start:
{
uint8_t v_mode_boxed_316_; lean_object* v_res_317_; 
v_mode_boxed_316_ = lean_unbox(v_mode_308_);
v_res_317_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce(v_mode_boxed_316_, v_e_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_, v_a_314_);
lean_dec(v_a_314_);
lean_dec_ref(v_a_313_);
lean_dec(v_a_312_);
lean_dec_ref(v_a_311_);
lean_dec(v_a_310_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0(lean_object* v_00_u03b2_318_, lean_object* v_m_319_, lean_object* v_a_320_, lean_object* v_b_321_){
_start:
{
lean_object* v___x_322_; 
v___x_322_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0___redArg(v_m_319_, v_a_320_, v_b_321_);
return v___x_322_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1(lean_object* v_00_u03b2_323_, lean_object* v_m_324_, lean_object* v_a_325_){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___redArg(v_m_324_, v_a_325_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1___boxed(lean_object* v_00_u03b2_327_, lean_object* v_m_328_, lean_object* v_a_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1(v_00_u03b2_327_, v_m_328_, v_a_329_);
lean_dec_ref(v_a_329_);
lean_dec_ref(v_m_328_);
return v_res_330_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0(lean_object* v_00_u03b2_331_, lean_object* v_a_332_, lean_object* v_x_333_){
_start:
{
uint8_t v___x_334_; 
v___x_334_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___redArg(v_a_332_, v_x_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0___boxed(lean_object* v_00_u03b2_335_, lean_object* v_a_336_, lean_object* v_x_337_){
_start:
{
uint8_t v_res_338_; lean_object* v_r_339_; 
v_res_338_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__0(v_00_u03b2_335_, v_a_336_, v_x_337_);
lean_dec(v_x_337_);
lean_dec_ref(v_a_336_);
v_r_339_ = lean_box(v_res_338_);
return v_r_339_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1(lean_object* v_00_u03b2_340_, lean_object* v_data_341_){
_start:
{
lean_object* v___x_342_; 
v___x_342_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1___redArg(v_data_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__2(lean_object* v_00_u03b2_343_, lean_object* v_a_344_, lean_object* v_b_345_, lean_object* v_x_346_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__2___redArg(v_a_344_, v_b_345_, v_x_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4(lean_object* v_00_u03b2_348_, lean_object* v_a_349_, lean_object* v_x_350_){
_start:
{
lean_object* v___x_351_; 
v___x_351_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___redArg(v_a_349_, v_x_350_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4___boxed(lean_object* v_00_u03b2_352_, lean_object* v_a_353_, lean_object* v_x_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__1_spec__4(v_00_u03b2_352_, v_a_353_, v_x_354_);
lean_dec(v_x_354_);
lean_dec_ref(v_a_353_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_356_, lean_object* v_i_357_, lean_object* v_source_358_, lean_object* v_target_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2___redArg(v_i_357_, v_source_358_, v_target_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_361_, lean_object* v_x_362_, lean_object* v_x_363_){
_start:
{
lean_object* v___x_364_; 
v___x_364_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce_spec__0_spec__1_spec__2_spec__4___redArg(v_x_362_, v_x_363_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo(lean_object* v_f_367_, lean_object* v_numArgs_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_){
_start:
{
uint8_t v___x_374_; 
v___x_374_ = l_Lean_Expr_hasLooseBVars(v_f_367_);
if (v___x_374_ == 0)
{
lean_object* v___x_375_; 
v___x_375_ = l_Lean_Meta_getFunInfoNArgs(v_f_367_, v_numArgs_368_, v_a_369_, v_a_370_, v_a_371_, v_a_372_);
if (lean_ptr_tag(v___x_375_) == 0)
{
lean_object* v_a_376_; lean_object* v___x_378_; uint8_t v_isShared_379_; uint8_t v_isSharedCheck_384_; 
v_a_376_ = lean_ctor_get(v___x_375_, 0);
v_isSharedCheck_384_ = !lean_is_exclusive(v___x_375_);
if (v_isSharedCheck_384_ == 0)
{
v___x_378_ = v___x_375_;
v_isShared_379_ = v_isSharedCheck_384_;
goto v_resetjp_377_;
}
else
{
lean_inc(v_a_376_);
lean_dec(v___x_375_);
v___x_378_ = lean_box(0);
v_isShared_379_ = v_isSharedCheck_384_;
goto v_resetjp_377_;
}
v_resetjp_377_:
{
lean_object* v_paramInfo_380_; lean_object* v___x_382_; 
v_paramInfo_380_ = lean_ctor_get(v_a_376_, 0);
lean_inc_ref(v_paramInfo_380_);
lean_dec(v_a_376_);
if (v_isShared_379_ == 0)
{
lean_ctor_set(v___x_378_, 0, v_paramInfo_380_);
v___x_382_ = v___x_378_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_paramInfo_380_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
return v___x_382_;
}
}
}
else
{
lean_object* v_a_385_; lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_392_; 
v_a_385_ = lean_ctor_get(v___x_375_, 0);
v_isSharedCheck_392_ = !lean_is_exclusive(v___x_375_);
if (v_isSharedCheck_392_ == 0)
{
v___x_387_ = v___x_375_;
v_isShared_388_ = v_isSharedCheck_392_;
goto v_resetjp_386_;
}
else
{
lean_inc(v_a_385_);
lean_dec(v___x_375_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_392_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_390_; 
if (v_isShared_388_ == 0)
{
v___x_390_ = v___x_387_;
goto v_reusejp_389_;
}
else
{
lean_object* v_reuseFailAlloc_391_; 
v_reuseFailAlloc_391_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_391_, 0, v_a_385_);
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
else
{
lean_object* v___x_393_; lean_object* v___x_394_; 
lean_dec(v_numArgs_368_);
lean_dec_ref(v_f_367_);
v___x_393_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo___closed__0));
v___x_394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_394_, 0, v___x_393_);
return v___x_394_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo___boxed(lean_object* v_f_395_, lean_object* v_numArgs_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo(v_f_395_, v_numArgs_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_);
lean_dec(v_a_400_);
lean_dec_ref(v_a_399_);
lean_dec(v_a_398_);
lean_dec_ref(v_a_397_);
return v_res_402_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__0(void){
_start:
{
lean_object* v___x_403_; 
v___x_403_ = l_instMonadEIO___redArg();
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3(lean_object* v_msg_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v_toApplicative_417_; lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_480_; 
v___x_415_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__0, &l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__0);
v___x_416_ = l_StateRefT_x27_instMonad___redArg(v___x_415_);
v_toApplicative_417_ = lean_ctor_get(v___x_416_, 0);
v_isSharedCheck_480_ = !lean_is_exclusive(v___x_416_);
if (v_isSharedCheck_480_ == 0)
{
lean_object* v_unused_481_; 
v_unused_481_ = lean_ctor_get(v___x_416_, 1);
lean_dec(v_unused_481_);
v___x_419_ = v___x_416_;
v_isShared_420_ = v_isSharedCheck_480_;
goto v_resetjp_418_;
}
else
{
lean_inc(v_toApplicative_417_);
lean_dec(v___x_416_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_480_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v_toFunctor_421_; lean_object* v_toSeq_422_; lean_object* v_toSeqLeft_423_; lean_object* v_toSeqRight_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_478_; 
v_toFunctor_421_ = lean_ctor_get(v_toApplicative_417_, 0);
v_toSeq_422_ = lean_ctor_get(v_toApplicative_417_, 2);
v_toSeqLeft_423_ = lean_ctor_get(v_toApplicative_417_, 3);
v_toSeqRight_424_ = lean_ctor_get(v_toApplicative_417_, 4);
v_isSharedCheck_478_ = !lean_is_exclusive(v_toApplicative_417_);
if (v_isSharedCheck_478_ == 0)
{
lean_object* v_unused_479_; 
v_unused_479_ = lean_ctor_get(v_toApplicative_417_, 1);
lean_dec(v_unused_479_);
v___x_426_ = v_toApplicative_417_;
v_isShared_427_ = v_isSharedCheck_478_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_toSeqRight_424_);
lean_inc(v_toSeqLeft_423_);
lean_inc(v_toSeq_422_);
lean_inc(v_toFunctor_421_);
lean_dec(v_toApplicative_417_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_478_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___f_428_; lean_object* v___f_429_; lean_object* v___f_430_; lean_object* v___f_431_; lean_object* v___x_432_; lean_object* v___f_433_; lean_object* v___f_434_; lean_object* v___f_435_; lean_object* v___x_437_; 
v___f_428_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__1));
v___f_429_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__2));
lean_inc_ref(v_toFunctor_421_);
v___f_430_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_430_, 0, v_toFunctor_421_);
v___f_431_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_431_, 0, v_toFunctor_421_);
v___x_432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_432_, 0, v___f_430_);
lean_ctor_set(v___x_432_, 1, v___f_431_);
v___f_433_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_433_, 0, v_toSeqRight_424_);
v___f_434_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_434_, 0, v_toSeqLeft_423_);
v___f_435_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_435_, 0, v_toSeq_422_);
if (v_isShared_427_ == 0)
{
lean_ctor_set(v___x_426_, 4, v___f_433_);
lean_ctor_set(v___x_426_, 3, v___f_434_);
lean_ctor_set(v___x_426_, 2, v___f_435_);
lean_ctor_set(v___x_426_, 1, v___f_428_);
lean_ctor_set(v___x_426_, 0, v___x_432_);
v___x_437_ = v___x_426_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_432_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v___f_428_);
lean_ctor_set(v_reuseFailAlloc_477_, 2, v___f_435_);
lean_ctor_set(v_reuseFailAlloc_477_, 3, v___f_434_);
lean_ctor_set(v_reuseFailAlloc_477_, 4, v___f_433_);
v___x_437_ = v_reuseFailAlloc_477_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
lean_object* v___x_439_; 
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 1, v___f_429_);
lean_ctor_set(v___x_419_, 0, v___x_437_);
v___x_439_ = v___x_419_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v___x_437_);
lean_ctor_set(v_reuseFailAlloc_476_, 1, v___f_429_);
v___x_439_ = v_reuseFailAlloc_476_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
lean_object* v___x_440_; lean_object* v_toApplicative_441_; lean_object* v___x_443_; uint8_t v_isShared_444_; uint8_t v_isSharedCheck_474_; 
v___x_440_ = l_StateRefT_x27_instMonad___redArg(v___x_439_);
v_toApplicative_441_ = lean_ctor_get(v___x_440_, 0);
v_isSharedCheck_474_ = !lean_is_exclusive(v___x_440_);
if (v_isSharedCheck_474_ == 0)
{
lean_object* v_unused_475_; 
v_unused_475_ = lean_ctor_get(v___x_440_, 1);
lean_dec(v_unused_475_);
v___x_443_ = v___x_440_;
v_isShared_444_ = v_isSharedCheck_474_;
goto v_resetjp_442_;
}
else
{
lean_inc(v_toApplicative_441_);
lean_dec(v___x_440_);
v___x_443_ = lean_box(0);
v_isShared_444_ = v_isSharedCheck_474_;
goto v_resetjp_442_;
}
v_resetjp_442_:
{
lean_object* v_toFunctor_445_; lean_object* v_toSeq_446_; lean_object* v_toSeqLeft_447_; lean_object* v_toSeqRight_448_; lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_472_; 
v_toFunctor_445_ = lean_ctor_get(v_toApplicative_441_, 0);
v_toSeq_446_ = lean_ctor_get(v_toApplicative_441_, 2);
v_toSeqLeft_447_ = lean_ctor_get(v_toApplicative_441_, 3);
v_toSeqRight_448_ = lean_ctor_get(v_toApplicative_441_, 4);
v_isSharedCheck_472_ = !lean_is_exclusive(v_toApplicative_441_);
if (v_isSharedCheck_472_ == 0)
{
lean_object* v_unused_473_; 
v_unused_473_ = lean_ctor_get(v_toApplicative_441_, 1);
lean_dec(v_unused_473_);
v___x_450_ = v_toApplicative_441_;
v_isShared_451_ = v_isSharedCheck_472_;
goto v_resetjp_449_;
}
else
{
lean_inc(v_toSeqRight_448_);
lean_inc(v_toSeqLeft_447_);
lean_inc(v_toSeq_446_);
lean_inc(v_toFunctor_445_);
lean_dec(v_toApplicative_441_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_472_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v___f_452_; lean_object* v___f_453_; lean_object* v___f_454_; lean_object* v___f_455_; lean_object* v___x_456_; lean_object* v___f_457_; lean_object* v___f_458_; lean_object* v___f_459_; lean_object* v___x_461_; 
v___f_452_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__3));
v___f_453_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___closed__4));
lean_inc_ref(v_toFunctor_445_);
v___f_454_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_454_, 0, v_toFunctor_445_);
v___f_455_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_455_, 0, v_toFunctor_445_);
v___x_456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_456_, 0, v___f_454_);
lean_ctor_set(v___x_456_, 1, v___f_455_);
v___f_457_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_457_, 0, v_toSeqRight_448_);
v___f_458_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_458_, 0, v_toSeqLeft_447_);
v___f_459_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_459_, 0, v_toSeq_446_);
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 4, v___f_457_);
lean_ctor_set(v___x_450_, 3, v___f_458_);
lean_ctor_set(v___x_450_, 2, v___f_459_);
lean_ctor_set(v___x_450_, 1, v___f_452_);
lean_ctor_set(v___x_450_, 0, v___x_456_);
v___x_461_ = v___x_450_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v___x_456_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v___f_452_);
lean_ctor_set(v_reuseFailAlloc_471_, 2, v___f_459_);
lean_ctor_set(v_reuseFailAlloc_471_, 3, v___f_458_);
lean_ctor_set(v_reuseFailAlloc_471_, 4, v___f_457_);
v___x_461_ = v_reuseFailAlloc_471_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
lean_object* v___x_463_; 
if (v_isShared_444_ == 0)
{
lean_ctor_set(v___x_443_, 1, v___f_453_);
lean_ctor_set(v___x_443_, 0, v___x_461_);
v___x_463_ = v___x_443_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v___x_461_);
lean_ctor_set(v_reuseFailAlloc_470_, 1, v___f_453_);
v___x_463_ = v_reuseFailAlloc_470_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
lean_object* v___x_464_; uint8_t v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_14461__overap_468_; lean_object* v___x_469_; 
v___x_464_ = l_StateRefT_x27_instMonad___redArg(v___x_463_);
v___x_465_ = 0;
v___x_466_ = lean_box(v___x_465_);
v___x_467_ = l_instInhabitedOfMonad___redArg(v___x_464_, v___x_466_);
v___x_14461__overap_468_ = lean_panic_fn_borrowed(v___x_467_, v_msg_408_);
lean_dec(v___x_467_);
lean_inc(v___y_413_);
lean_inc_ref(v___y_412_);
lean_inc(v___y_411_);
lean_inc_ref(v___y_410_);
lean_inc(v___y_409_);
v___x_469_ = lean_apply_6(v___x_14461__overap_468_, v___y_409_, v___y_410_, v___y_411_, v___y_412_, v___y_413_, lean_box(0));
return v___x_469_;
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3___boxed(lean_object* v_msg_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_){
_start:
{
lean_object* v_res_489_; 
v_res_489_ = l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3(v_msg_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_);
lean_dec(v___y_487_);
lean_dec_ref(v___y_486_);
lean_dec(v___y_485_);
lean_dec_ref(v___y_484_);
lean_dec(v___y_483_);
return v_res_489_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__2(lean_object* v_msg_490_){
_start:
{
lean_object* v___x_491_; lean_object* v___x_492_; 
v___x_491_ = l_Lean_instInhabitedLocalDecl_default;
v___x_492_ = lean_panic_fn_borrowed(v___x_491_, v_msg_490_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair(uint8_t v_mode_494_, lean_object* v_a_u2081_495_, lean_object* v_a_u2082_496_, lean_object* v_b_u2081_497_, lean_object* v_b_u2082_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
lean_object* v___x_505_; 
lean_inc_ref(v_b_u2081_497_);
lean_inc_ref(v_a_u2081_495_);
v___x_505_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_494_, v_a_u2081_495_, v_b_u2081_497_, v_a_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_);
if (lean_ptr_tag(v___x_505_) == 0)
{
lean_object* v_a_506_; uint8_t v___x_507_; 
v_a_506_ = lean_ctor_get(v___x_505_, 0);
v___x_507_ = lean_unbox(v_a_506_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; 
lean_inc(v_a_506_);
lean_dec_ref_known(v___x_505_, 1);
v___x_508_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_494_, v_b_u2081_497_, v_a_u2081_495_, v_a_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_);
if (lean_ptr_tag(v___x_508_) == 0)
{
lean_object* v_a_509_; lean_object* v___x_511_; uint8_t v_isShared_512_; uint8_t v_isSharedCheck_518_; 
v_a_509_ = lean_ctor_get(v___x_508_, 0);
v_isSharedCheck_518_ = !lean_is_exclusive(v___x_508_);
if (v_isSharedCheck_518_ == 0)
{
v___x_511_ = v___x_508_;
v_isShared_512_ = v_isSharedCheck_518_;
goto v_resetjp_510_;
}
else
{
lean_inc(v_a_509_);
lean_dec(v___x_508_);
v___x_511_ = lean_box(0);
v_isShared_512_ = v_isSharedCheck_518_;
goto v_resetjp_510_;
}
v_resetjp_510_:
{
uint8_t v___x_513_; 
v___x_513_ = lean_unbox(v_a_509_);
lean_dec(v_a_509_);
if (v___x_513_ == 0)
{
lean_object* v___x_514_; 
lean_del_object(v___x_511_);
lean_dec(v_a_506_);
v___x_514_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_494_, v_a_u2082_496_, v_b_u2082_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_);
return v___x_514_;
}
else
{
lean_object* v___x_516_; 
lean_dec_ref(v_b_u2082_498_);
lean_dec_ref(v_a_u2082_496_);
if (v_isShared_512_ == 0)
{
lean_ctor_set(v___x_511_, 0, v_a_506_);
v___x_516_ = v___x_511_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v_a_506_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
}
}
else
{
lean_dec(v_a_506_);
lean_dec_ref(v_b_u2082_498_);
lean_dec_ref(v_a_u2082_496_);
return v___x_508_;
}
}
else
{
lean_dec_ref(v_b_u2082_498_);
lean_dec_ref(v_b_u2081_497_);
lean_dec_ref(v_a_u2082_496_);
lean_dec_ref(v_a_u2081_495_);
return v___x_505_;
}
}
else
{
lean_dec_ref(v_b_u2082_498_);
lean_dec_ref(v_b_u2081_497_);
lean_dec_ref(v_a_u2082_496_);
lean_dec_ref(v_a_u2081_495_);
return v___x_505_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3(void){
_start:
{
lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; 
v___x_522_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__2));
v___x_523_ = lean_unsigned_to_nat(14u);
v___x_524_ = lean_unsigned_to_nat(22u);
v___x_525_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__1));
v___x_526_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__0));
v___x_527_ = l_mkPanicMessageWithDecl(v___x_526_, v___x_525_, v___x_524_, v___x_523_, v___x_522_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg(lean_object* v_upperBound_531_, lean_object* v_a_532_, lean_object* v___y_533_, lean_object* v___y_534_, uint8_t v_mode_535_, lean_object* v_a_536_, lean_object* v_b_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v_a_545_; uint8_t v___x_549_; 
v___x_549_ = lean_nat_dec_lt(v_a_536_, v_upperBound_531_);
if (v___x_549_ == 0)
{
lean_object* v___x_550_; 
lean_dec(v_a_536_);
v___x_550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_550_, 0, v_b_537_);
return v___x_550_;
}
else
{
lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v_isInstance_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
lean_dec_ref(v_b_537_);
v___x_551_ = l_Lean_Meta_instInhabitedParamInfo_default;
v___x_552_ = lean_array_get_borrowed(v___x_551_, v_a_532_, v_a_536_);
v_isInstance_553_ = lean_ctor_get_uint8(v___x_552_, sizeof(void*)*1 + 4);
v___x_554_ = lean_box(0);
v___x_555_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
if (v_isInstance_553_ == 0)
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_556_ = l_Lean_instInhabitedExpr;
v___x_557_ = lean_array_get_borrowed(v___x_556_, v___y_533_, v_a_536_);
v___x_558_ = lean_array_get_borrowed(v___x_556_, v___y_534_, v_a_536_);
lean_inc(v___x_558_);
lean_inc(v___x_557_);
v___x_559_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_535_, v___x_557_, v___x_558_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_);
if (lean_ptr_tag(v___x_559_) == 0)
{
lean_object* v_a_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_591_; 
v_a_560_ = lean_ctor_get(v___x_559_, 0);
v_isSharedCheck_591_ = !lean_is_exclusive(v___x_559_);
if (v_isSharedCheck_591_ == 0)
{
v___x_562_ = v___x_559_;
v_isShared_563_ = v_isSharedCheck_591_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_a_560_);
lean_dec(v___x_559_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_591_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
uint8_t v___x_564_; 
v___x_564_ = lean_unbox(v_a_560_);
if (v___x_564_ == 0)
{
lean_object* v___x_565_; 
lean_del_object(v___x_562_);
lean_inc(v___x_557_);
lean_inc(v___x_558_);
v___x_565_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_535_, v___x_558_, v___x_557_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_);
if (lean_ptr_tag(v___x_565_) == 0)
{
lean_object* v_a_566_; lean_object* v___x_568_; uint8_t v_isShared_569_; uint8_t v_isSharedCheck_576_; 
v_a_566_ = lean_ctor_get(v___x_565_, 0);
v_isSharedCheck_576_ = !lean_is_exclusive(v___x_565_);
if (v_isSharedCheck_576_ == 0)
{
v___x_568_ = v___x_565_;
v_isShared_569_ = v_isSharedCheck_576_;
goto v_resetjp_567_;
}
else
{
lean_inc(v_a_566_);
lean_dec(v___x_565_);
v___x_568_ = lean_box(0);
v_isShared_569_ = v_isSharedCheck_576_;
goto v_resetjp_567_;
}
v_resetjp_567_:
{
uint8_t v___x_570_; 
v___x_570_ = lean_unbox(v_a_566_);
lean_dec(v_a_566_);
if (v___x_570_ == 0)
{
lean_del_object(v___x_568_);
lean_dec(v_a_560_);
v_a_545_ = v___x_555_;
goto v___jp_544_;
}
else
{
lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_574_; 
lean_dec(v_a_536_);
v___x_571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_571_, 0, v_a_560_);
v___x_572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
lean_ctor_set(v___x_572_, 1, v___x_554_);
if (v_isShared_569_ == 0)
{
lean_ctor_set(v___x_568_, 0, v___x_572_);
v___x_574_ = v___x_568_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v___x_572_);
v___x_574_ = v_reuseFailAlloc_575_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
return v___x_574_;
}
}
}
}
else
{
lean_object* v_a_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_584_; 
lean_dec(v_a_560_);
lean_dec(v_a_536_);
v_a_577_ = lean_ctor_get(v___x_565_, 0);
v_isSharedCheck_584_ = !lean_is_exclusive(v___x_565_);
if (v_isSharedCheck_584_ == 0)
{
v___x_579_ = v___x_565_;
v_isShared_580_ = v_isSharedCheck_584_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_a_577_);
lean_dec(v___x_565_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_584_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_582_; 
if (v_isShared_580_ == 0)
{
v___x_582_ = v___x_579_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_a_577_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
return v___x_582_;
}
}
}
}
else
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_589_; 
lean_dec(v_a_560_);
lean_dec(v_a_536_);
v___x_585_ = lean_box(v___x_549_);
v___x_586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_586_, 0, v___x_585_);
v___x_587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
lean_ctor_set(v___x_587_, 1, v___x_554_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 0, v___x_587_);
v___x_589_ = v___x_562_;
goto v_reusejp_588_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v___x_587_);
v___x_589_ = v_reuseFailAlloc_590_;
goto v_reusejp_588_;
}
v_reusejp_588_:
{
return v___x_589_;
}
}
}
}
else
{
lean_object* v_a_592_; lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_599_; 
lean_dec(v_a_536_);
v_a_592_ = lean_ctor_get(v___x_559_, 0);
v_isSharedCheck_599_ = !lean_is_exclusive(v___x_559_);
if (v_isSharedCheck_599_ == 0)
{
v___x_594_ = v___x_559_;
v_isShared_595_ = v_isSharedCheck_599_;
goto v_resetjp_593_;
}
else
{
lean_inc(v_a_592_);
lean_dec(v___x_559_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_599_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
lean_object* v___x_597_; 
if (v_isShared_595_ == 0)
{
v___x_597_ = v___x_594_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_598_; 
v_reuseFailAlloc_598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_598_, 0, v_a_592_);
v___x_597_ = v_reuseFailAlloc_598_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
return v___x_597_;
}
}
}
}
else
{
v_a_545_ = v___x_555_;
goto v___jp_544_;
}
}
v___jp_544_:
{
lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_546_ = lean_unsigned_to_nat(1u);
v___x_547_ = lean_nat_add(v_a_536_, v___x_546_);
lean_dec(v_a_536_);
lean_inc_ref(v_a_545_);
v_a_536_ = v___x_547_;
v_b_537_ = v_a_545_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg(lean_object* v_upperBound_600_, lean_object* v___y_601_, lean_object* v___y_602_, uint8_t v_mode_603_, lean_object* v_a_604_, lean_object* v_b_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
uint8_t v___x_612_; 
v___x_612_ = lean_nat_dec_lt(v_a_604_, v_upperBound_600_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; 
lean_dec(v_a_604_);
v___x_613_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_613_, 0, v_b_605_);
return v___x_613_;
}
else
{
lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; 
lean_dec_ref(v_b_605_);
v___x_614_ = l_Lean_instInhabitedExpr;
v___x_615_ = lean_box(0);
v___x_616_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
v___x_617_ = lean_array_get_borrowed(v___x_614_, v___y_601_, v_a_604_);
v___x_618_ = lean_array_get_borrowed(v___x_614_, v___y_602_, v_a_604_);
lean_inc(v___x_618_);
lean_inc(v___x_617_);
v___x_619_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_603_, v___x_617_, v___x_618_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
if (lean_ptr_tag(v___x_619_) == 0)
{
lean_object* v_a_620_; lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_654_; 
v_a_620_ = lean_ctor_get(v___x_619_, 0);
v_isSharedCheck_654_ = !lean_is_exclusive(v___x_619_);
if (v_isSharedCheck_654_ == 0)
{
v___x_622_ = v___x_619_;
v_isShared_623_ = v_isSharedCheck_654_;
goto v_resetjp_621_;
}
else
{
lean_inc(v_a_620_);
lean_dec(v___x_619_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_654_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
uint8_t v___x_624_; 
v___x_624_ = lean_unbox(v_a_620_);
if (v___x_624_ == 0)
{
lean_object* v___x_625_; 
lean_del_object(v___x_622_);
lean_inc(v___x_617_);
lean_inc(v___x_618_);
v___x_625_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_603_, v___x_618_, v___x_617_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_);
if (lean_ptr_tag(v___x_625_) == 0)
{
lean_object* v_a_626_; lean_object* v___x_628_; uint8_t v_isShared_629_; uint8_t v_isSharedCheck_639_; 
v_a_626_ = lean_ctor_get(v___x_625_, 0);
v_isSharedCheck_639_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_639_ == 0)
{
v___x_628_ = v___x_625_;
v_isShared_629_ = v_isSharedCheck_639_;
goto v_resetjp_627_;
}
else
{
lean_inc(v_a_626_);
lean_dec(v___x_625_);
v___x_628_ = lean_box(0);
v_isShared_629_ = v_isSharedCheck_639_;
goto v_resetjp_627_;
}
v_resetjp_627_:
{
uint8_t v___x_630_; 
v___x_630_ = lean_unbox(v_a_626_);
lean_dec(v_a_626_);
if (v___x_630_ == 0)
{
lean_object* v___x_631_; lean_object* v___x_632_; 
lean_del_object(v___x_628_);
lean_dec(v_a_620_);
v___x_631_ = lean_unsigned_to_nat(1u);
v___x_632_ = lean_nat_add(v_a_604_, v___x_631_);
lean_dec(v_a_604_);
v_a_604_ = v___x_632_;
v_b_605_ = v___x_616_;
goto _start;
}
else
{
lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_637_; 
lean_dec(v_a_604_);
v___x_634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_634_, 0, v_a_620_);
v___x_635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_635_, 0, v___x_634_);
lean_ctor_set(v___x_635_, 1, v___x_615_);
if (v_isShared_629_ == 0)
{
lean_ctor_set(v___x_628_, 0, v___x_635_);
v___x_637_ = v___x_628_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_635_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
}
else
{
lean_object* v_a_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_647_; 
lean_dec(v_a_620_);
lean_dec(v_a_604_);
v_a_640_ = lean_ctor_get(v___x_625_, 0);
v_isSharedCheck_647_ = !lean_is_exclusive(v___x_625_);
if (v_isSharedCheck_647_ == 0)
{
v___x_642_ = v___x_625_;
v_isShared_643_ = v_isSharedCheck_647_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_a_640_);
lean_dec(v___x_625_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_647_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
lean_object* v___x_645_; 
if (v_isShared_643_ == 0)
{
v___x_645_ = v___x_642_;
goto v_reusejp_644_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v_a_640_);
v___x_645_ = v_reuseFailAlloc_646_;
goto v_reusejp_644_;
}
v_reusejp_644_:
{
return v___x_645_;
}
}
}
}
else
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_652_; 
lean_dec(v_a_620_);
lean_dec(v_a_604_);
v___x_648_ = lean_box(v___x_612_);
v___x_649_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_649_, 0, v___x_648_);
v___x_650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_650_, 0, v___x_649_);
lean_ctor_set(v___x_650_, 1, v___x_615_);
if (v_isShared_623_ == 0)
{
lean_ctor_set(v___x_622_, 0, v___x_650_);
v___x_652_ = v___x_622_;
goto v_reusejp_651_;
}
else
{
lean_object* v_reuseFailAlloc_653_; 
v_reuseFailAlloc_653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_653_, 0, v___x_650_);
v___x_652_ = v_reuseFailAlloc_653_;
goto v_reusejp_651_;
}
v_reusejp_651_:
{
return v___x_652_;
}
}
}
}
else
{
lean_object* v_a_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_662_; 
lean_dec(v_a_604_);
v_a_655_ = lean_ctor_get(v___x_619_, 0);
v_isSharedCheck_662_ = !lean_is_exclusive(v___x_619_);
if (v_isSharedCheck_662_ == 0)
{
v___x_657_ = v___x_619_;
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_a_655_);
lean_dec(v___x_619_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_662_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v___x_660_; 
if (v_isShared_658_ == 0)
{
v___x_660_ = v___x_657_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_661_; 
v_reuseFailAlloc_661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_661_, 0, v_a_655_);
v___x_660_ = v_reuseFailAlloc_661_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
return v___x_660_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp(uint8_t v_mode_665_, lean_object* v_a_666_, lean_object* v_b_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_){
_start:
{
lean_object* v_aFn_674_; lean_object* v_bFn_675_; lean_object* v___x_676_; 
v_aFn_674_ = l_Lean_Expr_getAppFn(v_a_666_);
v_bFn_675_ = l_Lean_Expr_getAppFn(v_b_667_);
lean_inc_ref(v_bFn_675_);
lean_inc_ref(v_aFn_674_);
v___x_676_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_665_, v_aFn_674_, v_bFn_675_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_);
if (lean_ptr_tag(v___x_676_) == 0)
{
lean_object* v_a_677_; lean_object* v___x_679_; uint8_t v_isShared_680_; uint8_t v_isSharedCheck_777_; 
v_a_677_ = lean_ctor_get(v___x_676_, 0);
v_isSharedCheck_777_ = !lean_is_exclusive(v___x_676_);
if (v_isSharedCheck_777_ == 0)
{
v___x_679_ = v___x_676_;
v_isShared_680_ = v_isSharedCheck_777_;
goto v_resetjp_678_;
}
else
{
lean_inc(v_a_677_);
lean_dec(v___x_676_);
v___x_679_ = lean_box(0);
v_isShared_680_ = v_isSharedCheck_777_;
goto v_resetjp_678_;
}
v_resetjp_678_:
{
uint8_t v___x_681_; uint8_t v___x_682_; 
v___x_681_ = 1;
v___x_682_ = lean_unbox(v_a_677_);
if (v___x_682_ == 0)
{
lean_object* v___x_683_; 
lean_inc_ref(v_aFn_674_);
v___x_683_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_665_, v_bFn_675_, v_aFn_674_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_);
if (lean_ptr_tag(v___x_683_) == 0)
{
lean_object* v_a_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_772_; 
v_a_684_ = lean_ctor_get(v___x_683_, 0);
v_isSharedCheck_772_ = !lean_is_exclusive(v___x_683_);
if (v_isSharedCheck_772_ == 0)
{
v___x_686_ = v___x_683_;
v_isShared_687_ = v_isSharedCheck_772_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_a_684_);
lean_dec(v___x_683_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_772_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___y_689_; lean_object* v___y_690_; lean_object* v___y_759_; uint8_t v___x_764_; 
v___x_764_ = lean_unbox(v_a_684_);
lean_dec(v_a_684_);
if (v___x_764_ == 0)
{
uint8_t v___x_765_; 
lean_del_object(v___x_679_);
lean_dec(v_a_677_);
v___x_765_ = l_Lean_Expr_isApp(v_a_666_);
if (v___x_765_ == 0)
{
lean_object* v___x_766_; 
v___x_766_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0));
v___y_759_ = v___x_766_;
goto v___jp_758_;
}
else
{
lean_object* v___x_767_; lean_object* v___x_768_; 
v___x_767_ = l_Lean_Expr_getAppNumArgs(v_a_666_);
v___x_768_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_767_, v_a_666_);
lean_dec(v___x_767_);
v___y_759_ = v___x_768_;
goto v___jp_758_;
}
}
else
{
lean_object* v___x_770_; 
lean_del_object(v___x_686_);
lean_dec_ref(v_aFn_674_);
if (v_isShared_680_ == 0)
{
v___x_770_ = v___x_679_;
goto v_reusejp_769_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_a_677_);
v___x_770_ = v_reuseFailAlloc_771_;
goto v_reusejp_769_;
}
v_reusejp_769_:
{
return v___x_770_;
}
}
v___jp_688_:
{
lean_object* v___x_691_; lean_object* v___x_692_; uint8_t v___x_693_; 
v___x_691_ = lean_array_get_size(v___y_689_);
v___x_692_ = lean_array_get_size(v___y_690_);
v___x_693_ = lean_nat_dec_lt(v___x_691_, v___x_692_);
if (v___x_693_ == 0)
{
uint8_t v___x_694_; 
v___x_694_ = lean_nat_dec_lt(v___x_692_, v___x_691_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; 
lean_del_object(v___x_686_);
v___x_695_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo(v_aFn_674_, v___x_691_, v_a_669_, v_a_670_, v_a_671_, v_a_672_);
if (lean_ptr_tag(v___x_695_) == 0)
{
lean_object* v_a_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; 
v_a_696_ = lean_ctor_get(v___x_695_, 0);
lean_inc(v_a_696_);
lean_dec_ref_known(v___x_695_, 1);
v___x_697_ = lean_array_get_size(v_a_696_);
v___x_698_ = lean_unsigned_to_nat(0u);
v___x_699_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
v___x_700_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg(v___x_697_, v_a_696_, v___y_689_, v___y_690_, v_mode_665_, v___x_698_, v___x_699_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_);
lean_dec(v_a_696_);
if (lean_ptr_tag(v___x_700_) == 0)
{
lean_object* v_a_701_; lean_object* v___x_703_; uint8_t v_isShared_704_; uint8_t v_isSharedCheck_733_; 
v_a_701_ = lean_ctor_get(v___x_700_, 0);
v_isSharedCheck_733_ = !lean_is_exclusive(v___x_700_);
if (v_isSharedCheck_733_ == 0)
{
v___x_703_ = v___x_700_;
v_isShared_704_ = v_isSharedCheck_733_;
goto v_resetjp_702_;
}
else
{
lean_inc(v_a_701_);
lean_dec(v___x_700_);
v___x_703_ = lean_box(0);
v_isShared_704_ = v_isSharedCheck_733_;
goto v_resetjp_702_;
}
v_resetjp_702_:
{
lean_object* v_fst_705_; 
v_fst_705_ = lean_ctor_get(v_a_701_, 0);
lean_inc(v_fst_705_);
lean_dec(v_a_701_);
if (!lean_is_scalar(v_fst_705_))
{
lean_object* v_val_729_; lean_object* v___x_731_; 
lean_dec_ref(v___y_690_);
lean_dec_ref(v___y_689_);
v_val_729_ = lean_ctor_get(v_fst_705_, 0);
lean_inc(v_val_729_);
lean_dec_ref_known(v_fst_705_, 1);
if (v_isShared_704_ == 0)
{
lean_ctor_set(v___x_703_, 0, v_val_729_);
v___x_731_ = v___x_703_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v_val_729_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
return v___x_731_;
}
}
else
{
lean_object* v___x_706_; 
lean_del_object(v___x_703_);
v___x_706_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg(v___x_691_, v___y_689_, v___y_690_, v_mode_665_, v___x_697_, v___x_699_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_);
lean_dec_ref(v___y_690_);
lean_dec_ref(v___y_689_);
if (lean_ptr_tag(v___x_706_) == 0)
{
lean_object* v_a_707_; lean_object* v___x_709_; uint8_t v_isShared_710_; uint8_t v_isSharedCheck_720_; 
v_a_707_ = lean_ctor_get(v___x_706_, 0);
v_isSharedCheck_720_ = !lean_is_exclusive(v___x_706_);
if (v_isSharedCheck_720_ == 0)
{
v___x_709_ = v___x_706_;
v_isShared_710_ = v_isSharedCheck_720_;
goto v_resetjp_708_;
}
else
{
lean_inc(v_a_707_);
lean_dec(v___x_706_);
v___x_709_ = lean_box(0);
v_isShared_710_ = v_isSharedCheck_720_;
goto v_resetjp_708_;
}
v_resetjp_708_:
{
lean_object* v_fst_711_; 
v_fst_711_ = lean_ctor_get(v_a_707_, 0);
lean_inc(v_fst_711_);
lean_dec(v_a_707_);
if (!lean_is_scalar(v_fst_711_))
{
lean_object* v_val_716_; lean_object* v___x_718_; 
v_val_716_ = lean_ctor_get(v_fst_711_, 0);
lean_inc(v_val_716_);
lean_dec_ref_known(v_fst_711_, 1);
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 0, v_val_716_);
v___x_718_ = v___x_709_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v_val_716_);
v___x_718_ = v_reuseFailAlloc_719_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
return v___x_718_;
}
}
else
{
lean_object* v___x_712_; lean_object* v___x_714_; 
v___x_712_ = lean_box(v___x_694_);
if (v_isShared_710_ == 0)
{
lean_ctor_set(v___x_709_, 0, v___x_712_);
v___x_714_ = v___x_709_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_715_; 
v_reuseFailAlloc_715_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_715_, 0, v___x_712_);
v___x_714_ = v_reuseFailAlloc_715_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
return v___x_714_;
}
}
}
}
else
{
lean_object* v_a_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_728_; 
v_a_721_ = lean_ctor_get(v___x_706_, 0);
v_isSharedCheck_728_ = !lean_is_exclusive(v___x_706_);
if (v_isSharedCheck_728_ == 0)
{
v___x_723_ = v___x_706_;
v_isShared_724_ = v_isSharedCheck_728_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_a_721_);
lean_dec(v___x_706_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_728_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v___x_726_; 
if (v_isShared_724_ == 0)
{
v___x_726_ = v___x_723_;
goto v_reusejp_725_;
}
else
{
lean_object* v_reuseFailAlloc_727_; 
v_reuseFailAlloc_727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_727_, 0, v_a_721_);
v___x_726_ = v_reuseFailAlloc_727_;
goto v_reusejp_725_;
}
v_reusejp_725_:
{
return v___x_726_;
}
}
}
}
}
}
else
{
lean_object* v_a_734_; lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_741_; 
lean_dec_ref(v___y_690_);
lean_dec_ref(v___y_689_);
v_a_734_ = lean_ctor_get(v___x_700_, 0);
v_isSharedCheck_741_ = !lean_is_exclusive(v___x_700_);
if (v_isSharedCheck_741_ == 0)
{
v___x_736_ = v___x_700_;
v_isShared_737_ = v_isSharedCheck_741_;
goto v_resetjp_735_;
}
else
{
lean_inc(v_a_734_);
lean_dec(v___x_700_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_741_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
lean_object* v___x_739_; 
if (v_isShared_737_ == 0)
{
v___x_739_ = v___x_736_;
goto v_reusejp_738_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v_a_734_);
v___x_739_ = v_reuseFailAlloc_740_;
goto v_reusejp_738_;
}
v_reusejp_738_:
{
return v___x_739_;
}
}
}
}
else
{
lean_object* v_a_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_749_; 
lean_dec_ref(v___y_690_);
lean_dec_ref(v___y_689_);
v_a_742_ = lean_ctor_get(v___x_695_, 0);
v_isSharedCheck_749_ = !lean_is_exclusive(v___x_695_);
if (v_isSharedCheck_749_ == 0)
{
v___x_744_ = v___x_695_;
v_isShared_745_ = v_isSharedCheck_749_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_a_742_);
lean_dec(v___x_695_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_749_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_747_; 
if (v_isShared_745_ == 0)
{
v___x_747_ = v___x_744_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v_a_742_);
v___x_747_ = v_reuseFailAlloc_748_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
return v___x_747_;
}
}
}
}
else
{
lean_object* v___x_750_; lean_object* v___x_752_; 
lean_dec_ref(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec_ref(v_aFn_674_);
v___x_750_ = lean_box(v___x_693_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 0, v___x_750_);
v___x_752_ = v___x_686_;
goto v_reusejp_751_;
}
else
{
lean_object* v_reuseFailAlloc_753_; 
v_reuseFailAlloc_753_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_753_, 0, v___x_750_);
v___x_752_ = v_reuseFailAlloc_753_;
goto v_reusejp_751_;
}
v_reusejp_751_:
{
return v___x_752_;
}
}
}
else
{
lean_object* v___x_754_; lean_object* v___x_756_; 
lean_dec_ref(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec_ref(v_aFn_674_);
v___x_754_ = lean_box(v___x_681_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 0, v___x_754_);
v___x_756_ = v___x_686_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v___x_754_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
v___jp_758_:
{
uint8_t v___x_760_; 
v___x_760_ = l_Lean_Expr_isApp(v_b_667_);
if (v___x_760_ == 0)
{
lean_object* v___x_761_; 
v___x_761_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0));
v___y_689_ = v___y_759_;
v___y_690_ = v___x_761_;
goto v___jp_688_;
}
else
{
lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_762_ = l_Lean_Expr_getAppNumArgs(v_b_667_);
v___x_763_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_762_, v_b_667_);
lean_dec(v___x_762_);
v___y_689_ = v___y_759_;
v___y_690_ = v___x_763_;
goto v___jp_688_;
}
}
}
}
else
{
lean_del_object(v___x_679_);
lean_dec(v_a_677_);
lean_dec_ref(v_aFn_674_);
return v___x_683_;
}
}
else
{
lean_object* v___x_773_; lean_object* v___x_775_; 
lean_dec(v_a_677_);
lean_dec_ref(v_bFn_675_);
lean_dec_ref(v_aFn_674_);
v___x_773_ = lean_box(v___x_681_);
if (v_isShared_680_ == 0)
{
lean_ctor_set(v___x_679_, 0, v___x_773_);
v___x_775_ = v___x_679_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v___x_773_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
}
}
else
{
lean_dec_ref(v_bFn_675_);
lean_dec_ref(v_aFn_674_);
return v___x_676_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7(void){
_start:
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; 
v___x_781_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__6));
v___x_782_ = lean_unsigned_to_nat(27u);
v___x_783_ = lean_unsigned_to_nat(161u);
v___x_784_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__5));
v___x_785_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__4));
v___x_786_ = l_mkPanicMessageWithDecl(v___x_785_, v___x_784_, v___x_783_, v___x_782_, v___x_781_);
return v___x_786_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor(uint8_t v_mode_787_, lean_object* v_a_788_, lean_object* v_b_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_, lean_object* v_a_794_){
_start:
{
lean_object* v_d_797_; lean_object* v_e_798_; lean_object* v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; lean_object* v___y_802_; lean_object* v___y_803_; 
switch(lean_ptr_tag(v_a_788_))
{
case 0:
{
lean_object* v_deBruijnIndex_807_; lean_object* v___x_808_; uint8_t v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; 
v_deBruijnIndex_807_ = lean_ctor_get(v_a_788_, 0);
lean_inc(v_deBruijnIndex_807_);
lean_dec_ref_known(v_a_788_, 1);
v___x_808_ = l_Lean_Expr_bvarIdx_x21(v_b_789_);
v___x_809_ = lean_nat_dec_lt(v_deBruijnIndex_807_, v___x_808_);
lean_dec(v___x_808_);
lean_dec(v_deBruijnIndex_807_);
v___x_810_ = lean_box(v___x_809_);
v___x_811_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_811_, 0, v___x_810_);
return v___x_811_;
}
case 1:
{
lean_object* v_fvarId_812_; lean_object* v___x_813_; 
v_fvarId_812_ = lean_ctor_get(v_a_788_, 0);
lean_inc(v_fvarId_812_);
lean_dec_ref_known(v_a_788_, 1);
v___x_813_ = l_Lean_FVarId_findDecl_x3f___redArg(v_fvarId_812_, v_a_791_);
lean_dec(v_fvarId_812_);
if (lean_ptr_tag(v___x_813_) == 0)
{
lean_object* v_a_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v_a_814_ = lean_ctor_get(v___x_813_, 0);
lean_inc(v_a_814_);
lean_dec_ref_known(v___x_813_, 1);
v___x_815_ = l_Lean_Expr_fvarId_x21(v_b_789_);
v___x_816_ = l_Lean_FVarId_findDecl_x3f___redArg(v___x_815_, v_a_791_);
lean_dec(v___x_815_);
if (lean_ptr_tag(v___x_816_) == 0)
{
lean_object* v_a_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_839_; 
v_a_817_ = lean_ctor_get(v___x_816_, 0);
v_isSharedCheck_839_ = !lean_is_exclusive(v___x_816_);
if (v_isSharedCheck_839_ == 0)
{
v___x_819_ = v___x_816_;
v_isShared_820_ = v_isSharedCheck_839_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_a_817_);
lean_dec(v___x_816_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_839_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___y_822_; lean_object* v___y_823_; lean_object* v___y_831_; 
if (!lean_is_scalar(v_a_814_))
{
lean_object* v_val_838_; 
v_val_838_ = lean_ctor_get(v_a_814_, 0);
lean_inc(v_val_838_);
lean_dec_ref_known(v_a_814_, 1);
v___y_831_ = v_val_838_;
goto v___jp_830_;
}
else
{
lean_object* v___x_836_; lean_object* v___x_837_; 
v___x_836_ = lean_obj_once(&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3, &l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3_once, _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3);
v___x_837_ = l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__2(v___x_836_);
v___y_831_ = v___x_837_;
goto v___jp_830_;
}
v___jp_821_:
{
lean_object* v___x_824_; uint8_t v___x_825_; lean_object* v___x_826_; lean_object* v___x_828_; 
v___x_824_ = l_Lean_LocalDecl_index(v___y_823_);
lean_dec_ref(v___y_823_);
v___x_825_ = lean_nat_dec_lt(v___y_822_, v___x_824_);
lean_dec(v___x_824_);
lean_dec(v___y_822_);
v___x_826_ = lean_box(v___x_825_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 0, v___x_826_);
v___x_828_ = v___x_819_;
goto v_reusejp_827_;
}
else
{
lean_object* v_reuseFailAlloc_829_; 
v_reuseFailAlloc_829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_829_, 0, v___x_826_);
v___x_828_ = v_reuseFailAlloc_829_;
goto v_reusejp_827_;
}
v_reusejp_827_:
{
return v___x_828_;
}
}
v___jp_830_:
{
lean_object* v___x_832_; 
v___x_832_ = l_Lean_LocalDecl_index(v___y_831_);
lean_dec_ref(v___y_831_);
if (!lean_is_scalar(v_a_817_))
{
lean_object* v_val_835_; 
v_val_835_ = lean_ctor_get(v_a_817_, 0);
lean_inc(v_val_835_);
lean_dec_ref_known(v_a_817_, 1);
v___y_822_ = v___x_832_;
v___y_823_ = v_val_835_;
goto v___jp_821_;
}
else
{
lean_object* v___x_833_; lean_object* v___x_834_; 
v___x_833_ = lean_obj_once(&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3, &l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3_once, _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__3);
v___x_834_ = l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__2(v___x_833_);
v___y_822_ = v___x_832_;
v___y_823_ = v___x_834_;
goto v___jp_821_;
}
}
}
}
else
{
lean_object* v_a_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_847_; 
lean_dec(v_a_814_);
v_a_840_ = lean_ctor_get(v___x_816_, 0);
v_isSharedCheck_847_ = !lean_is_exclusive(v___x_816_);
if (v_isSharedCheck_847_ == 0)
{
v___x_842_ = v___x_816_;
v_isShared_843_ = v_isSharedCheck_847_;
goto v_resetjp_841_;
}
else
{
lean_inc(v_a_840_);
lean_dec(v___x_816_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_847_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v___x_845_; 
if (v_isShared_843_ == 0)
{
v___x_845_ = v___x_842_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v_a_840_);
v___x_845_ = v_reuseFailAlloc_846_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
return v___x_845_;
}
}
}
}
else
{
lean_object* v_a_848_; lean_object* v___x_850_; uint8_t v_isShared_851_; uint8_t v_isSharedCheck_855_; 
v_a_848_ = lean_ctor_get(v___x_813_, 0);
v_isSharedCheck_855_ = !lean_is_exclusive(v___x_813_);
if (v_isSharedCheck_855_ == 0)
{
v___x_850_ = v___x_813_;
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
else
{
lean_inc(v_a_848_);
lean_dec(v___x_813_);
v___x_850_ = lean_box(0);
v_isShared_851_ = v_isSharedCheck_855_;
goto v_resetjp_849_;
}
v_resetjp_849_:
{
lean_object* v___x_853_; 
if (v_isShared_851_ == 0)
{
v___x_853_ = v___x_850_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v_a_848_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
}
case 2:
{
lean_object* v_mvarId_856_; lean_object* v___x_857_; uint8_t v___x_858_; lean_object* v___x_859_; lean_object* v___x_860_; 
v_mvarId_856_ = lean_ctor_get(v_a_788_, 0);
lean_inc(v_mvarId_856_);
lean_dec_ref_known(v_a_788_, 1);
v___x_857_ = l_Lean_Expr_mvarId_x21(v_b_789_);
v___x_858_ = l_Lean_Name_lt(v_mvarId_856_, v___x_857_);
lean_dec(v___x_857_);
lean_dec(v_mvarId_856_);
v___x_859_ = lean_box(v___x_858_);
v___x_860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_860_, 0, v___x_859_);
return v___x_860_;
}
case 3:
{
lean_object* v_u_861_; lean_object* v___x_862_; uint8_t v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; 
v_u_861_ = lean_ctor_get(v_a_788_, 0);
lean_inc(v_u_861_);
lean_dec_ref_known(v_a_788_, 1);
v___x_862_ = l_Lean_Expr_sortLevel_x21(v_b_789_);
v___x_863_ = l_Lean_Level_normLt(v_u_861_, v___x_862_);
lean_dec(v___x_862_);
lean_dec(v_u_861_);
v___x_864_ = lean_box(v___x_863_);
v___x_865_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_865_, 0, v___x_864_);
return v___x_865_;
}
case 4:
{
lean_object* v_declName_866_; lean_object* v___x_867_; uint8_t v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; 
v_declName_866_ = lean_ctor_get(v_a_788_, 0);
lean_inc(v_declName_866_);
lean_dec_ref_known(v_a_788_, 2);
v___x_867_ = l_Lean_Expr_constName_x21(v_b_789_);
v___x_868_ = l_Lean_Name_lt(v_declName_866_, v___x_867_);
lean_dec(v___x_867_);
lean_dec(v_declName_866_);
v___x_869_ = lean_box(v___x_868_);
v___x_870_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_870_, 0, v___x_869_);
return v___x_870_;
}
case 5:
{
lean_object* v___x_871_; 
v___x_871_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp(v_mode_787_, v_a_788_, v_b_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
lean_dec_ref_known(v_a_788_, 2);
return v___x_871_;
}
case 8:
{
lean_object* v_value_872_; lean_object* v_body_873_; lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v_value_872_ = lean_ctor_get(v_a_788_, 2);
lean_inc_ref(v_value_872_);
v_body_873_ = lean_ctor_get(v_a_788_, 3);
lean_inc_ref(v_body_873_);
lean_dec_ref_known(v_a_788_, 4);
v___x_874_ = l_Lean_Expr_letValue_x21(v_b_789_);
v___x_875_ = l_Lean_Expr_letBody_x21(v_b_789_);
v___x_876_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair(v_mode_787_, v_value_872_, v_body_873_, v___x_874_, v___x_875_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
return v___x_876_;
}
case 9:
{
lean_object* v_a_877_; lean_object* v___x_878_; uint8_t v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; 
v_a_877_ = lean_ctor_get(v_a_788_, 0);
lean_inc_ref(v_a_877_);
lean_dec_ref_known(v_a_788_, 1);
v___x_878_ = l_Lean_Expr_litValue_x21(v_b_789_);
v___x_879_ = l_Lean_Literal_lt(v_a_877_, v___x_878_);
lean_dec_ref(v___x_878_);
lean_dec_ref(v_a_877_);
v___x_880_ = lean_box(v___x_879_);
v___x_881_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_881_, 0, v___x_880_);
return v___x_881_;
}
case 10:
{
lean_object* v___x_882_; lean_object* v___x_883_; 
lean_dec_ref_known(v_a_788_, 2);
v___x_882_ = lean_obj_once(&l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7, &l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7_once, _init_l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___closed__7);
v___x_883_ = l_panic___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor_spec__3(v___x_882_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
return v___x_883_;
}
case 11:
{
lean_object* v_idx_884_; lean_object* v_struct_885_; lean_object* v___x_886_; uint8_t v___x_887_; 
v_idx_884_ = lean_ctor_get(v_a_788_, 1);
lean_inc(v_idx_884_);
v_struct_885_ = lean_ctor_get(v_a_788_, 2);
lean_inc_ref(v_struct_885_);
lean_dec_ref_known(v_a_788_, 3);
v___x_886_ = l_Lean_Expr_projIdx_x21(v_b_789_);
v___x_887_ = lean_nat_dec_eq(v_idx_884_, v___x_886_);
if (v___x_887_ == 0)
{
uint8_t v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
lean_dec_ref(v_struct_885_);
v___x_888_ = lean_nat_dec_lt(v_idx_884_, v___x_886_);
lean_dec(v___x_886_);
lean_dec(v_idx_884_);
v___x_889_ = lean_box(v___x_888_);
v___x_890_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_890_, 0, v___x_889_);
return v___x_890_;
}
else
{
lean_object* v___x_891_; lean_object* v___x_892_; 
lean_dec(v___x_886_);
lean_dec(v_idx_884_);
v___x_891_ = l_Lean_Expr_projExpr_x21(v_b_789_);
v___x_892_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_787_, v_struct_885_, v___x_891_, v_a_790_, v_a_791_, v_a_792_, v_a_793_, v_a_794_);
return v___x_892_;
}
}
default: 
{
lean_object* v_binderType_893_; lean_object* v_body_894_; 
v_binderType_893_ = lean_ctor_get(v_a_788_, 1);
lean_inc_ref(v_binderType_893_);
v_body_894_ = lean_ctor_get(v_a_788_, 2);
lean_inc_ref(v_body_894_);
lean_dec_ref(v_a_788_);
v_d_797_ = v_binderType_893_;
v_e_798_ = v_body_894_;
v___y_799_ = v_a_790_;
v___y_800_ = v_a_791_;
v___y_801_ = v_a_792_;
v___y_802_ = v_a_793_;
v___y_803_ = v_a_794_;
goto v___jp_796_;
}
}
v___jp_796_:
{
lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_804_ = l_Lean_Expr_bindingDomain_x21(v_b_789_);
v___x_805_ = l_Lean_Expr_bindingBody_x21(v_b_789_);
v___x_806_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair(v_mode_787_, v_d_797_, v_e_798_, v___x_804_, v___x_805_, v___y_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
return v___x_806_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo(uint8_t v_mode_895_, lean_object* v_a_896_, lean_object* v_b_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_){
_start:
{
lean_object* v___x_904_; lean_object* v___x_905_; 
v___x_904_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___closed__0));
v___x_905_ = l_Lean_Core_checkSystem(v___x_904_, v_a_901_, v_a_902_);
if (lean_ptr_tag(v___x_905_) == 0)
{
lean_object* v___x_906_; 
lean_dec_ref_known(v___x_905_, 1);
lean_inc_ref(v_a_896_);
lean_inc_ref(v_b_897_);
v___x_906_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe(v_mode_895_, v_b_897_, v_a_896_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
if (lean_ptr_tag(v___x_906_) == 0)
{
lean_object* v_a_907_; uint8_t v___x_908_; uint8_t v___x_909_; 
v_a_907_ = lean_ctor_get(v___x_906_, 0);
v___x_908_ = 1;
v___x_909_ = lean_unbox(v_a_907_);
if (v___x_909_ == 0)
{
uint8_t v___x_910_; uint8_t v___x_911_; uint8_t v___x_912_; 
v___x_910_ = l_Lean_Expr_ctorWeight(v_b_897_);
v___x_911_ = l_Lean_Expr_ctorWeight(v_a_896_);
v___x_912_ = lean_uint8_dec_lt(v___x_910_, v___x_911_);
if (v___x_912_ == 0)
{
lean_object* v___x_913_; 
lean_dec_ref_known(v___x_906_, 1);
lean_inc_ref(v_b_897_);
lean_inc_ref(v_a_896_);
v___x_913_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt(v_mode_895_, v_a_896_, v_b_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
if (lean_ptr_tag(v___x_913_) == 0)
{
lean_object* v_a_914_; lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_929_; 
v_a_914_ = lean_ctor_get(v___x_913_, 0);
v_isSharedCheck_929_ = !lean_is_exclusive(v___x_913_);
if (v_isSharedCheck_929_ == 0)
{
v___x_916_ = v___x_913_;
v_isShared_917_ = v_isSharedCheck_929_;
goto v_resetjp_915_;
}
else
{
lean_inc(v_a_914_);
lean_dec(v___x_913_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_929_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
uint8_t v___x_918_; 
v___x_918_ = lean_unbox(v_a_914_);
lean_dec(v_a_914_);
if (v___x_918_ == 0)
{
lean_object* v___x_919_; lean_object* v___x_921_; 
lean_dec_ref(v_b_897_);
lean_dec_ref(v_a_896_);
v___x_919_ = lean_box(v___x_912_);
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 0, v___x_919_);
v___x_921_ = v___x_916_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v___x_919_);
v___x_921_ = v_reuseFailAlloc_922_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
return v___x_921_;
}
}
else
{
uint8_t v___x_923_; 
v___x_923_ = lean_uint8_dec_lt(v___x_911_, v___x_910_);
if (v___x_923_ == 0)
{
lean_object* v___x_924_; 
lean_del_object(v___x_916_);
v___x_924_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor(v_mode_895_, v_a_896_, v_b_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
lean_dec_ref(v_b_897_);
return v___x_924_;
}
else
{
lean_object* v___x_925_; lean_object* v___x_927_; 
lean_dec_ref(v_b_897_);
lean_dec_ref(v_a_896_);
v___x_925_ = lean_box(v___x_908_);
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 0, v___x_925_);
v___x_927_ = v___x_916_;
goto v_reusejp_926_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v___x_925_);
v___x_927_ = v_reuseFailAlloc_928_;
goto v_reusejp_926_;
}
v_reusejp_926_:
{
return v___x_927_;
}
}
}
}
}
else
{
lean_dec_ref(v_b_897_);
lean_dec_ref(v_a_896_);
return v___x_913_;
}
}
else
{
lean_dec_ref(v_b_897_);
lean_dec_ref(v_a_896_);
return v___x_906_;
}
}
else
{
lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_937_; 
lean_dec_ref(v_b_897_);
lean_dec_ref(v_a_896_);
v_isSharedCheck_937_ = !lean_is_exclusive(v___x_906_);
if (v_isSharedCheck_937_ == 0)
{
lean_object* v_unused_938_; 
v_unused_938_ = lean_ctor_get(v___x_906_, 0);
lean_dec(v_unused_938_);
v___x_931_ = v___x_906_;
v_isShared_932_ = v_isSharedCheck_937_;
goto v_resetjp_930_;
}
else
{
lean_dec(v___x_906_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_937_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v___x_933_; lean_object* v___x_935_; 
v___x_933_ = lean_box(v___x_908_);
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 0, v___x_933_);
v___x_935_ = v___x_931_;
goto v_reusejp_934_;
}
else
{
lean_object* v_reuseFailAlloc_936_; 
v_reuseFailAlloc_936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_936_, 0, v___x_933_);
v___x_935_ = v_reuseFailAlloc_936_;
goto v_reusejp_934_;
}
v_reusejp_934_:
{
return v___x_935_;
}
}
}
}
else
{
lean_dec_ref(v_b_897_);
lean_dec_ref(v_a_896_);
return v___x_906_;
}
}
else
{
lean_object* v_a_939_; lean_object* v___x_941_; uint8_t v_isShared_942_; uint8_t v_isSharedCheck_946_; 
lean_dec_ref(v_b_897_);
lean_dec_ref(v_a_896_);
v_a_939_ = lean_ctor_get(v___x_905_, 0);
v_isSharedCheck_946_ = !lean_is_exclusive(v___x_905_);
if (v_isSharedCheck_946_ == 0)
{
v___x_941_ = v___x_905_;
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
else
{
lean_inc(v_a_939_);
lean_dec(v___x_905_);
v___x_941_ = lean_box(0);
v_isShared_942_ = v_isSharedCheck_946_;
goto v_resetjp_940_;
}
v_resetjp_940_:
{
lean_object* v___x_944_; 
if (v_isShared_942_ == 0)
{
v___x_944_ = v___x_941_;
goto v_reusejp_943_;
}
else
{
lean_object* v_reuseFailAlloc_945_; 
v_reuseFailAlloc_945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_945_, 0, v_a_939_);
v___x_944_ = v_reuseFailAlloc_945_;
goto v_reusejp_943_;
}
v_reusejp_943_:
{
return v___x_944_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(uint8_t v_mode_947_, lean_object* v_a_948_, lean_object* v_b_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_){
_start:
{
uint8_t v___x_956_; 
v___x_956_ = lean_expr_eqv(v_a_948_, v_b_949_);
if (v___x_956_ == 0)
{
uint8_t v___x_957_; 
v___x_957_ = l_Lean_Expr_isMData(v_a_948_);
if (v___x_957_ == 0)
{
uint8_t v___x_958_; 
v___x_958_ = l_Lean_Expr_isMData(v_b_949_);
if (v___x_958_ == 0)
{
lean_object* v___x_959_; 
v___x_959_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce(v_mode_947_, v_a_948_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_);
if (lean_ptr_tag(v___x_959_) == 0)
{
lean_object* v_a_960_; lean_object* v___x_961_; 
v_a_960_ = lean_ctor_get(v___x_959_, 0);
lean_inc(v_a_960_);
lean_dec_ref_known(v___x_959_, 1);
v___x_961_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_reduce(v_mode_947_, v_b_949_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_);
if (lean_ptr_tag(v___x_961_) == 0)
{
lean_object* v_a_962_; lean_object* v___x_963_; 
v_a_962_ = lean_ctor_get(v___x_961_, 0);
lean_inc(v_a_962_);
lean_dec_ref_known(v___x_961_, 1);
v___x_963_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo(v_mode_947_, v_a_960_, v_a_962_, v_a_950_, v_a_951_, v_a_952_, v_a_953_, v_a_954_);
return v___x_963_;
}
else
{
lean_object* v_a_964_; lean_object* v___x_966_; uint8_t v_isShared_967_; uint8_t v_isSharedCheck_971_; 
lean_dec(v_a_960_);
v_a_964_ = lean_ctor_get(v___x_961_, 0);
v_isSharedCheck_971_ = !lean_is_exclusive(v___x_961_);
if (v_isSharedCheck_971_ == 0)
{
v___x_966_ = v___x_961_;
v_isShared_967_ = v_isSharedCheck_971_;
goto v_resetjp_965_;
}
else
{
lean_inc(v_a_964_);
lean_dec(v___x_961_);
v___x_966_ = lean_box(0);
v_isShared_967_ = v_isSharedCheck_971_;
goto v_resetjp_965_;
}
v_resetjp_965_:
{
lean_object* v___x_969_; 
if (v_isShared_967_ == 0)
{
v___x_969_ = v___x_966_;
goto v_reusejp_968_;
}
else
{
lean_object* v_reuseFailAlloc_970_; 
v_reuseFailAlloc_970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_970_, 0, v_a_964_);
v___x_969_ = v_reuseFailAlloc_970_;
goto v_reusejp_968_;
}
v_reusejp_968_:
{
return v___x_969_;
}
}
}
}
else
{
lean_object* v_a_972_; lean_object* v___x_974_; uint8_t v_isShared_975_; uint8_t v_isSharedCheck_979_; 
lean_dec_ref(v_b_949_);
v_a_972_ = lean_ctor_get(v___x_959_, 0);
v_isSharedCheck_979_ = !lean_is_exclusive(v___x_959_);
if (v_isSharedCheck_979_ == 0)
{
v___x_974_ = v___x_959_;
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
else
{
lean_inc(v_a_972_);
lean_dec(v___x_959_);
v___x_974_ = lean_box(0);
v_isShared_975_ = v_isSharedCheck_979_;
goto v_resetjp_973_;
}
v_resetjp_973_:
{
lean_object* v___x_977_; 
if (v_isShared_975_ == 0)
{
v___x_977_ = v___x_974_;
goto v_reusejp_976_;
}
else
{
lean_object* v_reuseFailAlloc_978_; 
v_reuseFailAlloc_978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_978_, 0, v_a_972_);
v___x_977_ = v_reuseFailAlloc_978_;
goto v_reusejp_976_;
}
v_reusejp_976_:
{
return v___x_977_;
}
}
}
}
else
{
lean_object* v___x_980_; 
v___x_980_ = l_Lean_Expr_mdataExpr_x21(v_b_949_);
lean_dec_ref(v_b_949_);
v_b_949_ = v___x_980_;
goto _start;
}
}
else
{
lean_object* v___x_982_; 
v___x_982_ = l_Lean_Expr_mdataExpr_x21(v_a_948_);
lean_dec_ref(v_a_948_);
v_a_948_ = v___x_982_;
goto _start;
}
}
else
{
uint8_t v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; 
lean_dec_ref(v_b_949_);
lean_dec_ref(v_a_948_);
v___x_984_ = 0;
v___x_985_ = lean_box(v___x_984_);
v___x_986_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_986_, 0, v___x_985_);
return v___x_986_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg(lean_object* v_upperBound_987_, lean_object* v_a_988_, lean_object* v_args_989_, uint8_t v_mode_990_, lean_object* v_b_991_, lean_object* v_a_992_, lean_object* v_b_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_){
_start:
{
lean_object* v_a_1001_; uint8_t v___x_1005_; 
v___x_1005_ = lean_nat_dec_lt(v_a_992_, v_upperBound_987_);
if (v___x_1005_ == 0)
{
lean_object* v___x_1006_; 
lean_dec(v_a_992_);
lean_dec_ref(v_b_991_);
v___x_1006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1006_, 0, v_b_993_);
return v___x_1006_;
}
else
{
lean_object* v___x_1007_; lean_object* v___x_1008_; uint8_t v_isInstance_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
lean_dec_ref(v_b_993_);
v___x_1007_ = l_Lean_Meta_instInhabitedParamInfo_default;
v___x_1008_ = lean_array_get_borrowed(v___x_1007_, v_a_988_, v_a_992_);
v_isInstance_1009_ = lean_ctor_get_uint8(v___x_1008_, sizeof(void*)*1 + 4);
v___x_1010_ = lean_box(0);
v___x_1011_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
if (v_isInstance_1009_ == 0)
{
lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; 
v___x_1012_ = l_Lean_instInhabitedExpr;
v___x_1013_ = lean_array_get_borrowed(v___x_1012_, v_args_989_, v_a_992_);
lean_inc_ref(v_b_991_);
lean_inc(v___x_1013_);
v___x_1014_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_990_, v___x_1013_, v_b_991_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
if (lean_ptr_tag(v___x_1014_) == 0)
{
lean_object* v_a_1015_; lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1025_; 
v_a_1015_ = lean_ctor_get(v___x_1014_, 0);
v_isSharedCheck_1025_ = !lean_is_exclusive(v___x_1014_);
if (v_isSharedCheck_1025_ == 0)
{
v___x_1017_ = v___x_1014_;
v_isShared_1018_ = v_isSharedCheck_1025_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_a_1015_);
lean_dec(v___x_1014_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1025_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
uint8_t v___x_1019_; 
v___x_1019_ = lean_unbox(v_a_1015_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1023_; 
lean_dec(v_a_992_);
lean_dec_ref(v_b_991_);
v___x_1020_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1020_, 0, v_a_1015_);
v___x_1021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1020_);
lean_ctor_set(v___x_1021_, 1, v___x_1010_);
if (v_isShared_1018_ == 0)
{
lean_ctor_set(v___x_1017_, 0, v___x_1021_);
v___x_1023_ = v___x_1017_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1024_; 
v_reuseFailAlloc_1024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1024_, 0, v___x_1021_);
v___x_1023_ = v_reuseFailAlloc_1024_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
return v___x_1023_;
}
}
else
{
lean_del_object(v___x_1017_);
lean_dec(v_a_1015_);
v_a_1001_ = v___x_1011_;
goto v___jp_1000_;
}
}
}
else
{
lean_object* v_a_1026_; lean_object* v___x_1028_; uint8_t v_isShared_1029_; uint8_t v_isSharedCheck_1033_; 
lean_dec(v_a_992_);
lean_dec_ref(v_b_991_);
v_a_1026_ = lean_ctor_get(v___x_1014_, 0);
v_isSharedCheck_1033_ = !lean_is_exclusive(v___x_1014_);
if (v_isSharedCheck_1033_ == 0)
{
v___x_1028_ = v___x_1014_;
v_isShared_1029_ = v_isSharedCheck_1033_;
goto v_resetjp_1027_;
}
else
{
lean_inc(v_a_1026_);
lean_dec(v___x_1014_);
v___x_1028_ = lean_box(0);
v_isShared_1029_ = v_isSharedCheck_1033_;
goto v_resetjp_1027_;
}
v_resetjp_1027_:
{
lean_object* v___x_1031_; 
if (v_isShared_1029_ == 0)
{
v___x_1031_ = v___x_1028_;
goto v_reusejp_1030_;
}
else
{
lean_object* v_reuseFailAlloc_1032_; 
v_reuseFailAlloc_1032_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1032_, 0, v_a_1026_);
v___x_1031_ = v_reuseFailAlloc_1032_;
goto v_reusejp_1030_;
}
v_reusejp_1030_:
{
return v___x_1031_;
}
}
}
}
else
{
v_a_1001_ = v___x_1011_;
goto v___jp_1000_;
}
}
v___jp_1000_:
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1002_ = lean_unsigned_to_nat(1u);
v___x_1003_ = lean_nat_add(v_a_992_, v___x_1002_);
lean_dec(v_a_992_);
lean_inc_ref(v_a_1001_);
v_a_992_ = v___x_1003_;
v_b_993_ = v_a_1001_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg(lean_object* v_upperBound_1034_, lean_object* v_args_1035_, uint8_t v_mode_1036_, lean_object* v_b_1037_, lean_object* v_a_1038_, lean_object* v_b_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_){
_start:
{
uint8_t v___x_1046_; 
v___x_1046_ = lean_nat_dec_lt(v_a_1038_, v_upperBound_1034_);
if (v___x_1046_ == 0)
{
lean_object* v___x_1047_; 
lean_dec(v_a_1038_);
lean_dec_ref(v_b_1037_);
v___x_1047_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1047_, 0, v_b_1039_);
return v___x_1047_;
}
else
{
lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; 
lean_dec_ref(v_b_1039_);
v___x_1048_ = lean_box(0);
v___x_1049_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
v___x_1050_ = lean_array_fget_borrowed(v_args_1035_, v_a_1038_);
lean_inc_ref(v_b_1037_);
lean_inc(v___x_1050_);
v___x_1051_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_1036_, v___x_1050_, v_b_1037_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_);
if (lean_ptr_tag(v___x_1051_) == 0)
{
lean_object* v_a_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1065_; 
v_a_1052_ = lean_ctor_get(v___x_1051_, 0);
v_isSharedCheck_1065_ = !lean_is_exclusive(v___x_1051_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_1054_ = v___x_1051_;
v_isShared_1055_ = v_isSharedCheck_1065_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_a_1052_);
lean_dec(v___x_1051_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1065_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
uint8_t v___x_1056_; 
v___x_1056_ = lean_unbox(v_a_1052_);
if (v___x_1056_ == 0)
{
lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1060_; 
lean_dec(v_a_1038_);
lean_dec_ref(v_b_1037_);
v___x_1057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1057_, 0, v_a_1052_);
v___x_1058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1057_);
lean_ctor_set(v___x_1058_, 1, v___x_1048_);
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 0, v___x_1058_);
v___x_1060_ = v___x_1054_;
goto v_reusejp_1059_;
}
else
{
lean_object* v_reuseFailAlloc_1061_; 
v_reuseFailAlloc_1061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1061_, 0, v___x_1058_);
v___x_1060_ = v_reuseFailAlloc_1061_;
goto v_reusejp_1059_;
}
v_reusejp_1059_:
{
return v___x_1060_;
}
}
else
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
lean_del_object(v___x_1054_);
lean_dec(v_a_1052_);
v___x_1062_ = lean_unsigned_to_nat(1u);
v___x_1063_ = lean_nat_add(v_a_1038_, v___x_1062_);
lean_dec(v_a_1038_);
v_a_1038_ = v___x_1063_;
v_b_1039_ = v___x_1049_;
goto _start;
}
}
}
else
{
lean_object* v_a_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1073_; 
lean_dec(v_a_1038_);
lean_dec_ref(v_b_1037_);
v_a_1066_ = lean_ctor_get(v___x_1051_, 0);
v_isSharedCheck_1073_ = !lean_is_exclusive(v___x_1051_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1068_ = v___x_1051_;
v_isShared_1069_ = v_isSharedCheck_1073_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_a_1066_);
lean_dec(v___x_1051_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1073_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v___x_1071_; 
if (v_isShared_1069_ == 0)
{
v___x_1071_ = v___x_1068_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_a_1066_);
v___x_1071_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
return v___x_1071_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt(uint8_t v_mode_1074_, lean_object* v_a_1075_, lean_object* v_b_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_){
_start:
{
lean_object* v_d_1084_; lean_object* v_e_1085_; lean_object* v___y_1086_; lean_object* v___y_1087_; lean_object* v___y_1088_; lean_object* v___y_1089_; lean_object* v___y_1090_; lean_object* v_f_1096_; lean_object* v_args_1097_; lean_object* v___y_1098_; lean_object* v___y_1099_; lean_object* v___y_1100_; lean_object* v___y_1101_; lean_object* v___y_1102_; 
switch(lean_ptr_tag(v_a_1075_))
{
case 11:
{
lean_object* v_struct_1160_; lean_object* v___x_1161_; 
v_struct_1160_ = lean_ctor_get(v_a_1075_, 2);
lean_inc_ref(v_struct_1160_);
lean_dec_ref_known(v_a_1075_, 3);
v___x_1161_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_1074_, v_struct_1160_, v_b_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
return v___x_1161_;
}
case 5:
{
lean_object* v___x_1162_; uint8_t v___x_1163_; 
v___x_1162_ = l_Lean_Expr_getAppFn(v_a_1075_);
v___x_1163_ = l_Lean_Expr_isApp(v_a_1075_);
if (v___x_1163_ == 0)
{
lean_object* v___x_1164_; 
lean_dec_ref_known(v_a_1075_, 2);
v___x_1164_ = ((lean_object*)(l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___closed__0));
v_f_1096_ = v___x_1162_;
v_args_1097_ = v___x_1164_;
v___y_1098_ = v_a_1077_;
v___y_1099_ = v_a_1078_;
v___y_1100_ = v_a_1079_;
v___y_1101_ = v_a_1080_;
v___y_1102_ = v_a_1081_;
goto v___jp_1095_;
}
else
{
lean_object* v___x_1165_; lean_object* v___x_1166_; 
v___x_1165_ = l_Lean_Expr_getAppNumArgs(v_a_1075_);
v___x_1166_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1165_, v_a_1075_);
lean_dec_ref_known(v_a_1075_, 2);
lean_dec(v___x_1165_);
v_f_1096_ = v___x_1162_;
v_args_1097_ = v___x_1166_;
v___y_1098_ = v_a_1077_;
v___y_1099_ = v_a_1078_;
v___y_1100_ = v_a_1079_;
v___y_1101_ = v_a_1080_;
v___y_1102_ = v_a_1081_;
goto v___jp_1095_;
}
}
case 6:
{
lean_object* v_binderType_1167_; lean_object* v_body_1168_; 
v_binderType_1167_ = lean_ctor_get(v_a_1075_, 1);
lean_inc_ref(v_binderType_1167_);
v_body_1168_ = lean_ctor_get(v_a_1075_, 2);
lean_inc_ref(v_body_1168_);
lean_dec_ref_known(v_a_1075_, 3);
v_d_1084_ = v_binderType_1167_;
v_e_1085_ = v_body_1168_;
v___y_1086_ = v_a_1077_;
v___y_1087_ = v_a_1078_;
v___y_1088_ = v_a_1079_;
v___y_1089_ = v_a_1080_;
v___y_1090_ = v_a_1081_;
goto v___jp_1083_;
}
case 7:
{
lean_object* v_binderType_1169_; lean_object* v_body_1170_; 
v_binderType_1169_ = lean_ctor_get(v_a_1075_, 1);
lean_inc_ref(v_binderType_1169_);
v_body_1170_ = lean_ctor_get(v_a_1075_, 2);
lean_inc_ref(v_body_1170_);
lean_dec_ref_known(v_a_1075_, 3);
v_d_1084_ = v_binderType_1169_;
v_e_1085_ = v_body_1170_;
v___y_1086_ = v_a_1077_;
v___y_1087_ = v_a_1078_;
v___y_1088_ = v_a_1079_;
v___y_1089_ = v_a_1080_;
v___y_1090_ = v_a_1081_;
goto v___jp_1083_;
}
case 8:
{
lean_object* v_value_1171_; lean_object* v_body_1172_; lean_object* v___x_1173_; 
v_value_1171_ = lean_ctor_get(v_a_1075_, 2);
lean_inc_ref(v_value_1171_);
v_body_1172_ = lean_ctor_get(v_a_1075_, 3);
lean_inc_ref(v_body_1172_);
lean_dec_ref_known(v_a_1075_, 4);
lean_inc_ref(v_b_1076_);
v___x_1173_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_1074_, v_value_1171_, v_b_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
if (lean_ptr_tag(v___x_1173_) == 0)
{
lean_object* v_a_1174_; uint8_t v___x_1175_; 
v_a_1174_ = lean_ctor_get(v___x_1173_, 0);
v___x_1175_ = lean_unbox(v_a_1174_);
if (v___x_1175_ == 0)
{
lean_dec_ref(v_body_1172_);
lean_dec_ref(v_b_1076_);
return v___x_1173_;
}
else
{
lean_object* v___x_1176_; 
lean_dec_ref_known(v___x_1173_, 1);
v___x_1176_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_1074_, v_body_1172_, v_b_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_);
return v___x_1176_;
}
}
else
{
lean_dec_ref(v_body_1172_);
lean_dec_ref(v_b_1076_);
return v___x_1173_;
}
}
default: 
{
uint8_t v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; 
lean_dec_ref(v_b_1076_);
lean_dec_ref(v_a_1075_);
v___x_1177_ = 1;
v___x_1178_ = lean_box(v___x_1177_);
v___x_1179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
return v___x_1179_;
}
}
v___jp_1083_:
{
lean_object* v___x_1091_; 
lean_inc_ref(v_b_1076_);
v___x_1091_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_1074_, v_d_1084_, v_b_1076_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
if (lean_ptr_tag(v___x_1091_) == 0)
{
lean_object* v_a_1092_; uint8_t v___x_1093_; 
v_a_1092_ = lean_ctor_get(v___x_1091_, 0);
v___x_1093_ = lean_unbox(v_a_1092_);
if (v___x_1093_ == 0)
{
lean_dec_ref(v_e_1085_);
lean_dec_ref(v_b_1076_);
return v___x_1091_;
}
else
{
lean_object* v___x_1094_; 
lean_dec_ref_known(v___x_1091_, 1);
v___x_1094_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_1074_, v_e_1085_, v_b_1076_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_);
return v___x_1094_;
}
}
else
{
lean_dec_ref(v_e_1085_);
lean_dec_ref(v_b_1076_);
return v___x_1091_;
}
}
v___jp_1095_:
{
lean_object* v___x_1103_; lean_object* v___x_1104_; 
v___x_1103_ = lean_array_get_size(v_args_1097_);
v___x_1104_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_getParamsInfo(v_f_1096_, v___x_1103_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_);
if (lean_ptr_tag(v___x_1104_) == 0)
{
lean_object* v_a_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v_a_1105_ = lean_ctor_get(v___x_1104_, 0);
lean_inc(v_a_1105_);
lean_dec_ref_known(v___x_1104_, 1);
v___x_1106_ = lean_array_get_size(v_a_1105_);
v___x_1107_ = lean_unsigned_to_nat(0u);
v___x_1108_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___closed__0));
lean_inc_ref(v_b_1076_);
v___x_1109_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg(v___x_1106_, v_a_1105_, v_args_1097_, v_mode_1074_, v_b_1076_, v___x_1107_, v___x_1108_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_);
lean_dec(v_a_1105_);
if (lean_ptr_tag(v___x_1109_) == 0)
{
lean_object* v_a_1110_; lean_object* v___x_1112_; uint8_t v_isShared_1113_; uint8_t v_isSharedCheck_1143_; 
v_a_1110_ = lean_ctor_get(v___x_1109_, 0);
v_isSharedCheck_1143_ = !lean_is_exclusive(v___x_1109_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_1112_ = v___x_1109_;
v_isShared_1113_ = v_isSharedCheck_1143_;
goto v_resetjp_1111_;
}
else
{
lean_inc(v_a_1110_);
lean_dec(v___x_1109_);
v___x_1112_ = lean_box(0);
v_isShared_1113_ = v_isSharedCheck_1143_;
goto v_resetjp_1111_;
}
v_resetjp_1111_:
{
lean_object* v_fst_1114_; 
v_fst_1114_ = lean_ctor_get(v_a_1110_, 0);
lean_inc(v_fst_1114_);
lean_dec(v_a_1110_);
if (!lean_is_scalar(v_fst_1114_))
{
lean_object* v_val_1139_; lean_object* v___x_1141_; 
lean_dec_ref(v_args_1097_);
lean_dec_ref(v_b_1076_);
v_val_1139_ = lean_ctor_get(v_fst_1114_, 0);
lean_inc(v_val_1139_);
lean_dec_ref_known(v_fst_1114_, 1);
if (v_isShared_1113_ == 0)
{
lean_ctor_set(v___x_1112_, 0, v_val_1139_);
v___x_1141_ = v___x_1112_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v_val_1139_);
v___x_1141_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
return v___x_1141_;
}
}
else
{
lean_object* v___x_1115_; 
lean_del_object(v___x_1112_);
v___x_1115_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg(v___x_1103_, v_args_1097_, v_mode_1074_, v_b_1076_, v___x_1106_, v___x_1108_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_);
lean_dec_ref(v_args_1097_);
if (lean_ptr_tag(v___x_1115_) == 0)
{
lean_object* v_a_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1130_; 
v_a_1116_ = lean_ctor_get(v___x_1115_, 0);
v_isSharedCheck_1130_ = !lean_is_exclusive(v___x_1115_);
if (v_isSharedCheck_1130_ == 0)
{
v___x_1118_ = v___x_1115_;
v_isShared_1119_ = v_isSharedCheck_1130_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_a_1116_);
lean_dec(v___x_1115_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1130_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v_fst_1120_; 
v_fst_1120_ = lean_ctor_get(v_a_1116_, 0);
lean_inc(v_fst_1120_);
lean_dec(v_a_1116_);
if (!lean_is_scalar(v_fst_1120_))
{
lean_object* v_val_1126_; lean_object* v___x_1128_; 
v_val_1126_ = lean_ctor_get(v_fst_1120_, 0);
lean_inc(v_val_1126_);
lean_dec_ref_known(v_fst_1120_, 1);
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 0, v_val_1126_);
v___x_1128_ = v___x_1118_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v_val_1126_);
v___x_1128_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
return v___x_1128_;
}
}
else
{
uint8_t v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1124_; 
v___x_1121_ = 1;
v___x_1122_ = lean_box(v___x_1121_);
if (v_isShared_1119_ == 0)
{
lean_ctor_set(v___x_1118_, 0, v___x_1122_);
v___x_1124_ = v___x_1118_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v___x_1122_);
v___x_1124_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
return v___x_1124_;
}
}
}
}
else
{
lean_object* v_a_1131_; lean_object* v___x_1133_; uint8_t v_isShared_1134_; uint8_t v_isSharedCheck_1138_; 
v_a_1131_ = lean_ctor_get(v___x_1115_, 0);
v_isSharedCheck_1138_ = !lean_is_exclusive(v___x_1115_);
if (v_isSharedCheck_1138_ == 0)
{
v___x_1133_ = v___x_1115_;
v_isShared_1134_ = v_isSharedCheck_1138_;
goto v_resetjp_1132_;
}
else
{
lean_inc(v_a_1131_);
lean_dec(v___x_1115_);
v___x_1133_ = lean_box(0);
v_isShared_1134_ = v_isSharedCheck_1138_;
goto v_resetjp_1132_;
}
v_resetjp_1132_:
{
lean_object* v___x_1136_; 
if (v_isShared_1134_ == 0)
{
v___x_1136_ = v___x_1133_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v_a_1131_);
v___x_1136_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
return v___x_1136_;
}
}
}
}
}
}
else
{
lean_object* v_a_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1151_; 
lean_dec_ref(v_args_1097_);
lean_dec_ref(v_b_1076_);
v_a_1144_ = lean_ctor_get(v___x_1109_, 0);
v_isSharedCheck_1151_ = !lean_is_exclusive(v___x_1109_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1146_ = v___x_1109_;
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_a_1144_);
lean_dec(v___x_1109_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1151_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
lean_object* v___x_1149_; 
if (v_isShared_1147_ == 0)
{
v___x_1149_ = v___x_1146_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v_a_1144_);
v___x_1149_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
return v___x_1149_;
}
}
}
}
else
{
lean_object* v_a_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1159_; 
lean_dec_ref(v_args_1097_);
lean_dec_ref(v_b_1076_);
v_a_1152_ = lean_ctor_get(v___x_1104_, 0);
v_isSharedCheck_1159_ = !lean_is_exclusive(v___x_1104_);
if (v_isSharedCheck_1159_ == 0)
{
v___x_1154_ = v___x_1104_;
v_isShared_1155_ = v_isSharedCheck_1159_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_a_1152_);
lean_dec(v___x_1104_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1159_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___x_1157_; 
if (v_isShared_1155_ == 0)
{
v___x_1157_ = v___x_1154_;
goto v_reusejp_1156_;
}
else
{
lean_object* v_reuseFailAlloc_1158_; 
v_reuseFailAlloc_1158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1158_, 0, v_a_1152_);
v___x_1157_ = v_reuseFailAlloc_1158_;
goto v_reusejp_1156_;
}
v_reusejp_1156_:
{
return v___x_1157_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe(uint8_t v_mode_1180_, lean_object* v_a_1181_, lean_object* v_b_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_){
_start:
{
lean_object* v___x_1189_; 
v___x_1189_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt(v_mode_1180_, v_a_1181_, v_b_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_);
if (lean_ptr_tag(v___x_1189_) == 0)
{
lean_object* v_a_1190_; lean_object* v___x_1192_; uint8_t v_isShared_1193_; uint8_t v_isSharedCheck_1205_; 
v_a_1190_ = lean_ctor_get(v___x_1189_, 0);
v_isSharedCheck_1205_ = !lean_is_exclusive(v___x_1189_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1192_ = v___x_1189_;
v_isShared_1193_ = v_isSharedCheck_1205_;
goto v_resetjp_1191_;
}
else
{
lean_inc(v_a_1190_);
lean_dec(v___x_1189_);
v___x_1192_ = lean_box(0);
v_isShared_1193_ = v_isSharedCheck_1205_;
goto v_resetjp_1191_;
}
v_resetjp_1191_:
{
uint8_t v___x_1194_; 
v___x_1194_ = lean_unbox(v_a_1190_);
lean_dec(v_a_1190_);
if (v___x_1194_ == 0)
{
uint8_t v___x_1195_; lean_object* v___x_1196_; lean_object* v___x_1198_; 
v___x_1195_ = 1;
v___x_1196_ = lean_box(v___x_1195_);
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 0, v___x_1196_);
v___x_1198_ = v___x_1192_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v___x_1196_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
else
{
uint8_t v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1203_; 
v___x_1200_ = 0;
v___x_1201_ = lean_box(v___x_1200_);
if (v_isShared_1193_ == 0)
{
lean_ctor_set(v___x_1192_, 0, v___x_1201_);
v___x_1203_ = v___x_1192_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1204_; 
v_reuseFailAlloc_1204_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1204_, 0, v___x_1201_);
v___x_1203_ = v_reuseFailAlloc_1204_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
return v___x_1203_;
}
}
}
}
else
{
return v___x_1189_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe___boxed(lean_object* v_mode_1206_, lean_object* v_a_1207_, lean_object* v_b_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_){
_start:
{
uint8_t v_mode_boxed_1215_; lean_object* v_res_1216_; 
v_mode_boxed_1215_ = lean_unbox(v_mode_1206_);
v_res_1216_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_someChildGe(v_mode_boxed_1215_, v_a_1207_, v_b_1208_, v_a_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_);
lean_dec(v_a_1213_);
lean_dec_ref(v_a_1212_);
lean_dec(v_a_1211_);
lean_dec_ref(v_a_1210_);
lean_dec(v_a_1209_);
return v_res_1216_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair___boxed(lean_object* v_mode_1217_, lean_object* v_a_u2081_1218_, lean_object* v_a_u2082_1219_, lean_object* v_b_u2081_1220_, lean_object* v_b_u2082_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_, lean_object* v_a_1227_){
_start:
{
uint8_t v_mode_boxed_1228_; lean_object* v_res_1229_; 
v_mode_boxed_1228_ = lean_unbox(v_mode_1217_);
v_res_1229_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltPair(v_mode_boxed_1228_, v_a_u2081_1218_, v_a_u2082_1219_, v_b_u2081_1220_, v_b_u2082_1221_, v_a_1222_, v_a_1223_, v_a_1224_, v_a_1225_, v_a_1226_);
lean_dec(v_a_1226_);
lean_dec_ref(v_a_1225_);
lean_dec(v_a_1224_);
lean_dec_ref(v_a_1223_);
lean_dec(v_a_1222_);
return v_res_1229_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg___boxed(lean_object* v_upperBound_1230_, lean_object* v_args_1231_, lean_object* v_mode_1232_, lean_object* v_b_1233_, lean_object* v_a_1234_, lean_object* v_b_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_){
_start:
{
uint8_t v_mode_boxed_1242_; lean_object* v_res_1243_; 
v_mode_boxed_1242_ = lean_unbox(v_mode_1232_);
v_res_1243_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg(v_upperBound_1230_, v_args_1231_, v_mode_boxed_1242_, v_b_1233_, v_a_1234_, v_b_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_);
lean_dec(v___y_1240_);
lean_dec_ref(v___y_1239_);
lean_dec(v___y_1238_);
lean_dec_ref(v___y_1237_);
lean_dec(v___y_1236_);
lean_dec_ref(v_args_1231_);
lean_dec(v_upperBound_1230_);
return v_res_1243_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt___boxed(lean_object* v_mode_1244_, lean_object* v_a_1245_, lean_object* v_b_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_){
_start:
{
uint8_t v_mode_boxed_1253_; lean_object* v_res_1254_; 
v_mode_boxed_1253_ = lean_unbox(v_mode_1244_);
v_res_1254_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_boxed_1253_, v_a_1245_, v_b_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_);
lean_dec(v_a_1251_);
lean_dec_ref(v_a_1250_);
lean_dec(v_a_1249_);
lean_dec_ref(v_a_1248_);
lean_dec(v_a_1247_);
return v_res_1254_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg___boxed(lean_object* v_upperBound_1255_, lean_object* v_a_1256_, lean_object* v_args_1257_, lean_object* v_mode_1258_, lean_object* v_b_1259_, lean_object* v_a_1260_, lean_object* v_b_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_){
_start:
{
uint8_t v_mode_boxed_1268_; lean_object* v_res_1269_; 
v_mode_boxed_1268_ = lean_unbox(v_mode_1258_);
v_res_1269_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg(v_upperBound_1255_, v_a_1256_, v_args_1257_, v_mode_boxed_1268_, v_b_1259_, v_a_1260_, v_b_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_, v___y_1266_);
lean_dec(v___y_1266_);
lean_dec_ref(v___y_1265_);
lean_dec(v___y_1264_);
lean_dec_ref(v___y_1263_);
lean_dec(v___y_1262_);
lean_dec_ref(v_args_1257_);
lean_dec_ref(v_a_1256_);
lean_dec(v_upperBound_1255_);
return v_res_1269_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo___boxed(lean_object* v_mode_1270_, lean_object* v_a_1271_, lean_object* v_b_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_){
_start:
{
uint8_t v_mode_boxed_1279_; lean_object* v_res_1280_; 
v_mode_boxed_1279_ = lean_unbox(v_mode_1270_);
v_res_1280_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lpo(v_mode_boxed_1279_, v_a_1271_, v_b_1272_, v_a_1273_, v_a_1274_, v_a_1275_, v_a_1276_, v_a_1277_);
lean_dec(v_a_1277_);
lean_dec_ref(v_a_1276_);
lean_dec(v_a_1275_);
lean_dec_ref(v_a_1274_);
lean_dec(v_a_1273_);
return v_res_1280_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg___boxed(lean_object* v_upperBound_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v_mode_1284_, lean_object* v_a_1285_, lean_object* v_b_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_){
_start:
{
uint8_t v_mode_boxed_1293_; lean_object* v_res_1294_; 
v_mode_boxed_1293_ = lean_unbox(v_mode_1284_);
v_res_1294_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg(v_upperBound_1281_, v___y_1282_, v___y_1283_, v_mode_boxed_1293_, v_a_1285_, v_b_1286_, v___y_1287_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_);
lean_dec(v___y_1291_);
lean_dec_ref(v___y_1290_);
lean_dec(v___y_1289_);
lean_dec_ref(v___y_1288_);
lean_dec(v___y_1287_);
lean_dec_ref(v___y_1283_);
lean_dec_ref(v___y_1282_);
lean_dec(v_upperBound_1281_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg___boxed(lean_object* v_upperBound_1295_, lean_object* v_a_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v_mode_1299_, lean_object* v_a_1300_, lean_object* v_b_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
uint8_t v_mode_boxed_1308_; lean_object* v_res_1309_; 
v_mode_boxed_1308_ = lean_unbox(v_mode_1299_);
v_res_1309_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg(v_upperBound_1295_, v_a_1296_, v___y_1297_, v___y_1298_, v_mode_boxed_1308_, v_a_1300_, v_b_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_);
lean_dec(v___y_1306_);
lean_dec_ref(v___y_1305_);
lean_dec(v___y_1304_);
lean_dec_ref(v___y_1303_);
lean_dec(v___y_1302_);
lean_dec_ref(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec_ref(v_a_1296_);
lean_dec(v_upperBound_1295_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt___boxed(lean_object* v_mode_1310_, lean_object* v_a_1311_, lean_object* v_b_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_){
_start:
{
uint8_t v_mode_boxed_1319_; lean_object* v_res_1320_; 
v_mode_boxed_1319_ = lean_unbox(v_mode_1310_);
v_res_1320_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt(v_mode_boxed_1319_, v_a_1311_, v_b_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_);
lean_dec(v_a_1317_);
lean_dec_ref(v_a_1316_);
lean_dec(v_a_1315_);
lean_dec_ref(v_a_1314_);
lean_dec(v_a_1313_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp___boxed(lean_object* v_mode_1321_, lean_object* v_a_1322_, lean_object* v_b_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_, lean_object* v_a_1327_, lean_object* v_a_1328_, lean_object* v_a_1329_){
_start:
{
uint8_t v_mode_boxed_1330_; lean_object* v_res_1331_; 
v_mode_boxed_1330_ = lean_unbox(v_mode_1321_);
v_res_1331_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp(v_mode_boxed_1330_, v_a_1322_, v_b_1323_, v_a_1324_, v_a_1325_, v_a_1326_, v_a_1327_, v_a_1328_);
lean_dec(v_a_1328_);
lean_dec_ref(v_a_1327_);
lean_dec(v_a_1326_);
lean_dec_ref(v_a_1325_);
lean_dec(v_a_1324_);
lean_dec_ref(v_b_1323_);
lean_dec_ref(v_a_1322_);
return v_res_1331_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor___boxed(lean_object* v_mode_1332_, lean_object* v_a_1333_, lean_object* v_b_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_){
_start:
{
uint8_t v_mode_boxed_1341_; lean_object* v_res_1342_; 
v_mode_boxed_1341_ = lean_unbox(v_mode_1332_);
v_res_1342_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lexSameCtor(v_mode_boxed_1341_, v_a_1333_, v_b_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_);
lean_dec(v_a_1339_);
lean_dec_ref(v_a_1338_);
lean_dec(v_a_1337_);
lean_dec_ref(v_a_1336_);
lean_dec(v_a_1335_);
lean_dec_ref(v_b_1334_);
return v_res_1342_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6(lean_object* v_upperBound_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, uint8_t v_mode_1346_, lean_object* v_inst_1347_, lean_object* v_R_1348_, lean_object* v_a_1349_, lean_object* v_b_1350_, lean_object* v_c_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_){
_start:
{
lean_object* v___x_1358_; 
v___x_1358_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___redArg(v_upperBound_1343_, v___y_1344_, v___y_1345_, v_mode_1346_, v_a_1349_, v_b_1350_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_);
return v___x_1358_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6___boxed(lean_object* v_upperBound_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v_mode_1362_, lean_object* v_inst_1363_, lean_object* v_R_1364_, lean_object* v_a_1365_, lean_object* v_b_1366_, lean_object* v_c_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
uint8_t v_mode_boxed_1374_; lean_object* v_res_1375_; 
v_mode_boxed_1374_ = lean_unbox(v_mode_1362_);
v_res_1375_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__6(v_upperBound_1359_, v___y_1360_, v___y_1361_, v_mode_boxed_1374_, v_inst_1363_, v_R_1364_, v_a_1365_, v_b_1366_, v_c_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_);
lean_dec(v___y_1372_);
lean_dec_ref(v___y_1371_);
lean_dec(v___y_1370_);
lean_dec_ref(v___y_1369_);
lean_dec(v___y_1368_);
lean_dec_ref(v___y_1361_);
lean_dec_ref(v___y_1360_);
lean_dec(v_upperBound_1359_);
return v_res_1375_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7(lean_object* v_upperBound_1376_, lean_object* v_a_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, uint8_t v_mode_1380_, lean_object* v_inst_1381_, lean_object* v_R_1382_, lean_object* v_a_1383_, lean_object* v_b_1384_, lean_object* v_c_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
lean_object* v___x_1392_; 
v___x_1392_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___redArg(v_upperBound_1376_, v_a_1377_, v___y_1378_, v___y_1379_, v_mode_1380_, v_a_1383_, v_b_1384_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
return v___x_1392_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7___boxed(lean_object* v_upperBound_1393_, lean_object* v_a_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v_mode_1397_, lean_object* v_inst_1398_, lean_object* v_R_1399_, lean_object* v_a_1400_, lean_object* v_b_1401_, lean_object* v_c_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_){
_start:
{
uint8_t v_mode_boxed_1409_; lean_object* v_res_1410_; 
v_mode_boxed_1409_ = lean_unbox(v_mode_1397_);
v_res_1410_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_ltApp_spec__7(v_upperBound_1393_, v_a_1394_, v___y_1395_, v___y_1396_, v_mode_boxed_1409_, v_inst_1398_, v_R_1399_, v_a_1400_, v_b_1401_, v_c_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec_ref(v___y_1404_);
lean_dec(v___y_1403_);
lean_dec_ref(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec_ref(v_a_1394_);
lean_dec(v_upperBound_1393_);
return v_res_1410_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9(lean_object* v_upperBound_1411_, lean_object* v_args_1412_, uint8_t v_mode_1413_, lean_object* v_b_1414_, lean_object* v_inst_1415_, lean_object* v_R_1416_, lean_object* v_a_1417_, lean_object* v_b_1418_, lean_object* v_c_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
lean_object* v___x_1426_; 
v___x_1426_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___redArg(v_upperBound_1411_, v_args_1412_, v_mode_1413_, v_b_1414_, v_a_1417_, v_b_1418_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9___boxed(lean_object* v_upperBound_1427_, lean_object* v_args_1428_, lean_object* v_mode_1429_, lean_object* v_b_1430_, lean_object* v_inst_1431_, lean_object* v_R_1432_, lean_object* v_a_1433_, lean_object* v_b_1434_, lean_object* v_c_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_){
_start:
{
uint8_t v_mode_boxed_1442_; lean_object* v_res_1443_; 
v_mode_boxed_1442_ = lean_unbox(v_mode_1429_);
v_res_1443_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__9(v_upperBound_1427_, v_args_1428_, v_mode_boxed_1442_, v_b_1430_, v_inst_1431_, v_R_1432_, v_a_1433_, v_b_1434_, v_c_1435_, v___y_1436_, v___y_1437_, v___y_1438_, v___y_1439_, v___y_1440_);
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
lean_dec(v___y_1438_);
lean_dec_ref(v___y_1437_);
lean_dec(v___y_1436_);
lean_dec_ref(v_args_1428_);
lean_dec(v_upperBound_1427_);
return v_res_1443_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10(lean_object* v_upperBound_1444_, lean_object* v_a_1445_, lean_object* v_args_1446_, uint8_t v_mode_1447_, lean_object* v_b_1448_, lean_object* v_inst_1449_, lean_object* v_R_1450_, lean_object* v_a_1451_, lean_object* v_b_1452_, lean_object* v_c_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_){
_start:
{
lean_object* v___x_1460_; 
v___x_1460_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___redArg(v_upperBound_1444_, v_a_1445_, v_args_1446_, v_mode_1447_, v_b_1448_, v_a_1451_, v_b_1452_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10___boxed(lean_object* v_upperBound_1461_, lean_object* v_a_1462_, lean_object* v_args_1463_, lean_object* v_mode_1464_, lean_object* v_b_1465_, lean_object* v_inst_1466_, lean_object* v_R_1467_, lean_object* v_a_1468_, lean_object* v_b_1469_, lean_object* v_c_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_){
_start:
{
uint8_t v_mode_boxed_1477_; lean_object* v_res_1478_; 
v_mode_boxed_1477_ = lean_unbox(v_mode_1464_);
v_res_1478_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_allChildrenLt_spec__10(v_upperBound_1461_, v_a_1462_, v_args_1463_, v_mode_boxed_1477_, v_b_1465_, v_inst_1466_, v_R_1467_, v_a_1468_, v_b_1469_, v_c_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_);
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1471_);
lean_dec_ref(v_args_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_upperBound_1461_);
return v_res_1478_;
}
}
static lean_object* _init_l_Lean_Meta_ACLt_main___closed__0(void){
_start:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1479_ = lean_box(0);
v___x_1480_ = lean_unsigned_to_nat(16u);
v___x_1481_ = lean_mk_array(v___x_1480_, v___x_1479_);
return v___x_1481_;
}
}
static lean_object* _init_l_Lean_Meta_ACLt_main___closed__1(void){
_start:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1482_ = lean_obj_once(&l_Lean_Meta_ACLt_main___closed__0, &l_Lean_Meta_ACLt_main___closed__0_once, _init_l_Lean_Meta_ACLt_main___closed__0);
v___x_1483_ = lean_unsigned_to_nat(0u);
v___x_1484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1483_);
lean_ctor_set(v___x_1484_, 1, v___x_1482_);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_main(lean_object* v_a_1485_, lean_object* v_b_1486_, uint8_t v_mode_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_){
_start:
{
lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; 
v___x_1493_ = lean_obj_once(&l_Lean_Meta_ACLt_main___closed__1, &l_Lean_Meta_ACLt_main___closed__1_once, _init_l_Lean_Meta_ACLt_main___closed__1);
v___x_1494_ = lean_st_mk_ref(v___x_1493_);
v___x_1495_ = l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_main_lt(v_mode_1487_, v_a_1485_, v_b_1486_, v___x_1494_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_);
if (lean_ptr_tag(v___x_1495_) == 0)
{
lean_object* v_a_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1504_; 
v_a_1496_ = lean_ctor_get(v___x_1495_, 0);
v_isSharedCheck_1504_ = !lean_is_exclusive(v___x_1495_);
if (v_isSharedCheck_1504_ == 0)
{
v___x_1498_ = v___x_1495_;
v_isShared_1499_ = v_isSharedCheck_1504_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_a_1496_);
lean_dec(v___x_1495_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1504_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___x_1500_; lean_object* v___x_1502_; 
v___x_1500_ = lean_st_ref_get(v___x_1494_);
lean_dec(v___x_1494_);
lean_dec(v___x_1500_);
if (v_isShared_1499_ == 0)
{
v___x_1502_ = v___x_1498_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v_a_1496_);
v___x_1502_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
return v___x_1502_;
}
}
}
else
{
lean_dec(v___x_1494_);
return v___x_1495_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ACLt_main___boxed(lean_object* v_a_1505_, lean_object* v_b_1506_, lean_object* v_mode_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_){
_start:
{
uint8_t v_mode_boxed_1513_; lean_object* v_res_1514_; 
v_mode_boxed_1513_ = lean_unbox(v_mode_1507_);
v_res_1514_ = l_Lean_Meta_ACLt_main(v_a_1505_, v_b_1506_, v_mode_boxed_1513_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_);
lean_dec(v_a_1511_);
lean_dec_ref(v_a_1510_);
lean_dec(v_a_1509_);
lean_dec_ref(v_a_1508_);
return v_res_1514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_acLt(lean_object* v_a_1515_, lean_object* v_b_1516_, uint8_t v_mode_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_, lean_object* v_a_1520_, lean_object* v_a_1521_){
_start:
{
lean_object* v___x_1523_; 
v___x_1523_ = l_Lean_Meta_ACLt_main(v_a_1515_, v_b_1516_, v_mode_1517_, v_a_1518_, v_a_1519_, v_a_1520_, v_a_1521_);
return v___x_1523_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_acLt___boxed(lean_object* v_a_1524_, lean_object* v_b_1525_, lean_object* v_mode_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_){
_start:
{
uint8_t v_mode_boxed_1532_; lean_object* v_res_1533_; 
v_mode_boxed_1532_ = lean_unbox(v_mode_1526_);
v_res_1533_ = l_Lean_Meta_acLt(v_a_1524_, v_b_1525_, v_mode_boxed_1532_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_);
lean_dec(v_a_1530_);
lean_dec_ref(v_a_1529_);
lean_dec(v_a_1528_);
lean_dec_ref(v_a_1527_);
return v_res_1533_;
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
