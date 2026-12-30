// Lean compiler output
// Module: Lean.Meta.Transform
// Imports: public import Lean.Meta.FunInfo public import Init.Data.Range.Polymorphic.RangeIterator import Init.Data.Range.Polymorphic.Iterators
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_get___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_ExprStructEq_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Lean_ExprStructEq_beq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_mdata___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_proj___override(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_updateAppN(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Expr_letE___override(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ExprStructEq_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_ExprStructEq_hash___boxed(lean_object*);
lean_object* l_Lean_MonadCacheT_instMonad___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MonadCacheT_instMonadControl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfMonadControl___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instMonadControlTOfMonadControl___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ST_Prim_Ref_modifyGetUnsafe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Core_checkSystem___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MonadCacheT_instMonadLift___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MonadCacheT_instMonad___aux__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_withIncRecDepth___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_ConstantInfo_hasValue(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Core_instantiateValueLevelParams(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
lean_object* l_ST_Prim_mkRef___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_IO_CancelToken_isSet(lean_object*);
extern lean_object* l_Lean_interruptExceptionId;
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getFunInfoNArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLocalDecl___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_mkForallFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withLetDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_Lean_Meta_mkLetFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_withIncRecDepth___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_patternWithRef_x3f(lean_object*);
lean_object* l_Lean_instReprExpr_repr(lean_object*, lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Expr_betaRev(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_findDecl_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
lean_object* l_Lean_LocalDecl_index(lean_object*);
lean_object* l_Lean_Environment_unlockAsync(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object*, uint8_t);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getValue_x3f___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Core_liftIOCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_local_ctx_num_indices(lean_object*);
lean_object* l_Lean_inaccessible_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_done_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_done_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_visit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_visit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_continue_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_continue_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_instInhabitedTransformStep_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_instInhabitedTransformStep_default___closed__0 = (const lean_object*)&l_Lean_instInhabitedTransformStep_default___closed__0_value;
static const lean_ctor_object l_Lean_instInhabitedTransformStep_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_instInhabitedTransformStep_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_instInhabitedTransformStep_default___closed__1 = (const lean_object*)&l_Lean_instInhabitedTransformStep_default___closed__1_value;
static lean_once_cell_t l_Lean_instInhabitedTransformStep_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedTransformStep_default___closed__2;
static lean_once_cell_t l_Lean_instInhabitedTransformStep_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instInhabitedTransformStep_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTransformStep_default;
LEAN_EXPORT lean_object* l_Lean_instInhabitedTransformStep;
static const lean_string_object l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__0 = (const lean_object*)&l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__0_value;
static const lean_ctor_object l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__0_value)}};
static const lean_object* l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__1 = (const lean_object*)&l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__1_value;
static const lean_string_object l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "some "};
static const lean_object* l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__2 = (const lean_object*)&l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__2_value;
static const lean_ctor_object l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__2_value)}};
static const lean_object* l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__3 = (const lean_object*)&l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__3_value;
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_instReprTransformStep_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.TransformStep.done"};
static const lean_object* l_Lean_instReprTransformStep_repr___closed__0 = (const lean_object*)&l_Lean_instReprTransformStep_repr___closed__0_value;
static const lean_ctor_object l_Lean_instReprTransformStep_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprTransformStep_repr___closed__0_value)}};
static const lean_object* l_Lean_instReprTransformStep_repr___closed__1 = (const lean_object*)&l_Lean_instReprTransformStep_repr___closed__1_value;
static const lean_ctor_object l_Lean_instReprTransformStep_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprTransformStep_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprTransformStep_repr___closed__2 = (const lean_object*)&l_Lean_instReprTransformStep_repr___closed__2_value;
static lean_once_cell_t l_Lean_instReprTransformStep_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprTransformStep_repr___closed__3;
static lean_once_cell_t l_Lean_instReprTransformStep_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_instReprTransformStep_repr___closed__4;
static const lean_string_object l_Lean_instReprTransformStep_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "Lean.TransformStep.visit"};
static const lean_object* l_Lean_instReprTransformStep_repr___closed__5 = (const lean_object*)&l_Lean_instReprTransformStep_repr___closed__5_value;
static const lean_ctor_object l_Lean_instReprTransformStep_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprTransformStep_repr___closed__5_value)}};
static const lean_object* l_Lean_instReprTransformStep_repr___closed__6 = (const lean_object*)&l_Lean_instReprTransformStep_repr___closed__6_value;
static const lean_ctor_object l_Lean_instReprTransformStep_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprTransformStep_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprTransformStep_repr___closed__7 = (const lean_object*)&l_Lean_instReprTransformStep_repr___closed__7_value;
static const lean_string_object l_Lean_instReprTransformStep_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.TransformStep.continue"};
static const lean_object* l_Lean_instReprTransformStep_repr___closed__8 = (const lean_object*)&l_Lean_instReprTransformStep_repr___closed__8_value;
static const lean_ctor_object l_Lean_instReprTransformStep_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_instReprTransformStep_repr___closed__8_value)}};
static const lean_object* l_Lean_instReprTransformStep_repr___closed__9 = (const lean_object*)&l_Lean_instReprTransformStep_repr___closed__9_value;
static const lean_ctor_object l_Lean_instReprTransformStep_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_instReprTransformStep_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_instReprTransformStep_repr___closed__10 = (const lean_object*)&l_Lean_instReprTransformStep_repr___closed__10_value;
LEAN_EXPORT lean_object* l_Lean_instReprTransformStep_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instReprTransformStep_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_instReprTransformStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instReprTransformStep_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_instReprTransformStep___closed__0 = (const lean_object*)&l_Lean_instReprTransformStep___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_instReprTransformStep = (const lean_object*)&l_Lean_instReprTransformStep___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__13(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "transform"};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_checkSystem___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0_value)} };
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__1 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_ExprStructEq_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__6(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__5(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__7(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__9___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__10(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__10___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Core_transform___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___redArg___closed__0;
static lean_once_cell_t l_Lean_Core_transform___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___redArg___closed__1;
static lean_once_cell_t l_Lean_Core_transform___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Core_transform___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Core_betaReduce___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 2}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Core_betaReduce___lam__0___closed__0 = (const lean_object*)&l_Lean_Core_betaReduce___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Core_betaReduce___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_betaReduce___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Core_betaReduce___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_betaReduce___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Core_betaReduce___closed__0 = (const lean_object*)&l_Lean_Core_betaReduce___closed__0_value;
static const lean_closure_object l_Lean_Core_betaReduce___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_betaReduce___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Core_betaReduce___closed__1 = (const lean_object*)&l_Lean_Core_betaReduce___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Core_betaReduce(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0_value)} };
static const lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___closed__0 = (const lean_object*)&l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transformWithCache___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaReduce___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaReduce___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaReduce___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaReduce___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_zetaReduce___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_zetaReduce___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_zetaReduce___closed__0 = (const lean_object*)&l_Lean_Meta_zetaReduce___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaReduce(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaFVars___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldDeclsFrom___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldDeclsFrom___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldDeclsFrom(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0;
static lean_once_cell_t l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1;
static lean_once_cell_t l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldIfArgIsAppOf___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldIfArgIsAppOf___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldIfArgIsAppOf(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_eraseInaccessibleAnnotations___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_eraseInaccessibleAnnotations___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_eraseInaccessibleAnnotations___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_eraseInaccessibleAnnotations___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___closed__0 = (const lean_object*)&l_Lean_Meta_eraseInaccessibleAnnotations___closed__0_value;
static const lean_closure_object l_Lean_Meta_eraseInaccessibleAnnotations___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_eraseInaccessibleAnnotations___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___closed__1 = (const lean_object*)&l_Lean_Meta_eraseInaccessibleAnnotations___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_eraseInaccessibleAnnotations(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_erasePatternRefAnnotations___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_erasePatternRefAnnotations___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_erasePatternRefAnnotations___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_erasePatternRefAnnotations___closed__0 = (const lean_object*)&l_Lean_Meta_erasePatternRefAnnotations___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_erasePatternRefAnnotations(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TransformStep_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_TransformStep_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_TransformStep_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_TransformStep_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_ptr_tag(v_t_5_) == 2)
{
lean_object* v_e_x3f_7_; lean_object* v___x_8_; 
v_e_x3f_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_e_x3f_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_e_x3f_7_);
return v___x_8_;
}
else
{
lean_object* v_e_9_; lean_object* v___x_10_; 
v_e_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_e_9_);
lean_dec_ref(v_t_5_);
v___x_10_ = lean_apply_1(v_k_6_, v_e_9_);
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_TransformStep_ctorElim(lean_object* v_motive_11_, lean_object* v_ctorIdx_12_, lean_object* v_t_13_, lean_object* v_h_14_, lean_object* v_k_15_){
_start:
{
lean_object* v___x_16_; 
v___x_16_ = l_Lean_TransformStep_ctorElim___redArg(v_t_13_, v_k_15_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_TransformStep_ctorElim___boxed(lean_object* v_motive_17_, lean_object* v_ctorIdx_18_, lean_object* v_t_19_, lean_object* v_h_20_, lean_object* v_k_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_TransformStep_ctorElim(v_motive_17_, v_ctorIdx_18_, v_t_19_, v_h_20_, v_k_21_);
lean_dec(v_ctorIdx_18_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_TransformStep_done_elim___redArg(lean_object* v_t_23_, lean_object* v_done_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = l_Lean_TransformStep_ctorElim___redArg(v_t_23_, v_done_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_TransformStep_done_elim(lean_object* v_motive_26_, lean_object* v_t_27_, lean_object* v_h_28_, lean_object* v_done_29_){
_start:
{
lean_object* v___x_30_; 
v___x_30_ = l_Lean_TransformStep_ctorElim___redArg(v_t_27_, v_done_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_Lean_TransformStep_visit_elim___redArg(lean_object* v_t_31_, lean_object* v_visit_32_){
_start:
{
lean_object* v___x_33_; 
v___x_33_ = l_Lean_TransformStep_ctorElim___redArg(v_t_31_, v_visit_32_);
return v___x_33_;
}
}
LEAN_EXPORT lean_object* l_Lean_TransformStep_visit_elim(lean_object* v_motive_34_, lean_object* v_t_35_, lean_object* v_h_36_, lean_object* v_visit_37_){
_start:
{
lean_object* v___x_38_; 
v___x_38_ = l_Lean_TransformStep_ctorElim___redArg(v_t_35_, v_visit_37_);
return v___x_38_;
}
}
LEAN_EXPORT lean_object* l_Lean_TransformStep_continue_elim___redArg(lean_object* v_t_39_, lean_object* v_continue_40_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lean_TransformStep_ctorElim___redArg(v_t_39_, v_continue_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_TransformStep_continue_elim(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_continue_45_){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = l_Lean_TransformStep_ctorElim___redArg(v_t_43_, v_continue_45_);
return v___x_46_;
}
}
static lean_object* _init_l_Lean_instInhabitedTransformStep_default___closed__2(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_50_ = lean_box(0);
v___x_51_ = ((lean_object*)(l_Lean_instInhabitedTransformStep_default___closed__1));
v___x_52_ = l_Lean_Expr_const___override(v___x_51_, v___x_50_);
return v___x_52_;
}
}
static lean_object* _init_l_Lean_instInhabitedTransformStep_default___closed__3(void){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_53_ = lean_obj_once(&l_Lean_instInhabitedTransformStep_default___closed__2, &l_Lean_instInhabitedTransformStep_default___closed__2_once, _init_l_Lean_instInhabitedTransformStep_default___closed__2);
v___x_54_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_54_, 0, v___x_53_);
return v___x_54_;
}
}
static lean_object* _init_l_Lean_instInhabitedTransformStep_default(void){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = lean_obj_once(&l_Lean_instInhabitedTransformStep_default___closed__3, &l_Lean_instInhabitedTransformStep_default___closed__3_once, _init_l_Lean_instInhabitedTransformStep_default___closed__3);
return v___x_55_;
}
}
static lean_object* _init_l_Lean_instInhabitedTransformStep(void){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Lean_instInhabitedTransformStep_default;
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0(lean_object* v_x_63_, lean_object* v_x_64_){
_start:
{
if (!lean_is_scalar(v_x_63_))
{
lean_object* v_val_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; 
v_val_66_ = lean_ctor_get(v_x_63_, 0);
lean_inc(v_val_66_);
lean_dec_ref_known(v_x_63_, 1);
v___x_67_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__3));
v___x_68_ = lean_unsigned_to_nat(1024u);
v___x_69_ = l_Lean_instReprExpr_repr(v_val_66_, v___x_68_);
v___x_70_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_70_, 0, v___x_67_);
lean_ctor_set(v___x_70_, 1, v___x_69_);
v___x_71_ = l_Repr_addAppParen(v___x_70_, v_x_64_);
return v___x_71_;
}
else
{
lean_object* v___x_65_; 
v___x_65_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__1));
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___boxed(lean_object* v_x_72_, lean_object* v_x_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0(v_x_72_, v_x_73_);
lean_dec(v_x_73_);
return v_res_74_;
}
}
static lean_object* _init_l_Lean_instReprTransformStep_repr___closed__3(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_81_ = lean_unsigned_to_nat(2u);
v___x_82_ = lean_nat_to_int(v___x_81_);
return v___x_82_;
}
}
static lean_object* _init_l_Lean_instReprTransformStep_repr___closed__4(void){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_83_ = lean_unsigned_to_nat(1u);
v___x_84_ = lean_nat_to_int(v___x_83_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Lean_instReprTransformStep_repr(lean_object* v_x_97_, lean_object* v_prec_98_){
_start:
{
switch(lean_ptr_tag(v_x_97_))
{
case 0:
{
lean_object* v_e_99_; lean_object* v___y_101_; lean_object* v___x_110_; uint8_t v___x_111_; 
v_e_99_ = lean_ctor_get(v_x_97_, 0);
lean_inc_ref(v_e_99_);
lean_dec_ref_known(v_x_97_, 1);
v___x_110_ = lean_unsigned_to_nat(1024u);
v___x_111_ = lean_nat_dec_le(v___x_110_, v_prec_98_);
if (v___x_111_ == 0)
{
lean_object* v___x_112_; 
v___x_112_ = lean_obj_once(&l_Lean_instReprTransformStep_repr___closed__3, &l_Lean_instReprTransformStep_repr___closed__3_once, _init_l_Lean_instReprTransformStep_repr___closed__3);
v___y_101_ = v___x_112_;
goto v___jp_100_;
}
else
{
lean_object* v___x_113_; 
v___x_113_ = lean_obj_once(&l_Lean_instReprTransformStep_repr___closed__4, &l_Lean_instReprTransformStep_repr___closed__4_once, _init_l_Lean_instReprTransformStep_repr___closed__4);
v___y_101_ = v___x_113_;
goto v___jp_100_;
}
v___jp_100_:
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; uint8_t v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_102_ = ((lean_object*)(l_Lean_instReprTransformStep_repr___closed__2));
v___x_103_ = lean_unsigned_to_nat(1024u);
v___x_104_ = l_Lean_instReprExpr_repr(v_e_99_, v___x_103_);
v___x_105_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_102_);
lean_ctor_set(v___x_105_, 1, v___x_104_);
lean_inc(v___y_101_);
v___x_106_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_106_, 0, v___y_101_);
lean_ctor_set(v___x_106_, 1, v___x_105_);
v___x_107_ = 0;
v___x_108_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_108_, 0, v___x_106_);
lean_ctor_set_uint8(v___x_108_, sizeof(void*)*1, v___x_107_);
v___x_109_ = l_Repr_addAppParen(v___x_108_, v_prec_98_);
return v___x_109_;
}
}
case 1:
{
lean_object* v_e_114_; lean_object* v___y_116_; lean_object* v___x_125_; uint8_t v___x_126_; 
v_e_114_ = lean_ctor_get(v_x_97_, 0);
lean_inc_ref(v_e_114_);
lean_dec_ref_known(v_x_97_, 1);
v___x_125_ = lean_unsigned_to_nat(1024u);
v___x_126_ = lean_nat_dec_le(v___x_125_, v_prec_98_);
if (v___x_126_ == 0)
{
lean_object* v___x_127_; 
v___x_127_ = lean_obj_once(&l_Lean_instReprTransformStep_repr___closed__3, &l_Lean_instReprTransformStep_repr___closed__3_once, _init_l_Lean_instReprTransformStep_repr___closed__3);
v___y_116_ = v___x_127_;
goto v___jp_115_;
}
else
{
lean_object* v___x_128_; 
v___x_128_ = lean_obj_once(&l_Lean_instReprTransformStep_repr___closed__4, &l_Lean_instReprTransformStep_repr___closed__4_once, _init_l_Lean_instReprTransformStep_repr___closed__4);
v___y_116_ = v___x_128_;
goto v___jp_115_;
}
v___jp_115_:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_117_ = ((lean_object*)(l_Lean_instReprTransformStep_repr___closed__7));
v___x_118_ = lean_unsigned_to_nat(1024u);
v___x_119_ = l_Lean_instReprExpr_repr(v_e_114_, v___x_118_);
v___x_120_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_120_, 0, v___x_117_);
lean_ctor_set(v___x_120_, 1, v___x_119_);
lean_inc(v___y_116_);
v___x_121_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_121_, 0, v___y_116_);
lean_ctor_set(v___x_121_, 1, v___x_120_);
v___x_122_ = 0;
v___x_123_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_123_, 0, v___x_121_);
lean_ctor_set_uint8(v___x_123_, sizeof(void*)*1, v___x_122_);
v___x_124_ = l_Repr_addAppParen(v___x_123_, v_prec_98_);
return v___x_124_;
}
}
case 2:
{
lean_object* v_e_x3f_129_; lean_object* v___y_131_; lean_object* v___x_140_; uint8_t v___x_141_; 
v_e_x3f_129_ = lean_ctor_get(v_x_97_, 0);
lean_inc(v_e_x3f_129_);
lean_dec_ref_known(v_x_97_, 1);
v___x_140_ = lean_unsigned_to_nat(1024u);
v___x_141_ = lean_nat_dec_le(v___x_140_, v_prec_98_);
if (v___x_141_ == 0)
{
lean_object* v___x_142_; 
v___x_142_ = lean_obj_once(&l_Lean_instReprTransformStep_repr___closed__3, &l_Lean_instReprTransformStep_repr___closed__3_once, _init_l_Lean_instReprTransformStep_repr___closed__3);
v___y_131_ = v___x_142_;
goto v___jp_130_;
}
else
{
lean_object* v___x_143_; 
v___x_143_ = lean_obj_once(&l_Lean_instReprTransformStep_repr___closed__4, &l_Lean_instReprTransformStep_repr___closed__4_once, _init_l_Lean_instReprTransformStep_repr___closed__4);
v___y_131_ = v___x_143_;
goto v___jp_130_;
}
v___jp_130_:
{
lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; uint8_t v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_132_ = ((lean_object*)(l_Lean_instReprTransformStep_repr___closed__10));
v___x_133_ = lean_unsigned_to_nat(1024u);
v___x_134_ = l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0(v_e_x3f_129_, v___x_133_);
v___x_135_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_135_, 0, v___x_132_);
lean_ctor_set(v___x_135_, 1, v___x_134_);
lean_inc(v___y_131_);
v___x_136_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_136_, 0, v___y_131_);
lean_ctor_set(v___x_136_, 1, v___x_135_);
v___x_137_ = 0;
v___x_138_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_138_, 0, v___x_136_);
lean_ctor_set_uint8(v___x_138_, sizeof(void*)*1, v___x_137_);
v___x_139_ = l_Repr_addAppParen(v___x_138_, v_prec_98_);
return v___x_139_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_instReprTransformStep_repr___boxed(lean_object* v_x_144_, lean_object* v_prec_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = l_Lean_instReprTransformStep_repr(v_x_144_, v_prec_145_);
lean_dec(v_prec_145_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__0(lean_object* v_toApplicative_149_, lean_object* v___x_150_, lean_object* v___x_151_, lean_object* v_e_152_, lean_object* v_a_153_){
_start:
{
lean_object* v_toPure_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
v_toPure_154_ = lean_ctor_get(v_toApplicative_149_, 1);
lean_inc(v_toPure_154_);
lean_dec_ref(v_toApplicative_149_);
v___x_155_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___x_150_, v___x_151_, v_a_153_, v_e_152_);
v___x_156_ = lean_apply_2(v_toPure_154_, lean_box(0), v___x_155_);
return v___x_156_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__0___boxed(lean_object* v_toApplicative_157_, lean_object* v___x_158_, lean_object* v___x_159_, lean_object* v_e_160_, lean_object* v_a_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__0(v_toApplicative_157_, v___x_158_, v___x_159_, v_e_160_, v_a_161_);
lean_dec_ref(v_a_161_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__1(lean_object* v_toApplicative_163_, lean_object* v_a_164_, lean_object* v_a_165_){
_start:
{
lean_object* v_toPure_166_; lean_object* v___x_167_; 
v_toPure_166_ = lean_ctor_get(v_toApplicative_163_, 1);
lean_inc(v_toPure_166_);
lean_dec_ref(v_toApplicative_163_);
v___x_167_ = lean_apply_2(v_toPure_166_, lean_box(0), v_a_164_);
return v___x_167_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__2(lean_object* v___x_168_, lean_object* v___x_169_, lean_object* v_e_170_, lean_object* v_a_171_, lean_object* v_s_172_){
_start:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_173_ = lean_box(0);
v___x_174_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___x_168_, v___x_169_, v_s_172_, v_e_170_, v_a_171_);
v___x_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_175_, 0, v___x_173_);
lean_ctor_set(v___x_175_, 1, v___x_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__3(lean_object* v_toApplicative_176_, lean_object* v___x_177_, lean_object* v___x_178_, lean_object* v_e_179_, lean_object* v_a_180_, lean_object* v_x_181_, lean_object* v_toBind_182_, lean_object* v_a_183_){
_start:
{
lean_object* v___f_184_; lean_object* v___f_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
lean_inc_ref(v_a_183_);
v___f_184_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__1), 3, 2);
lean_closure_set(v___f_184_, 0, v_toApplicative_176_);
lean_closure_set(v___f_184_, 1, v_a_183_);
v___f_185_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__2), 5, 4);
lean_closure_set(v___f_185_, 0, v___x_177_);
lean_closure_set(v___f_185_, 1, v___x_178_);
lean_closure_set(v___f_185_, 2, v_e_179_);
lean_closure_set(v___f_185_, 3, v_a_183_);
lean_inc(v_a_180_);
v___x_186_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_modifyGetUnsafe___boxed), 6, 5);
lean_closure_set(v___x_186_, 0, lean_box(0));
lean_closure_set(v___x_186_, 1, lean_box(0));
lean_closure_set(v___x_186_, 2, lean_box(0));
lean_closure_set(v___x_186_, 3, v_a_180_);
lean_closure_set(v___x_186_, 4, v___f_185_);
v___x_187_ = lean_apply_2(v_x_181_, lean_box(0), v___x_186_);
v___x_188_ = lean_apply_4(v_toBind_182_, lean_box(0), lean_box(0), v___x_187_, v___f_184_);
return v___x_188_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__3___boxed(lean_object* v_toApplicative_189_, lean_object* v___x_190_, lean_object* v___x_191_, lean_object* v_e_192_, lean_object* v_a_193_, lean_object* v_x_194_, lean_object* v_toBind_195_, lean_object* v_a_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__3(v_toApplicative_189_, v___x_190_, v___x_191_, v_e_192_, v_a_193_, v_x_194_, v_toBind_195_, v_a_196_);
lean_dec(v_a_193_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__13(lean_object* v_toApplicative_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v_toPure_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v_toPure_201_ = lean_ctor_get(v_toApplicative_198_, 1);
lean_inc(v_toPure_201_);
lean_dec_ref(v_toApplicative_198_);
v___x_202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_202_, 0, v_a_199_);
lean_ctor_set(v___x_202_, 1, v_a_200_);
v___x_203_ = lean_apply_2(v_toPure_201_, lean_box(0), v___x_202_);
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__12(lean_object* v_toApplicative_204_, lean_object* v___y_205_, lean_object* v_a_206_){
_start:
{
lean_object* v_fst_207_; lean_object* v_snd_208_; lean_object* v_toPure_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v_fst_207_ = lean_ctor_get(v_a_206_, 0);
lean_inc(v_fst_207_);
v_snd_208_ = lean_ctor_get(v_a_206_, 1);
lean_inc(v_snd_208_);
lean_dec_ref(v_a_206_);
v_toPure_209_ = lean_ctor_get(v_toApplicative_204_, 1);
lean_inc(v_toPure_209_);
lean_dec_ref(v_toApplicative_204_);
v___x_210_ = l_Lean_Expr_updateAppN(v___y_205_, v_fst_207_, v_snd_208_);
lean_dec(v_snd_208_);
v___x_211_ = lean_apply_2(v_toPure_209_, lean_box(0), v___x_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__12___boxed(lean_object* v_toApplicative_212_, lean_object* v___y_213_, lean_object* v_a_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__12(v_toApplicative_212_, v___y_213_, v_a_214_);
lean_dec_ref(v___y_213_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19(lean_object* v_inst_219_, lean_object* v_x_220_, lean_object* v___x_221_, lean_object* v___x_222_, lean_object* v_inst_223_, lean_object* v___f_224_, lean_object* v___x_225_, lean_object* v___x_226_, lean_object* v_a_227_, lean_object* v_toBind_228_, lean_object* v___f_229_, lean_object* v_toApplicative_230_, lean_object* v_a_231_){
_start:
{
if (!lean_is_scalar(v_a_231_))
{
lean_object* v_val_239_; lean_object* v_toPure_240_; lean_object* v___x_241_; 
lean_dec(v___f_229_);
lean_dec(v_toBind_228_);
lean_dec_ref(v___x_226_);
lean_dec_ref(v___x_225_);
lean_dec(v___f_224_);
lean_dec_ref(v_inst_223_);
lean_dec_ref(v___x_222_);
lean_dec_ref(v___x_221_);
lean_dec(v_inst_219_);
v_val_239_ = lean_ctor_get(v_a_231_, 0);
lean_inc(v_val_239_);
lean_dec_ref_known(v_a_231_, 1);
v_toPure_240_ = lean_ctor_get(v_toApplicative_230_, 1);
lean_inc(v_toPure_240_);
lean_dec_ref(v_toApplicative_230_);
v___x_241_ = lean_apply_2(v_toPure_240_, lean_box(0), v_val_239_);
return v___x_241_;
}
else
{
lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_2625__overap_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
lean_dec_ref(v_toApplicative_230_);
v___x_232_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__1));
v___x_233_ = lean_apply_2(v_inst_219_, lean_box(0), v___x_232_);
lean_inc_ref(v___x_222_);
lean_inc_ref(v___x_221_);
v___x_234_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadLift___aux__1___boxed), 10, 9);
lean_closure_set(v___x_234_, 0, lean_box(0));
lean_closure_set(v___x_234_, 1, lean_box(0));
lean_closure_set(v___x_234_, 2, lean_box(0));
lean_closure_set(v___x_234_, 3, lean_box(0));
lean_closure_set(v___x_234_, 4, v_x_220_);
lean_closure_set(v___x_234_, 5, v___x_221_);
lean_closure_set(v___x_234_, 6, v___x_222_);
lean_closure_set(v___x_234_, 7, lean_box(0));
lean_closure_set(v___x_234_, 8, v___x_233_);
v___x_235_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__13___boxed), 13, 12);
lean_closure_set(v___x_235_, 0, lean_box(0));
lean_closure_set(v___x_235_, 1, lean_box(0));
lean_closure_set(v___x_235_, 2, lean_box(0));
lean_closure_set(v___x_235_, 3, lean_box(0));
lean_closure_set(v___x_235_, 4, v_x_220_);
lean_closure_set(v___x_235_, 5, v___x_221_);
lean_closure_set(v___x_235_, 6, v___x_222_);
lean_closure_set(v___x_235_, 7, v_inst_223_);
lean_closure_set(v___x_235_, 8, lean_box(0));
lean_closure_set(v___x_235_, 9, lean_box(0));
lean_closure_set(v___x_235_, 10, v___x_234_);
lean_closure_set(v___x_235_, 11, v___f_224_);
v___x_2625__overap_236_ = l_Lean_Core_withIncRecDepth___redArg(v___x_225_, v___x_226_, v___x_235_);
lean_inc(v_a_227_);
v___x_237_ = lean_apply_1(v___x_2625__overap_236_, v_a_227_);
v___x_238_ = lean_apply_4(v_toBind_228_, lean_box(0), lean_box(0), v___x_237_, v___f_229_);
return v___x_238_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___boxed(lean_object* v_inst_242_, lean_object* v_x_243_, lean_object* v___x_244_, lean_object* v___x_245_, lean_object* v_inst_246_, lean_object* v___f_247_, lean_object* v___x_248_, lean_object* v___x_249_, lean_object* v_a_250_, lean_object* v_toBind_251_, lean_object* v___f_252_, lean_object* v_toApplicative_253_, lean_object* v_a_254_){
_start:
{
lean_object* v_res_255_; 
v_res_255_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19(v_inst_242_, v_x_243_, v___x_244_, v___x_245_, v_inst_246_, v___f_247_, v___x_248_, v___x_249_, v_a_250_, v_toBind_251_, v___f_252_, v_toApplicative_253_, v_a_254_);
lean_dec(v_a_250_);
return v_res_255_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__4___boxed(lean_object* v_inst_258_, lean_object* v_inst_259_, lean_object* v_inst_260_, lean_object* v_pre_261_, lean_object* v_post_262_, lean_object* v_x_263_, lean_object* v_x_264_, lean_object* v___y_265_, lean_object* v_a_266_){
_start:
{
lean_object* v_res_267_; 
v_res_267_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__4(v_inst_258_, v_inst_259_, v_inst_260_, v_pre_261_, v_post_262_, v_x_263_, v_x_264_, v___y_265_, v_a_266_);
lean_dec(v___y_265_);
return v_res_267_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___boxed(lean_object* v_inst_268_, lean_object* v_inst_269_, lean_object* v_inst_270_, lean_object* v_pre_271_, lean_object* v_post_272_, lean_object* v_x_273_, lean_object* v_x_274_, lean_object* v_e_275_, lean_object* v_a_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_268_, v_inst_269_, v_inst_270_, v_pre_271_, v_post_272_, v_x_273_, v_x_274_, v_e_275_, v_a_276_);
lean_dec(v_a_276_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__14(lean_object* v_toApplicative_278_, lean_object* v_inst_279_, lean_object* v_inst_280_, lean_object* v_inst_281_, lean_object* v_pre_282_, lean_object* v_post_283_, lean_object* v_x_284_, lean_object* v_x_285_, lean_object* v_args_286_, lean_object* v___x_287_, lean_object* v___y_288_, lean_object* v_toBind_289_, lean_object* v_a_290_){
_start:
{
lean_object* v___f_291_; lean_object* v___x_292_; size_t v_sz_293_; size_t v___x_294_; lean_object* v___x_2498__overap_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
v___f_291_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_291_, 0, v_toApplicative_278_);
lean_closure_set(v___f_291_, 1, v_a_290_);
v___x_292_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___boxed), 9, 7);
lean_closure_set(v___x_292_, 0, v_inst_279_);
lean_closure_set(v___x_292_, 1, v_inst_280_);
lean_closure_set(v___x_292_, 2, v_inst_281_);
lean_closure_set(v___x_292_, 3, v_pre_282_);
lean_closure_set(v___x_292_, 4, v_post_283_);
lean_closure_set(v___x_292_, 5, v_x_284_);
lean_closure_set(v___x_292_, 6, v_x_285_);
v_sz_293_ = lean_array_size(v_args_286_);
v___x_294_ = ((size_t)0ULL);
v___x_2498__overap_295_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_287_, v___x_292_, v_sz_293_, v___x_294_, v_args_286_);
lean_inc(v___y_288_);
v___x_296_ = lean_apply_1(v___x_2498__overap_295_, v___y_288_);
v___x_297_ = lean_apply_4(v_toBind_289_, lean_box(0), lean_box(0), v___x_296_, v___f_291_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__14___boxed(lean_object* v_toApplicative_298_, lean_object* v_inst_299_, lean_object* v_inst_300_, lean_object* v_inst_301_, lean_object* v_pre_302_, lean_object* v_post_303_, lean_object* v_x_304_, lean_object* v_x_305_, lean_object* v_args_306_, lean_object* v___x_307_, lean_object* v___y_308_, lean_object* v_toBind_309_, lean_object* v_a_310_){
_start:
{
lean_object* v_res_311_; 
v_res_311_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__14(v_toApplicative_298_, v_inst_299_, v_inst_300_, v_inst_301_, v_pre_302_, v_post_303_, v_x_304_, v_x_305_, v_args_306_, v___x_307_, v___y_308_, v_toBind_309_, v_a_310_);
lean_dec(v___y_308_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__6(lean_object* v_binderType_312_, lean_object* v_a_313_, lean_object* v_binderName_314_, uint8_t v_binderInfo_315_, lean_object* v_inst_316_, lean_object* v_inst_317_, lean_object* v_inst_318_, lean_object* v_pre_319_, lean_object* v_post_320_, lean_object* v_x_321_, lean_object* v_x_322_, lean_object* v___y_323_, lean_object* v_body_324_, lean_object* v___y_325_, lean_object* v_a_326_){
_start:
{
size_t v___x_327_; size_t v___x_328_; uint8_t v___x_329_; 
v___x_327_ = lean_ptr_addr(v_binderType_312_);
v___x_328_ = lean_ptr_addr(v_a_313_);
v___x_329_ = lean_usize_dec_eq(v___x_327_, v___x_328_);
if (v___x_329_ == 0)
{
lean_object* v___x_330_; lean_object* v___x_331_; 
lean_dec_ref(v___y_325_);
v___x_330_ = l_Lean_Expr_forallE___override(v_binderName_314_, v_a_313_, v_a_326_, v_binderInfo_315_);
v___x_331_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_316_, v_inst_317_, v_inst_318_, v_pre_319_, v_post_320_, v_x_321_, v_x_322_, v___x_330_, v___y_323_);
return v___x_331_;
}
else
{
size_t v___x_332_; size_t v___x_333_; uint8_t v___x_334_; 
v___x_332_ = lean_ptr_addr(v_body_324_);
v___x_333_ = lean_ptr_addr(v_a_326_);
v___x_334_ = lean_usize_dec_eq(v___x_332_, v___x_333_);
if (v___x_334_ == 0)
{
lean_object* v___x_335_; lean_object* v___x_336_; 
lean_dec_ref(v___y_325_);
v___x_335_ = l_Lean_Expr_forallE___override(v_binderName_314_, v_a_313_, v_a_326_, v_binderInfo_315_);
v___x_336_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_316_, v_inst_317_, v_inst_318_, v_pre_319_, v_post_320_, v_x_321_, v_x_322_, v___x_335_, v___y_323_);
return v___x_336_;
}
else
{
uint8_t v___x_337_; 
v___x_337_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_315_, v_binderInfo_315_);
if (v___x_337_ == 0)
{
lean_object* v___x_338_; lean_object* v___x_339_; 
lean_dec_ref(v___y_325_);
v___x_338_ = l_Lean_Expr_forallE___override(v_binderName_314_, v_a_313_, v_a_326_, v_binderInfo_315_);
v___x_339_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_316_, v_inst_317_, v_inst_318_, v_pre_319_, v_post_320_, v_x_321_, v_x_322_, v___x_338_, v___y_323_);
return v___x_339_;
}
else
{
lean_object* v___x_340_; 
lean_dec_ref(v_a_326_);
lean_dec(v_binderName_314_);
lean_dec_ref(v_a_313_);
v___x_340_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_316_, v_inst_317_, v_inst_318_, v_pre_319_, v_post_320_, v_x_321_, v_x_322_, v___y_325_, v___y_323_);
return v___x_340_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__6___boxed(lean_object* v_binderType_341_, lean_object* v_a_342_, lean_object* v_binderName_343_, lean_object* v_binderInfo_344_, lean_object* v_inst_345_, lean_object* v_inst_346_, lean_object* v_inst_347_, lean_object* v_pre_348_, lean_object* v_post_349_, lean_object* v_x_350_, lean_object* v_x_351_, lean_object* v___y_352_, lean_object* v_body_353_, lean_object* v___y_354_, lean_object* v_a_355_){
_start:
{
uint8_t v_binderInfo_2922__boxed_356_; lean_object* v_res_357_; 
v_binderInfo_2922__boxed_356_ = lean_unbox(v_binderInfo_344_);
v_res_357_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__6(v_binderType_341_, v_a_342_, v_binderName_343_, v_binderInfo_2922__boxed_356_, v_inst_345_, v_inst_346_, v_inst_347_, v_pre_348_, v_post_349_, v_x_350_, v_x_351_, v___y_352_, v_body_353_, v___y_354_, v_a_355_);
lean_dec_ref(v_body_353_);
lean_dec(v___y_352_);
lean_dec_ref(v_binderType_341_);
return v_res_357_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__5(lean_object* v_binderType_358_, lean_object* v_binderName_359_, uint8_t v_binderInfo_360_, lean_object* v_inst_361_, lean_object* v_inst_362_, lean_object* v_inst_363_, lean_object* v_pre_364_, lean_object* v_post_365_, lean_object* v_x_366_, lean_object* v_x_367_, lean_object* v___y_368_, lean_object* v_body_369_, lean_object* v___y_370_, lean_object* v_toBind_371_, lean_object* v_a_372_){
_start:
{
lean_object* v___x_373_; lean_object* v___f_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_373_ = lean_box(v_binderInfo_360_);
lean_inc_ref(v_body_369_);
lean_inc(v___y_368_);
lean_inc(v_x_367_);
lean_inc(v_post_365_);
lean_inc(v_pre_364_);
lean_inc_ref(v_inst_363_);
lean_inc(v_inst_362_);
lean_inc_ref(v_inst_361_);
v___f_374_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__6___boxed), 15, 14);
lean_closure_set(v___f_374_, 0, v_binderType_358_);
lean_closure_set(v___f_374_, 1, v_a_372_);
lean_closure_set(v___f_374_, 2, v_binderName_359_);
lean_closure_set(v___f_374_, 3, v___x_373_);
lean_closure_set(v___f_374_, 4, v_inst_361_);
lean_closure_set(v___f_374_, 5, v_inst_362_);
lean_closure_set(v___f_374_, 6, v_inst_363_);
lean_closure_set(v___f_374_, 7, v_pre_364_);
lean_closure_set(v___f_374_, 8, v_post_365_);
lean_closure_set(v___f_374_, 9, v_x_366_);
lean_closure_set(v___f_374_, 10, v_x_367_);
lean_closure_set(v___f_374_, 11, v___y_368_);
lean_closure_set(v___f_374_, 12, v_body_369_);
lean_closure_set(v___f_374_, 13, v___y_370_);
v___x_375_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_361_, v_inst_362_, v_inst_363_, v_pre_364_, v_post_365_, v_x_366_, v_x_367_, v_body_369_, v___y_368_);
v___x_376_ = lean_apply_4(v_toBind_371_, lean_box(0), lean_box(0), v___x_375_, v___f_374_);
return v___x_376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__5___boxed(lean_object* v_binderType_377_, lean_object* v_binderName_378_, lean_object* v_binderInfo_379_, lean_object* v_inst_380_, lean_object* v_inst_381_, lean_object* v_inst_382_, lean_object* v_pre_383_, lean_object* v_post_384_, lean_object* v_x_385_, lean_object* v_x_386_, lean_object* v___y_387_, lean_object* v_body_388_, lean_object* v___y_389_, lean_object* v_toBind_390_, lean_object* v_a_391_){
_start:
{
uint8_t v_binderInfo_2795__boxed_392_; lean_object* v_res_393_; 
v_binderInfo_2795__boxed_392_ = lean_unbox(v_binderInfo_379_);
v_res_393_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__5(v_binderType_377_, v_binderName_378_, v_binderInfo_2795__boxed_392_, v_inst_380_, v_inst_381_, v_inst_382_, v_pre_383_, v_post_384_, v_x_385_, v_x_386_, v___y_387_, v_body_388_, v___y_389_, v_toBind_390_, v_a_391_);
lean_dec(v___y_387_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__7(lean_object* v_binderType_394_, lean_object* v_a_395_, lean_object* v_binderName_396_, uint8_t v_binderInfo_397_, lean_object* v_inst_398_, lean_object* v_inst_399_, lean_object* v_inst_400_, lean_object* v_pre_401_, lean_object* v_post_402_, lean_object* v_x_403_, lean_object* v_x_404_, lean_object* v___y_405_, lean_object* v_body_406_, lean_object* v___y_407_, lean_object* v_a_408_){
_start:
{
size_t v___x_409_; size_t v___x_410_; uint8_t v___x_411_; 
v___x_409_ = lean_ptr_addr(v_binderType_394_);
v___x_410_ = lean_ptr_addr(v_a_395_);
v___x_411_ = lean_usize_dec_eq(v___x_409_, v___x_410_);
if (v___x_411_ == 0)
{
lean_object* v___x_412_; lean_object* v___x_413_; 
lean_dec_ref(v___y_407_);
v___x_412_ = l_Lean_Expr_lam___override(v_binderName_396_, v_a_395_, v_a_408_, v_binderInfo_397_);
v___x_413_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_398_, v_inst_399_, v_inst_400_, v_pre_401_, v_post_402_, v_x_403_, v_x_404_, v___x_412_, v___y_405_);
return v___x_413_;
}
else
{
size_t v___x_414_; size_t v___x_415_; uint8_t v___x_416_; 
v___x_414_ = lean_ptr_addr(v_body_406_);
v___x_415_ = lean_ptr_addr(v_a_408_);
v___x_416_ = lean_usize_dec_eq(v___x_414_, v___x_415_);
if (v___x_416_ == 0)
{
lean_object* v___x_417_; lean_object* v___x_418_; 
lean_dec_ref(v___y_407_);
v___x_417_ = l_Lean_Expr_lam___override(v_binderName_396_, v_a_395_, v_a_408_, v_binderInfo_397_);
v___x_418_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_398_, v_inst_399_, v_inst_400_, v_pre_401_, v_post_402_, v_x_403_, v_x_404_, v___x_417_, v___y_405_);
return v___x_418_;
}
else
{
uint8_t v___x_419_; 
v___x_419_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_397_, v_binderInfo_397_);
if (v___x_419_ == 0)
{
lean_object* v___x_420_; lean_object* v___x_421_; 
lean_dec_ref(v___y_407_);
v___x_420_ = l_Lean_Expr_lam___override(v_binderName_396_, v_a_395_, v_a_408_, v_binderInfo_397_);
v___x_421_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_398_, v_inst_399_, v_inst_400_, v_pre_401_, v_post_402_, v_x_403_, v_x_404_, v___x_420_, v___y_405_);
return v___x_421_;
}
else
{
lean_object* v___x_422_; 
lean_dec_ref(v_a_408_);
lean_dec(v_binderName_396_);
lean_dec_ref(v_a_395_);
v___x_422_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_398_, v_inst_399_, v_inst_400_, v_pre_401_, v_post_402_, v_x_403_, v_x_404_, v___y_407_, v___y_405_);
return v___x_422_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__7___boxed(lean_object* v_binderType_423_, lean_object* v_a_424_, lean_object* v_binderName_425_, lean_object* v_binderInfo_426_, lean_object* v_inst_427_, lean_object* v_inst_428_, lean_object* v_inst_429_, lean_object* v_pre_430_, lean_object* v_post_431_, lean_object* v_x_432_, lean_object* v_x_433_, lean_object* v___y_434_, lean_object* v_body_435_, lean_object* v___y_436_, lean_object* v_a_437_){
_start:
{
uint8_t v_binderInfo_2947__boxed_438_; lean_object* v_res_439_; 
v_binderInfo_2947__boxed_438_ = lean_unbox(v_binderInfo_426_);
v_res_439_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__7(v_binderType_423_, v_a_424_, v_binderName_425_, v_binderInfo_2947__boxed_438_, v_inst_427_, v_inst_428_, v_inst_429_, v_pre_430_, v_post_431_, v_x_432_, v_x_433_, v___y_434_, v_body_435_, v___y_436_, v_a_437_);
lean_dec_ref(v_body_435_);
lean_dec(v___y_434_);
lean_dec_ref(v_binderType_423_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__8(lean_object* v_binderType_440_, lean_object* v_binderName_441_, uint8_t v_binderInfo_442_, lean_object* v_inst_443_, lean_object* v_inst_444_, lean_object* v_inst_445_, lean_object* v_pre_446_, lean_object* v_post_447_, lean_object* v_x_448_, lean_object* v_x_449_, lean_object* v___y_450_, lean_object* v_body_451_, lean_object* v___y_452_, lean_object* v_toBind_453_, lean_object* v_a_454_){
_start:
{
lean_object* v___x_455_; lean_object* v___f_456_; lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_455_ = lean_box(v_binderInfo_442_);
lean_inc_ref(v_body_451_);
lean_inc(v___y_450_);
lean_inc(v_x_449_);
lean_inc(v_post_447_);
lean_inc(v_pre_446_);
lean_inc_ref(v_inst_445_);
lean_inc(v_inst_444_);
lean_inc_ref(v_inst_443_);
v___f_456_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__7___boxed), 15, 14);
lean_closure_set(v___f_456_, 0, v_binderType_440_);
lean_closure_set(v___f_456_, 1, v_a_454_);
lean_closure_set(v___f_456_, 2, v_binderName_441_);
lean_closure_set(v___f_456_, 3, v___x_455_);
lean_closure_set(v___f_456_, 4, v_inst_443_);
lean_closure_set(v___f_456_, 5, v_inst_444_);
lean_closure_set(v___f_456_, 6, v_inst_445_);
lean_closure_set(v___f_456_, 7, v_pre_446_);
lean_closure_set(v___f_456_, 8, v_post_447_);
lean_closure_set(v___f_456_, 9, v_x_448_);
lean_closure_set(v___f_456_, 10, v_x_449_);
lean_closure_set(v___f_456_, 11, v___y_450_);
lean_closure_set(v___f_456_, 12, v_body_451_);
lean_closure_set(v___f_456_, 13, v___y_452_);
v___x_457_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_443_, v_inst_444_, v_inst_445_, v_pre_446_, v_post_447_, v_x_448_, v_x_449_, v_body_451_, v___y_450_);
v___x_458_ = lean_apply_4(v_toBind_453_, lean_box(0), lean_box(0), v___x_457_, v___f_456_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__8___boxed(lean_object* v_binderType_459_, lean_object* v_binderName_460_, lean_object* v_binderInfo_461_, lean_object* v_inst_462_, lean_object* v_inst_463_, lean_object* v_inst_464_, lean_object* v_pre_465_, lean_object* v_post_466_, lean_object* v_x_467_, lean_object* v_x_468_, lean_object* v___y_469_, lean_object* v_body_470_, lean_object* v___y_471_, lean_object* v_toBind_472_, lean_object* v_a_473_){
_start:
{
uint8_t v_binderInfo_2809__boxed_474_; lean_object* v_res_475_; 
v_binderInfo_2809__boxed_474_ = lean_unbox(v_binderInfo_461_);
v_res_475_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__8(v_binderType_459_, v_binderName_460_, v_binderInfo_2809__boxed_474_, v_inst_462_, v_inst_463_, v_inst_464_, v_pre_465_, v_post_466_, v_x_467_, v_x_468_, v___y_469_, v_body_470_, v___y_471_, v_toBind_472_, v_a_473_);
lean_dec(v___y_469_);
return v_res_475_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__9(lean_object* v_type_476_, lean_object* v_a_477_, lean_object* v_declName_478_, lean_object* v_a_479_, uint8_t v_nondep_480_, lean_object* v_inst_481_, lean_object* v_inst_482_, lean_object* v_inst_483_, lean_object* v_pre_484_, lean_object* v_post_485_, lean_object* v_x_486_, lean_object* v_x_487_, lean_object* v___y_488_, lean_object* v_value_489_, lean_object* v_body_490_, lean_object* v___y_491_, lean_object* v_a_492_){
_start:
{
size_t v___x_493_; size_t v___x_494_; uint8_t v___x_495_; 
v___x_493_ = lean_ptr_addr(v_type_476_);
v___x_494_ = lean_ptr_addr(v_a_477_);
v___x_495_ = lean_usize_dec_eq(v___x_493_, v___x_494_);
if (v___x_495_ == 0)
{
lean_object* v___x_496_; lean_object* v___x_497_; 
lean_dec_ref(v___y_491_);
v___x_496_ = l_Lean_Expr_letE___override(v_declName_478_, v_a_477_, v_a_479_, v_a_492_, v_nondep_480_);
v___x_497_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_481_, v_inst_482_, v_inst_483_, v_pre_484_, v_post_485_, v_x_486_, v_x_487_, v___x_496_, v___y_488_);
return v___x_497_;
}
else
{
size_t v___x_498_; size_t v___x_499_; uint8_t v___x_500_; 
v___x_498_ = lean_ptr_addr(v_value_489_);
v___x_499_ = lean_ptr_addr(v_a_479_);
v___x_500_ = lean_usize_dec_eq(v___x_498_, v___x_499_);
if (v___x_500_ == 0)
{
lean_object* v___x_501_; lean_object* v___x_502_; 
lean_dec_ref(v___y_491_);
v___x_501_ = l_Lean_Expr_letE___override(v_declName_478_, v_a_477_, v_a_479_, v_a_492_, v_nondep_480_);
v___x_502_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_481_, v_inst_482_, v_inst_483_, v_pre_484_, v_post_485_, v_x_486_, v_x_487_, v___x_501_, v___y_488_);
return v___x_502_;
}
else
{
size_t v___x_503_; size_t v___x_504_; uint8_t v___x_505_; 
v___x_503_ = lean_ptr_addr(v_body_490_);
v___x_504_ = lean_ptr_addr(v_a_492_);
v___x_505_ = lean_usize_dec_eq(v___x_503_, v___x_504_);
if (v___x_505_ == 0)
{
lean_object* v___x_506_; lean_object* v___x_507_; 
lean_dec_ref(v___y_491_);
v___x_506_ = l_Lean_Expr_letE___override(v_declName_478_, v_a_477_, v_a_479_, v_a_492_, v_nondep_480_);
v___x_507_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_481_, v_inst_482_, v_inst_483_, v_pre_484_, v_post_485_, v_x_486_, v_x_487_, v___x_506_, v___y_488_);
return v___x_507_;
}
else
{
lean_object* v___x_508_; 
lean_dec_ref(v_a_492_);
lean_dec_ref(v_a_479_);
lean_dec(v_declName_478_);
lean_dec_ref(v_a_477_);
v___x_508_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_481_, v_inst_482_, v_inst_483_, v_pre_484_, v_post_485_, v_x_486_, v_x_487_, v___y_491_, v___y_488_);
return v___x_508_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__9___boxed(lean_object** _args){
lean_object* v_type_509_ = _args[0];
lean_object* v_a_510_ = _args[1];
lean_object* v_declName_511_ = _args[2];
lean_object* v_a_512_ = _args[3];
lean_object* v_nondep_513_ = _args[4];
lean_object* v_inst_514_ = _args[5];
lean_object* v_inst_515_ = _args[6];
lean_object* v_inst_516_ = _args[7];
lean_object* v_pre_517_ = _args[8];
lean_object* v_post_518_ = _args[9];
lean_object* v_x_519_ = _args[10];
lean_object* v_x_520_ = _args[11];
lean_object* v___y_521_ = _args[12];
lean_object* v_value_522_ = _args[13];
lean_object* v_body_523_ = _args[14];
lean_object* v___y_524_ = _args[15];
lean_object* v_a_525_ = _args[16];
_start:
{
uint8_t v_nondep_2972__boxed_526_; lean_object* v_res_527_; 
v_nondep_2972__boxed_526_ = lean_unbox(v_nondep_513_);
v_res_527_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__9(v_type_509_, v_a_510_, v_declName_511_, v_a_512_, v_nondep_2972__boxed_526_, v_inst_514_, v_inst_515_, v_inst_516_, v_pre_517_, v_post_518_, v_x_519_, v_x_520_, v___y_521_, v_value_522_, v_body_523_, v___y_524_, v_a_525_);
lean_dec_ref(v_body_523_);
lean_dec_ref(v_value_522_);
lean_dec(v___y_521_);
lean_dec_ref(v_type_509_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__10(lean_object* v_type_528_, lean_object* v_a_529_, lean_object* v_declName_530_, uint8_t v_nondep_531_, lean_object* v_inst_532_, lean_object* v_inst_533_, lean_object* v_inst_534_, lean_object* v_pre_535_, lean_object* v_post_536_, lean_object* v_x_537_, lean_object* v_x_538_, lean_object* v___y_539_, lean_object* v_value_540_, lean_object* v_body_541_, lean_object* v___y_542_, lean_object* v_toBind_543_, lean_object* v_a_544_){
_start:
{
lean_object* v___x_545_; lean_object* v___f_546_; lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_545_ = lean_box(v_nondep_531_);
lean_inc_ref(v_body_541_);
lean_inc(v___y_539_);
lean_inc(v_x_538_);
lean_inc(v_post_536_);
lean_inc(v_pre_535_);
lean_inc_ref(v_inst_534_);
lean_inc(v_inst_533_);
lean_inc_ref(v_inst_532_);
v___f_546_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__9___boxed), 17, 16);
lean_closure_set(v___f_546_, 0, v_type_528_);
lean_closure_set(v___f_546_, 1, v_a_529_);
lean_closure_set(v___f_546_, 2, v_declName_530_);
lean_closure_set(v___f_546_, 3, v_a_544_);
lean_closure_set(v___f_546_, 4, v___x_545_);
lean_closure_set(v___f_546_, 5, v_inst_532_);
lean_closure_set(v___f_546_, 6, v_inst_533_);
lean_closure_set(v___f_546_, 7, v_inst_534_);
lean_closure_set(v___f_546_, 8, v_pre_535_);
lean_closure_set(v___f_546_, 9, v_post_536_);
lean_closure_set(v___f_546_, 10, v_x_537_);
lean_closure_set(v___f_546_, 11, v_x_538_);
lean_closure_set(v___f_546_, 12, v___y_539_);
lean_closure_set(v___f_546_, 13, v_value_540_);
lean_closure_set(v___f_546_, 14, v_body_541_);
lean_closure_set(v___f_546_, 15, v___y_542_);
v___x_547_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_532_, v_inst_533_, v_inst_534_, v_pre_535_, v_post_536_, v_x_537_, v_x_538_, v_body_541_, v___y_539_);
v___x_548_ = lean_apply_4(v_toBind_543_, lean_box(0), lean_box(0), v___x_547_, v___f_546_);
return v___x_548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_type_549_ = _args[0];
lean_object* v_a_550_ = _args[1];
lean_object* v_declName_551_ = _args[2];
lean_object* v_nondep_552_ = _args[3];
lean_object* v_inst_553_ = _args[4];
lean_object* v_inst_554_ = _args[5];
lean_object* v_inst_555_ = _args[6];
lean_object* v_pre_556_ = _args[7];
lean_object* v_post_557_ = _args[8];
lean_object* v_x_558_ = _args[9];
lean_object* v_x_559_ = _args[10];
lean_object* v___y_560_ = _args[11];
lean_object* v_value_561_ = _args[12];
lean_object* v_body_562_ = _args[13];
lean_object* v___y_563_ = _args[14];
lean_object* v_toBind_564_ = _args[15];
lean_object* v_a_565_ = _args[16];
_start:
{
uint8_t v_nondep_2765__boxed_566_; lean_object* v_res_567_; 
v_nondep_2765__boxed_566_ = lean_unbox(v_nondep_552_);
v_res_567_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__10(v_type_549_, v_a_550_, v_declName_551_, v_nondep_2765__boxed_566_, v_inst_553_, v_inst_554_, v_inst_555_, v_pre_556_, v_post_557_, v_x_558_, v_x_559_, v___y_560_, v_value_561_, v_body_562_, v___y_563_, v_toBind_564_, v_a_565_);
lean_dec(v___y_560_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__11(lean_object* v_type_568_, lean_object* v_declName_569_, uint8_t v_nondep_570_, lean_object* v_inst_571_, lean_object* v_inst_572_, lean_object* v_inst_573_, lean_object* v_pre_574_, lean_object* v_post_575_, lean_object* v_x_576_, lean_object* v_x_577_, lean_object* v___y_578_, lean_object* v_value_579_, lean_object* v_body_580_, lean_object* v___y_581_, lean_object* v_toBind_582_, lean_object* v_a_583_){
_start:
{
lean_object* v___x_584_; lean_object* v___f_585_; lean_object* v___x_586_; lean_object* v___x_587_; 
v___x_584_ = lean_box(v_nondep_570_);
lean_inc(v_toBind_582_);
lean_inc_ref(v_value_579_);
lean_inc(v___y_578_);
lean_inc(v_x_577_);
lean_inc(v_post_575_);
lean_inc(v_pre_574_);
lean_inc_ref(v_inst_573_);
lean_inc(v_inst_572_);
lean_inc_ref(v_inst_571_);
v___f_585_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_585_, 0, v_type_568_);
lean_closure_set(v___f_585_, 1, v_a_583_);
lean_closure_set(v___f_585_, 2, v_declName_569_);
lean_closure_set(v___f_585_, 3, v___x_584_);
lean_closure_set(v___f_585_, 4, v_inst_571_);
lean_closure_set(v___f_585_, 5, v_inst_572_);
lean_closure_set(v___f_585_, 6, v_inst_573_);
lean_closure_set(v___f_585_, 7, v_pre_574_);
lean_closure_set(v___f_585_, 8, v_post_575_);
lean_closure_set(v___f_585_, 9, v_x_576_);
lean_closure_set(v___f_585_, 10, v_x_577_);
lean_closure_set(v___f_585_, 11, v___y_578_);
lean_closure_set(v___f_585_, 12, v_value_579_);
lean_closure_set(v___f_585_, 13, v_body_580_);
lean_closure_set(v___f_585_, 14, v___y_581_);
lean_closure_set(v___f_585_, 15, v_toBind_582_);
v___x_586_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_571_, v_inst_572_, v_inst_573_, v_pre_574_, v_post_575_, v_x_576_, v_x_577_, v_value_579_, v___y_578_);
v___x_587_ = lean_apply_4(v_toBind_582_, lean_box(0), lean_box(0), v___x_586_, v___f_585_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__11___boxed(lean_object* v_type_588_, lean_object* v_declName_589_, lean_object* v_nondep_590_, lean_object* v_inst_591_, lean_object* v_inst_592_, lean_object* v_inst_593_, lean_object* v_pre_594_, lean_object* v_post_595_, lean_object* v_x_596_, lean_object* v_x_597_, lean_object* v___y_598_, lean_object* v_value_599_, lean_object* v_body_600_, lean_object* v___y_601_, lean_object* v_toBind_602_, lean_object* v_a_603_){
_start:
{
uint8_t v_nondep_2780__boxed_604_; lean_object* v_res_605_; 
v_nondep_2780__boxed_604_ = lean_unbox(v_nondep_590_);
v_res_605_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__11(v_type_588_, v_declName_589_, v_nondep_2780__boxed_604_, v_inst_591_, v_inst_592_, v_inst_593_, v_pre_594_, v_post_595_, v_x_596_, v_x_597_, v___y_598_, v_value_599_, v_body_600_, v___y_601_, v_toBind_602_, v_a_603_);
lean_dec(v___y_598_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__15(lean_object* v_expr_608_, lean_object* v_data_609_, lean_object* v_inst_610_, lean_object* v_inst_611_, lean_object* v_inst_612_, lean_object* v_pre_613_, lean_object* v_post_614_, lean_object* v_x_615_, lean_object* v_x_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v_a_619_){
_start:
{
size_t v___x_620_; size_t v___x_621_; uint8_t v___x_622_; 
v___x_620_ = lean_ptr_addr(v_expr_608_);
v___x_621_ = lean_ptr_addr(v_a_619_);
v___x_622_ = lean_usize_dec_eq(v___x_620_, v___x_621_);
if (v___x_622_ == 0)
{
lean_object* v___x_623_; lean_object* v___x_624_; 
lean_dec_ref(v___y_618_);
v___x_623_ = l_Lean_Expr_mdata___override(v_data_609_, v_a_619_);
v___x_624_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_610_, v_inst_611_, v_inst_612_, v_pre_613_, v_post_614_, v_x_615_, v_x_616_, v___x_623_, v___y_617_);
return v___x_624_;
}
else
{
lean_object* v___x_625_; 
lean_dec_ref(v_a_619_);
lean_dec(v_data_609_);
v___x_625_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_610_, v_inst_611_, v_inst_612_, v_pre_613_, v_post_614_, v_x_615_, v_x_616_, v___y_618_, v___y_617_);
return v___x_625_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__15___boxed(lean_object* v_expr_626_, lean_object* v_data_627_, lean_object* v_inst_628_, lean_object* v_inst_629_, lean_object* v_inst_630_, lean_object* v_pre_631_, lean_object* v_post_632_, lean_object* v_x_633_, lean_object* v_x_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v_a_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__15(v_expr_626_, v_data_627_, v_inst_628_, v_inst_629_, v_inst_630_, v_pre_631_, v_post_632_, v_x_633_, v_x_634_, v___y_635_, v___y_636_, v_a_637_);
lean_dec(v___y_635_);
lean_dec_ref(v_expr_626_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__16(lean_object* v_struct_639_, lean_object* v_typeName_640_, lean_object* v_idx_641_, lean_object* v_inst_642_, lean_object* v_inst_643_, lean_object* v_inst_644_, lean_object* v_pre_645_, lean_object* v_post_646_, lean_object* v_x_647_, lean_object* v_x_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v_a_651_){
_start:
{
size_t v___x_652_; size_t v___x_653_; uint8_t v___x_654_; 
v___x_652_ = lean_ptr_addr(v_struct_639_);
v___x_653_ = lean_ptr_addr(v_a_651_);
v___x_654_ = lean_usize_dec_eq(v___x_652_, v___x_653_);
if (v___x_654_ == 0)
{
lean_object* v___x_655_; lean_object* v___x_656_; 
lean_dec_ref(v___y_650_);
v___x_655_ = l_Lean_Expr_proj___override(v_typeName_640_, v_idx_641_, v_a_651_);
v___x_656_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_642_, v_inst_643_, v_inst_644_, v_pre_645_, v_post_646_, v_x_647_, v_x_648_, v___x_655_, v___y_649_);
return v___x_656_;
}
else
{
lean_object* v___x_657_; 
lean_dec_ref(v_a_651_);
lean_dec(v_idx_641_);
lean_dec(v_typeName_640_);
v___x_657_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_642_, v_inst_643_, v_inst_644_, v_pre_645_, v_post_646_, v_x_647_, v_x_648_, v___y_650_, v___y_649_);
return v___x_657_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__16___boxed(lean_object* v_struct_658_, lean_object* v_typeName_659_, lean_object* v_idx_660_, lean_object* v_inst_661_, lean_object* v_inst_662_, lean_object* v_inst_663_, lean_object* v_pre_664_, lean_object* v_post_665_, lean_object* v_x_666_, lean_object* v_x_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v_a_670_){
_start:
{
lean_object* v_res_671_; 
v_res_671_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__16(v_struct_658_, v_typeName_659_, v_idx_660_, v_inst_661_, v_inst_662_, v_inst_663_, v_pre_664_, v_post_665_, v_x_666_, v_x_667_, v___y_668_, v___y_669_, v_a_670_);
lean_dec(v___y_668_);
lean_dec_ref(v_struct_658_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17(lean_object* v_toApplicative_672_, lean_object* v_inst_673_, lean_object* v_inst_674_, lean_object* v_inst_675_, lean_object* v_pre_676_, lean_object* v_post_677_, lean_object* v_x_678_, lean_object* v_x_679_, lean_object* v___y_680_, lean_object* v_toBind_681_, lean_object* v___f_682_, lean_object* v___x_683_, lean_object* v___f_684_, lean_object* v_e_685_, lean_object* v_a_686_){
_start:
{
lean_object* v___y_688_; lean_object* v_f_689_; lean_object* v_args_690_; lean_object* v___y_697_; 
switch(lean_ptr_tag(v_a_686_))
{
case 0:
{
lean_object* v_e_741_; lean_object* v_toPure_742_; lean_object* v___x_743_; 
lean_dec_ref(v_e_685_);
lean_dec(v___f_684_);
lean_dec_ref(v___x_683_);
lean_dec(v___f_682_);
lean_dec(v_toBind_681_);
lean_dec(v_x_679_);
lean_dec(v_post_677_);
lean_dec(v_pre_676_);
lean_dec_ref(v_inst_675_);
lean_dec(v_inst_674_);
lean_dec_ref(v_inst_673_);
v_e_741_ = lean_ctor_get(v_a_686_, 0);
lean_inc_ref(v_e_741_);
lean_dec_ref_known(v_a_686_, 1);
v_toPure_742_ = lean_ctor_get(v_toApplicative_672_, 1);
lean_inc(v_toPure_742_);
lean_dec_ref(v_toApplicative_672_);
v___x_743_ = lean_apply_2(v_toPure_742_, lean_box(0), v_e_741_);
return v___x_743_;
}
case 1:
{
lean_object* v_e_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
lean_dec_ref(v_e_685_);
lean_dec(v___f_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v_toApplicative_672_);
v_e_744_ = lean_ctor_get(v_a_686_, 0);
lean_inc_ref(v_e_744_);
lean_dec_ref_known(v_a_686_, 1);
v___x_745_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_673_, v_inst_674_, v_inst_675_, v_pre_676_, v_post_677_, v_x_678_, v_x_679_, v_e_744_, v___y_680_);
v___x_746_ = lean_apply_4(v_toBind_681_, lean_box(0), lean_box(0), v___x_745_, v___f_682_);
return v___x_746_;
}
case 2:
{
lean_object* v_e_x3f_747_; 
lean_dec(v___f_682_);
v_e_x3f_747_ = lean_ctor_get(v_a_686_, 0);
lean_inc(v_e_x3f_747_);
lean_dec_ref_known(v_a_686_, 1);
if (!lean_is_scalar(v_e_x3f_747_))
{
lean_object* v_val_748_; 
lean_dec_ref(v_e_685_);
v_val_748_ = lean_ctor_get(v_e_x3f_747_, 0);
lean_inc(v_val_748_);
lean_dec_ref_known(v_e_x3f_747_, 1);
v___y_697_ = v_val_748_;
goto v___jp_696_;
}
else
{
v___y_697_ = v_e_685_;
goto v___jp_696_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_687_:
{
lean_object* v___f_691_; lean_object* v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; 
lean_inc_n(v_toBind_681_, 3);
lean_inc(v___y_680_);
lean_inc(v_x_679_);
lean_inc(v_post_677_);
lean_inc(v_pre_676_);
lean_inc_ref(v_inst_675_);
lean_inc(v_inst_674_);
lean_inc_ref(v_inst_673_);
v___f_691_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__14___boxed), 13, 12);
lean_closure_set(v___f_691_, 0, v_toApplicative_672_);
lean_closure_set(v___f_691_, 1, v_inst_673_);
lean_closure_set(v___f_691_, 2, v_inst_674_);
lean_closure_set(v___f_691_, 3, v_inst_675_);
lean_closure_set(v___f_691_, 4, v_pre_676_);
lean_closure_set(v___f_691_, 5, v_post_677_);
lean_closure_set(v___f_691_, 6, v_x_678_);
lean_closure_set(v___f_691_, 7, v_x_679_);
lean_closure_set(v___f_691_, 8, v_args_690_);
lean_closure_set(v___f_691_, 9, v___x_683_);
lean_closure_set(v___f_691_, 10, v___y_680_);
lean_closure_set(v___f_691_, 11, v_toBind_681_);
v___x_692_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_673_, v_inst_674_, v_inst_675_, v_pre_676_, v_post_677_, v_x_678_, v_x_679_, v_f_689_, v___y_680_);
v___x_693_ = lean_apply_4(v_toBind_681_, lean_box(0), lean_box(0), v___x_692_, v___f_691_);
v___x_694_ = lean_apply_4(v_toBind_681_, lean_box(0), lean_box(0), v___x_693_, v___y_688_);
v___x_695_ = lean_apply_4(v_toBind_681_, lean_box(0), lean_box(0), v___x_694_, v___f_684_);
return v___x_695_;
}
v___jp_696_:
{
switch(lean_ptr_tag(v___y_697_))
{
case 7:
{
lean_object* v_binderName_698_; lean_object* v_binderType_699_; lean_object* v_body_700_; uint8_t v_binderInfo_701_; lean_object* v___x_702_; lean_object* v___f_703_; lean_object* v___x_704_; lean_object* v___x_705_; 
lean_dec(v___f_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v_toApplicative_672_);
v_binderName_698_ = lean_ctor_get(v___y_697_, 0);
lean_inc(v_binderName_698_);
v_binderType_699_ = lean_ctor_get(v___y_697_, 1);
lean_inc_ref_n(v_binderType_699_, 2);
v_body_700_ = lean_ctor_get(v___y_697_, 2);
lean_inc_ref(v_body_700_);
v_binderInfo_701_ = lean_ctor_get_uint8(v___y_697_, sizeof(void*)*3 + 8);
v___x_702_ = lean_box(v_binderInfo_701_);
lean_inc(v_toBind_681_);
lean_inc(v___y_680_);
lean_inc(v_x_679_);
lean_inc(v_post_677_);
lean_inc(v_pre_676_);
lean_inc_ref(v_inst_675_);
lean_inc(v_inst_674_);
lean_inc_ref(v_inst_673_);
v___f_703_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__5___boxed), 15, 14);
lean_closure_set(v___f_703_, 0, v_binderType_699_);
lean_closure_set(v___f_703_, 1, v_binderName_698_);
lean_closure_set(v___f_703_, 2, v___x_702_);
lean_closure_set(v___f_703_, 3, v_inst_673_);
lean_closure_set(v___f_703_, 4, v_inst_674_);
lean_closure_set(v___f_703_, 5, v_inst_675_);
lean_closure_set(v___f_703_, 6, v_pre_676_);
lean_closure_set(v___f_703_, 7, v_post_677_);
lean_closure_set(v___f_703_, 8, v_x_678_);
lean_closure_set(v___f_703_, 9, v_x_679_);
lean_closure_set(v___f_703_, 10, v___y_680_);
lean_closure_set(v___f_703_, 11, v_body_700_);
lean_closure_set(v___f_703_, 12, v___y_697_);
lean_closure_set(v___f_703_, 13, v_toBind_681_);
v___x_704_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_673_, v_inst_674_, v_inst_675_, v_pre_676_, v_post_677_, v_x_678_, v_x_679_, v_binderType_699_, v___y_680_);
v___x_705_ = lean_apply_4(v_toBind_681_, lean_box(0), lean_box(0), v___x_704_, v___f_703_);
return v___x_705_;
}
case 6:
{
lean_object* v_binderName_706_; lean_object* v_binderType_707_; lean_object* v_body_708_; uint8_t v_binderInfo_709_; lean_object* v___x_710_; lean_object* v___f_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
lean_dec(v___f_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v_toApplicative_672_);
v_binderName_706_ = lean_ctor_get(v___y_697_, 0);
lean_inc(v_binderName_706_);
v_binderType_707_ = lean_ctor_get(v___y_697_, 1);
lean_inc_ref_n(v_binderType_707_, 2);
v_body_708_ = lean_ctor_get(v___y_697_, 2);
lean_inc_ref(v_body_708_);
v_binderInfo_709_ = lean_ctor_get_uint8(v___y_697_, sizeof(void*)*3 + 8);
v___x_710_ = lean_box(v_binderInfo_709_);
lean_inc(v_toBind_681_);
lean_inc(v___y_680_);
lean_inc(v_x_679_);
lean_inc(v_post_677_);
lean_inc(v_pre_676_);
lean_inc_ref(v_inst_675_);
lean_inc(v_inst_674_);
lean_inc_ref(v_inst_673_);
v___f_711_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__8___boxed), 15, 14);
lean_closure_set(v___f_711_, 0, v_binderType_707_);
lean_closure_set(v___f_711_, 1, v_binderName_706_);
lean_closure_set(v___f_711_, 2, v___x_710_);
lean_closure_set(v___f_711_, 3, v_inst_673_);
lean_closure_set(v___f_711_, 4, v_inst_674_);
lean_closure_set(v___f_711_, 5, v_inst_675_);
lean_closure_set(v___f_711_, 6, v_pre_676_);
lean_closure_set(v___f_711_, 7, v_post_677_);
lean_closure_set(v___f_711_, 8, v_x_678_);
lean_closure_set(v___f_711_, 9, v_x_679_);
lean_closure_set(v___f_711_, 10, v___y_680_);
lean_closure_set(v___f_711_, 11, v_body_708_);
lean_closure_set(v___f_711_, 12, v___y_697_);
lean_closure_set(v___f_711_, 13, v_toBind_681_);
v___x_712_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_673_, v_inst_674_, v_inst_675_, v_pre_676_, v_post_677_, v_x_678_, v_x_679_, v_binderType_707_, v___y_680_);
v___x_713_ = lean_apply_4(v_toBind_681_, lean_box(0), lean_box(0), v___x_712_, v___f_711_);
return v___x_713_;
}
case 8:
{
lean_object* v_declName_714_; lean_object* v_type_715_; lean_object* v_value_716_; lean_object* v_body_717_; uint8_t v_nondep_718_; lean_object* v___x_719_; lean_object* v___f_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
lean_dec(v___f_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v_toApplicative_672_);
v_declName_714_ = lean_ctor_get(v___y_697_, 0);
lean_inc(v_declName_714_);
v_type_715_ = lean_ctor_get(v___y_697_, 1);
lean_inc_ref_n(v_type_715_, 2);
v_value_716_ = lean_ctor_get(v___y_697_, 2);
lean_inc_ref(v_value_716_);
v_body_717_ = lean_ctor_get(v___y_697_, 3);
lean_inc_ref(v_body_717_);
v_nondep_718_ = lean_ctor_get_uint8(v___y_697_, sizeof(void*)*4 + 8);
v___x_719_ = lean_box(v_nondep_718_);
lean_inc(v_toBind_681_);
lean_inc(v___y_680_);
lean_inc(v_x_679_);
lean_inc(v_post_677_);
lean_inc(v_pre_676_);
lean_inc_ref(v_inst_675_);
lean_inc(v_inst_674_);
lean_inc_ref(v_inst_673_);
v___f_720_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__11___boxed), 16, 15);
lean_closure_set(v___f_720_, 0, v_type_715_);
lean_closure_set(v___f_720_, 1, v_declName_714_);
lean_closure_set(v___f_720_, 2, v___x_719_);
lean_closure_set(v___f_720_, 3, v_inst_673_);
lean_closure_set(v___f_720_, 4, v_inst_674_);
lean_closure_set(v___f_720_, 5, v_inst_675_);
lean_closure_set(v___f_720_, 6, v_pre_676_);
lean_closure_set(v___f_720_, 7, v_post_677_);
lean_closure_set(v___f_720_, 8, v_x_678_);
lean_closure_set(v___f_720_, 9, v_x_679_);
lean_closure_set(v___f_720_, 10, v___y_680_);
lean_closure_set(v___f_720_, 11, v_value_716_);
lean_closure_set(v___f_720_, 12, v_body_717_);
lean_closure_set(v___f_720_, 13, v___y_697_);
lean_closure_set(v___f_720_, 14, v_toBind_681_);
v___x_721_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_673_, v_inst_674_, v_inst_675_, v_pre_676_, v_post_677_, v_x_678_, v_x_679_, v_type_715_, v___y_680_);
v___x_722_ = lean_apply_4(v_toBind_681_, lean_box(0), lean_box(0), v___x_721_, v___f_720_);
return v___x_722_;
}
case 5:
{
lean_object* v___f_723_; lean_object* v___x_724_; uint8_t v___x_725_; 
lean_inc_ref(v___y_697_);
lean_inc_ref(v_toApplicative_672_);
v___f_723_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__12___boxed), 3, 2);
lean_closure_set(v___f_723_, 0, v_toApplicative_672_);
lean_closure_set(v___f_723_, 1, v___y_697_);
v___x_724_ = l_Lean_Expr_getAppFn(v___y_697_);
v___x_725_ = l_Lean_Expr_isApp(v___y_697_);
if (v___x_725_ == 0)
{
lean_object* v___x_726_; 
lean_dec_ref_known(v___y_697_, 2);
v___x_726_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_688_ = v___f_723_;
v_f_689_ = v___x_724_;
v_args_690_ = v___x_726_;
goto v___jp_687_;
}
else
{
lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_727_ = l_Lean_Expr_getAppNumArgs(v___y_697_);
v___x_728_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_727_, v___y_697_);
lean_dec_ref_known(v___y_697_, 2);
lean_dec(v___x_727_);
v___y_688_ = v___f_723_;
v_f_689_ = v___x_724_;
v_args_690_ = v___x_728_;
goto v___jp_687_;
}
}
case 10:
{
lean_object* v_data_729_; lean_object* v_expr_730_; lean_object* v___f_731_; lean_object* v___x_732_; lean_object* v___x_733_; 
lean_dec(v___f_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v_toApplicative_672_);
v_data_729_ = lean_ctor_get(v___y_697_, 0);
lean_inc(v_data_729_);
v_expr_730_ = lean_ctor_get(v___y_697_, 1);
lean_inc_ref_n(v_expr_730_, 2);
lean_inc(v___y_680_);
lean_inc(v_x_679_);
lean_inc(v_post_677_);
lean_inc(v_pre_676_);
lean_inc_ref(v_inst_675_);
lean_inc(v_inst_674_);
lean_inc_ref(v_inst_673_);
v___f_731_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__15___boxed), 12, 11);
lean_closure_set(v___f_731_, 0, v_expr_730_);
lean_closure_set(v___f_731_, 1, v_data_729_);
lean_closure_set(v___f_731_, 2, v_inst_673_);
lean_closure_set(v___f_731_, 3, v_inst_674_);
lean_closure_set(v___f_731_, 4, v_inst_675_);
lean_closure_set(v___f_731_, 5, v_pre_676_);
lean_closure_set(v___f_731_, 6, v_post_677_);
lean_closure_set(v___f_731_, 7, v_x_678_);
lean_closure_set(v___f_731_, 8, v_x_679_);
lean_closure_set(v___f_731_, 9, v___y_680_);
lean_closure_set(v___f_731_, 10, v___y_697_);
v___x_732_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_673_, v_inst_674_, v_inst_675_, v_pre_676_, v_post_677_, v_x_678_, v_x_679_, v_expr_730_, v___y_680_);
v___x_733_ = lean_apply_4(v_toBind_681_, lean_box(0), lean_box(0), v___x_732_, v___f_731_);
return v___x_733_;
}
case 11:
{
lean_object* v_typeName_734_; lean_object* v_idx_735_; lean_object* v_struct_736_; lean_object* v___f_737_; lean_object* v___x_738_; lean_object* v___x_739_; 
lean_dec(v___f_684_);
lean_dec_ref(v___x_683_);
lean_dec_ref(v_toApplicative_672_);
v_typeName_734_ = lean_ctor_get(v___y_697_, 0);
lean_inc(v_typeName_734_);
v_idx_735_ = lean_ctor_get(v___y_697_, 1);
lean_inc(v_idx_735_);
v_struct_736_ = lean_ctor_get(v___y_697_, 2);
lean_inc_ref_n(v_struct_736_, 2);
lean_inc(v___y_680_);
lean_inc(v_x_679_);
lean_inc(v_post_677_);
lean_inc(v_pre_676_);
lean_inc_ref(v_inst_675_);
lean_inc(v_inst_674_);
lean_inc_ref(v_inst_673_);
v___f_737_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__16___boxed), 13, 12);
lean_closure_set(v___f_737_, 0, v_struct_736_);
lean_closure_set(v___f_737_, 1, v_typeName_734_);
lean_closure_set(v___f_737_, 2, v_idx_735_);
lean_closure_set(v___f_737_, 3, v_inst_673_);
lean_closure_set(v___f_737_, 4, v_inst_674_);
lean_closure_set(v___f_737_, 5, v_inst_675_);
lean_closure_set(v___f_737_, 6, v_pre_676_);
lean_closure_set(v___f_737_, 7, v_post_677_);
lean_closure_set(v___f_737_, 8, v_x_678_);
lean_closure_set(v___f_737_, 9, v_x_679_);
lean_closure_set(v___f_737_, 10, v___y_680_);
lean_closure_set(v___f_737_, 11, v___y_697_);
v___x_738_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_673_, v_inst_674_, v_inst_675_, v_pre_676_, v_post_677_, v_x_678_, v_x_679_, v_struct_736_, v___y_680_);
v___x_739_ = lean_apply_4(v_toBind_681_, lean_box(0), lean_box(0), v___x_738_, v___f_737_);
return v___x_739_;
}
default: 
{
lean_object* v___x_740_; 
lean_dec(v___f_684_);
lean_dec_ref(v___x_683_);
lean_dec(v_toBind_681_);
lean_dec_ref(v_toApplicative_672_);
v___x_740_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_673_, v_inst_674_, v_inst_675_, v_pre_676_, v_post_677_, v_x_678_, v_x_679_, v___y_697_, v___y_680_);
return v___x_740_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___boxed(lean_object* v_toApplicative_749_, lean_object* v_inst_750_, lean_object* v_inst_751_, lean_object* v_inst_752_, lean_object* v_pre_753_, lean_object* v_post_754_, lean_object* v_x_755_, lean_object* v_x_756_, lean_object* v___y_757_, lean_object* v_toBind_758_, lean_object* v___f_759_, lean_object* v___x_760_, lean_object* v___f_761_, lean_object* v_e_762_, lean_object* v_a_763_){
_start:
{
lean_object* v_res_764_; 
v_res_764_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17(v_toApplicative_749_, v_inst_750_, v_inst_751_, v_inst_752_, v_pre_753_, v_post_754_, v_x_755_, v_x_756_, v___y_757_, v_toBind_758_, v___f_759_, v___x_760_, v___f_761_, v_e_762_, v_a_763_);
lean_dec(v___y_757_);
return v_res_764_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__18(lean_object* v_inst_765_, lean_object* v_inst_766_, lean_object* v_inst_767_, lean_object* v_pre_768_, lean_object* v_post_769_, lean_object* v_x_770_, lean_object* v_x_771_, lean_object* v_toApplicative_772_, lean_object* v_toBind_773_, lean_object* v___x_774_, lean_object* v_e_775_, lean_object* v_____r_776_, lean_object* v___y_777_){
_start:
{
lean_object* v___f_778_; lean_object* v___f_779_; lean_object* v___x_780_; lean_object* v___x_781_; 
lean_inc_n(v___y_777_, 2);
lean_inc(v_x_771_);
lean_inc(v_post_769_);
lean_inc_n(v_pre_768_, 2);
lean_inc_ref(v_inst_767_);
lean_inc(v_inst_766_);
lean_inc_ref(v_inst_765_);
v___f_778_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__4___boxed), 9, 8);
lean_closure_set(v___f_778_, 0, v_inst_765_);
lean_closure_set(v___f_778_, 1, v_inst_766_);
lean_closure_set(v___f_778_, 2, v_inst_767_);
lean_closure_set(v___f_778_, 3, v_pre_768_);
lean_closure_set(v___f_778_, 4, v_post_769_);
lean_closure_set(v___f_778_, 5, v_x_770_);
lean_closure_set(v___f_778_, 6, v_x_771_);
lean_closure_set(v___f_778_, 7, v___y_777_);
lean_inc_ref(v_e_775_);
lean_inc_ref(v___f_778_);
lean_inc(v_toBind_773_);
v___f_779_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___boxed), 15, 14);
lean_closure_set(v___f_779_, 0, v_toApplicative_772_);
lean_closure_set(v___f_779_, 1, v_inst_765_);
lean_closure_set(v___f_779_, 2, v_inst_766_);
lean_closure_set(v___f_779_, 3, v_inst_767_);
lean_closure_set(v___f_779_, 4, v_pre_768_);
lean_closure_set(v___f_779_, 5, v_post_769_);
lean_closure_set(v___f_779_, 6, v_x_770_);
lean_closure_set(v___f_779_, 7, v_x_771_);
lean_closure_set(v___f_779_, 8, v___y_777_);
lean_closure_set(v___f_779_, 9, v_toBind_773_);
lean_closure_set(v___f_779_, 10, v___f_778_);
lean_closure_set(v___f_779_, 11, v___x_774_);
lean_closure_set(v___f_779_, 12, v___f_778_);
lean_closure_set(v___f_779_, 13, v_e_775_);
v___x_780_ = lean_apply_1(v_pre_768_, v_e_775_);
v___x_781_ = lean_apply_4(v_toBind_773_, lean_box(0), lean_box(0), v___x_780_, v___f_779_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__18___boxed(lean_object* v_inst_782_, lean_object* v_inst_783_, lean_object* v_inst_784_, lean_object* v_pre_785_, lean_object* v_post_786_, lean_object* v_x_787_, lean_object* v_x_788_, lean_object* v_toApplicative_789_, lean_object* v_toBind_790_, lean_object* v___x_791_, lean_object* v_e_792_, lean_object* v_____r_793_, lean_object* v___y_794_){
_start:
{
lean_object* v_res_795_; 
v_res_795_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__18(v_inst_782_, v_inst_783_, v_inst_784_, v_pre_785_, v_post_786_, v_x_787_, v_x_788_, v_toApplicative_789_, v_toBind_790_, v___x_791_, v_e_792_, v_____r_793_, v___y_794_);
lean_dec(v___y_794_);
return v_res_795_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(lean_object* v_inst_796_, lean_object* v_inst_797_, lean_object* v_inst_798_, lean_object* v_pre_799_, lean_object* v_post_800_, lean_object* v_x_801_, lean_object* v_x_802_, lean_object* v_e_803_, lean_object* v_a_804_){
_start:
{
lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___f_809_; lean_object* v___f_810_; lean_object* v___x_811_; lean_object* v_toApplicative_812_; lean_object* v_toBind_813_; lean_object* v___f_814_; lean_object* v___f_815_; lean_object* v___f_816_; lean_object* v___f_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v___x_805_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_806_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref_n(v_inst_796_, 2);
v___x_807_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_801_, v___x_805_, v___x_806_, v_inst_796_);
v___x_808_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_801_, v___x_805_, v___x_806_);
lean_inc_ref_n(v_inst_798_, 2);
lean_inc_ref(v___x_808_);
v___f_809_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_809_, 0, v___x_808_);
lean_closure_set(v___f_809_, 1, v_inst_798_);
v___f_810_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_810_, 0, v___x_808_);
lean_closure_set(v___f_810_, 1, v_inst_798_);
v___x_811_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_811_, 0, v___f_809_);
lean_ctor_set(v___x_811_, 1, v___f_810_);
v_toApplicative_812_ = lean_ctor_get(v_inst_796_, 0);
lean_inc_ref_n(v_toApplicative_812_, 4);
v_toBind_813_ = lean_ctor_get(v_inst_796_, 1);
lean_inc_n(v_toBind_813_, 5);
lean_inc_ref_n(v_e_803_, 2);
v___f_814_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_814_, 0, v_toApplicative_812_);
lean_closure_set(v___f_814_, 1, v___x_805_);
lean_closure_set(v___f_814_, 2, v___x_806_);
lean_closure_set(v___f_814_, 3, v_e_803_);
lean_inc_n(v_x_802_, 2);
lean_inc_n(v_a_804_, 3);
v___f_815_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_815_, 0, v_toApplicative_812_);
lean_closure_set(v___f_815_, 1, v___x_805_);
lean_closure_set(v___f_815_, 2, v___x_806_);
lean_closure_set(v___f_815_, 3, v_e_803_);
lean_closure_set(v___f_815_, 4, v_a_804_);
lean_closure_set(v___f_815_, 5, v_x_802_);
lean_closure_set(v___f_815_, 6, v_toBind_813_);
lean_inc_ref(v___x_807_);
lean_inc(v_inst_797_);
v___f_816_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__18___boxed), 13, 11);
lean_closure_set(v___f_816_, 0, v_inst_796_);
lean_closure_set(v___f_816_, 1, v_inst_797_);
lean_closure_set(v___f_816_, 2, v_inst_798_);
lean_closure_set(v___f_816_, 3, v_pre_799_);
lean_closure_set(v___f_816_, 4, v_post_800_);
lean_closure_set(v___f_816_, 5, v_x_801_);
lean_closure_set(v___f_816_, 6, v_x_802_);
lean_closure_set(v___f_816_, 7, v_toApplicative_812_);
lean_closure_set(v___f_816_, 8, v_toBind_813_);
lean_closure_set(v___f_816_, 9, v___x_807_);
lean_closure_set(v___f_816_, 10, v_e_803_);
v___f_817_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___boxed), 13, 12);
lean_closure_set(v___f_817_, 0, v_inst_797_);
lean_closure_set(v___f_817_, 1, v_x_801_);
lean_closure_set(v___f_817_, 2, v___x_805_);
lean_closure_set(v___f_817_, 3, v___x_806_);
lean_closure_set(v___f_817_, 4, v_inst_796_);
lean_closure_set(v___f_817_, 5, v___f_816_);
lean_closure_set(v___f_817_, 6, v___x_807_);
lean_closure_set(v___f_817_, 7, v___x_811_);
lean_closure_set(v___f_817_, 8, v_a_804_);
lean_closure_set(v___f_817_, 9, v_toBind_813_);
lean_closure_set(v___f_817_, 10, v___f_815_);
lean_closure_set(v___f_817_, 11, v_toApplicative_812_);
v___x_818_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_818_, 0, lean_box(0));
lean_closure_set(v___x_818_, 1, lean_box(0));
lean_closure_set(v___x_818_, 2, v_a_804_);
v___x_819_ = lean_apply_2(v_x_802_, lean_box(0), v___x_818_);
v___x_820_ = lean_apply_4(v_toBind_813_, lean_box(0), lean_box(0), v___x_819_, v___f_814_);
v___x_821_ = lean_apply_4(v_toBind_813_, lean_box(0), lean_box(0), v___x_820_, v___f_817_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg___lam__0(lean_object* v_toApplicative_822_, lean_object* v_inst_823_, lean_object* v_inst_824_, lean_object* v_inst_825_, lean_object* v_pre_826_, lean_object* v_post_827_, lean_object* v_x_828_, lean_object* v_x_829_, lean_object* v_a_830_, lean_object* v_e_831_, lean_object* v_a_832_){
_start:
{
lean_object* v___y_834_; 
switch(lean_ptr_tag(v_a_832_))
{
case 0:
{
lean_object* v_e_837_; lean_object* v_toPure_838_; lean_object* v___x_839_; 
lean_dec_ref(v_e_831_);
lean_dec(v_x_829_);
lean_dec(v_post_827_);
lean_dec(v_pre_826_);
lean_dec_ref(v_inst_825_);
lean_dec(v_inst_824_);
lean_dec_ref(v_inst_823_);
v_e_837_ = lean_ctor_get(v_a_832_, 0);
lean_inc_ref(v_e_837_);
lean_dec_ref_known(v_a_832_, 1);
v_toPure_838_ = lean_ctor_get(v_toApplicative_822_, 1);
lean_inc(v_toPure_838_);
lean_dec_ref(v_toApplicative_822_);
v___x_839_ = lean_apply_2(v_toPure_838_, lean_box(0), v_e_837_);
return v___x_839_;
}
case 1:
{
lean_object* v_e_840_; lean_object* v___x_841_; 
lean_dec_ref(v_e_831_);
lean_dec_ref(v_toApplicative_822_);
v_e_840_ = lean_ctor_get(v_a_832_, 0);
lean_inc_ref(v_e_840_);
lean_dec_ref_known(v_a_832_, 1);
v___x_841_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_823_, v_inst_824_, v_inst_825_, v_pre_826_, v_post_827_, v_x_828_, v_x_829_, v_e_840_, v_a_830_);
return v___x_841_;
}
case 2:
{
lean_object* v_e_x3f_842_; 
lean_dec(v_x_829_);
lean_dec(v_post_827_);
lean_dec(v_pre_826_);
lean_dec_ref(v_inst_825_);
lean_dec(v_inst_824_);
lean_dec_ref(v_inst_823_);
v_e_x3f_842_ = lean_ctor_get(v_a_832_, 0);
lean_inc(v_e_x3f_842_);
lean_dec_ref_known(v_a_832_, 1);
if (!lean_is_scalar(v_e_x3f_842_))
{
lean_object* v_val_843_; 
lean_dec_ref(v_e_831_);
v_val_843_ = lean_ctor_get(v_e_x3f_842_, 0);
lean_inc(v_val_843_);
lean_dec_ref_known(v_e_x3f_842_, 1);
v___y_834_ = v_val_843_;
goto v___jp_833_;
}
else
{
v___y_834_ = v_e_831_;
goto v___jp_833_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_833_:
{
lean_object* v_toPure_835_; lean_object* v___x_836_; 
v_toPure_835_ = lean_ctor_get(v_toApplicative_822_, 1);
lean_inc(v_toPure_835_);
lean_dec_ref(v_toApplicative_822_);
v___x_836_ = lean_apply_2(v_toPure_835_, lean_box(0), v___y_834_);
return v___x_836_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg___lam__0___boxed(lean_object* v_toApplicative_844_, lean_object* v_inst_845_, lean_object* v_inst_846_, lean_object* v_inst_847_, lean_object* v_pre_848_, lean_object* v_post_849_, lean_object* v_x_850_, lean_object* v_x_851_, lean_object* v_a_852_, lean_object* v_e_853_, lean_object* v_a_854_){
_start:
{
lean_object* v_res_855_; 
v_res_855_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg___lam__0(v_toApplicative_844_, v_inst_845_, v_inst_846_, v_inst_847_, v_pre_848_, v_post_849_, v_x_850_, v_x_851_, v_a_852_, v_e_853_, v_a_854_);
lean_dec(v_a_852_);
return v_res_855_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(lean_object* v_inst_856_, lean_object* v_inst_857_, lean_object* v_inst_858_, lean_object* v_pre_859_, lean_object* v_post_860_, lean_object* v_x_861_, lean_object* v_x_862_, lean_object* v_e_863_, lean_object* v_a_864_){
_start:
{
lean_object* v_toApplicative_865_; lean_object* v_toBind_866_; lean_object* v___f_867_; lean_object* v___x_868_; lean_object* v___x_869_; 
v_toApplicative_865_ = lean_ctor_get(v_inst_856_, 0);
lean_inc_ref(v_toApplicative_865_);
v_toBind_866_ = lean_ctor_get(v_inst_856_, 1);
lean_inc(v_toBind_866_);
lean_inc_ref(v_e_863_);
lean_inc(v_a_864_);
lean_inc(v_post_860_);
v___f_867_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg___lam__0___boxed), 11, 10);
lean_closure_set(v___f_867_, 0, v_toApplicative_865_);
lean_closure_set(v___f_867_, 1, v_inst_856_);
lean_closure_set(v___f_867_, 2, v_inst_857_);
lean_closure_set(v___f_867_, 3, v_inst_858_);
lean_closure_set(v___f_867_, 4, v_pre_859_);
lean_closure_set(v___f_867_, 5, v_post_860_);
lean_closure_set(v___f_867_, 6, v_x_861_);
lean_closure_set(v___f_867_, 7, v_x_862_);
lean_closure_set(v___f_867_, 8, v_a_864_);
lean_closure_set(v___f_867_, 9, v_e_863_);
v___x_868_ = lean_apply_1(v_post_860_, v_e_863_);
v___x_869_ = lean_apply_4(v_toBind_866_, lean_box(0), lean_box(0), v___x_868_, v___f_867_);
return v___x_869_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__4(lean_object* v_inst_870_, lean_object* v_inst_871_, lean_object* v_inst_872_, lean_object* v_pre_873_, lean_object* v_post_874_, lean_object* v_x_875_, lean_object* v_x_876_, lean_object* v___y_877_, lean_object* v_a_878_){
_start:
{
lean_object* v___x_879_; 
v___x_879_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_870_, v_inst_871_, v_inst_872_, v_pre_873_, v_post_874_, v_x_875_, v_x_876_, v_a_878_, v___y_877_);
return v___x_879_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg___boxed(lean_object* v_inst_880_, lean_object* v_inst_881_, lean_object* v_inst_882_, lean_object* v_pre_883_, lean_object* v_post_884_, lean_object* v_x_885_, lean_object* v_x_886_, lean_object* v_e_887_, lean_object* v_a_888_){
_start:
{
lean_object* v_res_889_; 
v_res_889_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_880_, v_inst_881_, v_inst_882_, v_pre_883_, v_post_884_, v_x_885_, v_x_886_, v_e_887_, v_a_888_);
lean_dec(v_a_888_);
return v_res_889_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit(lean_object* v_m_890_, lean_object* v_inst_891_, lean_object* v_inst_892_, lean_object* v_inst_893_, lean_object* v_pre_894_, lean_object* v_post_895_, lean_object* v_x_896_, lean_object* v_x_897_, lean_object* v_e_898_, lean_object* v_a_899_){
_start:
{
lean_object* v___x_900_; 
v___x_900_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_891_, v_inst_892_, v_inst_893_, v_pre_894_, v_post_895_, v_x_896_, v_x_897_, v_e_898_, v_a_899_);
return v___x_900_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___boxed(lean_object* v_m_901_, lean_object* v_inst_902_, lean_object* v_inst_903_, lean_object* v_inst_904_, lean_object* v_pre_905_, lean_object* v_post_906_, lean_object* v_x_907_, lean_object* v_x_908_, lean_object* v_e_909_, lean_object* v_a_910_){
_start:
{
lean_object* v_res_911_; 
v_res_911_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit(v_m_901_, v_inst_902_, v_inst_903_, v_inst_904_, v_pre_905_, v_post_906_, v_x_907_, v_x_908_, v_e_909_, v_a_910_);
lean_dec(v_a_910_);
return v_res_911_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost(lean_object* v_m_912_, lean_object* v_inst_913_, lean_object* v_inst_914_, lean_object* v_inst_915_, lean_object* v_pre_916_, lean_object* v_post_917_, lean_object* v_x_918_, lean_object* v_x_919_, lean_object* v_e_920_, lean_object* v_a_921_){
_start:
{
lean_object* v___x_922_; 
v___x_922_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___redArg(v_inst_913_, v_inst_914_, v_inst_915_, v_pre_916_, v_post_917_, v_x_918_, v_x_919_, v_e_920_, v_a_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___boxed(lean_object* v_m_923_, lean_object* v_inst_924_, lean_object* v_inst_925_, lean_object* v_inst_926_, lean_object* v_pre_927_, lean_object* v_post_928_, lean_object* v_x_929_, lean_object* v_x_930_, lean_object* v_e_931_, lean_object* v_a_932_){
_start:
{
lean_object* v_res_933_; 
v_res_933_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost(v_m_923_, v_inst_924_, v_inst_925_, v_inst_926_, v_pre_927_, v_post_928_, v_x_929_, v_x_930_, v_e_931_, v_a_932_);
lean_dec(v_a_932_);
return v_res_933_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___redArg___lam__0(lean_object* v_x_934_){
_start:
{
lean_object* v___x_936_; uint8_t v_tag_937_; 
v___x_936_ = lean_apply_1(v_x_934_, lean_box(0));
v_tag_937_ = 0;
struct lean_results_1 _res = {v___x_936_, v_tag_937_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__0___boxed(lean_object* v_x_938_, lean_object* v___y_939_){
_start:
{
lean_object* v_res_940_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___redArg___lam__0(v_x_938_);
v_res_940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_940_, 0, _res.v0);
}
return v_res_940_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__1(lean_object* v_inst_941_, lean_object* v_00_u03b1_942_, lean_object* v_x_943_){
_start:
{
lean_object* v___f_944_; lean_object* v___x_945_; lean_object* v___x_946_; 
v___f_944_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_944_, 0, v_x_943_);
v___x_945_ = lean_alloc_closure((void*)(l_Lean_Core_liftIOCore___boxed), 5, 2);
lean_closure_set(v___x_945_, 0, lean_box(0));
lean_closure_set(v___x_945_, 1, v___f_944_);
v___x_946_ = lean_apply_2(v_inst_941_, lean_box(0), v___x_945_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__2(lean_object* v_toPure_947_, lean_object* v_____x_948_){
_start:
{
lean_object* v_fst_949_; lean_object* v___x_950_; 
v_fst_949_ = lean_ctor_get(v_____x_948_, 0);
lean_inc(v_fst_949_);
lean_dec_ref(v_____x_948_);
v___x_950_ = lean_apply_2(v_toPure_947_, lean_box(0), v_fst_949_);
return v___x_950_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__3(lean_object* v_a_951_, lean_object* v_toPure_952_, lean_object* v_s_953_){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_954_, 0, v_a_951_);
lean_ctor_set(v___x_954_, 1, v_s_953_);
v___x_955_ = lean_apply_2(v_toPure_952_, lean_box(0), v___x_954_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__4(lean_object* v_toPure_956_, lean_object* v_ref_957_, lean_object* v_x_958_, lean_object* v_toBind_959_, lean_object* v_a_960_){
_start:
{
lean_object* v___f_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; 
v___f_961_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__3), 3, 2);
lean_closure_set(v___f_961_, 0, v_a_960_);
lean_closure_set(v___f_961_, 1, v_toPure_956_);
v___x_962_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_962_, 0, lean_box(0));
lean_closure_set(v___x_962_, 1, lean_box(0));
lean_closure_set(v___x_962_, 2, v_ref_957_);
v___x_963_ = lean_apply_2(v_x_958_, lean_box(0), v___x_962_);
v___x_964_ = lean_apply_4(v_toBind_959_, lean_box(0), lean_box(0), v___x_963_, v___f_961_);
return v___x_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__5(lean_object* v_toPure_965_, lean_object* v_x_966_, lean_object* v_toBind_967_, lean_object* v_inst_968_, lean_object* v_inst_969_, lean_object* v_inst_970_, lean_object* v_pre_971_, lean_object* v_post_972_, lean_object* v_x_973_, lean_object* v_input_974_, lean_object* v_ref_975_){
_start:
{
lean_object* v___f_976_; lean_object* v___x_977_; lean_object* v___x_978_; 
lean_inc(v_toBind_967_);
lean_inc(v_x_966_);
lean_inc(v_ref_975_);
v___f_976_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__4), 5, 4);
lean_closure_set(v___f_976_, 0, v_toPure_965_);
lean_closure_set(v___f_976_, 1, v_ref_975_);
lean_closure_set(v___f_976_, 2, v_x_966_);
lean_closure_set(v___f_976_, 3, v_toBind_967_);
v___x_977_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg(v_inst_968_, v_inst_969_, v_inst_970_, v_pre_971_, v_post_972_, v_x_973_, v_x_966_, v_input_974_, v_ref_975_);
lean_dec(v_ref_975_);
v___x_978_ = lean_apply_4(v_toBind_967_, lean_box(0), lean_box(0), v___x_977_, v___f_976_);
return v___x_978_;
}
}
static lean_object* _init_l_Lean_Core_transform___redArg___closed__0(void){
_start:
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; 
v___x_979_ = lean_box(0);
v___x_980_ = lean_unsigned_to_nat(16u);
v___x_981_ = lean_mk_array(v___x_980_, v___x_979_);
return v___x_981_;
}
}
static lean_object* _init_l_Lean_Core_transform___redArg___closed__1(void){
_start:
{
lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; 
v___x_982_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__0, &l_Lean_Core_transform___redArg___closed__0_once, _init_l_Lean_Core_transform___redArg___closed__0);
v___x_983_ = lean_unsigned_to_nat(0u);
v___x_984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_984_, 0, v___x_983_);
lean_ctor_set(v___x_984_, 1, v___x_982_);
return v___x_984_;
}
}
static lean_object* _init_l_Lean_Core_transform___redArg___closed__2(void){
_start:
{
lean_object* v___x_985_; lean_object* v___x_986_; 
v___x_985_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__1, &l_Lean_Core_transform___redArg___closed__1_once, _init_l_Lean_Core_transform___redArg___closed__1);
v___x_986_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_986_, 0, lean_box(0));
lean_closure_set(v___x_986_, 1, lean_box(0));
lean_closure_set(v___x_986_, 2, v___x_985_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg(lean_object* v_inst_987_, lean_object* v_inst_988_, lean_object* v_inst_989_, lean_object* v_input_990_, lean_object* v_pre_991_, lean_object* v_post_992_){
_start:
{
lean_object* v_x_993_; lean_object* v_toApplicative_994_; lean_object* v_toBind_995_; lean_object* v_toPure_996_; lean_object* v_x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___f_1000_; lean_object* v___f_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; 
v_x_993_ = lean_box(0);
v_toApplicative_994_ = lean_ctor_get(v_inst_987_, 0);
v_toBind_995_ = lean_ctor_get(v_inst_987_, 1);
lean_inc_n(v_toBind_995_, 3);
v_toPure_996_ = lean_ctor_get(v_toApplicative_994_, 1);
lean_inc_n(v_toPure_996_, 2);
lean_inc_n(v_inst_988_, 2);
v_x_997_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__1), 3, 1);
lean_closure_set(v_x_997_, 0, v_inst_988_);
v___x_998_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__2, &l_Lean_Core_transform___redArg___closed__2_once, _init_l_Lean_Core_transform___redArg___closed__2);
v___x_999_ = l_Lean_Core_transform___redArg___lam__1(v_inst_988_, lean_box(0), v___x_998_);
v___f_1000_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__2), 2, 1);
lean_closure_set(v___f_1000_, 0, v_toPure_996_);
v___f_1001_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__5), 11, 10);
lean_closure_set(v___f_1001_, 0, v_toPure_996_);
lean_closure_set(v___f_1001_, 1, v_x_997_);
lean_closure_set(v___f_1001_, 2, v_toBind_995_);
lean_closure_set(v___f_1001_, 3, v_inst_987_);
lean_closure_set(v___f_1001_, 4, v_inst_988_);
lean_closure_set(v___f_1001_, 5, v_inst_989_);
lean_closure_set(v___f_1001_, 6, v_pre_991_);
lean_closure_set(v___f_1001_, 7, v_post_992_);
lean_closure_set(v___f_1001_, 8, v_x_993_);
lean_closure_set(v___f_1001_, 9, v_input_990_);
v___x_1002_ = lean_apply_4(v_toBind_995_, lean_box(0), lean_box(0), v___x_999_, v___f_1001_);
v___x_1003_ = lean_apply_4(v_toBind_995_, lean_box(0), lean_box(0), v___x_1002_, v___f_1000_);
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform(lean_object* v_m_1004_, lean_object* v_inst_1005_, lean_object* v_inst_1006_, lean_object* v_inst_1007_, lean_object* v_input_1008_, lean_object* v_pre_1009_, lean_object* v_post_1010_){
_start:
{
lean_object* v___x_1011_; 
v___x_1011_ = l_Lean_Core_transform___redArg(v_inst_1005_, v_inst_1006_, v_inst_1007_, v_input_1008_, v_pre_1009_, v_post_1010_);
return v___x_1011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_betaReduce___lam__0(lean_object* v_e_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
uint8_t v___x_1018_; uint8_t v___x_1019_; 
v___x_1018_ = 0;
v___x_1019_ = l_Lean_Expr_isHeadBetaTarget(v_e_1014_, v___x_1018_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1020_; uint8_t v_tag_1021_; 
v___x_1020_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_1021_ = 0;
struct lean_results_1 _res = {v___x_1020_, v_tag_1021_};
return _res;
}
else
{
lean_object* v___x_1022_; lean_object* v___x_1023_; uint8_t v_tag_1024_; 
v___x_1022_ = l_Lean_Expr_headBeta(v_e_1014_);
v___x_1023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1022_);
v_tag_1024_ = 0;
struct lean_results_1 _res = {v___x_1023_, v_tag_1024_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__0___boxed(lean_object* v_e_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_){
_start:
{
lean_object* v_res_1029_; 
{
struct lean_results_1 _res = l_Lean_Core_betaReduce___lam__0(v_e_1025_, v___y_1026_, v___y_1027_);
v_res_1029_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1029_, 0, _res.v0);
}
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec_ref(v_e_1025_);
return v_res_1029_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_betaReduce___lam__1(lean_object* v_e_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_){
_start:
{
lean_object* v___x_1034_; uint8_t v_tag_1035_; 
v___x_1034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1034_, 0, v_e_1030_);
v_tag_1035_ = 0;
struct lean_results_1 _res = {v___x_1034_, v_tag_1035_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__1___boxed(lean_object* v_e_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v_res_1040_; 
{
struct lean_results_1 _res = l_Lean_Core_betaReduce___lam__1(v_e_1036_, v___y_1037_, v___y_1038_);
v_res_1040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1040_, 0, _res.v0);
}
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
return v_res_1040_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1046_ = l_Lean_maxRecDepthErrorMessage;
v___x_1047_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1047_, 0, v___x_1046_);
return v___x_1047_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1048_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__3);
v___x_1049_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1048_);
return v___x_1049_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; 
v___x_1050_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__4);
v___x_1051_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__2));
v___x_1052_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1051_);
lean_ctor_set(v___x_1052_, 1, v___x_1050_);
return v___x_1052_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(lean_object* v_ref_1053_){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; uint8_t v_tag_1057_; 
v___x_1055_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_1056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1056_, 0, v_ref_1053_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
v_tag_1057_ = 1;
struct lean_results_1 _res = {v___x_1056_, v_tag_1057_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object* v_ref_1058_, lean_object* v___y_1059_){
_start:
{
lean_object* v_res_1060_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1058_);
v_res_1060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1060_, 0, _res.v0);
}
return v_res_1060_;
}
}
static lean_object* _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1061_ = lean_box(0);
v___x_1062_ = l_Lean_interruptExceptionId;
v___x_1063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
lean_ctor_set(v___x_1063_, 1, v___x_1061_);
return v___x_1063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_1065_; uint8_t v_tag_1066_; 
v___x_1065_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0);
v_tag_1066_ = 1;
struct lean_results_1 _res = {v___x_1065_, v_tag_1066_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v___y_1067_){
_start:
{
lean_object* v_res_1068_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg();
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
return v_res_1068_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(lean_object* v_x_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_){
_start:
{
lean_object* v___y_1075_; lean_object* v___y_1079_; lean_object* v___y_1080_; uint8_t v___y_1081_; uint8_t v___y_1082_; uint16_t v___y_1083_; uint8_t v___y_1084_; lean_object* v___y_1085_; lean_object* v_toCold_1090_; lean_object* v_currRecDepth_1091_; lean_object* v_ref_1092_; uint16_t v_optionFlags_1093_; uint8_t v_suppressElabErrors_1094_; uint8_t v_checkDeprecated_1095_; uint8_t v_isRecordingDeps_1096_; lean_object* v_maxRecDepth_1097_; lean_object* v_cancelTk_x3f_1098_; 
v_toCold_1090_ = lean_ctor_get(v___y_1071_, 0);
v_currRecDepth_1091_ = lean_ctor_get(v___y_1071_, 1);
v_ref_1092_ = lean_ctor_get(v___y_1071_, 2);
v_optionFlags_1093_ = lean_ctor_get_uint16(v___y_1071_, sizeof(void*)*3);
v_suppressElabErrors_1094_ = lean_ctor_get_uint8(v___y_1071_, sizeof(void*)*3 + 2);
v_checkDeprecated_1095_ = lean_ctor_get_uint8(v___y_1071_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1096_ = lean_ctor_get_uint8(v___y_1071_, sizeof(void*)*3 + 4);
v_maxRecDepth_1097_ = lean_ctor_get(v_toCold_1090_, 3);
v_cancelTk_x3f_1098_ = lean_ctor_get(v_toCold_1090_, 10);
if (lean_obj_tag(v_cancelTk_x3f_1098_) == 1)
{
lean_object* v_val_1104_; uint8_t v___x_1105_; 
v_val_1104_ = lean_ctor_get(v_cancelTk_x3f_1098_, 0);
v___x_1105_ = l_IO_CancelToken_isSet(v_val_1104_);
if (v___x_1105_ == 0)
{
goto v___jp_1099_;
}
else
{
lean_object* v___y_1106_; uint8_t v___y_1107_; uint8_t v_tag_1108_; 
lean_dec_ref(v_x_1069_);
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg();
v___y_1106_ = _res.v0;
v___y_1107_ = _res.v1;
}
v_tag_1108_ = 1;
struct lean_results_1 _res = {v___y_1106_, v_tag_1108_};
return _res;
}
}
else
{
goto v___jp_1099_;
}
v___jp_1074_:
{
if (lean_ptr_tag(v___y_1075_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1075_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1075_);
lean_dec_ref(v___y_1075_);
return _res;
}
else
{
lean_object* v_a_1076_; uint8_t v_tag_1077_; 
v_a_1076_ = lean_ctor_get(v___y_1075_, 0);
lean_inc(v_a_1076_);
lean_dec_ref_known(v___y_1075_, 1);
v_tag_1077_ = 1;
struct lean_results_1 _res = {v_a_1076_, v_tag_1077_};
return _res;
}
}
v___jp_1078_:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; 
v___x_1086_ = lean_unsigned_to_nat(1u);
v___x_1087_ = lean_nat_add(v___y_1085_, v___x_1086_);
lean_inc_ref(v___y_1080_);
v___x_1088_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1088_, 0, v___y_1080_);
lean_ctor_set(v___x_1088_, 1, v___x_1087_);
lean_ctor_set(v___x_1088_, 2, v___y_1079_);
lean_ctor_set_uint16(v___x_1088_, sizeof(void*)*3, v___y_1083_);
lean_ctor_set_uint8(v___x_1088_, sizeof(void*)*3 + 2, v___y_1081_);
lean_ctor_set_uint8(v___x_1088_, sizeof(void*)*3 + 3, v___y_1082_);
lean_ctor_set_uint8(v___x_1088_, sizeof(void*)*3 + 4, v___y_1084_);
lean_inc(v___y_1072_);
lean_inc(v___y_1070_);
v___x_1089_ = lean_apply_4(v_x_1069_, v___y_1070_, v___x_1088_, v___y_1072_, lean_box(0));
v___y_1075_ = v___x_1089_;
goto v___jp_1074_;
}
v___jp_1099_:
{
lean_object* v___x_1100_; uint8_t v___x_1101_; 
v___x_1100_ = lean_unsigned_to_nat(0u);
v___x_1101_ = lean_nat_dec_eq(v_maxRecDepth_1097_, v___x_1100_);
if (v___x_1101_ == 0)
{
uint8_t v___x_1102_; 
v___x_1102_ = lean_nat_dec_eq(v_currRecDepth_1091_, v_maxRecDepth_1097_);
if (v___x_1102_ == 0)
{
lean_inc(v_ref_1092_);
v___y_1079_ = v_ref_1092_;
v___y_1080_ = v_toCold_1090_;
v___y_1081_ = v_suppressElabErrors_1094_;
v___y_1082_ = v_checkDeprecated_1095_;
v___y_1083_ = v_optionFlags_1093_;
v___y_1084_ = v_isRecordingDeps_1096_;
v___y_1085_ = v_currRecDepth_1091_;
goto v___jp_1078_;
}
else
{
lean_object* v___x_1103_; 
lean_dec_ref(v_x_1069_);
lean_inc(v_ref_1092_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1092_);
v___x_1103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1103_, 0, _res.v0);
}
v___y_1075_ = v___x_1103_;
goto v___jp_1074_;
}
}
else
{
lean_inc(v_ref_1092_);
v___y_1079_ = v_ref_1092_;
v___y_1080_ = v_toCold_1090_;
v___y_1081_ = v_suppressElabErrors_1094_;
v___y_1082_ = v_checkDeprecated_1095_;
v___y_1083_ = v_optionFlags_1093_;
v___y_1084_ = v_isRecordingDeps_1096_;
v___y_1085_ = v_currRecDepth_1091_;
goto v___jp_1078_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v_res_1114_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(v_x_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
v_res_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1114_, 0, _res.v0);
}
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
return v_res_1114_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_1115_, lean_object* v_x_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v___x_1120_; uint8_t v_tag_1121_; 
v___x_1120_ = lean_apply_1(v_x_1116_, lean_box(0));
v_tag_1121_ = 0;
struct lean_results_1 _res = {v___x_1120_, v_tag_1121_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1122_, lean_object* v_x_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v_res_1127_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(v_00_u03b1_1122_, v_x_1123_, v___y_1124_, v___y_1125_);
v_res_1127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1127_, 0, _res.v0);
}
lean_dec(v___y_1125_);
lean_dec_ref(v___y_1124_);
return v_res_1127_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(lean_object* v_a_1128_, lean_object* v_x_1129_){
_start:
{
if (!lean_is_scalar(v_x_1129_))
{
lean_object* v_key_1131_; lean_object* v_tail_1132_; uint8_t v___x_1133_; 
v_key_1131_ = lean_ctor_get(v_x_1129_, 0);
v_tail_1132_ = lean_ctor_get(v_x_1129_, 2);
v___x_1133_ = l_Lean_ExprStructEq_beq(v_key_1131_, v_a_1128_);
if (v___x_1133_ == 0)
{
v_x_1129_ = v_tail_1132_;
goto _start;
}
else
{
return v___x_1133_;
}
}
else
{
uint8_t v___x_1130_; 
v___x_1130_ = 0;
return v___x_1130_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object* v_a_1135_, lean_object* v_x_1136_){
_start:
{
uint8_t v_res_1137_; lean_object* v_r_1138_; 
v_res_1137_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1135_, v_x_1136_);
lean_dec(v_x_1136_);
lean_dec_ref(v_a_1135_);
v_r_1138_ = lean_box(v_res_1137_);
return v_r_1138_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(lean_object* v_a_1139_, lean_object* v_b_1140_, lean_object* v_x_1141_){
_start:
{
if (!lean_is_scalar(v_x_1141_))
{
lean_object* v_key_1142_; lean_object* v_value_1143_; lean_object* v_tail_1144_; lean_object* v___x_1146_; uint8_t v_isShared_1147_; uint8_t v_isSharedCheck_1156_; 
v_key_1142_ = lean_ctor_get(v_x_1141_, 0);
v_value_1143_ = lean_ctor_get(v_x_1141_, 1);
v_tail_1144_ = lean_ctor_get(v_x_1141_, 2);
v_isSharedCheck_1156_ = !lean_is_exclusive(v_x_1141_);
if (v_isSharedCheck_1156_ == 0)
{
v___x_1146_ = v_x_1141_;
v_isShared_1147_ = v_isSharedCheck_1156_;
goto v_resetjp_1145_;
}
else
{
lean_inc(v_tail_1144_);
lean_inc(v_value_1143_);
lean_inc(v_key_1142_);
lean_dec(v_x_1141_);
v___x_1146_ = lean_box(0);
v_isShared_1147_ = v_isSharedCheck_1156_;
goto v_resetjp_1145_;
}
v_resetjp_1145_:
{
uint8_t v___x_1148_; 
v___x_1148_ = l_Lean_ExprStructEq_beq(v_key_1142_, v_a_1139_);
if (v___x_1148_ == 0)
{
lean_object* v___x_1149_; lean_object* v___x_1151_; 
v___x_1149_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1139_, v_b_1140_, v_tail_1144_);
if (v_isShared_1147_ == 0)
{
lean_ctor_set(v___x_1146_, 2, v___x_1149_);
v___x_1151_ = v___x_1146_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v_key_1142_);
lean_ctor_set(v_reuseFailAlloc_1152_, 1, v_value_1143_);
lean_ctor_set(v_reuseFailAlloc_1152_, 2, v___x_1149_);
v___x_1151_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
return v___x_1151_;
}
}
else
{
lean_object* v___x_1154_; 
lean_dec(v_value_1143_);
lean_dec(v_key_1142_);
if (v_isShared_1147_ == 0)
{
lean_ctor_set(v___x_1146_, 1, v_b_1140_);
lean_ctor_set(v___x_1146_, 0, v_a_1139_);
v___x_1154_ = v___x_1146_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_a_1139_);
lean_ctor_set(v_reuseFailAlloc_1155_, 1, v_b_1140_);
lean_ctor_set(v_reuseFailAlloc_1155_, 2, v_tail_1144_);
v___x_1154_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
return v___x_1154_;
}
}
}
}
else
{
lean_dec(v_b_1140_);
lean_dec_ref(v_a_1139_);
return v_x_1141_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object* v_x_1157_, lean_object* v_x_1158_){
_start:
{
if (!lean_is_scalar(v_x_1158_))
{
lean_object* v_key_1159_; lean_object* v_value_1160_; lean_object* v_tail_1161_; lean_object* v___x_1163_; uint8_t v_isShared_1164_; uint8_t v_isSharedCheck_1184_; 
v_key_1159_ = lean_ctor_get(v_x_1158_, 0);
v_value_1160_ = lean_ctor_get(v_x_1158_, 1);
v_tail_1161_ = lean_ctor_get(v_x_1158_, 2);
v_isSharedCheck_1184_ = !lean_is_exclusive(v_x_1158_);
if (v_isSharedCheck_1184_ == 0)
{
v___x_1163_ = v_x_1158_;
v_isShared_1164_ = v_isSharedCheck_1184_;
goto v_resetjp_1162_;
}
else
{
lean_inc(v_tail_1161_);
lean_inc(v_value_1160_);
lean_inc(v_key_1159_);
lean_dec(v_x_1158_);
v___x_1163_ = lean_box(0);
v_isShared_1164_ = v_isSharedCheck_1184_;
goto v_resetjp_1162_;
}
v_resetjp_1162_:
{
lean_object* v___x_1165_; uint64_t v___x_1166_; uint64_t v___x_1167_; uint64_t v___x_1168_; uint64_t v_fold_1169_; uint64_t v___x_1170_; uint64_t v___x_1171_; uint64_t v___x_1172_; size_t v___x_1173_; size_t v___x_1174_; size_t v___x_1175_; size_t v___x_1176_; size_t v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1180_; 
v___x_1165_ = lean_array_get_size(v_x_1157_);
v___x_1166_ = l_Lean_ExprStructEq_hash(v_key_1159_);
v___x_1167_ = 32ULL;
v___x_1168_ = lean_uint64_shift_right(v___x_1166_, v___x_1167_);
v_fold_1169_ = lean_uint64_xor(v___x_1166_, v___x_1168_);
v___x_1170_ = 16ULL;
v___x_1171_ = lean_uint64_shift_right(v_fold_1169_, v___x_1170_);
v___x_1172_ = lean_uint64_xor(v_fold_1169_, v___x_1171_);
v___x_1173_ = lean_uint64_to_usize(v___x_1172_);
v___x_1174_ = lean_usize_of_nat(v___x_1165_);
v___x_1175_ = ((size_t)1ULL);
v___x_1176_ = lean_usize_sub(v___x_1174_, v___x_1175_);
v___x_1177_ = lean_usize_land(v___x_1173_, v___x_1176_);
v___x_1178_ = lean_array_uget_borrowed(v_x_1157_, v___x_1177_);
lean_inc(v___x_1178_);
if (v_isShared_1164_ == 0)
{
lean_ctor_set(v___x_1163_, 2, v___x_1178_);
v___x_1180_ = v___x_1163_;
goto v_reusejp_1179_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v_key_1159_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v_value_1160_);
lean_ctor_set(v_reuseFailAlloc_1183_, 2, v___x_1178_);
v___x_1180_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1179_;
}
v_reusejp_1179_:
{
lean_object* v___x_1181_; 
v___x_1181_ = lean_array_uset(v_x_1157_, v___x_1177_, v___x_1180_);
v_x_1157_ = v___x_1181_;
v_x_1158_ = v_tail_1161_;
goto _start;
}
}
}
else
{
return v_x_1157_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object* v_i_1185_, lean_object* v_source_1186_, lean_object* v_target_1187_){
_start:
{
lean_object* v___x_1188_; uint8_t v___x_1189_; 
v___x_1188_ = lean_array_get_size(v_source_1186_);
v___x_1189_ = lean_nat_dec_lt(v_i_1185_, v___x_1188_);
if (v___x_1189_ == 0)
{
lean_dec_ref(v_source_1186_);
lean_dec(v_i_1185_);
return v_target_1187_;
}
else
{
lean_object* v_xs_1190_; lean_object* v_es_1191_; lean_object* v___x_1192_; lean_object* v_source_1193_; lean_object* v_target_1194_; lean_object* v___x_1195_; lean_object* v___x_1196_; 
v_xs_1190_ = lean_ensure_exclusive_array(v_source_1186_);
v_es_1191_ = lean_array_fget_borrowed(v_xs_1190_, v_i_1185_);
v___x_1192_ = lean_box(0);
v_source_1193_ = lean_array_fset_exclusive_no_dec(v_xs_1190_, v_i_1185_, v___x_1192_);
v_target_1194_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_1187_, v_es_1191_);
v___x_1195_ = lean_unsigned_to_nat(1u);
v___x_1196_ = lean_nat_add(v_i_1185_, v___x_1195_);
lean_dec(v_i_1185_);
v_i_1185_ = v___x_1196_;
v_source_1186_ = v_source_1193_;
v_target_1187_ = v_target_1194_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_1198_){
_start:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v_nbuckets_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; 
v___x_1199_ = lean_array_get_size(v_data_1198_);
v___x_1200_ = lean_unsigned_to_nat(2u);
v_nbuckets_1201_ = lean_nat_mul(v___x_1199_, v___x_1200_);
v___x_1202_ = lean_unsigned_to_nat(0u);
v___x_1203_ = lean_box(0);
v___x_1204_ = lean_mk_array(v_nbuckets_1201_, v___x_1203_);
v___x_1205_ = lean_array_propagate_mark(v_data_1198_, v___x_1204_);
v___x_1206_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_1202_, v_data_1198_, v___x_1205_);
return v___x_1206_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5___redArg(lean_object* v_m_1207_, lean_object* v_a_1208_, lean_object* v_b_1209_){
_start:
{
lean_object* v_size_1210_; lean_object* v_buckets_1211_; lean_object* v___x_1213_; uint8_t v_isShared_1214_; uint8_t v_isSharedCheck_1254_; 
v_size_1210_ = lean_ctor_get(v_m_1207_, 0);
v_buckets_1211_ = lean_ctor_get(v_m_1207_, 1);
v_isSharedCheck_1254_ = !lean_is_exclusive(v_m_1207_);
if (v_isSharedCheck_1254_ == 0)
{
v___x_1213_ = v_m_1207_;
v_isShared_1214_ = v_isSharedCheck_1254_;
goto v_resetjp_1212_;
}
else
{
lean_inc(v_buckets_1211_);
lean_inc(v_size_1210_);
lean_dec(v_m_1207_);
v___x_1213_ = lean_box(0);
v_isShared_1214_ = v_isSharedCheck_1254_;
goto v_resetjp_1212_;
}
v_resetjp_1212_:
{
lean_object* v___x_1215_; uint64_t v___x_1216_; uint64_t v___x_1217_; uint64_t v___x_1218_; uint64_t v_fold_1219_; uint64_t v___x_1220_; uint64_t v___x_1221_; uint64_t v___x_1222_; size_t v___x_1223_; size_t v___x_1224_; size_t v___x_1225_; size_t v___x_1226_; size_t v___x_1227_; lean_object* v_bkt_1228_; uint8_t v___x_1229_; 
v___x_1215_ = lean_array_get_size(v_buckets_1211_);
v___x_1216_ = l_Lean_ExprStructEq_hash(v_a_1208_);
v___x_1217_ = 32ULL;
v___x_1218_ = lean_uint64_shift_right(v___x_1216_, v___x_1217_);
v_fold_1219_ = lean_uint64_xor(v___x_1216_, v___x_1218_);
v___x_1220_ = 16ULL;
v___x_1221_ = lean_uint64_shift_right(v_fold_1219_, v___x_1220_);
v___x_1222_ = lean_uint64_xor(v_fold_1219_, v___x_1221_);
v___x_1223_ = lean_uint64_to_usize(v___x_1222_);
v___x_1224_ = lean_usize_of_nat(v___x_1215_);
v___x_1225_ = ((size_t)1ULL);
v___x_1226_ = lean_usize_sub(v___x_1224_, v___x_1225_);
v___x_1227_ = lean_usize_land(v___x_1223_, v___x_1226_);
v_bkt_1228_ = lean_array_uget_borrowed(v_buckets_1211_, v___x_1227_);
v___x_1229_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1208_, v_bkt_1228_);
if (v___x_1229_ == 0)
{
lean_object* v___x_1230_; lean_object* v_size_x27_1231_; lean_object* v___x_1232_; lean_object* v_buckets_x27_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; uint8_t v___x_1239_; 
v___x_1230_ = lean_unsigned_to_nat(1u);
v_size_x27_1231_ = lean_nat_add(v_size_1210_, v___x_1230_);
lean_dec(v_size_1210_);
lean_inc(v_bkt_1228_);
v___x_1232_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1232_, 0, v_a_1208_);
lean_ctor_set(v___x_1232_, 1, v_b_1209_);
lean_ctor_set(v___x_1232_, 2, v_bkt_1228_);
v_buckets_x27_1233_ = lean_array_uset(v_buckets_1211_, v___x_1227_, v___x_1232_);
v___x_1234_ = lean_unsigned_to_nat(4u);
v___x_1235_ = lean_nat_mul(v_size_x27_1231_, v___x_1234_);
v___x_1236_ = lean_unsigned_to_nat(3u);
v___x_1237_ = lean_nat_div(v___x_1235_, v___x_1236_);
lean_dec(v___x_1235_);
v___x_1238_ = lean_array_get_size(v_buckets_x27_1233_);
v___x_1239_ = lean_nat_dec_le(v___x_1237_, v___x_1238_);
lean_dec(v___x_1237_);
if (v___x_1239_ == 0)
{
lean_object* v_val_1240_; lean_object* v___x_1242_; 
v_val_1240_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_1233_);
if (v_isShared_1214_ == 0)
{
lean_ctor_set(v___x_1213_, 1, v_val_1240_);
lean_ctor_set(v___x_1213_, 0, v_size_x27_1231_);
v___x_1242_ = v___x_1213_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_size_x27_1231_);
lean_ctor_set(v_reuseFailAlloc_1243_, 1, v_val_1240_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
else
{
lean_object* v___x_1245_; 
if (v_isShared_1214_ == 0)
{
lean_ctor_set(v___x_1213_, 1, v_buckets_x27_1233_);
lean_ctor_set(v___x_1213_, 0, v_size_x27_1231_);
v___x_1245_ = v___x_1213_;
goto v_reusejp_1244_;
}
else
{
lean_object* v_reuseFailAlloc_1246_; 
v_reuseFailAlloc_1246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1246_, 0, v_size_x27_1231_);
lean_ctor_set(v_reuseFailAlloc_1246_, 1, v_buckets_x27_1233_);
v___x_1245_ = v_reuseFailAlloc_1246_;
goto v_reusejp_1244_;
}
v_reusejp_1244_:
{
return v___x_1245_;
}
}
}
else
{
lean_object* v___x_1247_; lean_object* v_buckets_x27_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1252_; 
lean_inc(v_bkt_1228_);
v___x_1247_ = lean_box(0);
v_buckets_x27_1248_ = lean_array_uset(v_buckets_1211_, v___x_1227_, v___x_1247_);
v___x_1249_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1208_, v_b_1209_, v_bkt_1228_);
v___x_1250_ = lean_array_uset(v_buckets_x27_1248_, v___x_1227_, v___x_1249_);
if (v_isShared_1214_ == 0)
{
lean_ctor_set(v___x_1213_, 1, v___x_1250_);
v___x_1252_ = v___x_1213_;
goto v_reusejp_1251_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_size_1210_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v___x_1250_);
v___x_1252_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1251_;
}
v_reusejp_1251_:
{
return v___x_1252_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2(lean_object* v_a_1255_, lean_object* v_e_1256_, lean_object* v_a_1257_){
_start:
{
lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1259_ = lean_st_ref_take(v_a_1255_);
v___x_1260_ = lean_box(0);
v___x_1261_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5___redArg(v___x_1259_, v_e_1256_, v_a_1257_);
v___x_1262_ = lean_st_ref_put(v_a_1255_, v___x_1261_);
return v___x_1260_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2___boxed(lean_object* v_a_1263_, lean_object* v_e_1264_, lean_object* v_a_1265_, lean_object* v___y_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2(v_a_1263_, v_e_1264_, v_a_1265_);
lean_dec(v_a_1263_);
return v_res_1267_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_1268_, lean_object* v_x_1269_){
_start:
{
if (!lean_is_scalar(v_x_1269_))
{
lean_object* v_key_1271_; lean_object* v_value_1272_; lean_object* v_tail_1273_; uint8_t v___x_1274_; 
v_key_1271_ = lean_ctor_get(v_x_1269_, 0);
v_value_1272_ = lean_ctor_get(v_x_1269_, 1);
v_tail_1273_ = lean_ctor_get(v_x_1269_, 2);
v___x_1274_ = l_Lean_ExprStructEq_beq(v_key_1271_, v_a_1268_);
if (v___x_1274_ == 0)
{
v_x_1269_ = v_tail_1273_;
goto _start;
}
else
{
lean_object* v___x_1276_; 
lean_inc(v_value_1272_);
v___x_1276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1276_, 0, v_value_1272_);
return v___x_1276_;
}
}
else
{
lean_object* v___x_1270_; 
v___x_1270_ = lean_box(0);
return v___x_1270_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_1277_, lean_object* v_x_1278_){
_start:
{
lean_object* v_res_1279_; 
v_res_1279_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1277_, v_x_1278_);
lean_dec(v_x_1278_);
lean_dec_ref(v_a_1277_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(lean_object* v_m_1280_, lean_object* v_a_1281_){
_start:
{
lean_object* v_buckets_1282_; lean_object* v___x_1283_; uint64_t v___x_1284_; uint64_t v___x_1285_; uint64_t v___x_1286_; uint64_t v_fold_1287_; uint64_t v___x_1288_; uint64_t v___x_1289_; uint64_t v___x_1290_; size_t v___x_1291_; size_t v___x_1292_; size_t v___x_1293_; size_t v___x_1294_; size_t v___x_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; 
v_buckets_1282_ = lean_ctor_get(v_m_1280_, 1);
v___x_1283_ = lean_array_get_size(v_buckets_1282_);
v___x_1284_ = l_Lean_ExprStructEq_hash(v_a_1281_);
v___x_1285_ = 32ULL;
v___x_1286_ = lean_uint64_shift_right(v___x_1284_, v___x_1285_);
v_fold_1287_ = lean_uint64_xor(v___x_1284_, v___x_1286_);
v___x_1288_ = 16ULL;
v___x_1289_ = lean_uint64_shift_right(v_fold_1287_, v___x_1288_);
v___x_1290_ = lean_uint64_xor(v_fold_1287_, v___x_1289_);
v___x_1291_ = lean_uint64_to_usize(v___x_1290_);
v___x_1292_ = lean_usize_of_nat(v___x_1283_);
v___x_1293_ = ((size_t)1ULL);
v___x_1294_ = lean_usize_sub(v___x_1292_, v___x_1293_);
v___x_1295_ = lean_usize_land(v___x_1291_, v___x_1294_);
v___x_1296_ = lean_array_uget_borrowed(v_buckets_1282_, v___x_1295_);
v___x_1297_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1281_, v___x_1296_);
return v___x_1297_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_1298_, lean_object* v_a_1299_){
_start:
{
lean_object* v_res_1300_; 
v_res_1300_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v_m_1298_, v_a_1299_);
lean_dec_ref(v_a_1299_);
lean_dec_ref(v_m_1298_);
return v_res_1300_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(lean_object* v_pre_1301_, lean_object* v_post_1302_, size_t v_sz_1303_, size_t v_i_1304_, lean_object* v_bs_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_){
_start:
{
uint8_t v___x_1310_; 
v___x_1310_ = lean_usize_dec_lt(v_i_1304_, v_sz_1303_);
if (v___x_1310_ == 0)
{
uint8_t v_tag_1311_; 
lean_dec_ref(v_post_1302_);
lean_dec_ref(v_pre_1301_);
v_tag_1311_ = 0;
struct lean_results_1 _res = {v_bs_1305_, v_tag_1311_};
return _res;
}
else
{
lean_object* v_v_1312_; lean_object* v___x_1313_; lean_object* v_bs_x27_1314_; lean_object* v___y_1315_; uint8_t v___y_1316_; 
v_v_1312_ = lean_array_uget(v_bs_1305_, v_i_1304_);
v___x_1313_ = lean_unsigned_to_nat(0u);
v_bs_x27_1314_ = lean_array_uset(v_bs_1305_, v_i_1304_, v___x_1313_);
lean_inc_ref(v_post_1302_);
lean_inc_ref(v_pre_1301_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1301_, v_post_1302_, v_v_1312_, v___y_1306_, v___y_1307_, v___y_1308_);
v___y_1315_ = _res.v0;
v___y_1316_ = _res.v1;
}
if (v___y_1316_ == 0)
{
size_t v___x_1317_; size_t v___x_1318_; lean_object* v___x_1319_; 
v___x_1317_ = ((size_t)1ULL);
v___x_1318_ = lean_usize_add(v_i_1304_, v___x_1317_);
v___x_1319_ = lean_array_uset(v_bs_x27_1314_, v_i_1304_, v___y_1315_);
v_i_1304_ = v___x_1318_;
v_bs_1305_ = v___x_1319_;
goto _start;
}
else
{
uint8_t v_tag_1322_; 
lean_dec_ref(v_bs_x27_1314_);
lean_dec_ref(v_post_1302_);
lean_dec_ref(v_pre_1301_);
v_tag_1322_ = 1;
struct lean_results_1 _res = {v___y_1315_, v_tag_1322_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1(lean_object* v___x_1323_, lean_object* v_pre_1324_, lean_object* v_e_1325_, lean_object* v_post_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
lean_object* v___y_1331_; uint8_t v___y_1332_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_1323_, v___y_1328_, v___y_1329_);
v___y_1331_ = _res.v0;
v___y_1332_ = _res.v1;
}
if (v___y_1332_ == 0)
{
lean_object* v___x_1333_; 
lean_dec(v___y_1331_);
lean_inc_ref(v_pre_1324_);
lean_inc(v___y_1329_);
lean_inc_ref(v___y_1328_);
lean_inc_ref(v_e_1325_);
v___x_1333_ = lean_apply_4(v_pre_1324_, v_e_1325_, v___y_1328_, v___y_1329_, lean_box(0));
if (lean_ptr_tag(v___x_1333_) == 0)
{
lean_object* v_a_1334_; lean_object* v___y_1336_; lean_object* v_f_1337_; lean_object* v_args_1338_; lean_object* v___y_1350_; 
v_a_1334_ = lean_ctor_get(v___x_1333_, 0);
lean_inc(v_a_1334_);
lean_dec_ref_known(v___x_1333_, 1);
switch(lean_obj_tag(v_a_1334_))
{
case 0:
{
lean_object* v_e_1466_; uint8_t v_tag_1467_; 
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_e_1325_);
lean_dec_ref(v_pre_1324_);
v_e_1466_ = lean_ctor_get(v_a_1334_, 0);
lean_inc_ref(v_e_1466_);
lean_dec_ref_known(v_a_1334_, 1);
v_tag_1467_ = 0;
struct lean_results_1 _res = {v_e_1466_, v_tag_1467_};
return _res;
}
case 1:
{
lean_object* v_e_1468_; lean_object* v___y_1469_; uint8_t v___y_1470_; 
lean_dec_ref(v_e_1325_);
v_e_1468_ = lean_ctor_get(v_a_1334_, 0);
lean_inc_ref(v_e_1468_);
lean_dec_ref_known(v_a_1334_, 1);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_e_1468_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1469_ = _res.v0;
v___y_1470_ = _res.v1;
}
if (v___y_1470_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___y_1469_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1469_, v___y_1470_};
return _res;
}
}
case 2:
{
lean_object* v_e_x3f_1473_; 
v_e_x3f_1473_ = lean_ctor_get(v_a_1334_, 0);
lean_inc(v_e_x3f_1473_);
lean_dec_ref_known(v_a_1334_, 1);
if (!lean_is_scalar(v_e_x3f_1473_))
{
lean_object* v_val_1474_; 
lean_dec_ref(v_e_1325_);
v_val_1474_ = lean_ctor_get(v_e_x3f_1473_, 0);
lean_inc(v_val_1474_);
lean_dec_ref_known(v_e_x3f_1473_, 1);
v___y_1350_ = v_val_1474_;
goto v___jp_1349_;
}
else
{
v___y_1350_ = v_e_1325_;
goto v___jp_1349_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_1335_:
{
lean_object* v___y_1339_; uint8_t v___y_1340_; 
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_f_1337_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1339_ = _res.v0;
v___y_1340_ = _res.v1;
}
if (v___y_1340_ == 0)
{
size_t v_sz_1341_; size_t v___x_1342_; lean_object* v___y_1343_; uint8_t v___y_1344_; 
v_sz_1341_ = lean_array_size(v_args_1338_);
v___x_1342_ = ((size_t)0ULL);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(v_pre_1324_, v_post_1326_, v_sz_1341_, v___x_1342_, v_args_1338_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1343_ = _res.v0;
v___y_1344_ = _res.v1;
}
if (v___y_1344_ == 0)
{
lean_object* v___x_1345_; 
v___x_1345_ = l_Lean_Expr_updateAppN(v___y_1336_, v___y_1339_, v___y_1343_);
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1336_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1345_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
uint8_t v_tag_1348_; 
lean_dec(v___y_1339_);
lean_dec_ref(v___y_1336_);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
v_tag_1348_ = 1;
struct lean_results_1 _res = {v___y_1343_, v_tag_1348_};
return _res;
}
}
else
{
lean_dec_ref(v_args_1338_);
lean_dec_ref(v___y_1336_);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1339_, v___y_1340_};
return _res;
}
}
v___jp_1349_:
{
switch(lean_ptr_tag(v___y_1350_))
{
case 7:
{
lean_object* v_binderName_1351_; lean_object* v_binderType_1352_; lean_object* v_body_1353_; uint8_t v_binderInfo_1354_; lean_object* v___y_1355_; uint8_t v___y_1356_; 
v_binderName_1351_ = lean_ctor_get(v___y_1350_, 0);
v_binderType_1352_ = lean_ctor_get(v___y_1350_, 1);
v_body_1353_ = lean_ctor_get(v___y_1350_, 2);
v_binderInfo_1354_ = lean_ctor_get_uint8(v___y_1350_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1352_);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_binderType_1352_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1355_ = _res.v0;
v___y_1356_ = _res.v1;
}
if (v___y_1356_ == 0)
{
lean_object* v___y_1357_; uint8_t v___y_1358_; 
lean_inc_ref(v_body_1353_);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_body_1353_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1357_ = _res.v0;
v___y_1358_ = _res.v1;
}
if (v___y_1358_ == 0)
{
size_t v___x_1359_; size_t v___x_1360_; uint8_t v___x_1361_; 
v___x_1359_ = lean_ptr_addr(v_binderType_1352_);
v___x_1360_ = lean_ptr_addr(v___y_1355_);
v___x_1361_ = lean_usize_dec_eq(v___x_1359_, v___x_1360_);
if (v___x_1361_ == 0)
{
lean_object* v___x_1362_; 
lean_inc(v_binderName_1351_);
lean_dec_ref_known(v___y_1350_, 3);
v___x_1362_ = l_Lean_Expr_forallE___override(v_binderName_1351_, v___y_1355_, v___y_1357_, v_binderInfo_1354_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1362_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
size_t v___x_1365_; size_t v___x_1366_; uint8_t v___x_1367_; 
v___x_1365_ = lean_ptr_addr(v_body_1353_);
v___x_1366_ = lean_ptr_addr(v___y_1357_);
v___x_1367_ = lean_usize_dec_eq(v___x_1365_, v___x_1366_);
if (v___x_1367_ == 0)
{
lean_object* v___x_1368_; 
lean_inc(v_binderName_1351_);
lean_dec_ref_known(v___y_1350_, 3);
v___x_1368_ = l_Lean_Expr_forallE___override(v_binderName_1351_, v___y_1355_, v___y_1357_, v_binderInfo_1354_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1368_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
uint8_t v___x_1371_; 
v___x_1371_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1354_, v_binderInfo_1354_);
if (v___x_1371_ == 0)
{
lean_object* v___x_1372_; 
lean_inc(v_binderName_1351_);
lean_dec_ref_known(v___y_1350_, 3);
v___x_1372_ = l_Lean_Expr_forallE___override(v_binderName_1351_, v___y_1355_, v___y_1357_, v_binderInfo_1354_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1372_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
lean_dec(v___y_1357_);
lean_dec(v___y_1355_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___y_1350_, v___y_1327_, v___y_1328_, v___y_1329_);
}
}
}
}
else
{
lean_dec(v___y_1355_);
lean_dec_ref_known(v___y_1350_, 3);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1357_, v___y_1358_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1350_, 3);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1355_, v___y_1356_};
return _res;
}
}
case 6:
{
lean_object* v_binderName_1377_; lean_object* v_binderType_1378_; lean_object* v_body_1379_; uint8_t v_binderInfo_1380_; lean_object* v___y_1381_; uint8_t v___y_1382_; 
v_binderName_1377_ = lean_ctor_get(v___y_1350_, 0);
v_binderType_1378_ = lean_ctor_get(v___y_1350_, 1);
v_body_1379_ = lean_ctor_get(v___y_1350_, 2);
v_binderInfo_1380_ = lean_ctor_get_uint8(v___y_1350_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1378_);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_binderType_1378_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1381_ = _res.v0;
v___y_1382_ = _res.v1;
}
if (v___y_1382_ == 0)
{
lean_object* v___y_1383_; uint8_t v___y_1384_; 
lean_inc_ref(v_body_1379_);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_body_1379_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1383_ = _res.v0;
v___y_1384_ = _res.v1;
}
if (v___y_1384_ == 0)
{
size_t v___x_1385_; size_t v___x_1386_; uint8_t v___x_1387_; 
v___x_1385_ = lean_ptr_addr(v_binderType_1378_);
v___x_1386_ = lean_ptr_addr(v___y_1381_);
v___x_1387_ = lean_usize_dec_eq(v___x_1385_, v___x_1386_);
if (v___x_1387_ == 0)
{
lean_object* v___x_1388_; 
lean_inc(v_binderName_1377_);
lean_dec_ref_known(v___y_1350_, 3);
v___x_1388_ = l_Lean_Expr_lam___override(v_binderName_1377_, v___y_1381_, v___y_1383_, v_binderInfo_1380_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1388_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
size_t v___x_1391_; size_t v___x_1392_; uint8_t v___x_1393_; 
v___x_1391_ = lean_ptr_addr(v_body_1379_);
v___x_1392_ = lean_ptr_addr(v___y_1383_);
v___x_1393_ = lean_usize_dec_eq(v___x_1391_, v___x_1392_);
if (v___x_1393_ == 0)
{
lean_object* v___x_1394_; 
lean_inc(v_binderName_1377_);
lean_dec_ref_known(v___y_1350_, 3);
v___x_1394_ = l_Lean_Expr_lam___override(v_binderName_1377_, v___y_1381_, v___y_1383_, v_binderInfo_1380_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1394_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
uint8_t v___x_1397_; 
v___x_1397_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1380_, v_binderInfo_1380_);
if (v___x_1397_ == 0)
{
lean_object* v___x_1398_; 
lean_inc(v_binderName_1377_);
lean_dec_ref_known(v___y_1350_, 3);
v___x_1398_ = l_Lean_Expr_lam___override(v_binderName_1377_, v___y_1381_, v___y_1383_, v_binderInfo_1380_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1398_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
lean_dec(v___y_1383_);
lean_dec(v___y_1381_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___y_1350_, v___y_1327_, v___y_1328_, v___y_1329_);
}
}
}
}
else
{
lean_dec(v___y_1381_);
lean_dec_ref_known(v___y_1350_, 3);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1383_, v___y_1384_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1350_, 3);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1381_, v___y_1382_};
return _res;
}
}
case 8:
{
lean_object* v_declName_1403_; lean_object* v_type_1404_; lean_object* v_value_1405_; lean_object* v_body_1406_; uint8_t v_nondep_1407_; lean_object* v___y_1408_; uint8_t v___y_1409_; 
v_declName_1403_ = lean_ctor_get(v___y_1350_, 0);
v_type_1404_ = lean_ctor_get(v___y_1350_, 1);
v_value_1405_ = lean_ctor_get(v___y_1350_, 2);
v_body_1406_ = lean_ctor_get(v___y_1350_, 3);
v_nondep_1407_ = lean_ctor_get_uint8(v___y_1350_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1404_);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_type_1404_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1408_ = _res.v0;
v___y_1409_ = _res.v1;
}
if (v___y_1409_ == 0)
{
lean_object* v___y_1410_; uint8_t v___y_1411_; 
lean_inc_ref(v_value_1405_);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_value_1405_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1410_ = _res.v0;
v___y_1411_ = _res.v1;
}
if (v___y_1411_ == 0)
{
lean_object* v___y_1412_; uint8_t v___y_1413_; 
lean_inc_ref(v_body_1406_);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_body_1406_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1412_ = _res.v0;
v___y_1413_ = _res.v1;
}
if (v___y_1413_ == 0)
{
size_t v___x_1414_; size_t v___x_1415_; uint8_t v___x_1416_; 
v___x_1414_ = lean_ptr_addr(v_type_1404_);
v___x_1415_ = lean_ptr_addr(v___y_1408_);
v___x_1416_ = lean_usize_dec_eq(v___x_1414_, v___x_1415_);
if (v___x_1416_ == 0)
{
lean_object* v___x_1417_; 
lean_inc(v_declName_1403_);
lean_dec_ref_known(v___y_1350_, 4);
v___x_1417_ = l_Lean_Expr_letE___override(v_declName_1403_, v___y_1408_, v___y_1410_, v___y_1412_, v_nondep_1407_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1417_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
size_t v___x_1420_; size_t v___x_1421_; uint8_t v___x_1422_; 
v___x_1420_ = lean_ptr_addr(v_value_1405_);
v___x_1421_ = lean_ptr_addr(v___y_1410_);
v___x_1422_ = lean_usize_dec_eq(v___x_1420_, v___x_1421_);
if (v___x_1422_ == 0)
{
lean_object* v___x_1423_; 
lean_inc(v_declName_1403_);
lean_dec_ref_known(v___y_1350_, 4);
v___x_1423_ = l_Lean_Expr_letE___override(v_declName_1403_, v___y_1408_, v___y_1410_, v___y_1412_, v_nondep_1407_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1423_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
size_t v___x_1426_; size_t v___x_1427_; uint8_t v___x_1428_; 
v___x_1426_ = lean_ptr_addr(v_body_1406_);
v___x_1427_ = lean_ptr_addr(v___y_1412_);
v___x_1428_ = lean_usize_dec_eq(v___x_1426_, v___x_1427_);
if (v___x_1428_ == 0)
{
lean_object* v___x_1429_; 
lean_inc(v_declName_1403_);
lean_dec_ref_known(v___y_1350_, 4);
v___x_1429_ = l_Lean_Expr_letE___override(v_declName_1403_, v___y_1408_, v___y_1410_, v___y_1412_, v_nondep_1407_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1429_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
lean_dec(v___y_1412_);
lean_dec(v___y_1410_);
lean_dec(v___y_1408_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___y_1350_, v___y_1327_, v___y_1328_, v___y_1329_);
}
}
}
}
else
{
lean_dec(v___y_1410_);
lean_dec(v___y_1408_);
lean_dec_ref_known(v___y_1350_, 4);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1412_, v___y_1413_};
return _res;
}
}
else
{
lean_dec(v___y_1408_);
lean_dec_ref_known(v___y_1350_, 4);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1410_, v___y_1411_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_1350_, 4);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1408_, v___y_1409_};
return _res;
}
}
case 5:
{
lean_object* v___x_1434_; uint8_t v___x_1435_; 
v___x_1434_ = l_Lean_Expr_getAppFn(v___y_1350_);
v___x_1435_ = l_Lean_Expr_isApp(v___y_1350_);
if (v___x_1435_ == 0)
{
lean_object* v___x_1436_; 
v___x_1436_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_1336_ = v___y_1350_;
v_f_1337_ = v___x_1434_;
v_args_1338_ = v___x_1436_;
goto v___jp_1335_;
}
else
{
lean_object* v___x_1437_; lean_object* v___x_1438_; 
v___x_1437_ = l_Lean_Expr_getAppNumArgs(v___y_1350_);
v___x_1438_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1437_, v___y_1350_);
lean_dec(v___x_1437_);
v___y_1336_ = v___y_1350_;
v_f_1337_ = v___x_1434_;
v_args_1338_ = v___x_1438_;
goto v___jp_1335_;
}
}
case 10:
{
lean_object* v_data_1439_; lean_object* v_expr_1440_; lean_object* v___y_1441_; uint8_t v___y_1442_; 
v_data_1439_ = lean_ctor_get(v___y_1350_, 0);
v_expr_1440_ = lean_ctor_get(v___y_1350_, 1);
lean_inc_ref(v_expr_1440_);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_expr_1440_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
size_t v___x_1443_; size_t v___x_1444_; uint8_t v___x_1445_; 
v___x_1443_ = lean_ptr_addr(v_expr_1440_);
v___x_1444_ = lean_ptr_addr(v___y_1441_);
v___x_1445_ = lean_usize_dec_eq(v___x_1443_, v___x_1444_);
if (v___x_1445_ == 0)
{
lean_object* v___x_1446_; 
lean_inc(v_data_1439_);
lean_dec_ref_known(v___y_1350_, 2);
v___x_1446_ = l_Lean_Expr_mdata___override(v_data_1439_, v___y_1441_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1446_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
lean_dec(v___y_1441_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___y_1350_, v___y_1327_, v___y_1328_, v___y_1329_);
}
}
else
{
lean_dec_ref_known(v___y_1350_, 2);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1441_, v___y_1442_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_1451_; lean_object* v_idx_1452_; lean_object* v_struct_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; 
v_typeName_1451_ = lean_ctor_get(v___y_1350_, 0);
v_idx_1452_ = lean_ctor_get(v___y_1350_, 1);
v_struct_1453_ = lean_ctor_get(v___y_1350_, 2);
lean_inc_ref(v_struct_1453_);
lean_inc_ref(v_post_1326_);
lean_inc_ref(v_pre_1324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1324_, v_post_1326_, v_struct_1453_, v___y_1327_, v___y_1328_, v___y_1329_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
size_t v___x_1456_; size_t v___x_1457_; uint8_t v___x_1458_; 
v___x_1456_ = lean_ptr_addr(v_struct_1453_);
v___x_1457_ = lean_ptr_addr(v___y_1454_);
v___x_1458_ = lean_usize_dec_eq(v___x_1456_, v___x_1457_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; 
lean_inc(v_idx_1452_);
lean_inc(v_typeName_1451_);
lean_dec_ref_known(v___y_1350_, 3);
v___x_1459_ = l_Lean_Expr_proj___override(v_typeName_1451_, v_idx_1452_, v___y_1454_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___x_1459_, v___y_1327_, v___y_1328_, v___y_1329_);
}
else
{
lean_dec(v___y_1454_);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___y_1350_, v___y_1327_, v___y_1328_, v___y_1329_);
}
}
else
{
lean_dec_ref_known(v___y_1350_, 3);
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_pre_1324_);
struct lean_results_1 _res = {v___y_1454_, v___y_1455_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1324_, v_post_1326_, v___y_1350_, v___y_1327_, v___y_1328_, v___y_1329_);
}
}
}
}
else
{
lean_object* v_a_1475_; uint8_t v_tag_1476_; 
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_e_1325_);
lean_dec_ref(v_pre_1324_);
v_a_1475_ = lean_ctor_get(v___x_1333_, 0);
lean_inc(v_a_1475_);
lean_dec_ref_known(v___x_1333_, 1);
v_tag_1476_ = 1;
struct lean_results_1 _res = {v_a_1475_, v_tag_1476_};
return _res;
}
}
else
{
uint8_t v_tag_1477_; 
lean_dec_ref(v_post_1326_);
lean_dec_ref(v_e_1325_);
lean_dec_ref(v_pre_1324_);
v_tag_1477_ = 1;
struct lean_results_1 _res = {v___y_1331_, v_tag_1477_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1___boxed(lean_object* v___x_1478_, lean_object* v_pre_1479_, lean_object* v_e_1480_, lean_object* v_post_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_){
_start:
{
lean_object* v_res_1486_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1(v___x_1478_, v_pre_1479_, v_e_1480_, v_post_1481_, v___y_1482_, v___y_1483_, v___y_1484_);
v_res_1486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1486_, 0, _res.v0);
}
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
lean_dec(v___y_1482_);
return v_res_1486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(lean_object* v_pre_1487_, lean_object* v_post_1488_, lean_object* v_e_1489_, lean_object* v_a_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
lean_object* v___x_1494_; lean_object* v___y_1495_; uint8_t v___y_1496_; 
lean_inc(v_a_1490_);
v___x_1494_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1494_, 0, lean_box(0));
lean_closure_set(v___x_1494_, 1, lean_box(0));
lean_closure_set(v___x_1494_, 2, v_a_1490_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(lean_box(0), v___x_1494_, v___y_1491_, v___y_1492_);
v___y_1495_ = _res.v0;
v___y_1496_ = _res.v1;
}
if (v___y_1496_ == 0)
{
lean_object* v___x_1497_; 
v___x_1497_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v___y_1495_, v_e_1489_);
lean_dec(v___y_1495_);
if (!lean_is_scalar(v___x_1497_))
{
lean_object* v_val_1507_; uint8_t v_tag_1508_; 
lean_dec_ref(v_e_1489_);
lean_dec_ref(v_post_1488_);
lean_dec_ref(v_pre_1487_);
v_val_1507_ = lean_ctor_get(v___x_1497_, 0);
lean_inc(v_val_1507_);
lean_dec_ref_known(v___x_1497_, 1);
v_tag_1508_ = 0;
struct lean_results_1 _res = {v_val_1507_, v_tag_1508_};
return _res;
}
else
{
lean_object* v___x_1498_; lean_object* v___f_1499_; lean_object* v___y_1500_; uint8_t v___y_1501_; 
v___x_1498_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0));
lean_inc_ref(v_e_1489_);
v___f_1499_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_1499_, 0, v___x_1498_);
lean_closure_set(v___f_1499_, 1, v_pre_1487_);
lean_closure_set(v___f_1499_, 2, v_e_1489_);
lean_closure_set(v___f_1499_, 3, v_post_1488_);
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(v___f_1499_, v_a_1490_, v___y_1491_, v___y_1492_);
v___y_1500_ = _res.v0;
v___y_1501_ = _res.v1;
}
if (v___y_1501_ == 0)
{
lean_object* v___f_1502_; lean_object* v___y_1503_; uint8_t v___y_1504_; 
lean_inc(v___y_1500_);
lean_inc(v_a_1490_);
v___f_1502_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1502_, 0, v_a_1490_);
lean_closure_set(v___f_1502_, 1, v_e_1489_);
lean_closure_set(v___f_1502_, 2, v___y_1500_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(lean_box(0), v___f_1502_, v___y_1491_, v___y_1492_);
v___y_1503_ = _res.v0;
v___y_1504_ = _res.v1;
}
if (v___y_1504_ == 0)
{
uint8_t v_tag_1505_; 
lean_dec(v___y_1503_);
v_tag_1505_ = 0;
struct lean_results_1 _res = {v___y_1500_, v_tag_1505_};
return _res;
}
else
{
uint8_t v_tag_1506_; 
lean_dec(v___y_1500_);
v_tag_1506_ = 1;
struct lean_results_1 _res = {v___y_1503_, v_tag_1506_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1489_);
struct lean_results_1 _res = {v___y_1500_, v___y_1501_};
return _res;
}
}
}
else
{
uint8_t v_tag_1509_; 
lean_dec_ref(v_e_1489_);
lean_dec_ref(v_post_1488_);
lean_dec_ref(v_pre_1487_);
v_tag_1509_ = 1;
struct lean_results_1 _res = {v___y_1495_, v_tag_1509_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(lean_object* v_pre_1510_, lean_object* v_post_1511_, lean_object* v_e_1512_, lean_object* v_a_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
lean_object* v___x_1517_; 
lean_inc_ref(v_post_1511_);
lean_inc(v___y_1515_);
lean_inc_ref(v___y_1514_);
lean_inc_ref(v_e_1512_);
v___x_1517_ = lean_apply_4(v_post_1511_, v_e_1512_, v___y_1514_, v___y_1515_, lean_box(0));
if (lean_ptr_tag(v___x_1517_) == 0)
{
lean_object* v_a_1518_; 
v_a_1518_ = lean_ctor_get(v___x_1517_, 0);
lean_inc(v_a_1518_);
lean_dec_ref_known(v___x_1517_, 1);
switch(lean_obj_tag(v_a_1518_))
{
case 0:
{
lean_object* v_e_1519_; uint8_t v_tag_1520_; 
lean_dec_ref(v_e_1512_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_e_1519_ = lean_ctor_get(v_a_1518_, 0);
lean_inc_ref(v_e_1519_);
lean_dec_ref_known(v_a_1518_, 1);
v_tag_1520_ = 0;
struct lean_results_1 _res = {v_e_1519_, v_tag_1520_};
return _res;
}
case 1:
{
lean_object* v_e_1521_; 
lean_dec_ref(v_e_1512_);
v_e_1521_ = lean_ctor_get(v_a_1518_, 0);
lean_inc_ref(v_e_1521_);
lean_dec_ref_known(v_a_1518_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1510_, v_post_1511_, v_e_1521_, v_a_1513_, v___y_1514_, v___y_1515_);
}
case 2:
{
lean_object* v_e_x3f_1524_; 
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_e_x3f_1524_ = lean_ctor_get(v_a_1518_, 0);
lean_inc(v_e_x3f_1524_);
lean_dec_ref_known(v_a_1518_, 1);
if (!lean_is_scalar(v_e_x3f_1524_))
{
lean_object* v_val_1526_; uint8_t v_tag_1527_; 
lean_dec_ref(v_e_1512_);
v_val_1526_ = lean_ctor_get(v_e_x3f_1524_, 0);
lean_inc(v_val_1526_);
lean_dec_ref_known(v_e_x3f_1524_, 1);
v_tag_1527_ = 0;
struct lean_results_1 _res = {v_val_1526_, v_tag_1527_};
return _res;
}
else
{
uint8_t v_tag_1525_; 
v_tag_1525_ = 0;
struct lean_results_1 _res = {v_e_1512_, v_tag_1525_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_1528_; uint8_t v_tag_1529_; 
lean_dec_ref(v_e_1512_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_a_1528_ = lean_ctor_get(v___x_1517_, 0);
lean_inc(v_a_1528_);
lean_dec_ref_known(v___x_1517_, 1);
v_tag_1529_ = 1;
struct lean_results_1 _res = {v_a_1528_, v_tag_1529_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_1530_, lean_object* v_post_1531_, lean_object* v_e_1532_, lean_object* v_a_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_){
_start:
{
lean_object* v_res_1537_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1530_, v_post_1531_, v_e_1532_, v_a_1533_, v___y_1534_, v___y_1535_);
v_res_1537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1537_, 0, _res.v0);
}
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec(v_a_1533_);
return v_res_1537_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_1538_, lean_object* v_post_1539_, lean_object* v_sz_1540_, lean_object* v_i_1541_, lean_object* v_bs_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
size_t v_sz_boxed_1547_; size_t v_i_boxed_1548_; lean_object* v_res_1549_; 
v_sz_boxed_1547_ = lean_unbox_usize(v_sz_1540_);
lean_dec(v_sz_1540_);
v_i_boxed_1548_ = lean_unbox_usize(v_i_1541_);
lean_dec(v_i_1541_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(v_pre_1538_, v_post_1539_, v_sz_boxed_1547_, v_i_boxed_1548_, v_bs_1542_, v___y_1543_, v___y_1544_, v___y_1545_);
v_res_1549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1549_, 0, _res.v0);
}
lean_dec(v___y_1545_);
lean_dec_ref(v___y_1544_);
lean_dec(v___y_1543_);
return v_res_1549_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___boxed(lean_object* v_pre_1550_, lean_object* v_post_1551_, lean_object* v_e_1552_, lean_object* v_a_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_){
_start:
{
lean_object* v_res_1557_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1550_, v_post_1551_, v_e_1552_, v_a_1553_, v___y_1554_, v___y_1555_);
v_res_1557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1557_, 0, _res.v0);
}
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec(v_a_1553_);
return v_res_1557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_object* v_00_u03b1_1558_, lean_object* v_x_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_){
_start:
{
lean_object* v___x_1563_; uint8_t v_tag_1564_; 
v___x_1563_ = lean_apply_1(v_x_1559_, lean_box(0));
v_tag_1564_ = 0;
struct lean_results_1 _res = {v___x_1563_, v_tag_1564_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1565_, lean_object* v_x_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_){
_start:
{
lean_object* v_res_1570_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(v_00_u03b1_1565_, v_x_1566_, v___y_1567_, v___y_1568_);
v_res_1570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1570_, 0, _res.v0);
}
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
return v_res_1570_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(lean_object* v_input_1571_, lean_object* v_pre_1572_, lean_object* v_post_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_){
_start:
{
lean_object* v___x_1577_; lean_object* v___y_1578_; uint8_t v___y_1579_; lean_object* v___y_1580_; uint8_t v___y_1581_; 
v___x_1577_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__2, &l_Lean_Core_transform___redArg___closed__2_once, _init_l_Lean_Core_transform___redArg___closed__2);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_box(0), v___x_1577_, v___y_1574_, v___y_1575_);
v___y_1578_ = _res.v0;
v___y_1579_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1572_, v_post_1573_, v_input_1571_, v___y_1578_, v___y_1574_, v___y_1575_);
v___y_1580_ = _res.v0;
v___y_1581_ = _res.v1;
}
if (v___y_1581_ == 0)
{
lean_object* v___x_1582_; lean_object* v___y_1583_; uint8_t v___y_1584_; uint8_t v_tag_1585_; 
v___x_1582_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1582_, 0, lean_box(0));
lean_closure_set(v___x_1582_, 1, lean_box(0));
lean_closure_set(v___x_1582_, 2, v___y_1578_);
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_box(0), v___x_1582_, v___y_1574_, v___y_1575_);
v___y_1583_ = _res.v0;
v___y_1584_ = _res.v1;
}
lean_dec(v___y_1583_);
v_tag_1585_ = 0;
struct lean_results_1 _res = {v___y_1580_, v_tag_1585_};
return _res;
}
else
{
lean_dec(v___y_1578_);
struct lean_results_1 _res = {v___y_1580_, v___y_1581_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___boxed(lean_object* v_input_1586_, lean_object* v_pre_1587_, lean_object* v_post_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v_res_1592_; 
{
struct lean_results_1 _res = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_input_1586_, v_pre_1587_, v_post_1588_, v___y_1589_, v___y_1590_);
v_res_1592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1592_, 0, _res.v0);
}
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
return v_res_1592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_betaReduce(lean_object* v_e_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_){
_start:
{
lean_object* v___f_1599_; lean_object* v___f_1600_; 
v___f_1599_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__0));
v___f_1600_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__1));
return l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_1595_, v___f_1599_, v___f_1600_, v_a_1596_, v_a_1597_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___boxed(lean_object* v_e_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_){
_start:
{
lean_object* v_res_1607_; 
{
struct lean_results_1 _res = l_Lean_Core_betaReduce(v_e_1603_, v_a_1604_, v_a_1605_);
v_res_1607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1607_, 0, _res.v0);
}
lean_dec(v_a_1605_);
lean_dec_ref(v_a_1604_);
return v_res_1607_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1608_, lean_object* v_m_1609_, lean_object* v_a_1610_){
_start:
{
lean_object* v___x_1611_; 
v___x_1611_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v_m_1609_, v_a_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1612_, lean_object* v_m_1613_, lean_object* v_a_1614_){
_start:
{
lean_object* v_res_1615_; 
v_res_1615_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1(v_00_u03b2_1612_, v_m_1613_, v_a_1614_);
lean_dec_ref(v_a_1614_);
lean_dec_ref(v_m_1613_);
return v_res_1615_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_1616_, lean_object* v_ref_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1617_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1623_, lean_object* v_ref_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_){
_start:
{
lean_object* v_res_1628_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_1623_, v_ref_1624_, v___y_1625_, v___y_1626_);
v_res_1628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1628_, 0, _res.v0);
}
lean_dec(v___y_1626_);
lean_dec_ref(v___y_1625_);
return v_res_1628_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_){
_start:
{
return l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_){
_start:
{
lean_object* v_res_1639_; 
{
struct lean_results_1 _res = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_1635_, v___y_1636_, v___y_1637_);
v_res_1639_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1639_, 0, _res.v0);
}
lean_dec(v___y_1637_);
lean_dec_ref(v___y_1636_);
return v_res_1639_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_1640_, lean_object* v_x_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_){
_start:
{
return l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(v_x_1641_, v___y_1642_, v___y_1643_, v___y_1644_);
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_1648_, lean_object* v_x_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_){
_start:
{
lean_object* v_res_1654_; 
{
struct lean_results_1 _res = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4(v_00_u03b1_1648_, v_x_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
v_res_1654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1654_, 0, _res.v0);
}
lean_dec(v___y_1652_);
lean_dec_ref(v___y_1651_);
lean_dec(v___y_1650_);
return v_res_1654_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_1655_, lean_object* v_m_1656_, lean_object* v_a_1657_, lean_object* v_b_1658_){
_start:
{
lean_object* v___x_1659_; 
v___x_1659_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5___redArg(v_m_1656_, v_a_1657_, v_b_1658_);
return v___x_1659_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1660_, lean_object* v_a_1661_, lean_object* v_x_1662_){
_start:
{
lean_object* v___x_1663_; 
v___x_1663_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1661_, v_x_1662_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1664_, lean_object* v_a_1665_, lean_object* v_x_1666_){
_start:
{
lean_object* v_res_1667_; 
v_res_1667_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_1664_, v_a_1665_, v_x_1666_);
lean_dec(v_x_1666_);
lean_dec_ref(v_a_1665_);
return v_res_1667_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_1668_, lean_object* v_a_1669_, lean_object* v_x_1670_){
_start:
{
uint8_t v___x_1671_; 
v___x_1671_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1669_, v_x_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1672_, lean_object* v_a_1673_, lean_object* v_x_1674_){
_start:
{
uint8_t v_res_1675_; lean_object* v_r_1676_; 
v_res_1675_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_1672_, v_a_1673_, v_x_1674_);
lean_dec(v_x_1674_);
lean_dec_ref(v_a_1673_);
v_r_1676_ = lean_box(v_res_1675_);
return v_r_1676_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_1677_, lean_object* v_data_1678_){
_start:
{
lean_object* v___x_1679_; 
v___x_1679_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10___redArg(v_data_1678_);
return v___x_1679_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_1680_, lean_object* v_a_1681_, lean_object* v_b_1682_, lean_object* v_x_1683_){
_start:
{
lean_object* v___x_1684_; 
v___x_1684_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1681_, v_b_1682_, v_x_1683_);
return v___x_1684_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_1685_, lean_object* v_i_1686_, lean_object* v_source_1687_, lean_object* v_target_1688_){
_start:
{
lean_object* v___x_1689_; 
v___x_1689_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_1686_, v_source_1687_, v_target_1688_);
return v___x_1689_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_1690_, lean_object* v_x_1691_, lean_object* v_x_1692_){
_start:
{
lean_object* v___x_1693_; 
v___x_1693_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_1691_, v_x_1692_);
return v___x_1693_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__0(lean_object* v_toApplicative_1694_, lean_object* v_a_1695_){
_start:
{
lean_object* v_toPure_1696_; lean_object* v___x_1697_; 
v_toPure_1696_ = lean_ctor_get(v_toApplicative_1694_, 1);
lean_inc(v_toPure_1696_);
lean_dec_ref(v_toApplicative_1694_);
v___x_1697_ = lean_apply_2(v_toPure_1696_, lean_box(0), v_a_1695_);
return v___x_1697_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12(lean_object* v___x_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_){
_start:
{
return l_Lean_Core_checkSystem(v___x_1698_, v___y_1701_, v___y_1702_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12___boxed(lean_object* v___x_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_){
_start:
{
lean_object* v_res_1712_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12(v___x_1706_, v___y_1707_, v___y_1708_, v___y_1709_, v___y_1710_);
v_res_1712_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1712_, 0, _res.v0);
}
lean_dec(v___y_1710_);
lean_dec_ref(v___y_1709_);
lean_dec(v___y_1708_);
lean_dec_ref(v___y_1707_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13(lean_object* v_inst_1715_, lean_object* v_x_1716_, lean_object* v___x_1717_, lean_object* v___x_1718_, lean_object* v_inst_1719_, lean_object* v___f_1720_, lean_object* v___x_1721_, lean_object* v___x_1722_, lean_object* v_a_1723_, lean_object* v_toBind_1724_, lean_object* v___f_1725_, lean_object* v_toApplicative_1726_, lean_object* v_a_1727_){
_start:
{
if (!lean_is_scalar(v_a_1727_))
{
lean_object* v_val_1735_; lean_object* v_toPure_1736_; lean_object* v___x_1737_; 
lean_dec(v___f_1725_);
lean_dec(v_toBind_1724_);
lean_dec_ref(v___x_1722_);
lean_dec_ref(v___x_1721_);
lean_dec(v___f_1720_);
lean_dec_ref(v_inst_1719_);
lean_dec_ref(v___x_1718_);
lean_dec_ref(v___x_1717_);
lean_dec(v_inst_1715_);
v_val_1735_ = lean_ctor_get(v_a_1727_, 0);
lean_inc(v_val_1735_);
lean_dec_ref_known(v_a_1727_, 1);
v_toPure_1736_ = lean_ctor_get(v_toApplicative_1726_, 1);
lean_inc(v_toPure_1736_);
lean_dec_ref(v_toApplicative_1726_);
v___x_1737_ = lean_apply_2(v_toPure_1736_, lean_box(0), v_val_1735_);
return v___x_1737_;
}
else
{
lean_object* v___f_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_3048__overap_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; 
lean_dec_ref(v_toApplicative_1726_);
v___f_1728_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___closed__0));
v___x_1729_ = lean_apply_2(v_inst_1715_, lean_box(0), v___f_1728_);
lean_inc_ref(v___x_1718_);
lean_inc_ref(v___x_1717_);
v___x_1730_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadLift___aux__1___boxed), 10, 9);
lean_closure_set(v___x_1730_, 0, lean_box(0));
lean_closure_set(v___x_1730_, 1, lean_box(0));
lean_closure_set(v___x_1730_, 2, lean_box(0));
lean_closure_set(v___x_1730_, 3, lean_box(0));
lean_closure_set(v___x_1730_, 4, v_x_1716_);
lean_closure_set(v___x_1730_, 5, v___x_1717_);
lean_closure_set(v___x_1730_, 6, v___x_1718_);
lean_closure_set(v___x_1730_, 7, lean_box(0));
lean_closure_set(v___x_1730_, 8, v___x_1729_);
v___x_1731_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__13___boxed), 13, 12);
lean_closure_set(v___x_1731_, 0, lean_box(0));
lean_closure_set(v___x_1731_, 1, lean_box(0));
lean_closure_set(v___x_1731_, 2, lean_box(0));
lean_closure_set(v___x_1731_, 3, lean_box(0));
lean_closure_set(v___x_1731_, 4, v_x_1716_);
lean_closure_set(v___x_1731_, 5, v___x_1717_);
lean_closure_set(v___x_1731_, 6, v___x_1718_);
lean_closure_set(v___x_1731_, 7, v_inst_1719_);
lean_closure_set(v___x_1731_, 8, lean_box(0));
lean_closure_set(v___x_1731_, 9, lean_box(0));
lean_closure_set(v___x_1731_, 10, v___x_1730_);
lean_closure_set(v___x_1731_, 11, v___f_1720_);
v___x_3048__overap_1732_ = l_Lean_Meta_withIncRecDepth___redArg(v___x_1721_, v___x_1722_, v___x_1731_);
lean_inc(v_a_1723_);
v___x_1733_ = lean_apply_1(v___x_3048__overap_1732_, v_a_1723_);
v___x_1734_ = lean_apply_4(v_toBind_1724_, lean_box(0), lean_box(0), v___x_1733_, v___f_1725_);
return v___x_1734_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___boxed(lean_object* v_inst_1738_, lean_object* v_x_1739_, lean_object* v___x_1740_, lean_object* v___x_1741_, lean_object* v_inst_1742_, lean_object* v___f_1743_, lean_object* v___x_1744_, lean_object* v___x_1745_, lean_object* v_a_1746_, lean_object* v_toBind_1747_, lean_object* v___f_1748_, lean_object* v_toApplicative_1749_, lean_object* v_a_1750_){
_start:
{
lean_object* v_res_1751_; 
v_res_1751_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13(v_inst_1738_, v_x_1739_, v___x_1740_, v___x_1741_, v_inst_1742_, v___f_1743_, v___x_1744_, v___x_1745_, v_a_1746_, v_toBind_1747_, v___f_1748_, v_toApplicative_1749_, v_a_1750_);
lean_dec(v_a_1746_);
return v_res_1751_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1(lean_object* v___x_1752_, lean_object* v___x_1753_, lean_object* v_declName_1754_, lean_object* v_a_1755_, lean_object* v___f_1756_, uint8_t v_nondep_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_){
_start:
{
uint8_t v___x_1760_; lean_object* v___x_3067__overap_1761_; lean_object* v___x_1762_; 
v___x_1760_ = 0;
v___x_3067__overap_1761_ = l_Lean_Meta_withLetDecl___redArg(v___x_1752_, v___x_1753_, v_declName_1754_, v_a_1755_, v_a_1759_, v___f_1756_, v_nondep_1757_, v___x_1760_);
lean_inc(v_a_1758_);
v___x_1762_ = lean_apply_1(v___x_3067__overap_1761_, v_a_1758_);
return v___x_1762_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1___boxed(lean_object* v___x_1763_, lean_object* v___x_1764_, lean_object* v_declName_1765_, lean_object* v_a_1766_, lean_object* v___f_1767_, lean_object* v_nondep_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_){
_start:
{
uint8_t v_nondep_3250__boxed_1771_; lean_object* v_res_1772_; 
v_nondep_3250__boxed_1771_ = lean_unbox(v_nondep_1768_);
v_res_1772_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1(v___x_1763_, v___x_1764_, v_declName_1765_, v_a_1766_, v___f_1767_, v_nondep_3250__boxed_1771_, v_a_1769_, v_a_1770_);
lean_dec(v_a_1769_);
return v_res_1772_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4(lean_object* v_fvars_1773_, uint8_t v_usedLetOnly_1774_, lean_object* v_inst_1775_, lean_object* v_toBind_1776_, lean_object* v___f_1777_, lean_object* v_a_1778_){
_start:
{
uint8_t v___x_1779_; uint8_t v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; lean_object* v___x_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; 
v___x_1779_ = 0;
v___x_1780_ = 1;
v___x_1781_ = lean_box(v_usedLetOnly_1774_);
v___x_1782_ = lean_box(v___x_1779_);
v___x_1783_ = lean_box(v___x_1780_);
v___x_1784_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLetFVars___boxed), 10, 5);
lean_closure_set(v___x_1784_, 0, v_fvars_1773_);
lean_closure_set(v___x_1784_, 1, v_a_1778_);
lean_closure_set(v___x_1784_, 2, v___x_1781_);
lean_closure_set(v___x_1784_, 3, v___x_1782_);
lean_closure_set(v___x_1784_, 4, v___x_1783_);
v___x_1785_ = lean_apply_2(v_inst_1775_, lean_box(0), v___x_1784_);
v___x_1786_ = lean_apply_4(v_toBind_1776_, lean_box(0), lean_box(0), v___x_1785_, v___f_1777_);
return v___x_1786_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4___boxed(lean_object* v_fvars_1787_, lean_object* v_usedLetOnly_1788_, lean_object* v_inst_1789_, lean_object* v_toBind_1790_, lean_object* v___f_1791_, lean_object* v_a_1792_){
_start:
{
uint8_t v_usedLetOnly_boxed_1793_; lean_object* v_res_1794_; 
v_usedLetOnly_boxed_1793_ = lean_unbox(v_usedLetOnly_1788_);
v_res_1794_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4(v_fvars_1787_, v_usedLetOnly_boxed_1793_, v_inst_1789_, v_toBind_1790_, v___f_1791_, v_a_1792_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7(lean_object* v___f_1795_, lean_object* v___y_1796_, lean_object* v_a_1797_){
_start:
{
lean_object* v___x_1798_; 
lean_inc(v___y_1796_);
v___x_1798_ = lean_apply_2(v___f_1795_, v_a_1797_, v___y_1796_);
return v___x_1798_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7___boxed(lean_object* v___f_1799_, lean_object* v___y_1800_, lean_object* v_a_1801_){
_start:
{
lean_object* v_res_1802_; 
v_res_1802_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7(v___f_1799_, v___y_1800_, v_a_1801_);
lean_dec(v___y_1800_);
return v_res_1802_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1(lean_object* v_toApplicative_1803_, lean_object* v_acc_1804_, lean_object* v_next_1805_, lean_object* v_a_1806_){
_start:
{
lean_object* v_toPure_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; lean_object* v___x_1810_; 
v_toPure_1807_ = lean_ctor_get(v_toApplicative_1803_, 1);
lean_inc(v_toPure_1807_);
lean_dec_ref(v_toApplicative_1803_);
v___x_1808_ = lean_array_fset(v_acc_1804_, v_next_1805_, v_a_1806_);
v___x_1809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1809_, 0, v___x_1808_);
v___x_1810_ = lean_apply_2(v_toPure_1807_, lean_box(0), v___x_1809_);
return v___x_1810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1___boxed(lean_object* v_toApplicative_1811_, lean_object* v_acc_1812_, lean_object* v_next_1813_, lean_object* v_a_1814_){
_start:
{
lean_object* v_res_1815_; 
v_res_1815_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1(v_toApplicative_1811_, v_acc_1812_, v_next_1813_, v_a_1814_);
lean_dec(v_next_1813_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2(lean_object* v_toApplicative_1816_, lean_object* v_next_1817_, lean_object* v_G_1818_, lean_object* v___y_1819_, lean_object* v_a_1820_){
_start:
{
if (lean_ptr_tag(v_a_1820_) == 0)
{
lean_object* v_a_1821_; lean_object* v_toPure_1822_; lean_object* v___x_1823_; 
lean_dec(v_G_1818_);
v_a_1821_ = lean_ctor_get(v_a_1820_, 0);
lean_inc(v_a_1821_);
lean_dec_ref_known(v_a_1820_, 1);
v_toPure_1822_ = lean_ctor_get(v_toApplicative_1816_, 1);
lean_inc(v_toPure_1822_);
lean_dec_ref(v_toApplicative_1816_);
v___x_1823_ = lean_apply_2(v_toPure_1822_, lean_box(0), v_a_1821_);
return v___x_1823_;
}
else
{
lean_object* v_a_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___x_1827_; 
lean_dec_ref(v_toApplicative_1816_);
v_a_1824_ = lean_ctor_get(v_a_1820_, 0);
lean_inc(v_a_1824_);
lean_dec_ref_known(v_a_1820_, 1);
v___x_1825_ = lean_unsigned_to_nat(1u);
v___x_1826_ = lean_nat_add(v_next_1817_, v___x_1825_);
lean_inc(v___y_1819_);
v___x_1827_ = lean_apply_5(v_G_1818_, v___x_1826_, v_a_1824_, lean_box(0), lean_box(0), v___y_1819_);
return v___x_1827_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2___boxed(lean_object* v_toApplicative_1828_, lean_object* v_next_1829_, lean_object* v_G_1830_, lean_object* v___y_1831_, lean_object* v_a_1832_){
_start:
{
lean_object* v_res_1833_; 
v_res_1833_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2(v_toApplicative_1828_, v_next_1829_, v_G_1830_, v___y_1831_, v_a_1832_);
lean_dec(v___y_1831_);
lean_dec(v_next_1829_);
return v_res_1833_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3(lean_object* v_fvars_1834_, uint8_t v_usedLetOnly_1835_, lean_object* v_inst_1836_, lean_object* v_toBind_1837_, lean_object* v___f_1838_, lean_object* v_a_1839_){
_start:
{
uint8_t v___x_1840_; uint8_t v___x_1841_; uint8_t v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; 
v___x_1840_ = 0;
v___x_1841_ = 1;
v___x_1842_ = 1;
v___x_1843_ = lean_box(v___x_1840_);
v___x_1844_ = lean_box(v_usedLetOnly_1835_);
v___x_1845_ = lean_box(v___x_1840_);
v___x_1846_ = lean_box(v___x_1841_);
v___x_1847_ = lean_box(v___x_1842_);
v___x_1848_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_1848_, 0, v_fvars_1834_);
lean_closure_set(v___x_1848_, 1, v_a_1839_);
lean_closure_set(v___x_1848_, 2, v___x_1843_);
lean_closure_set(v___x_1848_, 3, v___x_1844_);
lean_closure_set(v___x_1848_, 4, v___x_1845_);
lean_closure_set(v___x_1848_, 5, v___x_1846_);
lean_closure_set(v___x_1848_, 6, v___x_1847_);
v___x_1849_ = lean_apply_2(v_inst_1836_, lean_box(0), v___x_1848_);
v___x_1850_ = lean_apply_4(v_toBind_1837_, lean_box(0), lean_box(0), v___x_1849_, v___f_1838_);
return v___x_1850_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3___boxed(lean_object* v_fvars_1851_, lean_object* v_usedLetOnly_1852_, lean_object* v_inst_1853_, lean_object* v_toBind_1854_, lean_object* v___f_1855_, lean_object* v_a_1856_){
_start:
{
uint8_t v_usedLetOnly_boxed_1857_; lean_object* v_res_1858_; 
v_usedLetOnly_boxed_1857_ = lean_unbox(v_usedLetOnly_1852_);
v_res_1858_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3(v_fvars_1851_, v_usedLetOnly_boxed_1857_, v_inst_1853_, v_toBind_1854_, v___f_1855_, v_a_1856_);
return v_res_1858_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1(lean_object* v___x_1859_, lean_object* v___x_1860_, lean_object* v_binderName_1861_, uint8_t v_binderInfo_1862_, lean_object* v___f_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_){
_start:
{
uint8_t v___x_1866_; lean_object* v___x_3125__overap_1867_; lean_object* v___x_1868_; 
v___x_1866_ = 0;
v___x_3125__overap_1867_ = l_Lean_Meta_withLocalDecl___redArg(v___x_1859_, v___x_1860_, v_binderName_1861_, v_binderInfo_1862_, v_a_1865_, v___f_1863_, v___x_1866_);
lean_inc(v_a_1864_);
v___x_1868_ = lean_apply_1(v___x_3125__overap_1867_, v_a_1864_);
return v___x_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1___boxed(lean_object* v___x_1869_, lean_object* v___x_1870_, lean_object* v_binderName_1871_, lean_object* v_binderInfo_1872_, lean_object* v___f_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_){
_start:
{
uint8_t v_binderInfo_3347__boxed_1876_; lean_object* v_res_1877_; 
v_binderInfo_3347__boxed_1876_ = lean_unbox(v_binderInfo_1872_);
v_res_1877_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1(v___x_1869_, v___x_1870_, v_binderName_1871_, v_binderInfo_3347__boxed_1876_, v___f_1873_, v_a_1874_, v_a_1875_);
lean_dec(v_a_1874_);
return v_res_1877_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3(lean_object* v_fvars_1878_, uint8_t v_usedLetOnly_1879_, lean_object* v_inst_1880_, lean_object* v_toBind_1881_, lean_object* v___f_1882_, lean_object* v_a_1883_){
_start:
{
uint8_t v___x_1884_; uint8_t v___x_1885_; uint8_t v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; 
v___x_1884_ = 0;
v___x_1885_ = 1;
v___x_1886_ = 1;
v___x_1887_ = lean_box(v___x_1884_);
v___x_1888_ = lean_box(v_usedLetOnly_1879_);
v___x_1889_ = lean_box(v___x_1885_);
v___x_1890_ = lean_box(v___x_1886_);
v___x_1891_ = lean_alloc_closure((void*)(l_Lean_Meta_mkForallFVars___boxed), 11, 6);
lean_closure_set(v___x_1891_, 0, v_fvars_1878_);
lean_closure_set(v___x_1891_, 1, v_a_1883_);
lean_closure_set(v___x_1891_, 2, v___x_1887_);
lean_closure_set(v___x_1891_, 3, v___x_1888_);
lean_closure_set(v___x_1891_, 4, v___x_1889_);
lean_closure_set(v___x_1891_, 5, v___x_1890_);
v___x_1892_ = lean_apply_2(v_inst_1880_, lean_box(0), v___x_1891_);
v___x_1893_ = lean_apply_4(v_toBind_1881_, lean_box(0), lean_box(0), v___x_1892_, v___f_1882_);
return v___x_1893_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3___boxed(lean_object* v_fvars_1894_, lean_object* v_usedLetOnly_1895_, lean_object* v_inst_1896_, lean_object* v_toBind_1897_, lean_object* v___f_1898_, lean_object* v_a_1899_){
_start:
{
uint8_t v_usedLetOnly_boxed_1900_; lean_object* v_res_1901_; 
v_usedLetOnly_boxed_1900_ = lean_unbox(v_usedLetOnly_1895_);
v_res_1901_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3(v_fvars_1894_, v_usedLetOnly_boxed_1900_, v_inst_1896_, v_toBind_1897_, v___f_1898_, v_a_1899_);
return v_res_1901_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5(lean_object* v_f_1902_, lean_object* v_inst_1903_, lean_object* v_inst_1904_, lean_object* v_inst_1905_, lean_object* v_pre_1906_, lean_object* v_post_1907_, uint8_t v_usedLetOnly_1908_, uint8_t v_skipConstInApp_1909_, uint8_t v_skipInstances_1910_, lean_object* v_x_1911_, lean_object* v_x_1912_, lean_object* v___y_1913_, lean_object* v_a_1914_){
_start:
{
lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1915_ = l_Lean_mkAppN(v_f_1902_, v_a_1914_);
v___x_1916_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_1903_, v_inst_1904_, v_inst_1905_, v_pre_1906_, v_post_1907_, v_usedLetOnly_1908_, v_skipConstInApp_1909_, v_skipInstances_1910_, v_x_1911_, v_x_1912_, v___x_1915_, v___y_1913_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5___boxed(lean_object* v_f_1917_, lean_object* v_inst_1918_, lean_object* v_inst_1919_, lean_object* v_inst_1920_, lean_object* v_pre_1921_, lean_object* v_post_1922_, lean_object* v_usedLetOnly_1923_, lean_object* v_skipConstInApp_1924_, lean_object* v_skipInstances_1925_, lean_object* v_x_1926_, lean_object* v_x_1927_, lean_object* v___y_1928_, lean_object* v_a_1929_){
_start:
{
uint8_t v_usedLetOnly_boxed_1930_; uint8_t v_skipConstInApp_boxed_1931_; uint8_t v_skipInstances_boxed_1932_; lean_object* v_res_1933_; 
v_usedLetOnly_boxed_1930_ = lean_unbox(v_usedLetOnly_1923_);
v_skipConstInApp_boxed_1931_ = lean_unbox(v_skipConstInApp_1924_);
v_skipInstances_boxed_1932_ = lean_unbox(v_skipInstances_1925_);
v_res_1933_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5(v_f_1917_, v_inst_1918_, v_inst_1919_, v_inst_1920_, v_pre_1921_, v_post_1922_, v_usedLetOnly_boxed_1930_, v_skipConstInApp_boxed_1931_, v_skipInstances_boxed_1932_, v_x_1926_, v_x_1927_, v___y_1928_, v_a_1929_);
lean_dec_ref(v_a_1929_);
lean_dec(v___y_1928_);
return v_res_1933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___boxed(lean_object* v_inst_1934_, lean_object* v_inst_1935_, lean_object* v_inst_1936_, lean_object* v_pre_1937_, lean_object* v_post_1938_, lean_object* v_usedLetOnly_1939_, lean_object* v_skipConstInApp_1940_, lean_object* v_skipInstances_1941_, lean_object* v_x_1942_, lean_object* v_x_1943_, lean_object* v_e_1944_, lean_object* v_a_1945_){
_start:
{
uint8_t v_usedLetOnly_boxed_1946_; uint8_t v_skipConstInApp_boxed_1947_; uint8_t v_skipInstances_boxed_1948_; lean_object* v_res_1949_; 
v_usedLetOnly_boxed_1946_ = lean_unbox(v_usedLetOnly_1939_);
v_skipConstInApp_boxed_1947_ = lean_unbox(v_skipConstInApp_1940_);
v_skipInstances_boxed_1948_ = lean_unbox(v_skipInstances_1941_);
v_res_1949_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_1934_, v_inst_1935_, v_inst_1936_, v_pre_1937_, v_post_1938_, v_usedLetOnly_boxed_1946_, v_skipConstInApp_boxed_1947_, v_skipInstances_boxed_1948_, v_x_1942_, v_x_1943_, v_e_1944_, v_a_1945_);
lean_dec(v_a_1945_);
return v_res_1949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4(lean_object* v___x_1950_, lean_object* v_toApplicative_1951_, lean_object* v_toBind_1952_, lean_object* v___f_1953_, lean_object* v_paramInfo_1954_, lean_object* v_inst_1955_, lean_object* v_inst_1956_, lean_object* v_inst_1957_, lean_object* v_pre_1958_, lean_object* v_post_1959_, uint8_t v_usedLetOnly_1960_, uint8_t v_skipConstInApp_1961_, uint8_t v_skipInstances_1962_, lean_object* v_x_1963_, lean_object* v_x_1964_, lean_object* v_next_1965_, lean_object* v_acc_1966_, lean_object* v_h_1967_, lean_object* v_G_1968_, lean_object* v___y_1969_){
_start:
{
uint8_t v___x_1970_; 
v___x_1970_ = lean_nat_dec_lt(v_next_1965_, v___x_1950_);
if (v___x_1970_ == 0)
{
lean_object* v_toPure_1971_; lean_object* v___x_1972_; 
lean_dec(v_G_1968_);
lean_dec(v_next_1965_);
lean_dec(v_x_1964_);
lean_dec(v_post_1959_);
lean_dec(v_pre_1958_);
lean_dec_ref(v_inst_1957_);
lean_dec(v_inst_1956_);
lean_dec_ref(v_inst_1955_);
lean_dec(v___f_1953_);
lean_dec(v_toBind_1952_);
v_toPure_1971_ = lean_ctor_get(v_toApplicative_1951_, 1);
lean_inc(v_toPure_1971_);
lean_dec_ref(v_toApplicative_1951_);
v___x_1972_ = lean_apply_2(v_toPure_1971_, lean_box(0), v_acc_1966_);
return v___x_1972_;
}
else
{
lean_object* v___f_1973_; lean_object* v___y_1975_; lean_object* v___x_1978_; lean_object* v___x_1979_; uint8_t v___x_1980_; 
lean_inc(v___y_1969_);
lean_inc(v_next_1965_);
lean_inc_ref(v_toApplicative_1951_);
v___f_1973_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_1973_, 0, v_toApplicative_1951_);
lean_closure_set(v___f_1973_, 1, v_next_1965_);
lean_closure_set(v___f_1973_, 2, v_G_1968_);
lean_closure_set(v___f_1973_, 3, v___y_1969_);
v___x_1978_ = lean_array_fget_borrowed(v_acc_1966_, v_next_1965_);
v___x_1979_ = lean_array_get_size(v_paramInfo_1954_);
v___x_1980_ = lean_nat_dec_lt(v_next_1965_, v___x_1979_);
if (v___x_1980_ == 0)
{
lean_object* v___f_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; 
lean_inc(v___x_1978_);
v___f_1981_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1981_, 0, v_toApplicative_1951_);
lean_closure_set(v___f_1981_, 1, v_acc_1966_);
lean_closure_set(v___f_1981_, 2, v_next_1965_);
v___x_1982_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_1955_, v_inst_1956_, v_inst_1957_, v_pre_1958_, v_post_1959_, v_usedLetOnly_1960_, v_skipConstInApp_1961_, v_skipInstances_1962_, v_x_1963_, v_x_1964_, v___x_1978_, v___y_1969_);
lean_inc(v_toBind_1952_);
v___x_1983_ = lean_apply_4(v_toBind_1952_, lean_box(0), lean_box(0), v___x_1982_, v___f_1981_);
v___y_1975_ = v___x_1983_;
goto v___jp_1974_;
}
else
{
lean_object* v___x_1984_; uint8_t v_isInstance_1985_; 
v___x_1984_ = lean_array_fget_borrowed(v_paramInfo_1954_, v_next_1965_);
v_isInstance_1985_ = lean_ctor_get_uint8(v___x_1984_, sizeof(void*)*1 + 4);
if (v_isInstance_1985_ == 0)
{
lean_object* v___f_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; 
lean_inc(v___x_1978_);
v___f_1986_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_1986_, 0, v_toApplicative_1951_);
lean_closure_set(v___f_1986_, 1, v_acc_1966_);
lean_closure_set(v___f_1986_, 2, v_next_1965_);
v___x_1987_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_1955_, v_inst_1956_, v_inst_1957_, v_pre_1958_, v_post_1959_, v_usedLetOnly_1960_, v_skipConstInApp_1961_, v_skipInstances_1962_, v_x_1963_, v_x_1964_, v___x_1978_, v___y_1969_);
lean_inc(v_toBind_1952_);
v___x_1988_ = lean_apply_4(v_toBind_1952_, lean_box(0), lean_box(0), v___x_1987_, v___f_1986_);
v___y_1975_ = v___x_1988_;
goto v___jp_1974_;
}
else
{
lean_object* v_toPure_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; 
lean_dec(v_next_1965_);
lean_dec(v_x_1964_);
lean_dec(v_post_1959_);
lean_dec(v_pre_1958_);
lean_dec_ref(v_inst_1957_);
lean_dec(v_inst_1956_);
lean_dec_ref(v_inst_1955_);
v_toPure_1989_ = lean_ctor_get(v_toApplicative_1951_, 1);
lean_inc(v_toPure_1989_);
lean_dec_ref(v_toApplicative_1951_);
v___x_1990_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1990_, 0, v_acc_1966_);
v___x_1991_ = lean_apply_2(v_toPure_1989_, lean_box(0), v___x_1990_);
v___y_1975_ = v___x_1991_;
goto v___jp_1974_;
}
}
v___jp_1974_:
{
lean_object* v___x_1976_; lean_object* v___x_1977_; 
lean_inc(v_toBind_1952_);
v___x_1976_ = lean_apply_4(v_toBind_1952_, lean_box(0), lean_box(0), v___y_1975_, v___f_1953_);
v___x_1977_ = lean_apply_4(v_toBind_1952_, lean_box(0), lean_box(0), v___x_1976_, v___f_1973_);
return v___x_1977_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4___boxed(lean_object** _args){
lean_object* v___x_1992_ = _args[0];
lean_object* v_toApplicative_1993_ = _args[1];
lean_object* v_toBind_1994_ = _args[2];
lean_object* v___f_1995_ = _args[3];
lean_object* v_paramInfo_1996_ = _args[4];
lean_object* v_inst_1997_ = _args[5];
lean_object* v_inst_1998_ = _args[6];
lean_object* v_inst_1999_ = _args[7];
lean_object* v_pre_2000_ = _args[8];
lean_object* v_post_2001_ = _args[9];
lean_object* v_usedLetOnly_2002_ = _args[10];
lean_object* v_skipConstInApp_2003_ = _args[11];
lean_object* v_skipInstances_2004_ = _args[12];
lean_object* v_x_2005_ = _args[13];
lean_object* v_x_2006_ = _args[14];
lean_object* v_next_2007_ = _args[15];
lean_object* v_acc_2008_ = _args[16];
lean_object* v_h_2009_ = _args[17];
lean_object* v_G_2010_ = _args[18];
lean_object* v___y_2011_ = _args[19];
_start:
{
uint8_t v_usedLetOnly_boxed_2012_; uint8_t v_skipConstInApp_boxed_2013_; uint8_t v_skipInstances_boxed_2014_; lean_object* v_res_2015_; 
v_usedLetOnly_boxed_2012_ = lean_unbox(v_usedLetOnly_2002_);
v_skipConstInApp_boxed_2013_ = lean_unbox(v_skipConstInApp_2003_);
v_skipInstances_boxed_2014_ = lean_unbox(v_skipInstances_2004_);
v_res_2015_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4(v___x_1992_, v_toApplicative_1993_, v_toBind_1994_, v___f_1995_, v_paramInfo_1996_, v_inst_1997_, v_inst_1998_, v_inst_1999_, v_pre_2000_, v_post_2001_, v_usedLetOnly_boxed_2012_, v_skipConstInApp_boxed_2013_, v_skipInstances_boxed_2014_, v_x_2005_, v_x_2006_, v_next_2007_, v_acc_2008_, v_h_2009_, v_G_2010_, v___y_2011_);
lean_dec(v___y_2011_);
lean_dec_ref(v_paramInfo_1996_);
lean_dec(v___x_1992_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3(lean_object* v___x_2016_, lean_object* v_toApplicative_2017_, lean_object* v_toBind_2018_, lean_object* v___f_2019_, lean_object* v_inst_2020_, lean_object* v_inst_2021_, lean_object* v_inst_2022_, lean_object* v_pre_2023_, lean_object* v_post_2024_, uint8_t v_usedLetOnly_2025_, uint8_t v_skipConstInApp_2026_, uint8_t v_skipInstances_2027_, lean_object* v_x_2028_, lean_object* v_x_2029_, lean_object* v_args_2030_, lean_object* v___y_2031_, lean_object* v___f_2032_, lean_object* v_a_2033_){
_start:
{
lean_object* v_paramInfo_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___f_2039_; lean_object* v___x_2885__overap_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; 
v_paramInfo_2034_ = lean_ctor_get(v_a_2033_, 0);
lean_inc_ref(v_paramInfo_2034_);
lean_dec_ref(v_a_2033_);
v___x_2035_ = lean_unsigned_to_nat(0u);
v___x_2036_ = lean_box(v_usedLetOnly_2025_);
v___x_2037_ = lean_box(v_skipConstInApp_2026_);
v___x_2038_ = lean_box(v_skipInstances_2027_);
lean_inc(v_toBind_2018_);
v___f_2039_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4___boxed), 20, 15);
lean_closure_set(v___f_2039_, 0, v___x_2016_);
lean_closure_set(v___f_2039_, 1, v_toApplicative_2017_);
lean_closure_set(v___f_2039_, 2, v_toBind_2018_);
lean_closure_set(v___f_2039_, 3, v___f_2019_);
lean_closure_set(v___f_2039_, 4, v_paramInfo_2034_);
lean_closure_set(v___f_2039_, 5, v_inst_2020_);
lean_closure_set(v___f_2039_, 6, v_inst_2021_);
lean_closure_set(v___f_2039_, 7, v_inst_2022_);
lean_closure_set(v___f_2039_, 8, v_pre_2023_);
lean_closure_set(v___f_2039_, 9, v_post_2024_);
lean_closure_set(v___f_2039_, 10, v___x_2036_);
lean_closure_set(v___f_2039_, 11, v___x_2037_);
lean_closure_set(v___f_2039_, 12, v___x_2038_);
lean_closure_set(v___f_2039_, 13, v_x_2028_);
lean_closure_set(v___f_2039_, 14, v_x_2029_);
v___x_2885__overap_2040_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2039_, v___x_2035_, v_args_2030_, lean_box(0));
lean_inc(v___y_2031_);
v___x_2041_ = lean_apply_1(v___x_2885__overap_2040_, v___y_2031_);
v___x_2042_ = lean_apply_4(v_toBind_2018_, lean_box(0), lean_box(0), v___x_2041_, v___f_2032_);
return v___x_2042_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_2043_ = _args[0];
lean_object* v_toApplicative_2044_ = _args[1];
lean_object* v_toBind_2045_ = _args[2];
lean_object* v___f_2046_ = _args[3];
lean_object* v_inst_2047_ = _args[4];
lean_object* v_inst_2048_ = _args[5];
lean_object* v_inst_2049_ = _args[6];
lean_object* v_pre_2050_ = _args[7];
lean_object* v_post_2051_ = _args[8];
lean_object* v_usedLetOnly_2052_ = _args[9];
lean_object* v_skipConstInApp_2053_ = _args[10];
lean_object* v_skipInstances_2054_ = _args[11];
lean_object* v_x_2055_ = _args[12];
lean_object* v_x_2056_ = _args[13];
lean_object* v_args_2057_ = _args[14];
lean_object* v___y_2058_ = _args[15];
lean_object* v___f_2059_ = _args[16];
lean_object* v_a_2060_ = _args[17];
_start:
{
uint8_t v_usedLetOnly_boxed_2061_; uint8_t v_skipConstInApp_boxed_2062_; uint8_t v_skipInstances_boxed_2063_; lean_object* v_res_2064_; 
v_usedLetOnly_boxed_2061_ = lean_unbox(v_usedLetOnly_2052_);
v_skipConstInApp_boxed_2062_ = lean_unbox(v_skipConstInApp_2053_);
v_skipInstances_boxed_2063_ = lean_unbox(v_skipInstances_2054_);
v_res_2064_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3(v___x_2043_, v_toApplicative_2044_, v_toBind_2045_, v___f_2046_, v_inst_2047_, v_inst_2048_, v_inst_2049_, v_pre_2050_, v_post_2051_, v_usedLetOnly_boxed_2061_, v_skipConstInApp_boxed_2062_, v_skipInstances_boxed_2063_, v_x_2055_, v_x_2056_, v_args_2057_, v___y_2058_, v___f_2059_, v_a_2060_);
lean_dec(v___y_2058_);
return v_res_2064_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6(uint8_t v_skipInstances_2065_, lean_object* v_inst_2066_, lean_object* v_inst_2067_, lean_object* v_inst_2068_, lean_object* v_pre_2069_, lean_object* v_post_2070_, uint8_t v_usedLetOnly_2071_, uint8_t v_skipConstInApp_2072_, lean_object* v_x_2073_, lean_object* v_x_2074_, lean_object* v_args_2075_, lean_object* v___x_2076_, lean_object* v_toBind_2077_, lean_object* v_toApplicative_2078_, lean_object* v___f_2079_, lean_object* v_f_2080_, lean_object* v___y_2081_){
_start:
{
if (v_skipInstances_2065_ == 0)
{
lean_object* v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2084_; lean_object* v___f_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; size_t v_sz_2090_; size_t v___x_2091_; lean_object* v___x_2898__overap_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
lean_dec(v___f_2079_);
lean_dec_ref(v_toApplicative_2078_);
v___x_2082_ = lean_box(v_usedLetOnly_2071_);
v___x_2083_ = lean_box(v_skipConstInApp_2072_);
v___x_2084_ = lean_box(v_skipInstances_2065_);
lean_inc_n(v___y_2081_, 2);
lean_inc(v_x_2074_);
lean_inc(v_post_2070_);
lean_inc(v_pre_2069_);
lean_inc_ref(v_inst_2068_);
lean_inc(v_inst_2067_);
lean_inc_ref(v_inst_2066_);
v___f_2085_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5___boxed), 13, 12);
lean_closure_set(v___f_2085_, 0, v_f_2080_);
lean_closure_set(v___f_2085_, 1, v_inst_2066_);
lean_closure_set(v___f_2085_, 2, v_inst_2067_);
lean_closure_set(v___f_2085_, 3, v_inst_2068_);
lean_closure_set(v___f_2085_, 4, v_pre_2069_);
lean_closure_set(v___f_2085_, 5, v_post_2070_);
lean_closure_set(v___f_2085_, 6, v___x_2082_);
lean_closure_set(v___f_2085_, 7, v___x_2083_);
lean_closure_set(v___f_2085_, 8, v___x_2084_);
lean_closure_set(v___f_2085_, 9, v_x_2073_);
lean_closure_set(v___f_2085_, 10, v_x_2074_);
lean_closure_set(v___f_2085_, 11, v___y_2081_);
v___x_2086_ = lean_box(v_usedLetOnly_2071_);
v___x_2087_ = lean_box(v_skipConstInApp_2072_);
v___x_2088_ = lean_box(v_skipInstances_2065_);
v___x_2089_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___boxed), 12, 10);
lean_closure_set(v___x_2089_, 0, v_inst_2066_);
lean_closure_set(v___x_2089_, 1, v_inst_2067_);
lean_closure_set(v___x_2089_, 2, v_inst_2068_);
lean_closure_set(v___x_2089_, 3, v_pre_2069_);
lean_closure_set(v___x_2089_, 4, v_post_2070_);
lean_closure_set(v___x_2089_, 5, v___x_2086_);
lean_closure_set(v___x_2089_, 6, v___x_2087_);
lean_closure_set(v___x_2089_, 7, v___x_2088_);
lean_closure_set(v___x_2089_, 8, v_x_2073_);
lean_closure_set(v___x_2089_, 9, v_x_2074_);
v_sz_2090_ = lean_array_size(v_args_2075_);
v___x_2091_ = ((size_t)0ULL);
v___x_2898__overap_2092_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2076_, v___x_2089_, v_sz_2090_, v___x_2091_, v_args_2075_);
v___x_2093_ = lean_apply_1(v___x_2898__overap_2092_, v___y_2081_);
v___x_2094_ = lean_apply_4(v_toBind_2077_, lean_box(0), lean_box(0), v___x_2093_, v___f_2085_);
return v___x_2094_;
}
else
{
lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___f_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___f_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
lean_dec_ref(v___x_2076_);
v___x_2095_ = lean_box(v_usedLetOnly_2071_);
v___x_2096_ = lean_box(v_skipConstInApp_2072_);
v___x_2097_ = lean_box(v_skipInstances_2065_);
lean_inc_n(v___y_2081_, 2);
lean_inc(v_x_2074_);
lean_inc(v_post_2070_);
lean_inc(v_pre_2069_);
lean_inc_ref(v_inst_2068_);
lean_inc_n(v_inst_2067_, 2);
lean_inc_ref(v_inst_2066_);
lean_inc_ref(v_f_2080_);
v___f_2098_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5___boxed), 13, 12);
lean_closure_set(v___f_2098_, 0, v_f_2080_);
lean_closure_set(v___f_2098_, 1, v_inst_2066_);
lean_closure_set(v___f_2098_, 2, v_inst_2067_);
lean_closure_set(v___f_2098_, 3, v_inst_2068_);
lean_closure_set(v___f_2098_, 4, v_pre_2069_);
lean_closure_set(v___f_2098_, 5, v_post_2070_);
lean_closure_set(v___f_2098_, 6, v___x_2095_);
lean_closure_set(v___f_2098_, 7, v___x_2096_);
lean_closure_set(v___f_2098_, 8, v___x_2097_);
lean_closure_set(v___f_2098_, 9, v_x_2073_);
lean_closure_set(v___f_2098_, 10, v_x_2074_);
lean_closure_set(v___f_2098_, 11, v___y_2081_);
v___x_2099_ = lean_array_get_size(v_args_2075_);
v___x_2100_ = lean_box(v_usedLetOnly_2071_);
v___x_2101_ = lean_box(v_skipConstInApp_2072_);
v___x_2102_ = lean_box(v_skipInstances_2065_);
lean_inc(v_toBind_2077_);
v___f_2103_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_2103_, 0, v___x_2099_);
lean_closure_set(v___f_2103_, 1, v_toApplicative_2078_);
lean_closure_set(v___f_2103_, 2, v_toBind_2077_);
lean_closure_set(v___f_2103_, 3, v___f_2079_);
lean_closure_set(v___f_2103_, 4, v_inst_2066_);
lean_closure_set(v___f_2103_, 5, v_inst_2067_);
lean_closure_set(v___f_2103_, 6, v_inst_2068_);
lean_closure_set(v___f_2103_, 7, v_pre_2069_);
lean_closure_set(v___f_2103_, 8, v_post_2070_);
lean_closure_set(v___f_2103_, 9, v___x_2100_);
lean_closure_set(v___f_2103_, 10, v___x_2101_);
lean_closure_set(v___f_2103_, 11, v___x_2102_);
lean_closure_set(v___f_2103_, 12, v_x_2073_);
lean_closure_set(v___f_2103_, 13, v_x_2074_);
lean_closure_set(v___f_2103_, 14, v_args_2075_);
lean_closure_set(v___f_2103_, 15, v___y_2081_);
lean_closure_set(v___f_2103_, 16, v___f_2098_);
v___x_2104_ = lean_alloc_closure((void*)(l_Lean_Meta_getFunInfoNArgs___boxed), 7, 2);
lean_closure_set(v___x_2104_, 0, v_f_2080_);
lean_closure_set(v___x_2104_, 1, v___x_2099_);
v___x_2105_ = lean_apply_2(v_inst_2067_, lean_box(0), v___x_2104_);
v___x_2106_ = lean_apply_4(v_toBind_2077_, lean_box(0), lean_box(0), v___x_2105_, v___f_2103_);
return v___x_2106_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_skipInstances_2107_ = _args[0];
lean_object* v_inst_2108_ = _args[1];
lean_object* v_inst_2109_ = _args[2];
lean_object* v_inst_2110_ = _args[3];
lean_object* v_pre_2111_ = _args[4];
lean_object* v_post_2112_ = _args[5];
lean_object* v_usedLetOnly_2113_ = _args[6];
lean_object* v_skipConstInApp_2114_ = _args[7];
lean_object* v_x_2115_ = _args[8];
lean_object* v_x_2116_ = _args[9];
lean_object* v_args_2117_ = _args[10];
lean_object* v___x_2118_ = _args[11];
lean_object* v_toBind_2119_ = _args[12];
lean_object* v_toApplicative_2120_ = _args[13];
lean_object* v___f_2121_ = _args[14];
lean_object* v_f_2122_ = _args[15];
lean_object* v___y_2123_ = _args[16];
_start:
{
uint8_t v_skipInstances_boxed_2124_; uint8_t v_usedLetOnly_boxed_2125_; uint8_t v_skipConstInApp_boxed_2126_; lean_object* v_res_2127_; 
v_skipInstances_boxed_2124_ = lean_unbox(v_skipInstances_2107_);
v_usedLetOnly_boxed_2125_ = lean_unbox(v_usedLetOnly_2113_);
v_skipConstInApp_boxed_2126_ = lean_unbox(v_skipConstInApp_2114_);
v_res_2127_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6(v_skipInstances_boxed_2124_, v_inst_2108_, v_inst_2109_, v_inst_2110_, v_pre_2111_, v_post_2112_, v_usedLetOnly_boxed_2125_, v_skipConstInApp_boxed_2126_, v_x_2115_, v_x_2116_, v_args_2117_, v___x_2118_, v_toBind_2119_, v_toApplicative_2120_, v___f_2121_, v_f_2122_, v___y_2123_);
lean_dec(v___y_2123_);
return v_res_2127_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0(lean_object* v_fvars_2128_, lean_object* v_inst_2129_, lean_object* v_inst_2130_, lean_object* v_inst_2131_, lean_object* v_pre_2132_, lean_object* v_post_2133_, uint8_t v_usedLetOnly_2134_, uint8_t v_skipConstInApp_2135_, uint8_t v_skipInstances_2136_, lean_object* v_x_2137_, lean_object* v_x_2138_, lean_object* v_body_2139_, lean_object* v_x_2140_, lean_object* v___y_2141_){
_start:
{
lean_object* v___x_2142_; lean_object* v___x_2143_; 
v___x_2142_ = lean_array_push(v_fvars_2128_, v_x_2140_);
v___x_2143_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_2129_, v_inst_2130_, v_inst_2131_, v_pre_2132_, v_post_2133_, v_usedLetOnly_2134_, v_skipConstInApp_2135_, v_skipInstances_2136_, v_x_2137_, v_x_2138_, v___x_2142_, v_body_2139_, v___y_2141_);
return v___x_2143_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0___boxed(lean_object* v_fvars_2144_, lean_object* v_inst_2145_, lean_object* v_inst_2146_, lean_object* v_inst_2147_, lean_object* v_pre_2148_, lean_object* v_post_2149_, lean_object* v_usedLetOnly_2150_, lean_object* v_skipConstInApp_2151_, lean_object* v_skipInstances_2152_, lean_object* v_x_2153_, lean_object* v_x_2154_, lean_object* v_body_2155_, lean_object* v_x_2156_, lean_object* v___y_2157_){
_start:
{
uint8_t v_usedLetOnly_boxed_2158_; uint8_t v_skipConstInApp_boxed_2159_; uint8_t v_skipInstances_boxed_2160_; lean_object* v_res_2161_; 
v_usedLetOnly_boxed_2158_ = lean_unbox(v_usedLetOnly_2150_);
v_skipConstInApp_boxed_2159_ = lean_unbox(v_skipConstInApp_2151_);
v_skipInstances_boxed_2160_ = lean_unbox(v_skipInstances_2152_);
v_res_2161_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0(v_fvars_2144_, v_inst_2145_, v_inst_2146_, v_inst_2147_, v_pre_2148_, v_post_2149_, v_usedLetOnly_boxed_2158_, v_skipConstInApp_boxed_2159_, v_skipInstances_boxed_2160_, v_x_2153_, v_x_2154_, v_body_2155_, v_x_2156_, v___y_2157_);
lean_dec(v___y_2157_);
return v_res_2161_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed(lean_object* v_inst_2162_, lean_object* v_inst_2163_, lean_object* v_inst_2164_, lean_object* v_pre_2165_, lean_object* v_post_2166_, lean_object* v_usedLetOnly_2167_, lean_object* v_skipConstInApp_2168_, lean_object* v_skipInstances_2169_, lean_object* v_x_2170_, lean_object* v_x_2171_, lean_object* v_a_2172_, lean_object* v_a_2173_){
_start:
{
uint8_t v_usedLetOnly_boxed_2174_; uint8_t v_skipConstInApp_boxed_2175_; uint8_t v_skipInstances_boxed_2176_; lean_object* v_res_2177_; 
v_usedLetOnly_boxed_2174_ = lean_unbox(v_usedLetOnly_2167_);
v_skipConstInApp_boxed_2175_ = lean_unbox(v_skipConstInApp_2168_);
v_skipInstances_boxed_2176_ = lean_unbox(v_skipInstances_2169_);
v_res_2177_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3(v_inst_2162_, v_inst_2163_, v_inst_2164_, v_pre_2165_, v_post_2166_, v_usedLetOnly_boxed_2174_, v_skipConstInApp_boxed_2175_, v_skipInstances_boxed_2176_, v_x_2170_, v_x_2171_, v_a_2172_, v_a_2173_);
lean_dec(v_a_2172_);
return v_res_2177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(lean_object* v_inst_2178_, lean_object* v_inst_2179_, lean_object* v_inst_2180_, lean_object* v_pre_2181_, lean_object* v_post_2182_, uint8_t v_usedLetOnly_2183_, uint8_t v_skipConstInApp_2184_, uint8_t v_skipInstances_2185_, lean_object* v_x_2186_, lean_object* v_x_2187_, lean_object* v_fvars_2188_, lean_object* v_e_2189_, lean_object* v_a_2190_){
_start:
{
lean_object* v___x_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___f_2195_; lean_object* v___f_2196_; lean_object* v___x_2197_; 
v___x_2191_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2192_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref(v_inst_2178_);
v___x_2193_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2186_, v___x_2191_, v___x_2192_, v_inst_2178_);
v___x_2194_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2186_, v___x_2191_, v___x_2192_);
lean_inc_ref_n(v_inst_2180_, 2);
lean_inc_ref(v___x_2194_);
v___f_2195_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2195_, 0, v___x_2194_);
lean_closure_set(v___f_2195_, 1, v_inst_2180_);
v___f_2196_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2196_, 0, v___x_2194_);
lean_closure_set(v___f_2196_, 1, v_inst_2180_);
v___x_2197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2197_, 0, v___f_2195_);
lean_ctor_set(v___x_2197_, 1, v___f_2196_);
if (lean_ptr_tag(v_e_2189_) == 7)
{
lean_object* v_binderName_2198_; lean_object* v_binderType_2199_; lean_object* v_body_2200_; uint8_t v_binderInfo_2201_; lean_object* v_toBind_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; lean_object* v___f_2206_; lean_object* v___x_2207_; lean_object* v___f_2208_; lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
v_binderName_2198_ = lean_ctor_get(v_e_2189_, 0);
lean_inc(v_binderName_2198_);
v_binderType_2199_ = lean_ctor_get(v_e_2189_, 1);
lean_inc_ref(v_binderType_2199_);
v_body_2200_ = lean_ctor_get(v_e_2189_, 2);
lean_inc_ref(v_body_2200_);
v_binderInfo_2201_ = lean_ctor_get_uint8(v_e_2189_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2189_, 3);
v_toBind_2202_ = lean_ctor_get(v_inst_2178_, 1);
lean_inc(v_toBind_2202_);
v___x_2203_ = lean_box(v_usedLetOnly_2183_);
v___x_2204_ = lean_box(v_skipConstInApp_2184_);
v___x_2205_ = lean_box(v_skipInstances_2185_);
lean_inc(v_x_2187_);
lean_inc(v_post_2182_);
lean_inc(v_pre_2181_);
lean_inc_ref(v_inst_2180_);
lean_inc(v_inst_2179_);
lean_inc_ref(v_inst_2178_);
lean_inc_ref(v_fvars_2188_);
v___f_2206_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0___boxed), 14, 12);
lean_closure_set(v___f_2206_, 0, v_fvars_2188_);
lean_closure_set(v___f_2206_, 1, v_inst_2178_);
lean_closure_set(v___f_2206_, 2, v_inst_2179_);
lean_closure_set(v___f_2206_, 3, v_inst_2180_);
lean_closure_set(v___f_2206_, 4, v_pre_2181_);
lean_closure_set(v___f_2206_, 5, v_post_2182_);
lean_closure_set(v___f_2206_, 6, v___x_2203_);
lean_closure_set(v___f_2206_, 7, v___x_2204_);
lean_closure_set(v___f_2206_, 8, v___x_2205_);
lean_closure_set(v___f_2206_, 9, v_x_2186_);
lean_closure_set(v___f_2206_, 10, v_x_2187_);
lean_closure_set(v___f_2206_, 11, v_body_2200_);
v___x_2207_ = lean_box(v_binderInfo_2201_);
lean_inc(v_a_2190_);
v___f_2208_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_2208_, 0, v___x_2197_);
lean_closure_set(v___f_2208_, 1, v___x_2193_);
lean_closure_set(v___f_2208_, 2, v_binderName_2198_);
lean_closure_set(v___f_2208_, 3, v___x_2207_);
lean_closure_set(v___f_2208_, 4, v___f_2206_);
lean_closure_set(v___f_2208_, 5, v_a_2190_);
v___x_2209_ = lean_expr_instantiate_rev(v_binderType_2199_, v_fvars_2188_);
lean_dec_ref(v_fvars_2188_);
lean_dec_ref(v_binderType_2199_);
v___x_2210_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2178_, v_inst_2179_, v_inst_2180_, v_pre_2181_, v_post_2182_, v_usedLetOnly_2183_, v_skipConstInApp_2184_, v_skipInstances_2185_, v_x_2186_, v_x_2187_, v___x_2209_, v_a_2190_);
v___x_2211_ = lean_apply_4(v_toBind_2202_, lean_box(0), lean_box(0), v___x_2210_, v___f_2208_);
return v___x_2211_;
}
else
{
lean_object* v_toBind_2212_; lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; lean_object* v___f_2216_; lean_object* v___x_2217_; lean_object* v___f_2218_; lean_object* v___x_2219_; lean_object* v___x_2220_; lean_object* v___x_2221_; 
lean_dec_ref_known(v___x_2197_, 2);
lean_dec_ref(v___x_2193_);
v_toBind_2212_ = lean_ctor_get(v_inst_2178_, 1);
lean_inc_n(v_toBind_2212_, 2);
v___x_2213_ = lean_box(v_usedLetOnly_2183_);
v___x_2214_ = lean_box(v_skipConstInApp_2184_);
v___x_2215_ = lean_box(v_skipInstances_2185_);
lean_inc(v_a_2190_);
lean_inc(v_x_2187_);
lean_inc(v_post_2182_);
lean_inc(v_pre_2181_);
lean_inc_ref(v_inst_2180_);
lean_inc_n(v_inst_2179_, 2);
lean_inc_ref(v_inst_2178_);
v___f_2216_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed), 12, 11);
lean_closure_set(v___f_2216_, 0, v_inst_2178_);
lean_closure_set(v___f_2216_, 1, v_inst_2179_);
lean_closure_set(v___f_2216_, 2, v_inst_2180_);
lean_closure_set(v___f_2216_, 3, v_pre_2181_);
lean_closure_set(v___f_2216_, 4, v_post_2182_);
lean_closure_set(v___f_2216_, 5, v___x_2213_);
lean_closure_set(v___f_2216_, 6, v___x_2214_);
lean_closure_set(v___f_2216_, 7, v___x_2215_);
lean_closure_set(v___f_2216_, 8, v_x_2186_);
lean_closure_set(v___f_2216_, 9, v_x_2187_);
lean_closure_set(v___f_2216_, 10, v_a_2190_);
v___x_2217_ = lean_box(v_usedLetOnly_2183_);
lean_inc_ref(v_fvars_2188_);
v___f_2218_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_2218_, 0, v_fvars_2188_);
lean_closure_set(v___f_2218_, 1, v___x_2217_);
lean_closure_set(v___f_2218_, 2, v_inst_2179_);
lean_closure_set(v___f_2218_, 3, v_toBind_2212_);
lean_closure_set(v___f_2218_, 4, v___f_2216_);
v___x_2219_ = lean_expr_instantiate_rev(v_e_2189_, v_fvars_2188_);
lean_dec_ref(v_fvars_2188_);
lean_dec_ref(v_e_2189_);
v___x_2220_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2178_, v_inst_2179_, v_inst_2180_, v_pre_2181_, v_post_2182_, v_usedLetOnly_2183_, v_skipConstInApp_2184_, v_skipInstances_2185_, v_x_2186_, v_x_2187_, v___x_2219_, v_a_2190_);
v___x_2221_ = lean_apply_4(v_toBind_2212_, lean_box(0), lean_box(0), v___x_2220_, v___f_2218_);
return v___x_2221_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0(lean_object* v_fvars_2222_, lean_object* v_inst_2223_, lean_object* v_inst_2224_, lean_object* v_inst_2225_, lean_object* v_pre_2226_, lean_object* v_post_2227_, uint8_t v_usedLetOnly_2228_, uint8_t v_skipConstInApp_2229_, uint8_t v_skipInstances_2230_, lean_object* v_x_2231_, lean_object* v_x_2232_, lean_object* v_body_2233_, lean_object* v_x_2234_, lean_object* v___y_2235_){
_start:
{
lean_object* v___x_2236_; lean_object* v___x_2237_; 
v___x_2236_ = lean_array_push(v_fvars_2222_, v_x_2234_);
v___x_2237_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2223_, v_inst_2224_, v_inst_2225_, v_pre_2226_, v_post_2227_, v_usedLetOnly_2228_, v_skipConstInApp_2229_, v_skipInstances_2230_, v_x_2231_, v_x_2232_, v___x_2236_, v_body_2233_, v___y_2235_);
return v___x_2237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0___boxed(lean_object* v_fvars_2238_, lean_object* v_inst_2239_, lean_object* v_inst_2240_, lean_object* v_inst_2241_, lean_object* v_pre_2242_, lean_object* v_post_2243_, lean_object* v_usedLetOnly_2244_, lean_object* v_skipConstInApp_2245_, lean_object* v_skipInstances_2246_, lean_object* v_x_2247_, lean_object* v_x_2248_, lean_object* v_body_2249_, lean_object* v_x_2250_, lean_object* v___y_2251_){
_start:
{
uint8_t v_usedLetOnly_boxed_2252_; uint8_t v_skipConstInApp_boxed_2253_; uint8_t v_skipInstances_boxed_2254_; lean_object* v_res_2255_; 
v_usedLetOnly_boxed_2252_ = lean_unbox(v_usedLetOnly_2244_);
v_skipConstInApp_boxed_2253_ = lean_unbox(v_skipConstInApp_2245_);
v_skipInstances_boxed_2254_ = lean_unbox(v_skipInstances_2246_);
v_res_2255_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0(v_fvars_2238_, v_inst_2239_, v_inst_2240_, v_inst_2241_, v_pre_2242_, v_post_2243_, v_usedLetOnly_boxed_2252_, v_skipConstInApp_boxed_2253_, v_skipInstances_boxed_2254_, v_x_2247_, v_x_2248_, v_body_2249_, v_x_2250_, v___y_2251_);
lean_dec(v___y_2251_);
return v_res_2255_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(lean_object* v_inst_2256_, lean_object* v_inst_2257_, lean_object* v_inst_2258_, lean_object* v_pre_2259_, lean_object* v_post_2260_, uint8_t v_usedLetOnly_2261_, uint8_t v_skipConstInApp_2262_, uint8_t v_skipInstances_2263_, lean_object* v_x_2264_, lean_object* v_x_2265_, lean_object* v_fvars_2266_, lean_object* v_e_2267_, lean_object* v_a_2268_){
_start:
{
lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___f_2273_; lean_object* v___f_2274_; lean_object* v___x_2275_; 
v___x_2269_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2270_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref(v_inst_2256_);
v___x_2271_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2264_, v___x_2269_, v___x_2270_, v_inst_2256_);
v___x_2272_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2264_, v___x_2269_, v___x_2270_);
lean_inc_ref_n(v_inst_2258_, 2);
lean_inc_ref(v___x_2272_);
v___f_2273_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2273_, 0, v___x_2272_);
lean_closure_set(v___f_2273_, 1, v_inst_2258_);
v___f_2274_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2274_, 0, v___x_2272_);
lean_closure_set(v___f_2274_, 1, v_inst_2258_);
v___x_2275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2275_, 0, v___f_2273_);
lean_ctor_set(v___x_2275_, 1, v___f_2274_);
if (lean_ptr_tag(v_e_2267_) == 6)
{
lean_object* v_binderName_2276_; lean_object* v_binderType_2277_; lean_object* v_body_2278_; uint8_t v_binderInfo_2279_; lean_object* v_toBind_2280_; lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2283_; lean_object* v___f_2284_; lean_object* v___x_2285_; lean_object* v___f_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v___x_2289_; 
v_binderName_2276_ = lean_ctor_get(v_e_2267_, 0);
lean_inc(v_binderName_2276_);
v_binderType_2277_ = lean_ctor_get(v_e_2267_, 1);
lean_inc_ref(v_binderType_2277_);
v_body_2278_ = lean_ctor_get(v_e_2267_, 2);
lean_inc_ref(v_body_2278_);
v_binderInfo_2279_ = lean_ctor_get_uint8(v_e_2267_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2267_, 3);
v_toBind_2280_ = lean_ctor_get(v_inst_2256_, 1);
lean_inc(v_toBind_2280_);
v___x_2281_ = lean_box(v_usedLetOnly_2261_);
v___x_2282_ = lean_box(v_skipConstInApp_2262_);
v___x_2283_ = lean_box(v_skipInstances_2263_);
lean_inc(v_x_2265_);
lean_inc(v_post_2260_);
lean_inc(v_pre_2259_);
lean_inc_ref(v_inst_2258_);
lean_inc(v_inst_2257_);
lean_inc_ref(v_inst_2256_);
lean_inc_ref(v_fvars_2266_);
v___f_2284_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0___boxed), 14, 12);
lean_closure_set(v___f_2284_, 0, v_fvars_2266_);
lean_closure_set(v___f_2284_, 1, v_inst_2256_);
lean_closure_set(v___f_2284_, 2, v_inst_2257_);
lean_closure_set(v___f_2284_, 3, v_inst_2258_);
lean_closure_set(v___f_2284_, 4, v_pre_2259_);
lean_closure_set(v___f_2284_, 5, v_post_2260_);
lean_closure_set(v___f_2284_, 6, v___x_2281_);
lean_closure_set(v___f_2284_, 7, v___x_2282_);
lean_closure_set(v___f_2284_, 8, v___x_2283_);
lean_closure_set(v___f_2284_, 9, v_x_2264_);
lean_closure_set(v___f_2284_, 10, v_x_2265_);
lean_closure_set(v___f_2284_, 11, v_body_2278_);
v___x_2285_ = lean_box(v_binderInfo_2279_);
lean_inc(v_a_2268_);
v___f_2286_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_2286_, 0, v___x_2275_);
lean_closure_set(v___f_2286_, 1, v___x_2271_);
lean_closure_set(v___f_2286_, 2, v_binderName_2276_);
lean_closure_set(v___f_2286_, 3, v___x_2285_);
lean_closure_set(v___f_2286_, 4, v___f_2284_);
lean_closure_set(v___f_2286_, 5, v_a_2268_);
v___x_2287_ = lean_expr_instantiate_rev(v_binderType_2277_, v_fvars_2266_);
lean_dec_ref(v_fvars_2266_);
lean_dec_ref(v_binderType_2277_);
v___x_2288_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2256_, v_inst_2257_, v_inst_2258_, v_pre_2259_, v_post_2260_, v_usedLetOnly_2261_, v_skipConstInApp_2262_, v_skipInstances_2263_, v_x_2264_, v_x_2265_, v___x_2287_, v_a_2268_);
v___x_2289_ = lean_apply_4(v_toBind_2280_, lean_box(0), lean_box(0), v___x_2288_, v___f_2286_);
return v___x_2289_;
}
else
{
lean_object* v_toBind_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___f_2294_; lean_object* v___x_2295_; lean_object* v___f_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; 
lean_dec_ref_known(v___x_2275_, 2);
lean_dec_ref(v___x_2271_);
v_toBind_2290_ = lean_ctor_get(v_inst_2256_, 1);
lean_inc_n(v_toBind_2290_, 2);
v___x_2291_ = lean_box(v_usedLetOnly_2261_);
v___x_2292_ = lean_box(v_skipConstInApp_2262_);
v___x_2293_ = lean_box(v_skipInstances_2263_);
lean_inc(v_a_2268_);
lean_inc(v_x_2265_);
lean_inc(v_post_2260_);
lean_inc(v_pre_2259_);
lean_inc_ref(v_inst_2258_);
lean_inc_n(v_inst_2257_, 2);
lean_inc_ref(v_inst_2256_);
v___f_2294_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed), 12, 11);
lean_closure_set(v___f_2294_, 0, v_inst_2256_);
lean_closure_set(v___f_2294_, 1, v_inst_2257_);
lean_closure_set(v___f_2294_, 2, v_inst_2258_);
lean_closure_set(v___f_2294_, 3, v_pre_2259_);
lean_closure_set(v___f_2294_, 4, v_post_2260_);
lean_closure_set(v___f_2294_, 5, v___x_2291_);
lean_closure_set(v___f_2294_, 6, v___x_2292_);
lean_closure_set(v___f_2294_, 7, v___x_2293_);
lean_closure_set(v___f_2294_, 8, v_x_2264_);
lean_closure_set(v___f_2294_, 9, v_x_2265_);
lean_closure_set(v___f_2294_, 10, v_a_2268_);
v___x_2295_ = lean_box(v_usedLetOnly_2261_);
lean_inc_ref(v_fvars_2266_);
v___f_2296_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_2296_, 0, v_fvars_2266_);
lean_closure_set(v___f_2296_, 1, v___x_2295_);
lean_closure_set(v___f_2296_, 2, v_inst_2257_);
lean_closure_set(v___f_2296_, 3, v_toBind_2290_);
lean_closure_set(v___f_2296_, 4, v___f_2294_);
v___x_2297_ = lean_expr_instantiate_rev(v_e_2267_, v_fvars_2266_);
lean_dec_ref(v_fvars_2266_);
lean_dec_ref(v_e_2267_);
v___x_2298_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2256_, v_inst_2257_, v_inst_2258_, v_pre_2259_, v_post_2260_, v_usedLetOnly_2261_, v_skipConstInApp_2262_, v_skipInstances_2263_, v_x_2264_, v_x_2265_, v___x_2297_, v_a_2268_);
v___x_2299_ = lean_apply_4(v_toBind_2290_, lean_box(0), lean_box(0), v___x_2298_, v___f_2296_);
return v___x_2299_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0(lean_object* v_fvars_2300_, lean_object* v_inst_2301_, lean_object* v_inst_2302_, lean_object* v_inst_2303_, lean_object* v_pre_2304_, lean_object* v_post_2305_, uint8_t v_usedLetOnly_2306_, uint8_t v_skipConstInApp_2307_, uint8_t v_skipInstances_2308_, lean_object* v_x_2309_, lean_object* v_x_2310_, lean_object* v_body_2311_, lean_object* v_x_2312_, lean_object* v___y_2313_){
_start:
{
lean_object* v___x_2314_; lean_object* v___x_2315_; 
v___x_2314_ = lean_array_push(v_fvars_2300_, v_x_2312_);
v___x_2315_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2301_, v_inst_2302_, v_inst_2303_, v_pre_2304_, v_post_2305_, v_usedLetOnly_2306_, v_skipConstInApp_2307_, v_skipInstances_2308_, v_x_2309_, v_x_2310_, v___x_2314_, v_body_2311_, v___y_2313_);
return v___x_2315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0___boxed(lean_object* v_fvars_2316_, lean_object* v_inst_2317_, lean_object* v_inst_2318_, lean_object* v_inst_2319_, lean_object* v_pre_2320_, lean_object* v_post_2321_, lean_object* v_usedLetOnly_2322_, lean_object* v_skipConstInApp_2323_, lean_object* v_skipInstances_2324_, lean_object* v_x_2325_, lean_object* v_x_2326_, lean_object* v_body_2327_, lean_object* v_x_2328_, lean_object* v___y_2329_){
_start:
{
uint8_t v_usedLetOnly_boxed_2330_; uint8_t v_skipConstInApp_boxed_2331_; uint8_t v_skipInstances_boxed_2332_; lean_object* v_res_2333_; 
v_usedLetOnly_boxed_2330_ = lean_unbox(v_usedLetOnly_2322_);
v_skipConstInApp_boxed_2331_ = lean_unbox(v_skipConstInApp_2323_);
v_skipInstances_boxed_2332_ = lean_unbox(v_skipInstances_2324_);
v_res_2333_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0(v_fvars_2316_, v_inst_2317_, v_inst_2318_, v_inst_2319_, v_pre_2320_, v_post_2321_, v_usedLetOnly_boxed_2330_, v_skipConstInApp_boxed_2331_, v_skipInstances_boxed_2332_, v_x_2325_, v_x_2326_, v_body_2327_, v_x_2328_, v___y_2329_);
lean_dec(v___y_2329_);
return v_res_2333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2(lean_object* v___x_2334_, lean_object* v___x_2335_, lean_object* v_declName_2336_, lean_object* v___f_2337_, uint8_t v_nondep_2338_, lean_object* v_a_2339_, lean_object* v_value_2340_, lean_object* v_fvars_2341_, lean_object* v_inst_2342_, lean_object* v_inst_2343_, lean_object* v_inst_2344_, lean_object* v_pre_2345_, lean_object* v_post_2346_, uint8_t v_usedLetOnly_2347_, uint8_t v_skipConstInApp_2348_, uint8_t v_skipInstances_2349_, lean_object* v_x_2350_, lean_object* v_x_2351_, lean_object* v_toBind_2352_, lean_object* v_a_2353_){
_start:
{
lean_object* v___x_2354_; lean_object* v___f_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; 
v___x_2354_ = lean_box(v_nondep_2338_);
lean_inc(v_a_2339_);
v___f_2355_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_2355_, 0, v___x_2334_);
lean_closure_set(v___f_2355_, 1, v___x_2335_);
lean_closure_set(v___f_2355_, 2, v_declName_2336_);
lean_closure_set(v___f_2355_, 3, v_a_2353_);
lean_closure_set(v___f_2355_, 4, v___f_2337_);
lean_closure_set(v___f_2355_, 5, v___x_2354_);
lean_closure_set(v___f_2355_, 6, v_a_2339_);
v___x_2356_ = lean_expr_instantiate_rev(v_value_2340_, v_fvars_2341_);
v___x_2357_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2342_, v_inst_2343_, v_inst_2344_, v_pre_2345_, v_post_2346_, v_usedLetOnly_2347_, v_skipConstInApp_2348_, v_skipInstances_2349_, v_x_2350_, v_x_2351_, v___x_2356_, v_a_2339_);
v___x_2358_ = lean_apply_4(v_toBind_2352_, lean_box(0), lean_box(0), v___x_2357_, v___f_2355_);
return v___x_2358_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_2359_ = _args[0];
lean_object* v___x_2360_ = _args[1];
lean_object* v_declName_2361_ = _args[2];
lean_object* v___f_2362_ = _args[3];
lean_object* v_nondep_2363_ = _args[4];
lean_object* v_a_2364_ = _args[5];
lean_object* v_value_2365_ = _args[6];
lean_object* v_fvars_2366_ = _args[7];
lean_object* v_inst_2367_ = _args[8];
lean_object* v_inst_2368_ = _args[9];
lean_object* v_inst_2369_ = _args[10];
lean_object* v_pre_2370_ = _args[11];
lean_object* v_post_2371_ = _args[12];
lean_object* v_usedLetOnly_2372_ = _args[13];
lean_object* v_skipConstInApp_2373_ = _args[14];
lean_object* v_skipInstances_2374_ = _args[15];
lean_object* v_x_2375_ = _args[16];
lean_object* v_x_2376_ = _args[17];
lean_object* v_toBind_2377_ = _args[18];
lean_object* v_a_2378_ = _args[19];
_start:
{
uint8_t v_nondep_3462__boxed_2379_; uint8_t v_usedLetOnly_boxed_2380_; uint8_t v_skipConstInApp_boxed_2381_; uint8_t v_skipInstances_boxed_2382_; lean_object* v_res_2383_; 
v_nondep_3462__boxed_2379_ = lean_unbox(v_nondep_2363_);
v_usedLetOnly_boxed_2380_ = lean_unbox(v_usedLetOnly_2372_);
v_skipConstInApp_boxed_2381_ = lean_unbox(v_skipConstInApp_2373_);
v_skipInstances_boxed_2382_ = lean_unbox(v_skipInstances_2374_);
v_res_2383_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2(v___x_2359_, v___x_2360_, v_declName_2361_, v___f_2362_, v_nondep_3462__boxed_2379_, v_a_2364_, v_value_2365_, v_fvars_2366_, v_inst_2367_, v_inst_2368_, v_inst_2369_, v_pre_2370_, v_post_2371_, v_usedLetOnly_boxed_2380_, v_skipConstInApp_boxed_2381_, v_skipInstances_boxed_2382_, v_x_2375_, v_x_2376_, v_toBind_2377_, v_a_2378_);
lean_dec_ref(v_fvars_2366_);
lean_dec_ref(v_value_2365_);
lean_dec(v_a_2364_);
return v_res_2383_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(lean_object* v_inst_2384_, lean_object* v_inst_2385_, lean_object* v_inst_2386_, lean_object* v_pre_2387_, lean_object* v_post_2388_, uint8_t v_usedLetOnly_2389_, uint8_t v_skipConstInApp_2390_, uint8_t v_skipInstances_2391_, lean_object* v_x_2392_, lean_object* v_x_2393_, lean_object* v_fvars_2394_, lean_object* v_e_2395_, lean_object* v_a_2396_){
_start:
{
lean_object* v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___f_2401_; lean_object* v___f_2402_; lean_object* v___x_2403_; 
v___x_2397_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2398_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref(v_inst_2384_);
v___x_2399_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2392_, v___x_2397_, v___x_2398_, v_inst_2384_);
v___x_2400_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2392_, v___x_2397_, v___x_2398_);
lean_inc_ref_n(v_inst_2386_, 2);
lean_inc_ref(v___x_2400_);
v___f_2401_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2401_, 0, v___x_2400_);
lean_closure_set(v___f_2401_, 1, v_inst_2386_);
v___f_2402_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2402_, 0, v___x_2400_);
lean_closure_set(v___f_2402_, 1, v_inst_2386_);
v___x_2403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2403_, 0, v___f_2401_);
lean_ctor_set(v___x_2403_, 1, v___f_2402_);
if (lean_ptr_tag(v_e_2395_) == 8)
{
lean_object* v_declName_2404_; lean_object* v_type_2405_; lean_object* v_value_2406_; lean_object* v_body_2407_; uint8_t v_nondep_2408_; lean_object* v_toBind_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___f_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___f_2418_; lean_object* v___x_2419_; lean_object* v___x_2420_; lean_object* v___x_2421_; 
v_declName_2404_ = lean_ctor_get(v_e_2395_, 0);
lean_inc(v_declName_2404_);
v_type_2405_ = lean_ctor_get(v_e_2395_, 1);
lean_inc_ref(v_type_2405_);
v_value_2406_ = lean_ctor_get(v_e_2395_, 2);
lean_inc_ref(v_value_2406_);
v_body_2407_ = lean_ctor_get(v_e_2395_, 3);
lean_inc_ref(v_body_2407_);
v_nondep_2408_ = lean_ctor_get_uint8(v_e_2395_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_2395_, 4);
v_toBind_2409_ = lean_ctor_get(v_inst_2384_, 1);
lean_inc_n(v_toBind_2409_, 2);
v___x_2410_ = lean_box(v_usedLetOnly_2389_);
v___x_2411_ = lean_box(v_skipConstInApp_2390_);
v___x_2412_ = lean_box(v_skipInstances_2391_);
lean_inc_n(v_x_2393_, 2);
lean_inc_n(v_post_2388_, 2);
lean_inc_n(v_pre_2387_, 2);
lean_inc_ref_n(v_inst_2386_, 2);
lean_inc_n(v_inst_2385_, 2);
lean_inc_ref_n(v_inst_2384_, 2);
lean_inc_ref_n(v_fvars_2394_, 2);
v___f_2413_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0___boxed), 14, 12);
lean_closure_set(v___f_2413_, 0, v_fvars_2394_);
lean_closure_set(v___f_2413_, 1, v_inst_2384_);
lean_closure_set(v___f_2413_, 2, v_inst_2385_);
lean_closure_set(v___f_2413_, 3, v_inst_2386_);
lean_closure_set(v___f_2413_, 4, v_pre_2387_);
lean_closure_set(v___f_2413_, 5, v_post_2388_);
lean_closure_set(v___f_2413_, 6, v___x_2410_);
lean_closure_set(v___f_2413_, 7, v___x_2411_);
lean_closure_set(v___f_2413_, 8, v___x_2412_);
lean_closure_set(v___f_2413_, 9, v_x_2392_);
lean_closure_set(v___f_2413_, 10, v_x_2393_);
lean_closure_set(v___f_2413_, 11, v_body_2407_);
v___x_2414_ = lean_box(v_nondep_2408_);
v___x_2415_ = lean_box(v_usedLetOnly_2389_);
v___x_2416_ = lean_box(v_skipConstInApp_2390_);
v___x_2417_ = lean_box(v_skipInstances_2391_);
lean_inc(v_a_2396_);
v___f_2418_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2___boxed), 20, 19);
lean_closure_set(v___f_2418_, 0, v___x_2403_);
lean_closure_set(v___f_2418_, 1, v___x_2399_);
lean_closure_set(v___f_2418_, 2, v_declName_2404_);
lean_closure_set(v___f_2418_, 3, v___f_2413_);
lean_closure_set(v___f_2418_, 4, v___x_2414_);
lean_closure_set(v___f_2418_, 5, v_a_2396_);
lean_closure_set(v___f_2418_, 6, v_value_2406_);
lean_closure_set(v___f_2418_, 7, v_fvars_2394_);
lean_closure_set(v___f_2418_, 8, v_inst_2384_);
lean_closure_set(v___f_2418_, 9, v_inst_2385_);
lean_closure_set(v___f_2418_, 10, v_inst_2386_);
lean_closure_set(v___f_2418_, 11, v_pre_2387_);
lean_closure_set(v___f_2418_, 12, v_post_2388_);
lean_closure_set(v___f_2418_, 13, v___x_2415_);
lean_closure_set(v___f_2418_, 14, v___x_2416_);
lean_closure_set(v___f_2418_, 15, v___x_2417_);
lean_closure_set(v___f_2418_, 16, v_x_2392_);
lean_closure_set(v___f_2418_, 17, v_x_2393_);
lean_closure_set(v___f_2418_, 18, v_toBind_2409_);
v___x_2419_ = lean_expr_instantiate_rev(v_type_2405_, v_fvars_2394_);
lean_dec_ref(v_fvars_2394_);
lean_dec_ref(v_type_2405_);
v___x_2420_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2384_, v_inst_2385_, v_inst_2386_, v_pre_2387_, v_post_2388_, v_usedLetOnly_2389_, v_skipConstInApp_2390_, v_skipInstances_2391_, v_x_2392_, v_x_2393_, v___x_2419_, v_a_2396_);
v___x_2421_ = lean_apply_4(v_toBind_2409_, lean_box(0), lean_box(0), v___x_2420_, v___f_2418_);
return v___x_2421_;
}
else
{
lean_object* v_toBind_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___f_2426_; lean_object* v___x_2427_; lean_object* v___f_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; 
lean_dec_ref_known(v___x_2403_, 2);
lean_dec_ref(v___x_2399_);
v_toBind_2422_ = lean_ctor_get(v_inst_2384_, 1);
lean_inc_n(v_toBind_2422_, 2);
v___x_2423_ = lean_box(v_usedLetOnly_2389_);
v___x_2424_ = lean_box(v_skipConstInApp_2390_);
v___x_2425_ = lean_box(v_skipInstances_2391_);
lean_inc(v_a_2396_);
lean_inc(v_x_2393_);
lean_inc(v_post_2388_);
lean_inc(v_pre_2387_);
lean_inc_ref(v_inst_2386_);
lean_inc_n(v_inst_2385_, 2);
lean_inc_ref(v_inst_2384_);
v___f_2426_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed), 12, 11);
lean_closure_set(v___f_2426_, 0, v_inst_2384_);
lean_closure_set(v___f_2426_, 1, v_inst_2385_);
lean_closure_set(v___f_2426_, 2, v_inst_2386_);
lean_closure_set(v___f_2426_, 3, v_pre_2387_);
lean_closure_set(v___f_2426_, 4, v_post_2388_);
lean_closure_set(v___f_2426_, 5, v___x_2423_);
lean_closure_set(v___f_2426_, 6, v___x_2424_);
lean_closure_set(v___f_2426_, 7, v___x_2425_);
lean_closure_set(v___f_2426_, 8, v_x_2392_);
lean_closure_set(v___f_2426_, 9, v_x_2393_);
lean_closure_set(v___f_2426_, 10, v_a_2396_);
v___x_2427_ = lean_box(v_usedLetOnly_2389_);
lean_inc_ref(v_fvars_2394_);
v___f_2428_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_2428_, 0, v_fvars_2394_);
lean_closure_set(v___f_2428_, 1, v___x_2427_);
lean_closure_set(v___f_2428_, 2, v_inst_2385_);
lean_closure_set(v___f_2428_, 3, v_toBind_2422_);
lean_closure_set(v___f_2428_, 4, v___f_2426_);
v___x_2429_ = lean_expr_instantiate_rev(v_e_2395_, v_fvars_2394_);
lean_dec_ref(v_fvars_2394_);
lean_dec_ref(v_e_2395_);
v___x_2430_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2384_, v_inst_2385_, v_inst_2386_, v_pre_2387_, v_post_2388_, v_usedLetOnly_2389_, v_skipConstInApp_2390_, v_skipInstances_2391_, v_x_2392_, v_x_2393_, v___x_2429_, v_a_2396_);
v___x_2431_ = lean_apply_4(v_toBind_2422_, lean_box(0), lean_box(0), v___x_2430_, v___f_2428_);
return v___x_2431_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9(lean_object* v_expr_2432_, lean_object* v_data_2433_, lean_object* v_inst_2434_, lean_object* v_inst_2435_, lean_object* v_inst_2436_, lean_object* v_pre_2437_, lean_object* v_post_2438_, uint8_t v_usedLetOnly_2439_, uint8_t v_skipConstInApp_2440_, uint8_t v_skipInstances_2441_, lean_object* v_x_2442_, lean_object* v_x_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v_a_2446_){
_start:
{
size_t v___x_2447_; size_t v___x_2448_; uint8_t v___x_2449_; 
v___x_2447_ = lean_ptr_addr(v_expr_2432_);
v___x_2448_ = lean_ptr_addr(v_a_2446_);
v___x_2449_ = lean_usize_dec_eq(v___x_2447_, v___x_2448_);
if (v___x_2449_ == 0)
{
lean_object* v___x_2450_; lean_object* v___x_2451_; 
lean_dec_ref(v___y_2445_);
v___x_2450_ = l_Lean_Expr_mdata___override(v_data_2433_, v_a_2446_);
v___x_2451_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2434_, v_inst_2435_, v_inst_2436_, v_pre_2437_, v_post_2438_, v_usedLetOnly_2439_, v_skipConstInApp_2440_, v_skipInstances_2441_, v_x_2442_, v_x_2443_, v___x_2450_, v___y_2444_);
return v___x_2451_;
}
else
{
lean_object* v___x_2452_; 
lean_dec_ref(v_a_2446_);
lean_dec(v_data_2433_);
v___x_2452_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2434_, v_inst_2435_, v_inst_2436_, v_pre_2437_, v_post_2438_, v_usedLetOnly_2439_, v_skipConstInApp_2440_, v_skipInstances_2441_, v_x_2442_, v_x_2443_, v___y_2445_, v___y_2444_);
return v___x_2452_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9___boxed(lean_object* v_expr_2453_, lean_object* v_data_2454_, lean_object* v_inst_2455_, lean_object* v_inst_2456_, lean_object* v_inst_2457_, lean_object* v_pre_2458_, lean_object* v_post_2459_, lean_object* v_usedLetOnly_2460_, lean_object* v_skipConstInApp_2461_, lean_object* v_skipInstances_2462_, lean_object* v_x_2463_, lean_object* v_x_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v_a_2467_){
_start:
{
uint8_t v_usedLetOnly_boxed_2468_; uint8_t v_skipConstInApp_boxed_2469_; uint8_t v_skipInstances_boxed_2470_; lean_object* v_res_2471_; 
v_usedLetOnly_boxed_2468_ = lean_unbox(v_usedLetOnly_2460_);
v_skipConstInApp_boxed_2469_ = lean_unbox(v_skipConstInApp_2461_);
v_skipInstances_boxed_2470_ = lean_unbox(v_skipInstances_2462_);
v_res_2471_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9(v_expr_2453_, v_data_2454_, v_inst_2455_, v_inst_2456_, v_inst_2457_, v_pre_2458_, v_post_2459_, v_usedLetOnly_boxed_2468_, v_skipConstInApp_boxed_2469_, v_skipInstances_boxed_2470_, v_x_2463_, v_x_2464_, v___y_2465_, v___y_2466_, v_a_2467_);
lean_dec(v___y_2465_);
lean_dec_ref(v_expr_2453_);
return v_res_2471_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8(lean_object* v_struct_2472_, lean_object* v_typeName_2473_, lean_object* v_idx_2474_, lean_object* v_inst_2475_, lean_object* v_inst_2476_, lean_object* v_inst_2477_, lean_object* v_pre_2478_, lean_object* v_post_2479_, uint8_t v_usedLetOnly_2480_, uint8_t v_skipConstInApp_2481_, uint8_t v_skipInstances_2482_, lean_object* v_x_2483_, lean_object* v_x_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v_a_2487_){
_start:
{
size_t v___x_2488_; size_t v___x_2489_; uint8_t v___x_2490_; 
v___x_2488_ = lean_ptr_addr(v_struct_2472_);
v___x_2489_ = lean_ptr_addr(v_a_2487_);
v___x_2490_ = lean_usize_dec_eq(v___x_2488_, v___x_2489_);
if (v___x_2490_ == 0)
{
lean_object* v___x_2491_; lean_object* v___x_2492_; 
lean_dec_ref(v___y_2486_);
v___x_2491_ = l_Lean_Expr_proj___override(v_typeName_2473_, v_idx_2474_, v_a_2487_);
v___x_2492_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2475_, v_inst_2476_, v_inst_2477_, v_pre_2478_, v_post_2479_, v_usedLetOnly_2480_, v_skipConstInApp_2481_, v_skipInstances_2482_, v_x_2483_, v_x_2484_, v___x_2491_, v___y_2485_);
return v___x_2492_;
}
else
{
lean_object* v___x_2493_; 
lean_dec_ref(v_a_2487_);
lean_dec(v_idx_2474_);
lean_dec(v_typeName_2473_);
v___x_2493_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2475_, v_inst_2476_, v_inst_2477_, v_pre_2478_, v_post_2479_, v_usedLetOnly_2480_, v_skipConstInApp_2481_, v_skipInstances_2482_, v_x_2483_, v_x_2484_, v___y_2486_, v___y_2485_);
return v___x_2493_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8___boxed(lean_object* v_struct_2494_, lean_object* v_typeName_2495_, lean_object* v_idx_2496_, lean_object* v_inst_2497_, lean_object* v_inst_2498_, lean_object* v_inst_2499_, lean_object* v_pre_2500_, lean_object* v_post_2501_, lean_object* v_usedLetOnly_2502_, lean_object* v_skipConstInApp_2503_, lean_object* v_skipInstances_2504_, lean_object* v_x_2505_, lean_object* v_x_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v_a_2509_){
_start:
{
uint8_t v_usedLetOnly_boxed_2510_; uint8_t v_skipConstInApp_boxed_2511_; uint8_t v_skipInstances_boxed_2512_; lean_object* v_res_2513_; 
v_usedLetOnly_boxed_2510_ = lean_unbox(v_usedLetOnly_2502_);
v_skipConstInApp_boxed_2511_ = lean_unbox(v_skipConstInApp_2503_);
v_skipInstances_boxed_2512_ = lean_unbox(v_skipInstances_2504_);
v_res_2513_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8(v_struct_2494_, v_typeName_2495_, v_idx_2496_, v_inst_2497_, v_inst_2498_, v_inst_2499_, v_pre_2500_, v_post_2501_, v_usedLetOnly_boxed_2510_, v_skipConstInApp_boxed_2511_, v_skipInstances_boxed_2512_, v_x_2505_, v_x_2506_, v___y_2507_, v___y_2508_, v_a_2509_);
lean_dec(v___y_2507_);
lean_dec_ref(v_struct_2494_);
return v_res_2513_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10(lean_object* v_toApplicative_2514_, lean_object* v_inst_2515_, lean_object* v_inst_2516_, lean_object* v_inst_2517_, lean_object* v_pre_2518_, lean_object* v_post_2519_, uint8_t v_usedLetOnly_2520_, uint8_t v_skipConstInApp_2521_, uint8_t v_skipInstances_2522_, lean_object* v_x_2523_, lean_object* v_x_2524_, lean_object* v___y_2525_, lean_object* v_toBind_2526_, lean_object* v___x_2527_, lean_object* v___f_2528_, lean_object* v_e_2529_, lean_object* v_a_2530_){
_start:
{
lean_object* v___y_2532_; lean_object* v___y_2533_; lean_object* v___y_2534_; lean_object* v_f_2538_; lean_object* v_args_2539_; lean_object* v___y_2540_; lean_object* v___y_2551_; 
switch(lean_ptr_tag(v_a_2530_))
{
case 0:
{
lean_object* v_e_2581_; lean_object* v_toPure_2582_; lean_object* v___x_2583_; 
lean_dec_ref(v_e_2529_);
lean_dec(v___f_2528_);
lean_dec_ref(v___x_2527_);
lean_dec(v_toBind_2526_);
lean_dec(v_x_2524_);
lean_dec(v_post_2519_);
lean_dec(v_pre_2518_);
lean_dec_ref(v_inst_2517_);
lean_dec(v_inst_2516_);
lean_dec_ref(v_inst_2515_);
v_e_2581_ = lean_ctor_get(v_a_2530_, 0);
lean_inc_ref(v_e_2581_);
lean_dec_ref_known(v_a_2530_, 1);
v_toPure_2582_ = lean_ctor_get(v_toApplicative_2514_, 1);
lean_inc(v_toPure_2582_);
lean_dec_ref(v_toApplicative_2514_);
v___x_2583_ = lean_apply_2(v_toPure_2582_, lean_box(0), v_e_2581_);
return v___x_2583_;
}
case 1:
{
lean_object* v_e_2584_; lean_object* v___x_2585_; 
lean_dec_ref(v_e_2529_);
lean_dec(v___f_2528_);
lean_dec_ref(v___x_2527_);
lean_dec(v_toBind_2526_);
lean_dec_ref(v_toApplicative_2514_);
v_e_2584_ = lean_ctor_get(v_a_2530_, 0);
lean_inc_ref(v_e_2584_);
lean_dec_ref_known(v_a_2530_, 1);
v___x_2585_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2515_, v_inst_2516_, v_inst_2517_, v_pre_2518_, v_post_2519_, v_usedLetOnly_2520_, v_skipConstInApp_2521_, v_skipInstances_2522_, v_x_2523_, v_x_2524_, v_e_2584_, v___y_2525_);
return v___x_2585_;
}
case 2:
{
lean_object* v_e_x3f_2586_; 
v_e_x3f_2586_ = lean_ctor_get(v_a_2530_, 0);
lean_inc(v_e_x3f_2586_);
lean_dec_ref_known(v_a_2530_, 1);
if (!lean_is_scalar(v_e_x3f_2586_))
{
lean_object* v_val_2587_; 
lean_dec_ref(v_e_2529_);
v_val_2587_ = lean_ctor_get(v_e_x3f_2586_, 0);
lean_inc(v_val_2587_);
lean_dec_ref_known(v_e_x3f_2586_, 1);
v___y_2551_ = v_val_2587_;
goto v___jp_2550_;
}
else
{
v___y_2551_ = v_e_2529_;
goto v___jp_2550_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2531_:
{
lean_object* v___x_2535_; lean_object* v___x_2536_; 
v___x_2535_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2515_, v_inst_2516_, v_inst_2517_, v_pre_2518_, v_post_2519_, v_usedLetOnly_2520_, v_skipConstInApp_2521_, v_skipInstances_2522_, v_x_2523_, v_x_2524_, v___y_2532_, v___y_2533_);
v___x_2536_ = lean_apply_4(v_toBind_2526_, lean_box(0), lean_box(0), v___x_2535_, v___y_2534_);
return v___x_2536_;
}
v___jp_2537_:
{
lean_object* v___x_2541_; lean_object* v___x_2542_; lean_object* v___x_2543_; lean_object* v___f_2544_; lean_object* v___f_2545_; 
v___x_2541_ = lean_box(v_skipInstances_2522_);
v___x_2542_ = lean_box(v_usedLetOnly_2520_);
v___x_2543_ = lean_box(v_skipConstInApp_2521_);
lean_inc_ref(v_toApplicative_2514_);
lean_inc(v_toBind_2526_);
lean_inc(v_x_2524_);
lean_inc(v_post_2519_);
lean_inc(v_pre_2518_);
lean_inc_ref(v_inst_2517_);
lean_inc(v_inst_2516_);
lean_inc_ref(v_inst_2515_);
v___f_2544_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6___boxed), 17, 15);
lean_closure_set(v___f_2544_, 0, v___x_2541_);
lean_closure_set(v___f_2544_, 1, v_inst_2515_);
lean_closure_set(v___f_2544_, 2, v_inst_2516_);
lean_closure_set(v___f_2544_, 3, v_inst_2517_);
lean_closure_set(v___f_2544_, 4, v_pre_2518_);
lean_closure_set(v___f_2544_, 5, v_post_2519_);
lean_closure_set(v___f_2544_, 6, v___x_2542_);
lean_closure_set(v___f_2544_, 7, v___x_2543_);
lean_closure_set(v___f_2544_, 8, v_x_2523_);
lean_closure_set(v___f_2544_, 9, v_x_2524_);
lean_closure_set(v___f_2544_, 10, v_args_2539_);
lean_closure_set(v___f_2544_, 11, v___x_2527_);
lean_closure_set(v___f_2544_, 12, v_toBind_2526_);
lean_closure_set(v___f_2544_, 13, v_toApplicative_2514_);
lean_closure_set(v___f_2544_, 14, v___f_2528_);
lean_inc(v___y_2540_);
v___f_2545_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_2545_, 0, v___f_2544_);
lean_closure_set(v___f_2545_, 1, v___y_2540_);
if (v_skipConstInApp_2521_ == 0)
{
lean_dec_ref(v_toApplicative_2514_);
v___y_2532_ = v_f_2538_;
v___y_2533_ = v___y_2540_;
v___y_2534_ = v___f_2545_;
goto v___jp_2531_;
}
else
{
uint8_t v___x_2546_; 
v___x_2546_ = l_Lean_Expr_isConst(v_f_2538_);
if (v___x_2546_ == 0)
{
lean_dec_ref(v_toApplicative_2514_);
v___y_2532_ = v_f_2538_;
v___y_2533_ = v___y_2540_;
v___y_2534_ = v___f_2545_;
goto v___jp_2531_;
}
else
{
lean_object* v_toPure_2547_; lean_object* v___x_2548_; lean_object* v___x_2549_; 
lean_dec(v_x_2524_);
lean_dec(v_post_2519_);
lean_dec(v_pre_2518_);
lean_dec_ref(v_inst_2517_);
lean_dec(v_inst_2516_);
lean_dec_ref(v_inst_2515_);
v_toPure_2547_ = lean_ctor_get(v_toApplicative_2514_, 1);
lean_inc(v_toPure_2547_);
lean_dec_ref(v_toApplicative_2514_);
v___x_2548_ = lean_apply_2(v_toPure_2547_, lean_box(0), v_f_2538_);
v___x_2549_ = lean_apply_4(v_toBind_2526_, lean_box(0), lean_box(0), v___x_2548_, v___f_2545_);
return v___x_2549_;
}
}
}
v___jp_2550_:
{
switch(lean_ptr_tag(v___y_2551_))
{
case 7:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; 
lean_dec(v___f_2528_);
lean_dec_ref(v___x_2527_);
lean_dec(v_toBind_2526_);
lean_dec_ref(v_toApplicative_2514_);
v___x_2552_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_2553_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_2515_, v_inst_2516_, v_inst_2517_, v_pre_2518_, v_post_2519_, v_usedLetOnly_2520_, v_skipConstInApp_2521_, v_skipInstances_2522_, v_x_2523_, v_x_2524_, v___x_2552_, v___y_2551_, v___y_2525_);
return v___x_2553_;
}
case 6:
{
lean_object* v___x_2554_; lean_object* v___x_2555_; 
lean_dec(v___f_2528_);
lean_dec_ref(v___x_2527_);
lean_dec(v_toBind_2526_);
lean_dec_ref(v_toApplicative_2514_);
v___x_2554_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_2555_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2515_, v_inst_2516_, v_inst_2517_, v_pre_2518_, v_post_2519_, v_usedLetOnly_2520_, v_skipConstInApp_2521_, v_skipInstances_2522_, v_x_2523_, v_x_2524_, v___x_2554_, v___y_2551_, v___y_2525_);
return v___x_2555_;
}
case 8:
{
lean_object* v___x_2556_; lean_object* v___x_2557_; 
lean_dec(v___f_2528_);
lean_dec_ref(v___x_2527_);
lean_dec(v_toBind_2526_);
lean_dec_ref(v_toApplicative_2514_);
v___x_2556_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_2557_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2515_, v_inst_2516_, v_inst_2517_, v_pre_2518_, v_post_2519_, v_usedLetOnly_2520_, v_skipConstInApp_2521_, v_skipInstances_2522_, v_x_2523_, v_x_2524_, v___x_2556_, v___y_2551_, v___y_2525_);
return v___x_2557_;
}
case 5:
{
lean_object* v___x_2558_; uint8_t v___x_2559_; 
v___x_2558_ = l_Lean_Expr_getAppFn(v___y_2551_);
v___x_2559_ = l_Lean_Expr_isApp(v___y_2551_);
if (v___x_2559_ == 0)
{
lean_object* v___x_2560_; 
lean_dec_ref_known(v___y_2551_, 2);
v___x_2560_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v_f_2538_ = v___x_2558_;
v_args_2539_ = v___x_2560_;
v___y_2540_ = v___y_2525_;
goto v___jp_2537_;
}
else
{
lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2561_ = l_Lean_Expr_getAppNumArgs(v___y_2551_);
v___x_2562_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2561_, v___y_2551_);
lean_dec_ref_known(v___y_2551_, 2);
lean_dec(v___x_2561_);
v_f_2538_ = v___x_2558_;
v_args_2539_ = v___x_2562_;
v___y_2540_ = v___y_2525_;
goto v___jp_2537_;
}
}
case 10:
{
lean_object* v_data_2563_; lean_object* v_expr_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___f_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; 
lean_dec(v___f_2528_);
lean_dec_ref(v___x_2527_);
lean_dec_ref(v_toApplicative_2514_);
v_data_2563_ = lean_ctor_get(v___y_2551_, 0);
lean_inc(v_data_2563_);
v_expr_2564_ = lean_ctor_get(v___y_2551_, 1);
lean_inc_ref_n(v_expr_2564_, 2);
v___x_2565_ = lean_box(v_usedLetOnly_2520_);
v___x_2566_ = lean_box(v_skipConstInApp_2521_);
v___x_2567_ = lean_box(v_skipInstances_2522_);
lean_inc(v___y_2525_);
lean_inc(v_x_2524_);
lean_inc(v_post_2519_);
lean_inc(v_pre_2518_);
lean_inc_ref(v_inst_2517_);
lean_inc(v_inst_2516_);
lean_inc_ref(v_inst_2515_);
v___f_2568_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9___boxed), 15, 14);
lean_closure_set(v___f_2568_, 0, v_expr_2564_);
lean_closure_set(v___f_2568_, 1, v_data_2563_);
lean_closure_set(v___f_2568_, 2, v_inst_2515_);
lean_closure_set(v___f_2568_, 3, v_inst_2516_);
lean_closure_set(v___f_2568_, 4, v_inst_2517_);
lean_closure_set(v___f_2568_, 5, v_pre_2518_);
lean_closure_set(v___f_2568_, 6, v_post_2519_);
lean_closure_set(v___f_2568_, 7, v___x_2565_);
lean_closure_set(v___f_2568_, 8, v___x_2566_);
lean_closure_set(v___f_2568_, 9, v___x_2567_);
lean_closure_set(v___f_2568_, 10, v_x_2523_);
lean_closure_set(v___f_2568_, 11, v_x_2524_);
lean_closure_set(v___f_2568_, 12, v___y_2525_);
lean_closure_set(v___f_2568_, 13, v___y_2551_);
v___x_2569_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2515_, v_inst_2516_, v_inst_2517_, v_pre_2518_, v_post_2519_, v_usedLetOnly_2520_, v_skipConstInApp_2521_, v_skipInstances_2522_, v_x_2523_, v_x_2524_, v_expr_2564_, v___y_2525_);
v___x_2570_ = lean_apply_4(v_toBind_2526_, lean_box(0), lean_box(0), v___x_2569_, v___f_2568_);
return v___x_2570_;
}
case 11:
{
lean_object* v_typeName_2571_; lean_object* v_idx_2572_; lean_object* v_struct_2573_; lean_object* v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___f_2577_; lean_object* v___x_2578_; lean_object* v___x_2579_; 
lean_dec(v___f_2528_);
lean_dec_ref(v___x_2527_);
lean_dec_ref(v_toApplicative_2514_);
v_typeName_2571_ = lean_ctor_get(v___y_2551_, 0);
lean_inc(v_typeName_2571_);
v_idx_2572_ = lean_ctor_get(v___y_2551_, 1);
lean_inc(v_idx_2572_);
v_struct_2573_ = lean_ctor_get(v___y_2551_, 2);
lean_inc_ref_n(v_struct_2573_, 2);
v___x_2574_ = lean_box(v_usedLetOnly_2520_);
v___x_2575_ = lean_box(v_skipConstInApp_2521_);
v___x_2576_ = lean_box(v_skipInstances_2522_);
lean_inc(v___y_2525_);
lean_inc(v_x_2524_);
lean_inc(v_post_2519_);
lean_inc(v_pre_2518_);
lean_inc_ref(v_inst_2517_);
lean_inc(v_inst_2516_);
lean_inc_ref(v_inst_2515_);
v___f_2577_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8___boxed), 16, 15);
lean_closure_set(v___f_2577_, 0, v_struct_2573_);
lean_closure_set(v___f_2577_, 1, v_typeName_2571_);
lean_closure_set(v___f_2577_, 2, v_idx_2572_);
lean_closure_set(v___f_2577_, 3, v_inst_2515_);
lean_closure_set(v___f_2577_, 4, v_inst_2516_);
lean_closure_set(v___f_2577_, 5, v_inst_2517_);
lean_closure_set(v___f_2577_, 6, v_pre_2518_);
lean_closure_set(v___f_2577_, 7, v_post_2519_);
lean_closure_set(v___f_2577_, 8, v___x_2574_);
lean_closure_set(v___f_2577_, 9, v___x_2575_);
lean_closure_set(v___f_2577_, 10, v___x_2576_);
lean_closure_set(v___f_2577_, 11, v_x_2523_);
lean_closure_set(v___f_2577_, 12, v_x_2524_);
lean_closure_set(v___f_2577_, 13, v___y_2525_);
lean_closure_set(v___f_2577_, 14, v___y_2551_);
v___x_2578_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2515_, v_inst_2516_, v_inst_2517_, v_pre_2518_, v_post_2519_, v_usedLetOnly_2520_, v_skipConstInApp_2521_, v_skipInstances_2522_, v_x_2523_, v_x_2524_, v_struct_2573_, v___y_2525_);
v___x_2579_ = lean_apply_4(v_toBind_2526_, lean_box(0), lean_box(0), v___x_2578_, v___f_2577_);
return v___x_2579_;
}
default: 
{
lean_object* v___x_2580_; 
lean_dec(v___f_2528_);
lean_dec_ref(v___x_2527_);
lean_dec(v_toBind_2526_);
lean_dec_ref(v_toApplicative_2514_);
v___x_2580_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2515_, v_inst_2516_, v_inst_2517_, v_pre_2518_, v_post_2519_, v_usedLetOnly_2520_, v_skipConstInApp_2521_, v_skipInstances_2522_, v_x_2523_, v_x_2524_, v___y_2551_, v___y_2525_);
return v___x_2580_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_toApplicative_2588_ = _args[0];
lean_object* v_inst_2589_ = _args[1];
lean_object* v_inst_2590_ = _args[2];
lean_object* v_inst_2591_ = _args[3];
lean_object* v_pre_2592_ = _args[4];
lean_object* v_post_2593_ = _args[5];
lean_object* v_usedLetOnly_2594_ = _args[6];
lean_object* v_skipConstInApp_2595_ = _args[7];
lean_object* v_skipInstances_2596_ = _args[8];
lean_object* v_x_2597_ = _args[9];
lean_object* v_x_2598_ = _args[10];
lean_object* v___y_2599_ = _args[11];
lean_object* v_toBind_2600_ = _args[12];
lean_object* v___x_2601_ = _args[13];
lean_object* v___f_2602_ = _args[14];
lean_object* v_e_2603_ = _args[15];
lean_object* v_a_2604_ = _args[16];
_start:
{
uint8_t v_usedLetOnly_boxed_2605_; uint8_t v_skipConstInApp_boxed_2606_; uint8_t v_skipInstances_boxed_2607_; lean_object* v_res_2608_; 
v_usedLetOnly_boxed_2605_ = lean_unbox(v_usedLetOnly_2594_);
v_skipConstInApp_boxed_2606_ = lean_unbox(v_skipConstInApp_2595_);
v_skipInstances_boxed_2607_ = lean_unbox(v_skipInstances_2596_);
v_res_2608_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10(v_toApplicative_2588_, v_inst_2589_, v_inst_2590_, v_inst_2591_, v_pre_2592_, v_post_2593_, v_usedLetOnly_boxed_2605_, v_skipConstInApp_boxed_2606_, v_skipInstances_boxed_2607_, v_x_2597_, v_x_2598_, v___y_2599_, v_toBind_2600_, v___x_2601_, v___f_2602_, v_e_2603_, v_a_2604_);
lean_dec(v___y_2599_);
return v_res_2608_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11(lean_object* v_toApplicative_2609_, lean_object* v_inst_2610_, lean_object* v_inst_2611_, lean_object* v_inst_2612_, lean_object* v_pre_2613_, lean_object* v_post_2614_, uint8_t v_usedLetOnly_2615_, uint8_t v_skipConstInApp_2616_, uint8_t v_skipInstances_2617_, lean_object* v_x_2618_, lean_object* v_x_2619_, lean_object* v_toBind_2620_, lean_object* v___x_2621_, lean_object* v___f_2622_, lean_object* v_e_2623_, lean_object* v_____r_2624_, lean_object* v___y_2625_){
_start:
{
lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___f_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; 
v___x_2626_ = lean_box(v_usedLetOnly_2615_);
v___x_2627_ = lean_box(v_skipConstInApp_2616_);
v___x_2628_ = lean_box(v_skipInstances_2617_);
lean_inc_ref(v_e_2623_);
lean_inc(v_toBind_2620_);
lean_inc(v___y_2625_);
lean_inc(v_pre_2613_);
v___f_2629_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_2629_, 0, v_toApplicative_2609_);
lean_closure_set(v___f_2629_, 1, v_inst_2610_);
lean_closure_set(v___f_2629_, 2, v_inst_2611_);
lean_closure_set(v___f_2629_, 3, v_inst_2612_);
lean_closure_set(v___f_2629_, 4, v_pre_2613_);
lean_closure_set(v___f_2629_, 5, v_post_2614_);
lean_closure_set(v___f_2629_, 6, v___x_2626_);
lean_closure_set(v___f_2629_, 7, v___x_2627_);
lean_closure_set(v___f_2629_, 8, v___x_2628_);
lean_closure_set(v___f_2629_, 9, v_x_2618_);
lean_closure_set(v___f_2629_, 10, v_x_2619_);
lean_closure_set(v___f_2629_, 11, v___y_2625_);
lean_closure_set(v___f_2629_, 12, v_toBind_2620_);
lean_closure_set(v___f_2629_, 13, v___x_2621_);
lean_closure_set(v___f_2629_, 14, v___f_2622_);
lean_closure_set(v___f_2629_, 15, v_e_2623_);
v___x_2630_ = lean_apply_1(v_pre_2613_, v_e_2623_);
v___x_2631_ = lean_apply_4(v_toBind_2620_, lean_box(0), lean_box(0), v___x_2630_, v___f_2629_);
return v___x_2631_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_toApplicative_2632_ = _args[0];
lean_object* v_inst_2633_ = _args[1];
lean_object* v_inst_2634_ = _args[2];
lean_object* v_inst_2635_ = _args[3];
lean_object* v_pre_2636_ = _args[4];
lean_object* v_post_2637_ = _args[5];
lean_object* v_usedLetOnly_2638_ = _args[6];
lean_object* v_skipConstInApp_2639_ = _args[7];
lean_object* v_skipInstances_2640_ = _args[8];
lean_object* v_x_2641_ = _args[9];
lean_object* v_x_2642_ = _args[10];
lean_object* v_toBind_2643_ = _args[11];
lean_object* v___x_2644_ = _args[12];
lean_object* v___f_2645_ = _args[13];
lean_object* v_e_2646_ = _args[14];
lean_object* v_____r_2647_ = _args[15];
lean_object* v___y_2648_ = _args[16];
_start:
{
uint8_t v_usedLetOnly_boxed_2649_; uint8_t v_skipConstInApp_boxed_2650_; uint8_t v_skipInstances_boxed_2651_; lean_object* v_res_2652_; 
v_usedLetOnly_boxed_2649_ = lean_unbox(v_usedLetOnly_2638_);
v_skipConstInApp_boxed_2650_ = lean_unbox(v_skipConstInApp_2639_);
v_skipInstances_boxed_2651_ = lean_unbox(v_skipInstances_2640_);
v_res_2652_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11(v_toApplicative_2632_, v_inst_2633_, v_inst_2634_, v_inst_2635_, v_pre_2636_, v_post_2637_, v_usedLetOnly_boxed_2649_, v_skipConstInApp_boxed_2650_, v_skipInstances_boxed_2651_, v_x_2641_, v_x_2642_, v_toBind_2643_, v___x_2644_, v___f_2645_, v_e_2646_, v_____r_2647_, v___y_2648_);
lean_dec(v___y_2648_);
return v_res_2652_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(lean_object* v_inst_2653_, lean_object* v_inst_2654_, lean_object* v_inst_2655_, lean_object* v_pre_2656_, lean_object* v_post_2657_, uint8_t v_usedLetOnly_2658_, uint8_t v_skipConstInApp_2659_, uint8_t v_skipInstances_2660_, lean_object* v_x_2661_, lean_object* v_x_2662_, lean_object* v_e_2663_, lean_object* v_a_2664_){
_start:
{
lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v___f_2669_; lean_object* v___f_2670_; lean_object* v___x_2671_; lean_object* v_toApplicative_2672_; lean_object* v_toBind_2673_; lean_object* v___f_2674_; lean_object* v___f_2675_; lean_object* v___f_2676_; lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___f_2680_; lean_object* v___f_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; 
v___x_2665_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2666_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref_n(v_inst_2653_, 2);
v___x_2667_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2661_, v___x_2665_, v___x_2666_, v_inst_2653_);
v___x_2668_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2661_, v___x_2665_, v___x_2666_);
lean_inc_ref_n(v_inst_2655_, 2);
lean_inc_ref(v___x_2668_);
v___f_2669_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2669_, 0, v___x_2668_);
lean_closure_set(v___f_2669_, 1, v_inst_2655_);
v___f_2670_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2670_, 0, v___x_2668_);
lean_closure_set(v___f_2670_, 1, v_inst_2655_);
v___x_2671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2671_, 0, v___f_2669_);
lean_ctor_set(v___x_2671_, 1, v___f_2670_);
v_toApplicative_2672_ = lean_ctor_get(v_inst_2653_, 0);
lean_inc_ref_n(v_toApplicative_2672_, 5);
v_toBind_2673_ = lean_ctor_get(v_inst_2653_, 1);
lean_inc_n(v_toBind_2673_, 5);
v___f_2674_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2674_, 0, v_toApplicative_2672_);
lean_inc_ref_n(v_e_2663_, 2);
v___f_2675_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2675_, 0, v_toApplicative_2672_);
lean_closure_set(v___f_2675_, 1, v___x_2665_);
lean_closure_set(v___f_2675_, 2, v___x_2666_);
lean_closure_set(v___f_2675_, 3, v_e_2663_);
lean_inc_n(v_x_2662_, 2);
lean_inc_n(v_a_2664_, 3);
v___f_2676_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_2676_, 0, v_toApplicative_2672_);
lean_closure_set(v___f_2676_, 1, v___x_2665_);
lean_closure_set(v___f_2676_, 2, v___x_2666_);
lean_closure_set(v___f_2676_, 3, v_e_2663_);
lean_closure_set(v___f_2676_, 4, v_a_2664_);
lean_closure_set(v___f_2676_, 5, v_x_2662_);
lean_closure_set(v___f_2676_, 6, v_toBind_2673_);
v___x_2677_ = lean_box(v_usedLetOnly_2658_);
v___x_2678_ = lean_box(v_skipConstInApp_2659_);
v___x_2679_ = lean_box(v_skipInstances_2660_);
lean_inc_ref(v___x_2667_);
lean_inc(v_inst_2654_);
v___f_2680_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11___boxed), 17, 15);
lean_closure_set(v___f_2680_, 0, v_toApplicative_2672_);
lean_closure_set(v___f_2680_, 1, v_inst_2653_);
lean_closure_set(v___f_2680_, 2, v_inst_2654_);
lean_closure_set(v___f_2680_, 3, v_inst_2655_);
lean_closure_set(v___f_2680_, 4, v_pre_2656_);
lean_closure_set(v___f_2680_, 5, v_post_2657_);
lean_closure_set(v___f_2680_, 6, v___x_2677_);
lean_closure_set(v___f_2680_, 7, v___x_2678_);
lean_closure_set(v___f_2680_, 8, v___x_2679_);
lean_closure_set(v___f_2680_, 9, v_x_2661_);
lean_closure_set(v___f_2680_, 10, v_x_2662_);
lean_closure_set(v___f_2680_, 11, v_toBind_2673_);
lean_closure_set(v___f_2680_, 12, v___x_2667_);
lean_closure_set(v___f_2680_, 13, v___f_2674_);
lean_closure_set(v___f_2680_, 14, v_e_2663_);
v___f_2681_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___boxed), 13, 12);
lean_closure_set(v___f_2681_, 0, v_inst_2654_);
lean_closure_set(v___f_2681_, 1, v_x_2661_);
lean_closure_set(v___f_2681_, 2, v___x_2665_);
lean_closure_set(v___f_2681_, 3, v___x_2666_);
lean_closure_set(v___f_2681_, 4, v_inst_2653_);
lean_closure_set(v___f_2681_, 5, v___f_2680_);
lean_closure_set(v___f_2681_, 6, v___x_2671_);
lean_closure_set(v___f_2681_, 7, v___x_2667_);
lean_closure_set(v___f_2681_, 8, v_a_2664_);
lean_closure_set(v___f_2681_, 9, v_toBind_2673_);
lean_closure_set(v___f_2681_, 10, v___f_2676_);
lean_closure_set(v___f_2681_, 11, v_toApplicative_2672_);
v___x_2682_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2682_, 0, lean_box(0));
lean_closure_set(v___x_2682_, 1, lean_box(0));
lean_closure_set(v___x_2682_, 2, v_a_2664_);
v___x_2683_ = lean_apply_2(v_x_2662_, lean_box(0), v___x_2682_);
v___x_2684_ = lean_apply_4(v_toBind_2673_, lean_box(0), lean_box(0), v___x_2683_, v___f_2675_);
v___x_2685_ = lean_apply_4(v_toBind_2673_, lean_box(0), lean_box(0), v___x_2684_, v___f_2681_);
return v___x_2685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0(lean_object* v_toApplicative_2686_, lean_object* v_inst_2687_, lean_object* v_inst_2688_, lean_object* v_inst_2689_, lean_object* v_pre_2690_, lean_object* v_post_2691_, uint8_t v_usedLetOnly_2692_, uint8_t v_skipConstInApp_2693_, uint8_t v_skipInstances_2694_, lean_object* v_x_2695_, lean_object* v_x_2696_, lean_object* v_a_2697_, lean_object* v_e_2698_, lean_object* v_a_2699_){
_start:
{
lean_object* v___y_2701_; 
switch(lean_ptr_tag(v_a_2699_))
{
case 0:
{
lean_object* v_e_2704_; lean_object* v_toPure_2705_; lean_object* v___x_2706_; 
lean_dec_ref(v_e_2698_);
lean_dec(v_x_2696_);
lean_dec(v_post_2691_);
lean_dec(v_pre_2690_);
lean_dec_ref(v_inst_2689_);
lean_dec(v_inst_2688_);
lean_dec_ref(v_inst_2687_);
v_e_2704_ = lean_ctor_get(v_a_2699_, 0);
lean_inc_ref(v_e_2704_);
lean_dec_ref_known(v_a_2699_, 1);
v_toPure_2705_ = lean_ctor_get(v_toApplicative_2686_, 1);
lean_inc(v_toPure_2705_);
lean_dec_ref(v_toApplicative_2686_);
v___x_2706_ = lean_apply_2(v_toPure_2705_, lean_box(0), v_e_2704_);
return v___x_2706_;
}
case 1:
{
lean_object* v_e_2707_; lean_object* v___x_2708_; 
lean_dec_ref(v_e_2698_);
lean_dec_ref(v_toApplicative_2686_);
v_e_2707_ = lean_ctor_get(v_a_2699_, 0);
lean_inc_ref(v_e_2707_);
lean_dec_ref_known(v_a_2699_, 1);
v___x_2708_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2687_, v_inst_2688_, v_inst_2689_, v_pre_2690_, v_post_2691_, v_usedLetOnly_2692_, v_skipConstInApp_2693_, v_skipInstances_2694_, v_x_2695_, v_x_2696_, v_e_2707_, v_a_2697_);
return v___x_2708_;
}
case 2:
{
lean_object* v_e_x3f_2709_; 
lean_dec(v_x_2696_);
lean_dec(v_post_2691_);
lean_dec(v_pre_2690_);
lean_dec_ref(v_inst_2689_);
lean_dec(v_inst_2688_);
lean_dec_ref(v_inst_2687_);
v_e_x3f_2709_ = lean_ctor_get(v_a_2699_, 0);
lean_inc(v_e_x3f_2709_);
lean_dec_ref_known(v_a_2699_, 1);
if (!lean_is_scalar(v_e_x3f_2709_))
{
lean_object* v_val_2710_; 
lean_dec_ref(v_e_2698_);
v_val_2710_ = lean_ctor_get(v_e_x3f_2709_, 0);
lean_inc(v_val_2710_);
lean_dec_ref_known(v_e_x3f_2709_, 1);
v___y_2701_ = v_val_2710_;
goto v___jp_2700_;
}
else
{
v___y_2701_ = v_e_2698_;
goto v___jp_2700_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_2700_:
{
lean_object* v_toPure_2702_; lean_object* v___x_2703_; 
v_toPure_2702_ = lean_ctor_get(v_toApplicative_2686_, 1);
lean_inc(v_toPure_2702_);
lean_dec_ref(v_toApplicative_2686_);
v___x_2703_ = lean_apply_2(v_toPure_2702_, lean_box(0), v___y_2701_);
return v___x_2703_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0___boxed(lean_object* v_toApplicative_2711_, lean_object* v_inst_2712_, lean_object* v_inst_2713_, lean_object* v_inst_2714_, lean_object* v_pre_2715_, lean_object* v_post_2716_, lean_object* v_usedLetOnly_2717_, lean_object* v_skipConstInApp_2718_, lean_object* v_skipInstances_2719_, lean_object* v_x_2720_, lean_object* v_x_2721_, lean_object* v_a_2722_, lean_object* v_e_2723_, lean_object* v_a_2724_){
_start:
{
uint8_t v_usedLetOnly_boxed_2725_; uint8_t v_skipConstInApp_boxed_2726_; uint8_t v_skipInstances_boxed_2727_; lean_object* v_res_2728_; 
v_usedLetOnly_boxed_2725_ = lean_unbox(v_usedLetOnly_2717_);
v_skipConstInApp_boxed_2726_ = lean_unbox(v_skipConstInApp_2718_);
v_skipInstances_boxed_2727_ = lean_unbox(v_skipInstances_2719_);
v_res_2728_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0(v_toApplicative_2711_, v_inst_2712_, v_inst_2713_, v_inst_2714_, v_pre_2715_, v_post_2716_, v_usedLetOnly_boxed_2725_, v_skipConstInApp_boxed_2726_, v_skipInstances_boxed_2727_, v_x_2720_, v_x_2721_, v_a_2722_, v_e_2723_, v_a_2724_);
lean_dec(v_a_2722_);
return v_res_2728_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(lean_object* v_inst_2729_, lean_object* v_inst_2730_, lean_object* v_inst_2731_, lean_object* v_pre_2732_, lean_object* v_post_2733_, uint8_t v_usedLetOnly_2734_, uint8_t v_skipConstInApp_2735_, uint8_t v_skipInstances_2736_, lean_object* v_x_2737_, lean_object* v_x_2738_, lean_object* v_e_2739_, lean_object* v_a_2740_){
_start:
{
lean_object* v_toApplicative_2741_; lean_object* v_toBind_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___f_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; 
v_toApplicative_2741_ = lean_ctor_get(v_inst_2729_, 0);
lean_inc_ref(v_toApplicative_2741_);
v_toBind_2742_ = lean_ctor_get(v_inst_2729_, 1);
lean_inc(v_toBind_2742_);
v___x_2743_ = lean_box(v_usedLetOnly_2734_);
v___x_2744_ = lean_box(v_skipConstInApp_2735_);
v___x_2745_ = lean_box(v_skipInstances_2736_);
lean_inc_ref(v_e_2739_);
lean_inc(v_a_2740_);
lean_inc(v_post_2733_);
v___f_2746_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0___boxed), 14, 13);
lean_closure_set(v___f_2746_, 0, v_toApplicative_2741_);
lean_closure_set(v___f_2746_, 1, v_inst_2729_);
lean_closure_set(v___f_2746_, 2, v_inst_2730_);
lean_closure_set(v___f_2746_, 3, v_inst_2731_);
lean_closure_set(v___f_2746_, 4, v_pre_2732_);
lean_closure_set(v___f_2746_, 5, v_post_2733_);
lean_closure_set(v___f_2746_, 6, v___x_2743_);
lean_closure_set(v___f_2746_, 7, v___x_2744_);
lean_closure_set(v___f_2746_, 8, v___x_2745_);
lean_closure_set(v___f_2746_, 9, v_x_2737_);
lean_closure_set(v___f_2746_, 10, v_x_2738_);
lean_closure_set(v___f_2746_, 11, v_a_2740_);
lean_closure_set(v___f_2746_, 12, v_e_2739_);
v___x_2747_ = lean_apply_1(v_post_2733_, v_e_2739_);
v___x_2748_ = lean_apply_4(v_toBind_2742_, lean_box(0), lean_box(0), v___x_2747_, v___f_2746_);
return v___x_2748_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3(lean_object* v_inst_2749_, lean_object* v_inst_2750_, lean_object* v_inst_2751_, lean_object* v_pre_2752_, lean_object* v_post_2753_, uint8_t v_usedLetOnly_2754_, uint8_t v_skipConstInApp_2755_, uint8_t v_skipInstances_2756_, lean_object* v_x_2757_, lean_object* v_x_2758_, lean_object* v_a_2759_, lean_object* v_a_2760_){
_start:
{
lean_object* v___x_2761_; 
v___x_2761_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2749_, v_inst_2750_, v_inst_2751_, v_pre_2752_, v_post_2753_, v_usedLetOnly_2754_, v_skipConstInApp_2755_, v_skipInstances_2756_, v_x_2757_, v_x_2758_, v_a_2760_, v_a_2759_);
return v___x_2761_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___boxed(lean_object* v_inst_2762_, lean_object* v_inst_2763_, lean_object* v_inst_2764_, lean_object* v_pre_2765_, lean_object* v_post_2766_, lean_object* v_usedLetOnly_2767_, lean_object* v_skipConstInApp_2768_, lean_object* v_skipInstances_2769_, lean_object* v_x_2770_, lean_object* v_x_2771_, lean_object* v_e_2772_, lean_object* v_a_2773_){
_start:
{
uint8_t v_usedLetOnly_boxed_2774_; uint8_t v_skipConstInApp_boxed_2775_; uint8_t v_skipInstances_boxed_2776_; lean_object* v_res_2777_; 
v_usedLetOnly_boxed_2774_ = lean_unbox(v_usedLetOnly_2767_);
v_skipConstInApp_boxed_2775_ = lean_unbox(v_skipConstInApp_2768_);
v_skipInstances_boxed_2776_ = lean_unbox(v_skipInstances_2769_);
v_res_2777_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2762_, v_inst_2763_, v_inst_2764_, v_pre_2765_, v_post_2766_, v_usedLetOnly_boxed_2774_, v_skipConstInApp_boxed_2775_, v_skipInstances_boxed_2776_, v_x_2770_, v_x_2771_, v_e_2772_, v_a_2773_);
lean_dec(v_a_2773_);
return v_res_2777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___boxed(lean_object* v_inst_2778_, lean_object* v_inst_2779_, lean_object* v_inst_2780_, lean_object* v_pre_2781_, lean_object* v_post_2782_, lean_object* v_usedLetOnly_2783_, lean_object* v_skipConstInApp_2784_, lean_object* v_skipInstances_2785_, lean_object* v_x_2786_, lean_object* v_x_2787_, lean_object* v_fvars_2788_, lean_object* v_e_2789_, lean_object* v_a_2790_){
_start:
{
uint8_t v_usedLetOnly_boxed_2791_; uint8_t v_skipConstInApp_boxed_2792_; uint8_t v_skipInstances_boxed_2793_; lean_object* v_res_2794_; 
v_usedLetOnly_boxed_2791_ = lean_unbox(v_usedLetOnly_2783_);
v_skipConstInApp_boxed_2792_ = lean_unbox(v_skipConstInApp_2784_);
v_skipInstances_boxed_2793_ = lean_unbox(v_skipInstances_2785_);
v_res_2794_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_2778_, v_inst_2779_, v_inst_2780_, v_pre_2781_, v_post_2782_, v_usedLetOnly_boxed_2791_, v_skipConstInApp_boxed_2792_, v_skipInstances_boxed_2793_, v_x_2786_, v_x_2787_, v_fvars_2788_, v_e_2789_, v_a_2790_);
lean_dec(v_a_2790_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___boxed(lean_object* v_inst_2795_, lean_object* v_inst_2796_, lean_object* v_inst_2797_, lean_object* v_pre_2798_, lean_object* v_post_2799_, lean_object* v_usedLetOnly_2800_, lean_object* v_skipConstInApp_2801_, lean_object* v_skipInstances_2802_, lean_object* v_x_2803_, lean_object* v_x_2804_, lean_object* v_fvars_2805_, lean_object* v_e_2806_, lean_object* v_a_2807_){
_start:
{
uint8_t v_usedLetOnly_boxed_2808_; uint8_t v_skipConstInApp_boxed_2809_; uint8_t v_skipInstances_boxed_2810_; lean_object* v_res_2811_; 
v_usedLetOnly_boxed_2808_ = lean_unbox(v_usedLetOnly_2800_);
v_skipConstInApp_boxed_2809_ = lean_unbox(v_skipConstInApp_2801_);
v_skipInstances_boxed_2810_ = lean_unbox(v_skipInstances_2802_);
v_res_2811_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2795_, v_inst_2796_, v_inst_2797_, v_pre_2798_, v_post_2799_, v_usedLetOnly_boxed_2808_, v_skipConstInApp_boxed_2809_, v_skipInstances_boxed_2810_, v_x_2803_, v_x_2804_, v_fvars_2805_, v_e_2806_, v_a_2807_);
lean_dec(v_a_2807_);
return v_res_2811_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___boxed(lean_object* v_inst_2812_, lean_object* v_inst_2813_, lean_object* v_inst_2814_, lean_object* v_pre_2815_, lean_object* v_post_2816_, lean_object* v_usedLetOnly_2817_, lean_object* v_skipConstInApp_2818_, lean_object* v_skipInstances_2819_, lean_object* v_x_2820_, lean_object* v_x_2821_, lean_object* v_fvars_2822_, lean_object* v_e_2823_, lean_object* v_a_2824_){
_start:
{
uint8_t v_usedLetOnly_boxed_2825_; uint8_t v_skipConstInApp_boxed_2826_; uint8_t v_skipInstances_boxed_2827_; lean_object* v_res_2828_; 
v_usedLetOnly_boxed_2825_ = lean_unbox(v_usedLetOnly_2817_);
v_skipConstInApp_boxed_2826_ = lean_unbox(v_skipConstInApp_2818_);
v_skipInstances_boxed_2827_ = lean_unbox(v_skipInstances_2819_);
v_res_2828_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2812_, v_inst_2813_, v_inst_2814_, v_pre_2815_, v_post_2816_, v_usedLetOnly_boxed_2825_, v_skipConstInApp_boxed_2826_, v_skipInstances_boxed_2827_, v_x_2820_, v_x_2821_, v_fvars_2822_, v_e_2823_, v_a_2824_);
lean_dec(v_a_2824_);
return v_res_2828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit(lean_object* v_m_2829_, lean_object* v_inst_2830_, lean_object* v_inst_2831_, lean_object* v_inst_2832_, lean_object* v_pre_2833_, lean_object* v_post_2834_, uint8_t v_usedLetOnly_2835_, uint8_t v_skipConstInApp_2836_, uint8_t v_skipInstances_2837_, lean_object* v_x_2838_, lean_object* v_x_2839_, lean_object* v_e_2840_, lean_object* v_a_2841_){
_start:
{
lean_object* v___x_2842_; 
v___x_2842_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2830_, v_inst_2831_, v_inst_2832_, v_pre_2833_, v_post_2834_, v_usedLetOnly_2835_, v_skipConstInApp_2836_, v_skipInstances_2837_, v_x_2838_, v_x_2839_, v_e_2840_, v_a_2841_);
return v___x_2842_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___boxed(lean_object* v_m_2843_, lean_object* v_inst_2844_, lean_object* v_inst_2845_, lean_object* v_inst_2846_, lean_object* v_pre_2847_, lean_object* v_post_2848_, lean_object* v_usedLetOnly_2849_, lean_object* v_skipConstInApp_2850_, lean_object* v_skipInstances_2851_, lean_object* v_x_2852_, lean_object* v_x_2853_, lean_object* v_e_2854_, lean_object* v_a_2855_){
_start:
{
uint8_t v_usedLetOnly_boxed_2856_; uint8_t v_skipConstInApp_boxed_2857_; uint8_t v_skipInstances_boxed_2858_; lean_object* v_res_2859_; 
v_usedLetOnly_boxed_2856_ = lean_unbox(v_usedLetOnly_2849_);
v_skipConstInApp_boxed_2857_ = lean_unbox(v_skipConstInApp_2850_);
v_skipInstances_boxed_2858_ = lean_unbox(v_skipInstances_2851_);
v_res_2859_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit(v_m_2843_, v_inst_2844_, v_inst_2845_, v_inst_2846_, v_pre_2847_, v_post_2848_, v_usedLetOnly_boxed_2856_, v_skipConstInApp_boxed_2857_, v_skipInstances_boxed_2858_, v_x_2852_, v_x_2853_, v_e_2854_, v_a_2855_);
lean_dec(v_a_2855_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet(lean_object* v_m_2860_, lean_object* v_inst_2861_, lean_object* v_inst_2862_, lean_object* v_inst_2863_, lean_object* v_pre_2864_, lean_object* v_post_2865_, uint8_t v_usedLetOnly_2866_, uint8_t v_skipConstInApp_2867_, uint8_t v_skipInstances_2868_, lean_object* v_x_2869_, lean_object* v_x_2870_, lean_object* v_fvars_2871_, lean_object* v_e_2872_, lean_object* v_a_2873_){
_start:
{
lean_object* v___x_2874_; 
v___x_2874_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2861_, v_inst_2862_, v_inst_2863_, v_pre_2864_, v_post_2865_, v_usedLetOnly_2866_, v_skipConstInApp_2867_, v_skipInstances_2868_, v_x_2869_, v_x_2870_, v_fvars_2871_, v_e_2872_, v_a_2873_);
return v___x_2874_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___boxed(lean_object* v_m_2875_, lean_object* v_inst_2876_, lean_object* v_inst_2877_, lean_object* v_inst_2878_, lean_object* v_pre_2879_, lean_object* v_post_2880_, lean_object* v_usedLetOnly_2881_, lean_object* v_skipConstInApp_2882_, lean_object* v_skipInstances_2883_, lean_object* v_x_2884_, lean_object* v_x_2885_, lean_object* v_fvars_2886_, lean_object* v_e_2887_, lean_object* v_a_2888_){
_start:
{
uint8_t v_usedLetOnly_boxed_2889_; uint8_t v_skipConstInApp_boxed_2890_; uint8_t v_skipInstances_boxed_2891_; lean_object* v_res_2892_; 
v_usedLetOnly_boxed_2889_ = lean_unbox(v_usedLetOnly_2881_);
v_skipConstInApp_boxed_2890_ = lean_unbox(v_skipConstInApp_2882_);
v_skipInstances_boxed_2891_ = lean_unbox(v_skipInstances_2883_);
v_res_2892_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet(v_m_2875_, v_inst_2876_, v_inst_2877_, v_inst_2878_, v_pre_2879_, v_post_2880_, v_usedLetOnly_boxed_2889_, v_skipConstInApp_boxed_2890_, v_skipInstances_boxed_2891_, v_x_2884_, v_x_2885_, v_fvars_2886_, v_e_2887_, v_a_2888_);
lean_dec(v_a_2888_);
return v_res_2892_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost(lean_object* v_m_2893_, lean_object* v_inst_2894_, lean_object* v_inst_2895_, lean_object* v_inst_2896_, lean_object* v_pre_2897_, lean_object* v_post_2898_, uint8_t v_usedLetOnly_2899_, uint8_t v_skipConstInApp_2900_, uint8_t v_skipInstances_2901_, lean_object* v_x_2902_, lean_object* v_x_2903_, lean_object* v_e_2904_, lean_object* v_a_2905_){
_start:
{
lean_object* v___x_2906_; 
v___x_2906_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2894_, v_inst_2895_, v_inst_2896_, v_pre_2897_, v_post_2898_, v_usedLetOnly_2899_, v_skipConstInApp_2900_, v_skipInstances_2901_, v_x_2902_, v_x_2903_, v_e_2904_, v_a_2905_);
return v___x_2906_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___boxed(lean_object* v_m_2907_, lean_object* v_inst_2908_, lean_object* v_inst_2909_, lean_object* v_inst_2910_, lean_object* v_pre_2911_, lean_object* v_post_2912_, lean_object* v_usedLetOnly_2913_, lean_object* v_skipConstInApp_2914_, lean_object* v_skipInstances_2915_, lean_object* v_x_2916_, lean_object* v_x_2917_, lean_object* v_e_2918_, lean_object* v_a_2919_){
_start:
{
uint8_t v_usedLetOnly_boxed_2920_; uint8_t v_skipConstInApp_boxed_2921_; uint8_t v_skipInstances_boxed_2922_; lean_object* v_res_2923_; 
v_usedLetOnly_boxed_2920_ = lean_unbox(v_usedLetOnly_2913_);
v_skipConstInApp_boxed_2921_ = lean_unbox(v_skipConstInApp_2914_);
v_skipInstances_boxed_2922_ = lean_unbox(v_skipInstances_2915_);
v_res_2923_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost(v_m_2907_, v_inst_2908_, v_inst_2909_, v_inst_2910_, v_pre_2911_, v_post_2912_, v_usedLetOnly_boxed_2920_, v_skipConstInApp_boxed_2921_, v_skipInstances_boxed_2922_, v_x_2916_, v_x_2917_, v_e_2918_, v_a_2919_);
lean_dec(v_a_2919_);
return v_res_2923_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda(lean_object* v_m_2924_, lean_object* v_inst_2925_, lean_object* v_inst_2926_, lean_object* v_inst_2927_, lean_object* v_pre_2928_, lean_object* v_post_2929_, uint8_t v_usedLetOnly_2930_, uint8_t v_skipConstInApp_2931_, uint8_t v_skipInstances_2932_, lean_object* v_x_2933_, lean_object* v_x_2934_, lean_object* v_fvars_2935_, lean_object* v_e_2936_, lean_object* v_a_2937_){
_start:
{
lean_object* v___x_2938_; 
v___x_2938_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2925_, v_inst_2926_, v_inst_2927_, v_pre_2928_, v_post_2929_, v_usedLetOnly_2930_, v_skipConstInApp_2931_, v_skipInstances_2932_, v_x_2933_, v_x_2934_, v_fvars_2935_, v_e_2936_, v_a_2937_);
return v___x_2938_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___boxed(lean_object* v_m_2939_, lean_object* v_inst_2940_, lean_object* v_inst_2941_, lean_object* v_inst_2942_, lean_object* v_pre_2943_, lean_object* v_post_2944_, lean_object* v_usedLetOnly_2945_, lean_object* v_skipConstInApp_2946_, lean_object* v_skipInstances_2947_, lean_object* v_x_2948_, lean_object* v_x_2949_, lean_object* v_fvars_2950_, lean_object* v_e_2951_, lean_object* v_a_2952_){
_start:
{
uint8_t v_usedLetOnly_boxed_2953_; uint8_t v_skipConstInApp_boxed_2954_; uint8_t v_skipInstances_boxed_2955_; lean_object* v_res_2956_; 
v_usedLetOnly_boxed_2953_ = lean_unbox(v_usedLetOnly_2945_);
v_skipConstInApp_boxed_2954_ = lean_unbox(v_skipConstInApp_2946_);
v_skipInstances_boxed_2955_ = lean_unbox(v_skipInstances_2947_);
v_res_2956_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda(v_m_2939_, v_inst_2940_, v_inst_2941_, v_inst_2942_, v_pre_2943_, v_post_2944_, v_usedLetOnly_boxed_2953_, v_skipConstInApp_boxed_2954_, v_skipInstances_boxed_2955_, v_x_2948_, v_x_2949_, v_fvars_2950_, v_e_2951_, v_a_2952_);
lean_dec(v_a_2952_);
return v_res_2956_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall(lean_object* v_m_2957_, lean_object* v_inst_2958_, lean_object* v_inst_2959_, lean_object* v_inst_2960_, lean_object* v_pre_2961_, lean_object* v_post_2962_, uint8_t v_usedLetOnly_2963_, uint8_t v_skipConstInApp_2964_, uint8_t v_skipInstances_2965_, lean_object* v_x_2966_, lean_object* v_x_2967_, lean_object* v_fvars_2968_, lean_object* v_e_2969_, lean_object* v_a_2970_){
_start:
{
lean_object* v___x_2971_; 
v___x_2971_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_2958_, v_inst_2959_, v_inst_2960_, v_pre_2961_, v_post_2962_, v_usedLetOnly_2963_, v_skipConstInApp_2964_, v_skipInstances_2965_, v_x_2966_, v_x_2967_, v_fvars_2968_, v_e_2969_, v_a_2970_);
return v___x_2971_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___boxed(lean_object* v_m_2972_, lean_object* v_inst_2973_, lean_object* v_inst_2974_, lean_object* v_inst_2975_, lean_object* v_pre_2976_, lean_object* v_post_2977_, lean_object* v_usedLetOnly_2978_, lean_object* v_skipConstInApp_2979_, lean_object* v_skipInstances_2980_, lean_object* v_x_2981_, lean_object* v_x_2982_, lean_object* v_fvars_2983_, lean_object* v_e_2984_, lean_object* v_a_2985_){
_start:
{
uint8_t v_usedLetOnly_boxed_2986_; uint8_t v_skipConstInApp_boxed_2987_; uint8_t v_skipInstances_boxed_2988_; lean_object* v_res_2989_; 
v_usedLetOnly_boxed_2986_ = lean_unbox(v_usedLetOnly_2978_);
v_skipConstInApp_boxed_2987_ = lean_unbox(v_skipConstInApp_2979_);
v_skipInstances_boxed_2988_ = lean_unbox(v_skipInstances_2980_);
v_res_2989_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall(v_m_2972_, v_inst_2973_, v_inst_2974_, v_inst_2975_, v_pre_2976_, v_post_2977_, v_usedLetOnly_boxed_2986_, v_skipConstInApp_boxed_2987_, v_skipInstances_boxed_2988_, v_x_2981_, v_x_2982_, v_fvars_2983_, v_e_2984_, v_a_2985_);
lean_dec(v_a_2985_);
return v_res_2989_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transformWithCache___redArg___lam__0(lean_object* v_x_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_){
_start:
{
lean_object* v___x_2996_; uint8_t v_tag_2997_; 
v___x_2996_ = lean_apply_1(v_x_2990_, lean_box(0));
v_tag_2997_ = 0;
struct lean_results_1 _res = {v___x_2996_, v_tag_2997_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__0___boxed(lean_object* v_x_2998_, lean_object* v___y_2999_, lean_object* v___y_3000_, lean_object* v___y_3001_, lean_object* v___y_3002_, lean_object* v___y_3003_){
_start:
{
lean_object* v_res_3004_; 
{
struct lean_results_1 _res = l_Lean_Meta_transformWithCache___redArg___lam__0(v_x_2998_, v___y_2999_, v___y_3000_, v___y_3001_, v___y_3002_);
v_res_3004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3004_, 0, _res.v0);
}
lean_dec(v___y_3002_);
lean_dec_ref(v___y_3001_);
lean_dec(v___y_3000_);
lean_dec_ref(v___y_2999_);
return v_res_3004_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__1(lean_object* v_inst_3005_, lean_object* v_00_u03b1_3006_, lean_object* v_x_3007_){
_start:
{
lean_object* v___f_3008_; lean_object* v___x_3009_; 
v___f_3008_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3008_, 0, v_x_3007_);
v___x_3009_ = lean_apply_2(v_inst_3005_, lean_box(0), v___f_3008_);
return v___x_3009_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__4(lean_object* v_toPure_3010_, lean_object* v_x_3011_, lean_object* v_toBind_3012_, lean_object* v_inst_3013_, lean_object* v_inst_3014_, lean_object* v_inst_3015_, lean_object* v_pre_3016_, lean_object* v_post_3017_, uint8_t v_usedLetOnly_3018_, uint8_t v_skipConstInApp_3019_, uint8_t v_skipInstances_3020_, lean_object* v_x_3021_, lean_object* v_input_3022_, lean_object* v_ref_3023_){
_start:
{
lean_object* v___f_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; 
lean_inc(v_toBind_3012_);
lean_inc(v_x_3011_);
lean_inc(v_ref_3023_);
v___f_3024_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__4), 5, 4);
lean_closure_set(v___f_3024_, 0, v_toPure_3010_);
lean_closure_set(v___f_3024_, 1, v_ref_3023_);
lean_closure_set(v___f_3024_, 2, v_x_3011_);
lean_closure_set(v___f_3024_, 3, v_toBind_3012_);
v___x_3025_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_3013_, v_inst_3014_, v_inst_3015_, v_pre_3016_, v_post_3017_, v_usedLetOnly_3018_, v_skipConstInApp_3019_, v_skipInstances_3020_, v_x_3021_, v_x_3011_, v_input_3022_, v_ref_3023_);
lean_dec(v_ref_3023_);
v___x_3026_ = lean_apply_4(v_toBind_3012_, lean_box(0), lean_box(0), v___x_3025_, v___f_3024_);
return v___x_3026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__4___boxed(lean_object* v_toPure_3027_, lean_object* v_x_3028_, lean_object* v_toBind_3029_, lean_object* v_inst_3030_, lean_object* v_inst_3031_, lean_object* v_inst_3032_, lean_object* v_pre_3033_, lean_object* v_post_3034_, lean_object* v_usedLetOnly_3035_, lean_object* v_skipConstInApp_3036_, lean_object* v_skipInstances_3037_, lean_object* v_x_3038_, lean_object* v_input_3039_, lean_object* v_ref_3040_){
_start:
{
uint8_t v_usedLetOnly_boxed_3041_; uint8_t v_skipConstInApp_boxed_3042_; uint8_t v_skipInstances_boxed_3043_; lean_object* v_res_3044_; 
v_usedLetOnly_boxed_3041_ = lean_unbox(v_usedLetOnly_3035_);
v_skipConstInApp_boxed_3042_ = lean_unbox(v_skipConstInApp_3036_);
v_skipInstances_boxed_3043_ = lean_unbox(v_skipInstances_3037_);
v_res_3044_ = l_Lean_Meta_transformWithCache___redArg___lam__4(v_toPure_3027_, v_x_3028_, v_toBind_3029_, v_inst_3030_, v_inst_3031_, v_inst_3032_, v_pre_3033_, v_post_3034_, v_usedLetOnly_boxed_3041_, v_skipConstInApp_boxed_3042_, v_skipInstances_boxed_3043_, v_x_3038_, v_input_3039_, v_ref_3040_);
return v_res_3044_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg(lean_object* v_inst_3045_, lean_object* v_inst_3046_, lean_object* v_inst_3047_, lean_object* v_input_3048_, lean_object* v_cache_3049_, lean_object* v_pre_3050_, lean_object* v_post_3051_, uint8_t v_usedLetOnly_3052_, uint8_t v_skipConstInApp_3053_, uint8_t v_skipInstances_3054_){
_start:
{
lean_object* v_x_3055_; lean_object* v_toApplicative_3056_; lean_object* v_toBind_3057_; lean_object* v_toPure_3058_; lean_object* v_x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___f_3065_; lean_object* v___x_3066_; 
v_x_3055_ = lean_box(0);
v_toApplicative_3056_ = lean_ctor_get(v_inst_3045_, 0);
v_toBind_3057_ = lean_ctor_get(v_inst_3045_, 1);
lean_inc_n(v_toBind_3057_, 2);
v_toPure_3058_ = lean_ctor_get(v_toApplicative_3056_, 1);
lean_inc(v_toPure_3058_);
lean_inc_n(v_inst_3046_, 2);
v_x_3059_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__1), 3, 1);
lean_closure_set(v_x_3059_, 0, v_inst_3046_);
v___x_3060_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_3060_, 0, lean_box(0));
lean_closure_set(v___x_3060_, 1, lean_box(0));
lean_closure_set(v___x_3060_, 2, v_cache_3049_);
v___x_3061_ = l_Lean_Meta_transformWithCache___redArg___lam__1(v_inst_3046_, lean_box(0), v___x_3060_);
v___x_3062_ = lean_box(v_usedLetOnly_3052_);
v___x_3063_ = lean_box(v_skipConstInApp_3053_);
v___x_3064_ = lean_box(v_skipInstances_3054_);
v___f_3065_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__4___boxed), 14, 13);
lean_closure_set(v___f_3065_, 0, v_toPure_3058_);
lean_closure_set(v___f_3065_, 1, v_x_3059_);
lean_closure_set(v___f_3065_, 2, v_toBind_3057_);
lean_closure_set(v___f_3065_, 3, v_inst_3045_);
lean_closure_set(v___f_3065_, 4, v_inst_3046_);
lean_closure_set(v___f_3065_, 5, v_inst_3047_);
lean_closure_set(v___f_3065_, 6, v_pre_3050_);
lean_closure_set(v___f_3065_, 7, v_post_3051_);
lean_closure_set(v___f_3065_, 8, v___x_3062_);
lean_closure_set(v___f_3065_, 9, v___x_3063_);
lean_closure_set(v___f_3065_, 10, v___x_3064_);
lean_closure_set(v___f_3065_, 11, v_x_3055_);
lean_closure_set(v___f_3065_, 12, v_input_3048_);
v___x_3066_ = lean_apply_4(v_toBind_3057_, lean_box(0), lean_box(0), v___x_3061_, v___f_3065_);
return v___x_3066_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___boxed(lean_object* v_inst_3067_, lean_object* v_inst_3068_, lean_object* v_inst_3069_, lean_object* v_input_3070_, lean_object* v_cache_3071_, lean_object* v_pre_3072_, lean_object* v_post_3073_, lean_object* v_usedLetOnly_3074_, lean_object* v_skipConstInApp_3075_, lean_object* v_skipInstances_3076_){
_start:
{
uint8_t v_usedLetOnly_boxed_3077_; uint8_t v_skipConstInApp_boxed_3078_; uint8_t v_skipInstances_boxed_3079_; lean_object* v_res_3080_; 
v_usedLetOnly_boxed_3077_ = lean_unbox(v_usedLetOnly_3074_);
v_skipConstInApp_boxed_3078_ = lean_unbox(v_skipConstInApp_3075_);
v_skipInstances_boxed_3079_ = lean_unbox(v_skipInstances_3076_);
v_res_3080_ = l_Lean_Meta_transformWithCache___redArg(v_inst_3067_, v_inst_3068_, v_inst_3069_, v_input_3070_, v_cache_3071_, v_pre_3072_, v_post_3073_, v_usedLetOnly_boxed_3077_, v_skipConstInApp_boxed_3078_, v_skipInstances_boxed_3079_);
return v_res_3080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache(lean_object* v_m_3081_, lean_object* v_inst_3082_, lean_object* v_inst_3083_, lean_object* v_inst_3084_, lean_object* v_input_3085_, lean_object* v_cache_3086_, lean_object* v_pre_3087_, lean_object* v_post_3088_, uint8_t v_usedLetOnly_3089_, uint8_t v_skipConstInApp_3090_, uint8_t v_skipInstances_3091_){
_start:
{
lean_object* v_x_3092_; lean_object* v_toApplicative_3093_; lean_object* v_toBind_3094_; lean_object* v_toPure_3095_; lean_object* v_x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; lean_object* v___x_3101_; lean_object* v___f_3102_; lean_object* v___x_3103_; 
v_x_3092_ = lean_box(0);
v_toApplicative_3093_ = lean_ctor_get(v_inst_3082_, 0);
v_toBind_3094_ = lean_ctor_get(v_inst_3082_, 1);
lean_inc_n(v_toBind_3094_, 2);
v_toPure_3095_ = lean_ctor_get(v_toApplicative_3093_, 1);
lean_inc(v_toPure_3095_);
lean_inc_n(v_inst_3083_, 2);
v_x_3096_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__1), 3, 1);
lean_closure_set(v_x_3096_, 0, v_inst_3083_);
v___x_3097_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_3097_, 0, lean_box(0));
lean_closure_set(v___x_3097_, 1, lean_box(0));
lean_closure_set(v___x_3097_, 2, v_cache_3086_);
v___x_3098_ = l_Lean_Meta_transformWithCache___redArg___lam__1(v_inst_3083_, lean_box(0), v___x_3097_);
v___x_3099_ = lean_box(v_usedLetOnly_3089_);
v___x_3100_ = lean_box(v_skipConstInApp_3090_);
v___x_3101_ = lean_box(v_skipInstances_3091_);
v___f_3102_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__4___boxed), 14, 13);
lean_closure_set(v___f_3102_, 0, v_toPure_3095_);
lean_closure_set(v___f_3102_, 1, v_x_3096_);
lean_closure_set(v___f_3102_, 2, v_toBind_3094_);
lean_closure_set(v___f_3102_, 3, v_inst_3082_);
lean_closure_set(v___f_3102_, 4, v_inst_3083_);
lean_closure_set(v___f_3102_, 5, v_inst_3084_);
lean_closure_set(v___f_3102_, 6, v_pre_3087_);
lean_closure_set(v___f_3102_, 7, v_post_3088_);
lean_closure_set(v___f_3102_, 8, v___x_3099_);
lean_closure_set(v___f_3102_, 9, v___x_3100_);
lean_closure_set(v___f_3102_, 10, v___x_3101_);
lean_closure_set(v___f_3102_, 11, v_x_3092_);
lean_closure_set(v___f_3102_, 12, v_input_3085_);
v___x_3103_ = lean_apply_4(v_toBind_3094_, lean_box(0), lean_box(0), v___x_3098_, v___f_3102_);
return v___x_3103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___boxed(lean_object* v_m_3104_, lean_object* v_inst_3105_, lean_object* v_inst_3106_, lean_object* v_inst_3107_, lean_object* v_input_3108_, lean_object* v_cache_3109_, lean_object* v_pre_3110_, lean_object* v_post_3111_, lean_object* v_usedLetOnly_3112_, lean_object* v_skipConstInApp_3113_, lean_object* v_skipInstances_3114_){
_start:
{
uint8_t v_usedLetOnly_boxed_3115_; uint8_t v_skipConstInApp_boxed_3116_; uint8_t v_skipInstances_boxed_3117_; lean_object* v_res_3118_; 
v_usedLetOnly_boxed_3115_ = lean_unbox(v_usedLetOnly_3112_);
v_skipConstInApp_boxed_3116_ = lean_unbox(v_skipConstInApp_3113_);
v_skipInstances_boxed_3117_ = lean_unbox(v_skipInstances_3114_);
v_res_3118_ = l_Lean_Meta_transformWithCache(v_m_3104_, v_inst_3105_, v_inst_3106_, v_inst_3107_, v_input_3108_, v_cache_3109_, v_pre_3110_, v_post_3111_, v_usedLetOnly_boxed_3115_, v_skipConstInApp_boxed_3116_, v_skipInstances_boxed_3117_);
return v_res_3118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___lam__5(lean_object* v_toPure_3119_, lean_object* v_x_3120_, lean_object* v_toBind_3121_, lean_object* v_inst_3122_, lean_object* v_inst_3123_, lean_object* v_inst_3124_, lean_object* v_pre_3125_, lean_object* v_post_3126_, uint8_t v_usedLetOnly_3127_, uint8_t v_skipConstInApp_3128_, uint8_t v___x_3129_, lean_object* v_x_3130_, lean_object* v_input_3131_, lean_object* v_ref_3132_){
_start:
{
lean_object* v___f_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; 
lean_inc(v_toBind_3121_);
lean_inc(v_x_3120_);
lean_inc(v_ref_3132_);
v___f_3133_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__4), 5, 4);
lean_closure_set(v___f_3133_, 0, v_toPure_3119_);
lean_closure_set(v___f_3133_, 1, v_ref_3132_);
lean_closure_set(v___f_3133_, 2, v_x_3120_);
lean_closure_set(v___f_3133_, 3, v_toBind_3121_);
v___x_3134_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_3122_, v_inst_3123_, v_inst_3124_, v_pre_3125_, v_post_3126_, v_usedLetOnly_3127_, v_skipConstInApp_3128_, v___x_3129_, v_x_3130_, v_x_3120_, v_input_3131_, v_ref_3132_);
lean_dec(v_ref_3132_);
v___x_3135_ = lean_apply_4(v_toBind_3121_, lean_box(0), lean_box(0), v___x_3134_, v___f_3133_);
return v___x_3135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___lam__5___boxed(lean_object* v_toPure_3136_, lean_object* v_x_3137_, lean_object* v_toBind_3138_, lean_object* v_inst_3139_, lean_object* v_inst_3140_, lean_object* v_inst_3141_, lean_object* v_pre_3142_, lean_object* v_post_3143_, lean_object* v_usedLetOnly_3144_, lean_object* v_skipConstInApp_3145_, lean_object* v___x_3146_, lean_object* v_x_3147_, lean_object* v_input_3148_, lean_object* v_ref_3149_){
_start:
{
uint8_t v_usedLetOnly_boxed_3150_; uint8_t v_skipConstInApp_boxed_3151_; uint8_t v___x_115__boxed_3152_; lean_object* v_res_3153_; 
v_usedLetOnly_boxed_3150_ = lean_unbox(v_usedLetOnly_3144_);
v_skipConstInApp_boxed_3151_ = lean_unbox(v_skipConstInApp_3145_);
v___x_115__boxed_3152_ = lean_unbox(v___x_3146_);
v_res_3153_ = l_Lean_Meta_transform___redArg___lam__5(v_toPure_3136_, v_x_3137_, v_toBind_3138_, v_inst_3139_, v_inst_3140_, v_inst_3141_, v_pre_3142_, v_post_3143_, v_usedLetOnly_boxed_3150_, v_skipConstInApp_boxed_3151_, v___x_115__boxed_3152_, v_x_3147_, v_input_3148_, v_ref_3149_);
return v_res_3153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg(lean_object* v_inst_3154_, lean_object* v_inst_3155_, lean_object* v_inst_3156_, lean_object* v_input_3157_, lean_object* v_pre_3158_, lean_object* v_post_3159_, uint8_t v_usedLetOnly_3160_, uint8_t v_skipConstInApp_3161_){
_start:
{
lean_object* v_toApplicative_3162_; lean_object* v_toBind_3163_; lean_object* v_x_3164_; lean_object* v_toPure_3165_; lean_object* v_x_3166_; uint8_t v___x_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; lean_object* v___f_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; lean_object* v___x_3173_; lean_object* v___f_3174_; lean_object* v___x_3175_; lean_object* v___x_3176_; 
v_toApplicative_3162_ = lean_ctor_get(v_inst_3154_, 0);
v_toBind_3163_ = lean_ctor_get(v_inst_3154_, 1);
lean_inc_n(v_toBind_3163_, 3);
v_x_3164_ = lean_box(0);
v_toPure_3165_ = lean_ctor_get(v_toApplicative_3162_, 1);
lean_inc_n(v_toPure_3165_, 2);
lean_inc_n(v_inst_3155_, 2);
v_x_3166_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__1), 3, 1);
lean_closure_set(v_x_3166_, 0, v_inst_3155_);
v___x_3167_ = 0;
v___x_3168_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__2, &l_Lean_Core_transform___redArg___closed__2_once, _init_l_Lean_Core_transform___redArg___closed__2);
v___x_3169_ = l_Lean_Meta_transformWithCache___redArg___lam__1(v_inst_3155_, lean_box(0), v___x_3168_);
v___f_3170_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3170_, 0, v_toPure_3165_);
v___x_3171_ = lean_box(v_usedLetOnly_3160_);
v___x_3172_ = lean_box(v_skipConstInApp_3161_);
v___x_3173_ = lean_box(v___x_3167_);
v___f_3174_ = lean_alloc_closure((void*)(l_Lean_Meta_transform___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_3174_, 0, v_toPure_3165_);
lean_closure_set(v___f_3174_, 1, v_x_3166_);
lean_closure_set(v___f_3174_, 2, v_toBind_3163_);
lean_closure_set(v___f_3174_, 3, v_inst_3154_);
lean_closure_set(v___f_3174_, 4, v_inst_3155_);
lean_closure_set(v___f_3174_, 5, v_inst_3156_);
lean_closure_set(v___f_3174_, 6, v_pre_3158_);
lean_closure_set(v___f_3174_, 7, v_post_3159_);
lean_closure_set(v___f_3174_, 8, v___x_3171_);
lean_closure_set(v___f_3174_, 9, v___x_3172_);
lean_closure_set(v___f_3174_, 10, v___x_3173_);
lean_closure_set(v___f_3174_, 11, v_x_3164_);
lean_closure_set(v___f_3174_, 12, v_input_3157_);
v___x_3175_ = lean_apply_4(v_toBind_3163_, lean_box(0), lean_box(0), v___x_3169_, v___f_3174_);
v___x_3176_ = lean_apply_4(v_toBind_3163_, lean_box(0), lean_box(0), v___x_3175_, v___f_3170_);
return v___x_3176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___boxed(lean_object* v_inst_3177_, lean_object* v_inst_3178_, lean_object* v_inst_3179_, lean_object* v_input_3180_, lean_object* v_pre_3181_, lean_object* v_post_3182_, lean_object* v_usedLetOnly_3183_, lean_object* v_skipConstInApp_3184_){
_start:
{
uint8_t v_usedLetOnly_boxed_3185_; uint8_t v_skipConstInApp_boxed_3186_; lean_object* v_res_3187_; 
v_usedLetOnly_boxed_3185_ = lean_unbox(v_usedLetOnly_3183_);
v_skipConstInApp_boxed_3186_ = lean_unbox(v_skipConstInApp_3184_);
v_res_3187_ = l_Lean_Meta_transform___redArg(v_inst_3177_, v_inst_3178_, v_inst_3179_, v_input_3180_, v_pre_3181_, v_post_3182_, v_usedLetOnly_boxed_3185_, v_skipConstInApp_boxed_3186_);
return v_res_3187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform(lean_object* v_m_3188_, lean_object* v_inst_3189_, lean_object* v_inst_3190_, lean_object* v_inst_3191_, lean_object* v_input_3192_, lean_object* v_pre_3193_, lean_object* v_post_3194_, uint8_t v_usedLetOnly_3195_, uint8_t v_skipConstInApp_3196_){
_start:
{
lean_object* v___x_3197_; 
v___x_3197_ = l_Lean_Meta_transform___redArg(v_inst_3189_, v_inst_3190_, v_inst_3191_, v_input_3192_, v_pre_3193_, v_post_3194_, v_usedLetOnly_3195_, v_skipConstInApp_3196_);
return v___x_3197_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___boxed(lean_object* v_m_3198_, lean_object* v_inst_3199_, lean_object* v_inst_3200_, lean_object* v_inst_3201_, lean_object* v_input_3202_, lean_object* v_pre_3203_, lean_object* v_post_3204_, lean_object* v_usedLetOnly_3205_, lean_object* v_skipConstInApp_3206_){
_start:
{
uint8_t v_usedLetOnly_boxed_3207_; uint8_t v_skipConstInApp_boxed_3208_; lean_object* v_res_3209_; 
v_usedLetOnly_boxed_3207_ = lean_unbox(v_usedLetOnly_3205_);
v_skipConstInApp_boxed_3208_ = lean_unbox(v_skipConstInApp_3206_);
v_res_3209_ = l_Lean_Meta_transform(v_m_3198_, v_inst_3199_, v_inst_3200_, v_inst_3201_, v_input_3202_, v_pre_3203_, v_post_3204_, v_usedLetOnly_boxed_3207_, v_skipConstInApp_boxed_3208_);
return v_res_3209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(lean_object* v_e_3210_, lean_object* v___y_3211_){
_start:
{
uint8_t v___x_3213_; 
v___x_3213_ = l_Lean_Expr_hasMVar(v_e_3210_);
if (v___x_3213_ == 0)
{
uint8_t v_tag_3214_; 
v_tag_3214_ = 0;
struct lean_results_1 _res = {v_e_3210_, v_tag_3214_};
return _res;
}
else
{
lean_object* v___x_3215_; lean_object* v_mctx_3216_; lean_object* v___x_3217_; lean_object* v_fst_3218_; lean_object* v_snd_3219_; lean_object* v___x_3220_; lean_object* v_cache_3221_; lean_object* v_zetaDeltaFVarIds_3222_; lean_object* v_postponed_3223_; lean_object* v_diag_3224_; lean_object* v___x_3226_; uint8_t v_isShared_3227_; uint8_t v_isSharedCheck_3233_; 
v___x_3215_ = lean_st_ref_get(v___y_3211_);
v_mctx_3216_ = lean_ctor_get(v___x_3215_, 0);
lean_inc_ref(v_mctx_3216_);
lean_dec(v___x_3215_);
v___x_3217_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_3210_, v_mctx_3216_);
v_fst_3218_ = lean_ctor_get(v___x_3217_, 0);
lean_inc(v_fst_3218_);
v_snd_3219_ = lean_ctor_get(v___x_3217_, 1);
lean_inc(v_snd_3219_);
lean_dec_ref(v___x_3217_);
v___x_3220_ = lean_st_ref_take(v___y_3211_);
v_cache_3221_ = lean_ctor_get(v___x_3220_, 1);
v_zetaDeltaFVarIds_3222_ = lean_ctor_get(v___x_3220_, 2);
v_postponed_3223_ = lean_ctor_get(v___x_3220_, 3);
v_diag_3224_ = lean_ctor_get(v___x_3220_, 4);
v_isSharedCheck_3233_ = !lean_is_exclusive(v___x_3220_);
if (v_isSharedCheck_3233_ == 0)
{
lean_object* v_unused_3234_; 
v_unused_3234_ = lean_ctor_get(v___x_3220_, 0);
lean_dec(v_unused_3234_);
v___x_3226_ = v___x_3220_;
v_isShared_3227_ = v_isSharedCheck_3233_;
goto v_resetjp_3225_;
}
else
{
lean_inc(v_diag_3224_);
lean_inc(v_postponed_3223_);
lean_inc(v_zetaDeltaFVarIds_3222_);
lean_inc(v_cache_3221_);
lean_dec(v___x_3220_);
v___x_3226_ = lean_box(0);
v_isShared_3227_ = v_isSharedCheck_3233_;
goto v_resetjp_3225_;
}
v_resetjp_3225_:
{
lean_object* v___x_3229_; 
if (v_isShared_3227_ == 0)
{
lean_ctor_set(v___x_3226_, 0, v_snd_3219_);
v___x_3229_ = v___x_3226_;
goto v_reusejp_3228_;
}
else
{
lean_object* v_reuseFailAlloc_3232_; 
v_reuseFailAlloc_3232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3232_, 0, v_snd_3219_);
lean_ctor_set(v_reuseFailAlloc_3232_, 1, v_cache_3221_);
lean_ctor_set(v_reuseFailAlloc_3232_, 2, v_zetaDeltaFVarIds_3222_);
lean_ctor_set(v_reuseFailAlloc_3232_, 3, v_postponed_3223_);
lean_ctor_set(v_reuseFailAlloc_3232_, 4, v_diag_3224_);
v___x_3229_ = v_reuseFailAlloc_3232_;
goto v_reusejp_3228_;
}
v_reusejp_3228_:
{
lean_object* v___x_3230_; uint8_t v_tag_3231_; 
v___x_3230_ = lean_st_ref_put(v___y_3211_, v___x_3229_);
v_tag_3231_ = 0;
struct lean_results_1 _res = {v_fst_3218_, v_tag_3231_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg___boxed(lean_object* v_e_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_){
_start:
{
lean_object* v_res_3238_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_e_3235_, v___y_3236_);
v_res_3238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3238_, 0, _res.v0);
}
lean_dec(v___y_3236_);
return v_res_3238_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0(lean_object* v_e_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_e_3239_, v___y_3241_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___boxed(lean_object* v_e_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_){
_start:
{
lean_object* v_res_3253_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0(v_e_3247_, v___y_3248_, v___y_3249_, v___y_3250_, v___y_3251_);
v_res_3253_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3253_, 0, _res.v0);
}
lean_dec(v___y_3251_);
lean_dec_ref(v___y_3250_);
lean_dec(v___y_3249_);
lean_dec_ref(v___y_3248_);
return v_res_3253_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaReduce___lam__0(uint8_t v_zetaHave_3254_, lean_object* v___x_3255_, uint8_t v_zetaDelta_3256_, lean_object* v_fvarId_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_){
_start:
{
lean_object* v___y_3263_; uint8_t v___y_3264_; 
{
struct lean_results_1 _res = l_Lean_FVarId_findDecl_x3f___redArg(v_fvarId_3257_, v___y_3258_);
v___y_3263_ = _res.v0;
v___y_3264_ = _res.v1;
}
if (v___y_3264_ == 0)
{
if (lean_obj_tag(v___y_3263_) == 1)
{
lean_object* v_val_3265_; uint8_t v___y_3267_; 
v_val_3265_ = lean_ctor_get(v___y_3263_, 0);
lean_inc(v_val_3265_);
lean_dec_ref_known(v___y_3263_, 1);
if (v_zetaDelta_3256_ == 0)
{
lean_object* v___x_3273_; uint8_t v___x_3274_; 
v___x_3273_ = l_Lean_LocalDecl_index(v_val_3265_);
v___x_3274_ = lean_nat_dec_lt(v___x_3273_, v___x_3255_);
lean_dec(v___x_3273_);
if (v___x_3274_ == 0)
{
goto v___jp_3270_;
}
else
{
lean_object* v___x_3275_; uint8_t v_tag_3276_; 
lean_dec(v_val_3265_);
v___x_3275_ = lean_box(0);
v_tag_3276_ = 0;
struct lean_results_1 _res = {v___x_3275_, v_tag_3276_};
return _res;
}
}
else
{
goto v___jp_3270_;
}
v___jp_3266_:
{
lean_object* v___x_3268_; uint8_t v_tag_3269_; 
v___x_3268_ = l_Lean_LocalDecl_value_x3f(v_val_3265_, v___y_3267_);
lean_dec(v_val_3265_);
v_tag_3269_ = 0;
struct lean_results_1 _res = {v___x_3268_, v_tag_3269_};
return _res;
}
v___jp_3270_:
{
if (v_zetaHave_3254_ == 0)
{
v___y_3267_ = v_zetaHave_3254_;
goto v___jp_3266_;
}
else
{
lean_object* v___x_3271_; uint8_t v___x_3272_; 
v___x_3271_ = l_Lean_LocalDecl_index(v_val_3265_);
v___x_3272_ = lean_nat_dec_le(v___x_3255_, v___x_3271_);
lean_dec(v___x_3271_);
v___y_3267_ = v___x_3272_;
goto v___jp_3266_;
}
}
}
else
{
lean_object* v___x_3277_; uint8_t v_tag_3278_; 
lean_dec(v___y_3263_);
v___x_3277_ = lean_box(0);
v_tag_3278_ = 0;
struct lean_results_1 _res = {v___x_3277_, v_tag_3278_};
return _res;
}
}
else
{
uint8_t v_tag_3279_; 
v_tag_3279_ = 1;
struct lean_results_1 _res = {v___y_3263_, v_tag_3279_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__0___boxed(lean_object* v_zetaHave_3280_, lean_object* v___x_3281_, lean_object* v_zetaDelta_3282_, lean_object* v_fvarId_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_){
_start:
{
uint8_t v_zetaHave_boxed_3289_; uint8_t v_zetaDelta_boxed_3290_; lean_object* v_res_3291_; 
v_zetaHave_boxed_3289_ = lean_unbox(v_zetaHave_3280_);
v_zetaDelta_boxed_3290_ = lean_unbox(v_zetaDelta_3282_);
{
struct lean_results_1 _res = l_Lean_Meta_zetaReduce___lam__0(v_zetaHave_boxed_3289_, v___x_3281_, v_zetaDelta_boxed_3290_, v_fvarId_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_);
v_res_3291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3291_, 0, _res.v0);
}
lean_dec(v___y_3287_);
lean_dec_ref(v___y_3286_);
lean_dec(v___y_3285_);
lean_dec_ref(v___y_3284_);
lean_dec(v_fvarId_3283_);
lean_dec(v___x_3281_);
return v_res_3291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaReduce___lam__1(lean_object* v_e_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_){
_start:
{
lean_object* v___x_3298_; uint8_t v_tag_3299_; 
v___x_3298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3298_, 0, v_e_3292_);
v_tag_3299_ = 0;
struct lean_results_1 _res = {v___x_3298_, v_tag_3299_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__1___boxed(lean_object* v_e_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_){
_start:
{
lean_object* v_res_3306_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaReduce___lam__1(v_e_3300_, v___y_3301_, v___y_3302_, v___y_3303_, v___y_3304_);
v_res_3306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3306_, 0, _res.v0);
}
lean_dec(v___y_3304_);
lean_dec_ref(v___y_3303_);
lean_dec(v___y_3302_);
lean_dec_ref(v___y_3301_);
return v_res_3306_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaReduce___lam__2(lean_object* v___f_3307_, lean_object* v_e_3308_, lean_object* v___y_3309_, lean_object* v___y_3310_, lean_object* v___y_3311_, lean_object* v___y_3312_){
_start:
{
if (lean_ptr_tag(v_e_3308_) == 1)
{
lean_object* v_fvarId_3314_; lean_object* v___x_3315_; 
v_fvarId_3314_ = lean_ctor_get(v_e_3308_, 0);
lean_inc(v___y_3312_);
lean_inc_ref(v___y_3311_);
lean_inc(v___y_3310_);
lean_inc_ref(v___y_3309_);
lean_inc(v_fvarId_3314_);
v___x_3315_ = lean_apply_6(v___f_3307_, v_fvarId_3314_, v___y_3309_, v___y_3310_, v___y_3311_, v___y_3312_, lean_box(0));
if (lean_ptr_tag(v___x_3315_) == 0)
{
lean_object* v_a_3316_; lean_object* v___x_3318_; uint8_t v_isShared_3319_; uint8_t v_isSharedCheck_3335_; 
v_a_3316_ = lean_ctor_get(v___x_3315_, 0);
v_isSharedCheck_3335_ = !lean_is_exclusive(v___x_3315_);
if (v_isSharedCheck_3335_ == 0)
{
v___x_3318_ = v___x_3315_;
v_isShared_3319_ = v_isSharedCheck_3335_;
goto v_resetjp_3317_;
}
else
{
lean_inc(v_a_3316_);
lean_dec(v___x_3315_);
v___x_3318_ = lean_box(0);
v_isShared_3319_ = v_isSharedCheck_3335_;
goto v_resetjp_3317_;
}
v_resetjp_3317_:
{
if (lean_obj_tag(v_a_3316_) == 1)
{
lean_object* v_val_3320_; lean_object* v___x_3322_; uint8_t v_isShared_3323_; uint8_t v_isSharedCheck_3330_; 
lean_del_object(v___x_3318_);
lean_dec_ref_known(v_e_3308_, 1);
v_val_3320_ = lean_ctor_get(v_a_3316_, 0);
v_isSharedCheck_3330_ = !lean_is_exclusive(v_a_3316_);
if (v_isSharedCheck_3330_ == 0)
{
v___x_3322_ = v_a_3316_;
v_isShared_3323_ = v_isSharedCheck_3330_;
goto v_resetjp_3321_;
}
else
{
lean_inc(v_val_3320_);
lean_dec(v_a_3316_);
v___x_3322_ = lean_box(0);
v_isShared_3323_ = v_isSharedCheck_3330_;
goto v_resetjp_3321_;
}
v_resetjp_3321_:
{
lean_object* v___y_3324_; uint8_t v___y_3325_; lean_object* v___x_3327_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_val_3320_, v___y_3310_);
v___y_3324_ = _res.v0;
v___y_3325_ = _res.v1;
}
if (v_isShared_3323_ == 0)
{
lean_ctor_set(v___x_3322_, 0, v___y_3324_);
v___x_3327_ = v___x_3322_;
goto v_reusejp_3326_;
}
else
{
lean_object* v_reuseFailAlloc_3329_; 
v_reuseFailAlloc_3329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3329_, 0, v___y_3324_);
v___x_3327_ = v_reuseFailAlloc_3329_;
goto v_reusejp_3326_;
}
v_reusejp_3326_:
{
uint8_t v_tag_3328_; 
v_tag_3328_ = 0;
struct lean_results_1 _res = {v___x_3327_, v_tag_3328_};
return _res;
}
}
}
else
{
lean_object* v___x_3332_; 
lean_dec(v_a_3316_);
if (v_isShared_3319_ == 0)
{
lean_ctor_set(v___x_3318_, 0, v_e_3308_);
v___x_3332_ = v___x_3318_;
goto v_reusejp_3331_;
}
else
{
lean_object* v_reuseFailAlloc_3334_; 
v_reuseFailAlloc_3334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3334_, 0, v_e_3308_);
v___x_3332_ = v_reuseFailAlloc_3334_;
goto v_reusejp_3331_;
}
v_reusejp_3331_:
{
uint8_t v_tag_3333_; 
v_tag_3333_ = 0;
struct lean_results_1 _res = {v___x_3332_, v_tag_3333_};
return _res;
}
}
}
}
else
{
lean_object* v_a_3336_; uint8_t v_tag_3337_; 
lean_dec_ref_known(v_e_3308_, 1);
v_a_3336_ = lean_ctor_get(v___x_3315_, 0);
lean_inc(v_a_3336_);
lean_dec_ref_known(v___x_3315_, 1);
v_tag_3337_ = 1;
struct lean_results_1 _res = {v_a_3336_, v_tag_3337_};
return _res;
}
}
else
{
lean_object* v___x_3338_; uint8_t v_tag_3339_; 
lean_dec_ref(v_e_3308_);
lean_dec_ref(v___f_3307_);
v___x_3338_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_3339_ = 0;
struct lean_results_1 _res = {v___x_3338_, v_tag_3339_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__2___boxed(lean_object* v___f_3340_, lean_object* v_e_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_){
_start:
{
lean_object* v_res_3347_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaReduce___lam__2(v___f_3340_, v_e_3341_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_);
v_res_3347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3347_, 0, _res.v0);
}
lean_dec(v___y_3345_);
lean_dec_ref(v___y_3344_);
lean_dec(v___y_3343_);
lean_dec_ref(v___y_3342_);
return v_res_3347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaReduce___lam__4(lean_object* v___f_3348_, lean_object* v_e_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_){
_start:
{
lean_object* v___x_3355_; 
v___x_3355_ = l_Lean_Expr_getAppFn(v_e_3349_);
if (lean_ptr_tag(v___x_3355_) == 1)
{
lean_object* v_fvarId_3356_; lean_object* v___x_3357_; 
v_fvarId_3356_ = lean_ctor_get(v___x_3355_, 0);
lean_inc(v_fvarId_3356_);
lean_dec_ref_known(v___x_3355_, 1);
lean_inc(v___y_3353_);
lean_inc_ref(v___y_3352_);
lean_inc(v___y_3351_);
lean_inc_ref(v___y_3350_);
v___x_3357_ = lean_apply_6(v___f_3348_, v_fvarId_3356_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_, lean_box(0));
if (lean_ptr_tag(v___x_3357_) == 0)
{
lean_object* v_a_3358_; 
v_a_3358_ = lean_ctor_get(v___x_3357_, 0);
lean_inc(v_a_3358_);
lean_dec_ref_known(v___x_3357_, 1);
if (lean_obj_tag(v_a_3358_) == 1)
{
lean_object* v_val_3359_; lean_object* v___x_3361_; uint8_t v_isShared_3362_; uint8_t v_isSharedCheck_3376_; 
v_val_3359_ = lean_ctor_get(v_a_3358_, 0);
v_isSharedCheck_3376_ = !lean_is_exclusive(v_a_3358_);
if (v_isSharedCheck_3376_ == 0)
{
v___x_3361_ = v_a_3358_;
v_isShared_3362_ = v_isSharedCheck_3376_;
goto v_resetjp_3360_;
}
else
{
lean_inc(v_val_3359_);
lean_dec(v_a_3358_);
v___x_3361_ = lean_box(0);
v_isShared_3362_ = v_isSharedCheck_3376_;
goto v_resetjp_3360_;
}
v_resetjp_3360_:
{
lean_object* v___y_3363_; uint8_t v___y_3364_; lean_object* v___y_3366_; uint8_t v___x_3372_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_val_3359_, v___y_3351_);
v___y_3363_ = _res.v0;
v___y_3364_ = _res.v1;
}
v___x_3372_ = l_Lean_Expr_isApp(v_e_3349_);
if (v___x_3372_ == 0)
{
lean_object* v___x_3373_; 
v___x_3373_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_3366_ = v___x_3373_;
goto v___jp_3365_;
}
else
{
lean_object* v___x_3374_; lean_object* v___x_3375_; 
v___x_3374_ = l_Lean_Expr_getAppNumArgs(v_e_3349_);
v___x_3375_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3374_, v_e_3349_);
lean_dec(v___x_3374_);
v___y_3366_ = v___x_3375_;
goto v___jp_3365_;
}
v___jp_3365_:
{
lean_object* v___x_3367_; lean_object* v___x_3369_; 
v___x_3367_ = l_Lean_Expr_beta(v___y_3363_, v___y_3366_);
if (v_isShared_3362_ == 0)
{
lean_ctor_set(v___x_3361_, 0, v___x_3367_);
v___x_3369_ = v___x_3361_;
goto v_reusejp_3368_;
}
else
{
lean_object* v_reuseFailAlloc_3371_; 
v_reuseFailAlloc_3371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3371_, 0, v___x_3367_);
v___x_3369_ = v_reuseFailAlloc_3371_;
goto v_reusejp_3368_;
}
v_reusejp_3368_:
{
uint8_t v_tag_3370_; 
v_tag_3370_ = 0;
struct lean_results_1 _res = {v___x_3369_, v_tag_3370_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3377_; uint8_t v_tag_3378_; 
lean_dec(v_a_3358_);
v___x_3377_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_3378_ = 0;
struct lean_results_1 _res = {v___x_3377_, v_tag_3378_};
return _res;
}
}
else
{
lean_object* v_a_3379_; uint8_t v_tag_3380_; 
v_a_3379_ = lean_ctor_get(v___x_3357_, 0);
lean_inc(v_a_3379_);
lean_dec_ref_known(v___x_3357_, 1);
v_tag_3380_ = 1;
struct lean_results_1 _res = {v_a_3379_, v_tag_3380_};
return _res;
}
}
else
{
lean_object* v___x_3381_; uint8_t v_tag_3382_; 
lean_dec_ref(v___x_3355_);
lean_dec_ref(v___f_3348_);
v___x_3381_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_3382_ = 0;
struct lean_results_1 _res = {v___x_3381_, v_tag_3382_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__4___boxed(lean_object* v___f_3383_, lean_object* v_e_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_){
_start:
{
lean_object* v_res_3390_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaReduce___lam__4(v___f_3383_, v_e_3384_, v___y_3385_, v___y_3386_, v___y_3387_, v___y_3388_);
v_res_3390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3390_, 0, _res.v0);
}
lean_dec(v___y_3388_);
lean_dec_ref(v___y_3387_);
lean_dec(v___y_3386_);
lean_dec_ref(v___y_3385_);
lean_dec_ref(v_e_3384_);
return v_res_3390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_object* v_00_u03b1_3391_, lean_object* v_x_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_){
_start:
{
lean_object* v___x_3398_; uint8_t v_tag_3399_; 
v___x_3398_ = lean_apply_1(v_x_3392_, lean_box(0));
v_tag_3399_ = 0;
struct lean_results_1 _res = {v___x_3398_, v_tag_3399_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0___boxed(lean_object* v_00_u03b1_3400_, lean_object* v_x_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_){
_start:
{
lean_object* v_res_3407_; 
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(v_00_u03b1_3400_, v_x_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_);
v_res_3407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3407_, 0, _res.v0);
}
lean_dec(v___y_3405_);
lean_dec_ref(v___y_3404_);
lean_dec(v___y_3403_);
lean_dec_ref(v___y_3402_);
return v_res_3407_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2(lean_object* v___x_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_){
_start:
{
uint8_t v_tag_3414_; 
v_tag_3414_ = 0;
struct lean_results_1 _res = {v___x_3408_, v_tag_3414_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed(lean_object* v___x_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_){
_start:
{
lean_object* v_res_3421_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2(v___x_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_);
v_res_3421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3421_, 0, _res.v0);
}
lean_dec(v___y_3419_);
lean_dec_ref(v___y_3418_);
lean_dec(v___y_3417_);
lean_dec_ref(v___y_3416_);
return v_res_3421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0(lean_object* v_k_3422_, lean_object* v___y_3423_, lean_object* v_b_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_){
_start:
{
lean_object* v___x_3430_; 
lean_inc(v___y_3428_);
lean_inc_ref(v___y_3427_);
lean_inc(v___y_3426_);
lean_inc_ref(v___y_3425_);
lean_inc(v___y_3423_);
v___x_3430_ = lean_apply_7(v_k_3422_, v_b_3424_, v___y_3423_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3430_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3430_);
lean_dec_ref(v___x_3430_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed(lean_object* v_k_3431_, lean_object* v___y_3432_, lean_object* v_b_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_){
_start:
{
lean_object* v_res_3439_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0(v_k_3431_, v___y_3432_, v_b_3433_, v___y_3434_, v___y_3435_, v___y_3436_, v___y_3437_);
v_res_3439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3439_, 0, _res.v0);
}
lean_dec(v___y_3437_);
lean_dec_ref(v___y_3436_);
lean_dec(v___y_3435_);
lean_dec_ref(v___y_3434_);
lean_dec(v___y_3432_);
return v_res_3439_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(lean_object* v_name_3440_, uint8_t v_bi_3441_, lean_object* v_type_3442_, lean_object* v_k_3443_, uint8_t v_kind_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_){
_start:
{
lean_object* v___f_3451_; lean_object* v___y_3452_; uint8_t v___y_3453_; 
lean_inc(v___y_3445_);
v___f_3451_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3451_, 0, v_k_3443_);
lean_closure_set(v___f_3451_, 1, v___y_3445_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3440_, v_bi_3441_, v_type_3442_, v___f_3451_, v_kind_3444_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_);
v___y_3452_ = _res.v0;
v___y_3453_ = _res.v1;
}
if (v___y_3453_ == 0)
{
struct lean_results_1 _res = {v___y_3452_, v___y_3453_};
return _res;
}
else
{
uint8_t v_tag_3454_; 
v_tag_3454_ = 1;
struct lean_results_1 _res = {v___y_3452_, v_tag_3454_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___boxed(lean_object* v_name_3455_, lean_object* v_bi_3456_, lean_object* v_type_3457_, lean_object* v_k_3458_, lean_object* v_kind_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_){
_start:
{
uint8_t v_bi_boxed_3466_; uint8_t v_kind_boxed_3467_; lean_object* v_res_3468_; 
v_bi_boxed_3466_ = lean_unbox(v_bi_3456_);
v_kind_boxed_3467_ = lean_unbox(v_kind_3459_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_name_3455_, v_bi_boxed_3466_, v_type_3457_, v_k_3458_, v_kind_boxed_3467_, v___y_3460_, v___y_3461_, v___y_3462_, v___y_3463_, v___y_3464_);
v_res_3468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3468_, 0, _res.v0);
}
lean_dec(v___y_3464_);
lean_dec_ref(v___y_3463_);
lean_dec(v___y_3462_);
lean_dec_ref(v___y_3461_);
lean_dec(v___y_3460_);
return v_res_3468_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(lean_object* v_name_3469_, lean_object* v_type_3470_, lean_object* v_val_3471_, lean_object* v_k_3472_, uint8_t v_nondep_3473_, uint8_t v_kind_3474_, lean_object* v___y_3475_, lean_object* v___y_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_){
_start:
{
lean_object* v___f_3481_; lean_object* v___y_3482_; uint8_t v___y_3483_; 
lean_inc(v___y_3475_);
v___f_3481_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3481_, 0, v_k_3472_);
lean_closure_set(v___f_3481_, 1, v___y_3475_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_3469_, v_type_3470_, v_val_3471_, v___f_3481_, v_nondep_3473_, v_kind_3474_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_);
v___y_3482_ = _res.v0;
v___y_3483_ = _res.v1;
}
if (v___y_3483_ == 0)
{
struct lean_results_1 _res = {v___y_3482_, v___y_3483_};
return _res;
}
else
{
uint8_t v_tag_3484_; 
v_tag_3484_ = 1;
struct lean_results_1 _res = {v___y_3482_, v_tag_3484_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg___boxed(lean_object* v_name_3485_, lean_object* v_type_3486_, lean_object* v_val_3487_, lean_object* v_k_3488_, lean_object* v_nondep_3489_, lean_object* v_kind_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_, lean_object* v___y_3493_, lean_object* v___y_3494_, lean_object* v___y_3495_, lean_object* v___y_3496_){
_start:
{
uint8_t v_nondep_boxed_3497_; uint8_t v_kind_boxed_3498_; lean_object* v_res_3499_; 
v_nondep_boxed_3497_ = lean_unbox(v_nondep_3489_);
v_kind_boxed_3498_ = lean_unbox(v_kind_3490_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(v_name_3485_, v_type_3486_, v_val_3487_, v_k_3488_, v_nondep_boxed_3497_, v_kind_boxed_3498_, v___y_3491_, v___y_3492_, v___y_3493_, v___y_3494_, v___y_3495_);
v_res_3499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3499_, 0, _res.v0);
}
lean_dec(v___y_3495_);
lean_dec_ref(v___y_3494_);
lean_dec(v___y_3493_);
lean_dec_ref(v___y_3492_);
lean_dec(v___y_3491_);
return v_res_3499_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(lean_object* v_ref_3500_){
_start:
{
lean_object* v___x_3502_; lean_object* v___x_3503_; uint8_t v_tag_3504_; 
v___x_3502_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_3503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3503_, 0, v_ref_3500_);
lean_ctor_set(v___x_3503_, 1, v___x_3502_);
v_tag_3504_ = 1;
struct lean_results_1 _res = {v___x_3503_, v_tag_3504_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg___boxed(lean_object* v_ref_3505_, lean_object* v___y_3506_){
_start:
{
lean_object* v_res_3507_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_ref_3505_);
v_res_3507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3507_, 0, _res.v0);
}
return v_res_3507_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(lean_object* v_x_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_){
_start:
{
lean_object* v___y_3516_; lean_object* v_toCold_3519_; lean_object* v_currRecDepth_3520_; lean_object* v_ref_3521_; uint16_t v_optionFlags_3522_; uint8_t v_suppressElabErrors_3523_; uint8_t v_checkDeprecated_3524_; uint8_t v_isRecordingDeps_3525_; lean_object* v_maxRecDepth_3531_; lean_object* v___x_3532_; uint8_t v___x_3533_; 
v_toCold_3519_ = lean_ctor_get(v___y_3512_, 0);
v_currRecDepth_3520_ = lean_ctor_get(v___y_3512_, 1);
v_ref_3521_ = lean_ctor_get(v___y_3512_, 2);
v_optionFlags_3522_ = lean_ctor_get_uint16(v___y_3512_, sizeof(void*)*3);
v_suppressElabErrors_3523_ = lean_ctor_get_uint8(v___y_3512_, sizeof(void*)*3 + 2);
v_checkDeprecated_3524_ = lean_ctor_get_uint8(v___y_3512_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3525_ = lean_ctor_get_uint8(v___y_3512_, sizeof(void*)*3 + 4);
v_maxRecDepth_3531_ = lean_ctor_get(v_toCold_3519_, 3);
v___x_3532_ = lean_unsigned_to_nat(0u);
v___x_3533_ = lean_nat_dec_eq(v_maxRecDepth_3531_, v___x_3532_);
if (v___x_3533_ == 0)
{
uint8_t v___x_3534_; 
v___x_3534_ = lean_nat_dec_eq(v_currRecDepth_3520_, v_maxRecDepth_3531_);
if (v___x_3534_ == 0)
{
goto v___jp_3526_;
}
else
{
lean_object* v___x_3535_; 
lean_dec_ref(v_x_3508_);
lean_inc(v_ref_3521_);
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_ref_3521_);
v___x_3535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3535_, 0, _res.v0);
}
v___y_3516_ = v___x_3535_;
goto v___jp_3515_;
}
}
else
{
goto v___jp_3526_;
}
v___jp_3515_:
{
if (lean_ptr_tag(v___y_3516_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3516_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3516_);
lean_dec_ref(v___y_3516_);
return _res;
}
else
{
lean_object* v_a_3517_; uint8_t v_tag_3518_; 
v_a_3517_ = lean_ctor_get(v___y_3516_, 0);
lean_inc(v_a_3517_);
lean_dec_ref_known(v___y_3516_, 1);
v_tag_3518_ = 1;
struct lean_results_1 _res = {v_a_3517_, v_tag_3518_};
return _res;
}
}
v___jp_3526_:
{
lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; 
v___x_3527_ = lean_unsigned_to_nat(1u);
v___x_3528_ = lean_nat_add(v_currRecDepth_3520_, v___x_3527_);
lean_inc(v_ref_3521_);
lean_inc_ref(v_toCold_3519_);
v___x_3529_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3529_, 0, v_toCold_3519_);
lean_ctor_set(v___x_3529_, 1, v___x_3528_);
lean_ctor_set(v___x_3529_, 2, v_ref_3521_);
lean_ctor_set_uint16(v___x_3529_, sizeof(void*)*3, v_optionFlags_3522_);
lean_ctor_set_uint8(v___x_3529_, sizeof(void*)*3 + 2, v_suppressElabErrors_3523_);
lean_ctor_set_uint8(v___x_3529_, sizeof(void*)*3 + 3, v_checkDeprecated_3524_);
lean_ctor_set_uint8(v___x_3529_, sizeof(void*)*3 + 4, v_isRecordingDeps_3525_);
lean_inc(v___y_3513_);
lean_inc(v___y_3511_);
lean_inc_ref(v___y_3510_);
lean_inc(v___y_3509_);
v___x_3530_ = lean_apply_6(v_x_3508_, v___y_3509_, v___y_3510_, v___y_3511_, v___x_3529_, v___y_3513_, lean_box(0));
v___y_3516_ = v___x_3530_;
goto v___jp_3515_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg___boxed(lean_object* v_x_3536_, lean_object* v___y_3537_, lean_object* v___y_3538_, lean_object* v___y_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_){
_start:
{
lean_object* v_res_3543_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(v_x_3536_, v___y_3537_, v___y_3538_, v___y_3539_, v___y_3540_, v___y_3541_);
v_res_3543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3543_, 0, _res.v0);
}
lean_dec(v___y_3541_);
lean_dec_ref(v___y_3540_);
lean_dec(v___y_3539_);
lean_dec_ref(v___y_3538_);
lean_dec(v___y_3537_);
return v_res_3543_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_object* v_00_u03b1_3544_, lean_object* v_x_3545_, lean_object* v___y_3546_, lean_object* v___y_3547_, lean_object* v___y_3548_, lean_object* v___y_3549_){
_start:
{
lean_object* v___x_3551_; uint8_t v_tag_3552_; 
v___x_3551_ = lean_apply_1(v_x_3545_, lean_box(0));
v_tag_3552_ = 0;
struct lean_results_1 _res = {v___x_3551_, v_tag_3552_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0___boxed(lean_object* v_00_u03b1_3553_, lean_object* v_x_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_){
_start:
{
lean_object* v_res_3560_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(v_00_u03b1_3553_, v_x_3554_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_);
v_res_3560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3560_, 0, _res.v0);
}
lean_dec(v___y_3558_);
lean_dec_ref(v___y_3557_);
lean_dec(v___y_3556_);
lean_dec_ref(v___y_3555_);
return v_res_3560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0___boxed(lean_object* v_fvars_3561_, lean_object* v_pre_3562_, lean_object* v_post_3563_, lean_object* v_usedLetOnly_3564_, lean_object* v_skipConstInApp_3565_, lean_object* v_skipInstances_3566_, lean_object* v_body_3567_, lean_object* v_x_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_){
_start:
{
uint8_t v_usedLetOnly_boxed_3575_; uint8_t v_skipConstInApp_boxed_3576_; uint8_t v_skipInstances_boxed_3577_; lean_object* v_res_3578_; 
v_usedLetOnly_boxed_3575_ = lean_unbox(v_usedLetOnly_3564_);
v_skipConstInApp_boxed_3576_ = lean_unbox(v_skipConstInApp_3565_);
v_skipInstances_boxed_3577_ = lean_unbox(v_skipInstances_3566_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0(v_fvars_3561_, v_pre_3562_, v_post_3563_, v_usedLetOnly_boxed_3575_, v_skipConstInApp_boxed_3576_, v_skipInstances_boxed_3577_, v_body_3567_, v_x_3568_, v___y_3569_, v___y_3570_, v___y_3571_, v___y_3572_, v___y_3573_);
v_res_3578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3578_, 0, _res.v0);
}
lean_dec(v___y_3573_);
lean_dec_ref(v___y_3572_);
lean_dec(v___y_3571_);
lean_dec_ref(v___y_3570_);
lean_dec(v___y_3569_);
return v_res_3578_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(lean_object* v_pre_3579_, lean_object* v_post_3580_, uint8_t v_usedLetOnly_3581_, uint8_t v_skipConstInApp_3582_, uint8_t v_skipInstances_3583_, size_t v_sz_3584_, size_t v_i_3585_, lean_object* v_bs_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_){
_start:
{
uint8_t v___x_3593_; 
v___x_3593_ = lean_usize_dec_lt(v_i_3585_, v_sz_3584_);
if (v___x_3593_ == 0)
{
uint8_t v_tag_3594_; 
lean_dec_ref(v_post_3580_);
lean_dec_ref(v_pre_3579_);
v_tag_3594_ = 0;
struct lean_results_1 _res = {v_bs_3586_, v_tag_3594_};
return _res;
}
else
{
lean_object* v_v_3595_; lean_object* v___x_3596_; lean_object* v_bs_x27_3597_; lean_object* v___y_3598_; uint8_t v___y_3599_; 
v_v_3595_ = lean_array_uget(v_bs_3586_, v_i_3585_);
v___x_3596_ = lean_unsigned_to_nat(0u);
v_bs_x27_3597_ = lean_array_uset(v_bs_3586_, v_i_3585_, v___x_3596_);
lean_inc_ref(v_post_3580_);
lean_inc_ref(v_pre_3579_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3579_, v_post_3580_, v_usedLetOnly_3581_, v_skipConstInApp_3582_, v_skipInstances_3583_, v_v_3595_, v___y_3587_, v___y_3588_, v___y_3589_, v___y_3590_, v___y_3591_);
v___y_3598_ = _res.v0;
v___y_3599_ = _res.v1;
}
if (v___y_3599_ == 0)
{
size_t v___x_3600_; size_t v___x_3601_; lean_object* v___x_3602_; 
v___x_3600_ = ((size_t)1ULL);
v___x_3601_ = lean_usize_add(v_i_3585_, v___x_3600_);
v___x_3602_ = lean_array_uset(v_bs_x27_3597_, v_i_3585_, v___y_3598_);
v_i_3585_ = v___x_3601_;
v_bs_3586_ = v___x_3602_;
goto _start;
}
else
{
uint8_t v_tag_3605_; 
lean_dec_ref(v_bs_x27_3597_);
lean_dec_ref(v_post_3580_);
lean_dec_ref(v_pre_3579_);
v_tag_3605_ = 1;
struct lean_results_1 _res = {v___y_3598_, v_tag_3605_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(lean_object* v_pre_3606_, lean_object* v_post_3607_, uint8_t v_usedLetOnly_3608_, uint8_t v_skipConstInApp_3609_, uint8_t v_skipInstances_3610_, lean_object* v_e_3611_, lean_object* v_a_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_){
_start:
{
lean_object* v___x_3618_; 
lean_inc_ref(v_post_3607_);
lean_inc(v___y_3616_);
lean_inc_ref(v___y_3615_);
lean_inc(v___y_3614_);
lean_inc_ref(v___y_3613_);
lean_inc_ref(v_e_3611_);
v___x_3618_ = lean_apply_6(v_post_3607_, v_e_3611_, v___y_3613_, v___y_3614_, v___y_3615_, v___y_3616_, lean_box(0));
if (lean_ptr_tag(v___x_3618_) == 0)
{
lean_object* v_a_3619_; 
v_a_3619_ = lean_ctor_get(v___x_3618_, 0);
lean_inc(v_a_3619_);
lean_dec_ref_known(v___x_3618_, 1);
switch(lean_obj_tag(v_a_3619_))
{
case 0:
{
lean_object* v_e_3620_; uint8_t v_tag_3621_; 
lean_dec_ref(v_e_3611_);
lean_dec_ref(v_post_3607_);
lean_dec_ref(v_pre_3606_);
v_e_3620_ = lean_ctor_get(v_a_3619_, 0);
lean_inc_ref(v_e_3620_);
lean_dec_ref_known(v_a_3619_, 1);
v_tag_3621_ = 0;
struct lean_results_1 _res = {v_e_3620_, v_tag_3621_};
return _res;
}
case 1:
{
lean_object* v_e_3622_; 
lean_dec_ref(v_e_3611_);
v_e_3622_ = lean_ctor_get(v_a_3619_, 0);
lean_inc_ref(v_e_3622_);
lean_dec_ref_known(v_a_3619_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3606_, v_post_3607_, v_usedLetOnly_3608_, v_skipConstInApp_3609_, v_skipInstances_3610_, v_e_3622_, v_a_3612_, v___y_3613_, v___y_3614_, v___y_3615_, v___y_3616_);
}
case 2:
{
lean_object* v_e_x3f_3625_; 
lean_dec_ref(v_post_3607_);
lean_dec_ref(v_pre_3606_);
v_e_x3f_3625_ = lean_ctor_get(v_a_3619_, 0);
lean_inc(v_e_x3f_3625_);
lean_dec_ref_known(v_a_3619_, 1);
if (!lean_is_scalar(v_e_x3f_3625_))
{
lean_object* v_val_3627_; uint8_t v_tag_3628_; 
lean_dec_ref(v_e_3611_);
v_val_3627_ = lean_ctor_get(v_e_x3f_3625_, 0);
lean_inc(v_val_3627_);
lean_dec_ref_known(v_e_x3f_3625_, 1);
v_tag_3628_ = 0;
struct lean_results_1 _res = {v_val_3627_, v_tag_3628_};
return _res;
}
else
{
uint8_t v_tag_3626_; 
v_tag_3626_ = 0;
struct lean_results_1 _res = {v_e_3611_, v_tag_3626_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_a_3629_; uint8_t v_tag_3630_; 
lean_dec_ref(v_e_3611_);
lean_dec_ref(v_post_3607_);
lean_dec_ref(v_pre_3606_);
v_a_3629_ = lean_ctor_get(v___x_3618_, 0);
lean_inc(v_a_3629_);
lean_dec_ref_known(v___x_3618_, 1);
v_tag_3630_ = 1;
struct lean_results_1 _res = {v_a_3629_, v_tag_3630_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0(lean_object* v_pre_3631_, lean_object* v_post_3632_, uint8_t v_usedLetOnly_3633_, uint8_t v_skipConstInApp_3634_, uint8_t v_skipInstances_3635_, lean_object* v___x_3636_, lean_object* v___y_3637_, lean_object* v_b_3638_, lean_object* v_a_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_){
_start:
{
lean_object* v___y_3645_; uint8_t v___y_3646_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3631_, v_post_3632_, v_usedLetOnly_3633_, v_skipConstInApp_3634_, v_skipInstances_3635_, v___x_3636_, v___y_3637_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_);
v___y_3645_ = _res.v0;
v___y_3646_ = _res.v1;
}
if (v___y_3646_ == 0)
{
lean_object* v___x_3647_; lean_object* v___x_3648_; uint8_t v_tag_3649_; 
v___x_3647_ = lean_array_fset(v_b_3638_, v_a_3639_, v___y_3645_);
v___x_3648_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3648_, 0, v___x_3647_);
v_tag_3649_ = 0;
struct lean_results_1 _res = {v___x_3648_, v_tag_3649_};
return _res;
}
else
{
uint8_t v_tag_3650_; 
lean_dec_ref(v_b_3638_);
v_tag_3650_ = 1;
struct lean_results_1 _res = {v___y_3645_, v_tag_3650_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed(lean_object* v_pre_3651_, lean_object* v_post_3652_, lean_object* v_usedLetOnly_3653_, lean_object* v_skipConstInApp_3654_, lean_object* v_skipInstances_3655_, lean_object* v___x_3656_, lean_object* v___y_3657_, lean_object* v_b_3658_, lean_object* v_a_3659_, lean_object* v___y_3660_, lean_object* v___y_3661_, lean_object* v___y_3662_, lean_object* v___y_3663_, lean_object* v___y_3664_){
_start:
{
uint8_t v_usedLetOnly_boxed_3665_; uint8_t v_skipConstInApp_boxed_3666_; uint8_t v_skipInstances_boxed_3667_; lean_object* v_res_3668_; 
v_usedLetOnly_boxed_3665_ = lean_unbox(v_usedLetOnly_3653_);
v_skipConstInApp_boxed_3666_ = lean_unbox(v_skipConstInApp_3654_);
v_skipInstances_boxed_3667_ = lean_unbox(v_skipInstances_3655_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0(v_pre_3651_, v_post_3652_, v_usedLetOnly_boxed_3665_, v_skipConstInApp_boxed_3666_, v_skipInstances_boxed_3667_, v___x_3656_, v___y_3657_, v_b_3658_, v_a_3659_, v___y_3660_, v___y_3661_, v___y_3662_, v___y_3663_);
v_res_3668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3668_, 0, _res.v0);
}
lean_dec(v___y_3663_);
lean_dec_ref(v___y_3662_);
lean_dec(v___y_3661_);
lean_dec_ref(v___y_3660_);
lean_dec(v_a_3659_);
lean_dec(v___y_3657_);
return v_res_3668_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(lean_object* v_upperBound_3669_, lean_object* v___x_3670_, lean_object* v_pre_3671_, lean_object* v_post_3672_, uint8_t v_usedLetOnly_3673_, uint8_t v_skipConstInApp_3674_, uint8_t v_skipInstances_3675_, lean_object* v_a_3676_, lean_object* v_b_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_, lean_object* v___y_3682_){
_start:
{
lean_object* v___y_3685_; uint8_t v___x_3697_; 
v___x_3697_ = lean_nat_dec_lt(v_a_3676_, v_upperBound_3669_);
if (v___x_3697_ == 0)
{
uint8_t v_tag_3698_; 
lean_dec(v_a_3676_);
lean_dec_ref(v_post_3672_);
lean_dec_ref(v_pre_3671_);
v_tag_3698_ = 0;
struct lean_results_1 _res = {v_b_3677_, v_tag_3698_};
return _res;
}
else
{
lean_object* v___x_3699_; lean_object* v___x_3700_; uint8_t v___x_3701_; 
v___x_3699_ = lean_array_fget_borrowed(v_b_3677_, v_a_3676_);
v___x_3700_ = lean_array_get_size(v___x_3670_);
v___x_3701_ = lean_nat_dec_lt(v_a_3676_, v___x_3700_);
if (v___x_3701_ == 0)
{
lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___f_3705_; 
lean_inc(v___x_3699_);
v___x_3702_ = lean_box(v_usedLetOnly_3673_);
v___x_3703_ = lean_box(v_skipConstInApp_3674_);
v___x_3704_ = lean_box(v_skipInstances_3675_);
lean_inc(v_a_3676_);
lean_inc(v___y_3678_);
lean_inc_ref(v_post_3672_);
lean_inc_ref(v_pre_3671_);
v___f_3705_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_3705_, 0, v_pre_3671_);
lean_closure_set(v___f_3705_, 1, v_post_3672_);
lean_closure_set(v___f_3705_, 2, v___x_3702_);
lean_closure_set(v___f_3705_, 3, v___x_3703_);
lean_closure_set(v___f_3705_, 4, v___x_3704_);
lean_closure_set(v___f_3705_, 5, v___x_3699_);
lean_closure_set(v___f_3705_, 6, v___y_3678_);
lean_closure_set(v___f_3705_, 7, v_b_3677_);
lean_closure_set(v___f_3705_, 8, v_a_3676_);
v___y_3685_ = v___f_3705_;
goto v___jp_3684_;
}
else
{
lean_object* v___x_3706_; uint8_t v_isInstance_3707_; 
v___x_3706_ = lean_array_fget_borrowed(v___x_3670_, v_a_3676_);
v_isInstance_3707_ = lean_ctor_get_uint8(v___x_3706_, sizeof(void*)*1 + 4);
if (v_isInstance_3707_ == 0)
{
lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___f_3711_; 
lean_inc(v___x_3699_);
v___x_3708_ = lean_box(v_usedLetOnly_3673_);
v___x_3709_ = lean_box(v_skipConstInApp_3674_);
v___x_3710_ = lean_box(v_skipInstances_3675_);
lean_inc(v_a_3676_);
lean_inc(v___y_3678_);
lean_inc_ref(v_post_3672_);
lean_inc_ref(v_pre_3671_);
v___f_3711_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_3711_, 0, v_pre_3671_);
lean_closure_set(v___f_3711_, 1, v_post_3672_);
lean_closure_set(v___f_3711_, 2, v___x_3708_);
lean_closure_set(v___f_3711_, 3, v___x_3709_);
lean_closure_set(v___f_3711_, 4, v___x_3710_);
lean_closure_set(v___f_3711_, 5, v___x_3699_);
lean_closure_set(v___f_3711_, 6, v___y_3678_);
lean_closure_set(v___f_3711_, 7, v_b_3677_);
lean_closure_set(v___f_3711_, 8, v_a_3676_);
v___y_3685_ = v___f_3711_;
goto v___jp_3684_;
}
else
{
lean_object* v___x_3712_; lean_object* v___f_3713_; 
v___x_3712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3712_, 0, v_b_3677_);
v___f_3713_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_3713_, 0, v___x_3712_);
v___y_3685_ = v___f_3713_;
goto v___jp_3684_;
}
}
}
v___jp_3684_:
{
lean_object* v___x_3686_; 
lean_inc(v___y_3682_);
lean_inc_ref(v___y_3681_);
lean_inc(v___y_3680_);
lean_inc_ref(v___y_3679_);
v___x_3686_ = lean_apply_5(v___y_3685_, v___y_3679_, v___y_3680_, v___y_3681_, v___y_3682_, lean_box(0));
if (lean_ptr_tag(v___x_3686_) == 0)
{
lean_object* v_a_3687_; 
v_a_3687_ = lean_ctor_get(v___x_3686_, 0);
lean_inc(v_a_3687_);
lean_dec_ref_known(v___x_3686_, 1);
if (lean_obj_tag(v_a_3687_) == 0)
{
lean_object* v_a_3688_; uint8_t v_tag_3689_; 
lean_dec(v_a_3676_);
lean_dec_ref(v_post_3672_);
lean_dec_ref(v_pre_3671_);
v_a_3688_ = lean_ctor_get(v_a_3687_, 0);
lean_inc(v_a_3688_);
lean_dec_ref_known(v_a_3687_, 1);
v_tag_3689_ = 0;
struct lean_results_1 _res = {v_a_3688_, v_tag_3689_};
return _res;
}
else
{
lean_object* v_a_3690_; lean_object* v___x_3691_; lean_object* v___x_3692_; 
v_a_3690_ = lean_ctor_get(v_a_3687_, 0);
lean_inc(v_a_3690_);
lean_dec_ref_known(v_a_3687_, 1);
v___x_3691_ = lean_unsigned_to_nat(1u);
v___x_3692_ = lean_nat_add(v_a_3676_, v___x_3691_);
lean_dec(v_a_3676_);
v_a_3676_ = v___x_3692_;
v_b_3677_ = v_a_3690_;
goto _start;
}
}
else
{
lean_object* v_a_3695_; uint8_t v_tag_3696_; 
lean_dec(v_a_3676_);
lean_dec_ref(v_post_3672_);
lean_dec_ref(v_pre_3671_);
v_a_3695_ = lean_ctor_get(v___x_3686_, 0);
lean_inc(v_a_3695_);
lean_dec_ref_known(v___x_3686_, 1);
v_tag_3696_ = 1;
struct lean_results_1 _res = {v_a_3695_, v_tag_3696_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0(lean_object* v_fvars_3714_, lean_object* v_pre_3715_, lean_object* v_post_3716_, uint8_t v_usedLetOnly_3717_, uint8_t v_skipConstInApp_3718_, uint8_t v_skipInstances_3719_, lean_object* v_body_3720_, lean_object* v_x_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_){
_start:
{
lean_object* v___x_3728_; 
v___x_3728_ = lean_array_push(v_fvars_3714_, v_x_3721_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(v_pre_3715_, v_post_3716_, v_usedLetOnly_3717_, v_skipConstInApp_3718_, v_skipInstances_3719_, v___x_3728_, v_body_3720_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0___boxed(lean_object* v_fvars_3731_, lean_object* v_pre_3732_, lean_object* v_post_3733_, lean_object* v_usedLetOnly_3734_, lean_object* v_skipConstInApp_3735_, lean_object* v_skipInstances_3736_, lean_object* v_body_3737_, lean_object* v_x_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_){
_start:
{
uint8_t v_usedLetOnly_boxed_3745_; uint8_t v_skipConstInApp_boxed_3746_; uint8_t v_skipInstances_boxed_3747_; lean_object* v_res_3748_; 
v_usedLetOnly_boxed_3745_ = lean_unbox(v_usedLetOnly_3734_);
v_skipConstInApp_boxed_3746_ = lean_unbox(v_skipConstInApp_3735_);
v_skipInstances_boxed_3747_ = lean_unbox(v_skipInstances_3736_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0(v_fvars_3731_, v_pre_3732_, v_post_3733_, v_usedLetOnly_boxed_3745_, v_skipConstInApp_boxed_3746_, v_skipInstances_boxed_3747_, v_body_3737_, v_x_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_);
v_res_3748_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3748_, 0, _res.v0);
}
lean_dec(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec(v___y_3741_);
lean_dec_ref(v___y_3740_);
lean_dec(v___y_3739_);
return v_res_3748_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(lean_object* v_pre_3749_, lean_object* v_post_3750_, uint8_t v_usedLetOnly_3751_, uint8_t v_skipConstInApp_3752_, uint8_t v_skipInstances_3753_, lean_object* v_fvars_3754_, lean_object* v_e_3755_, lean_object* v_a_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_){
_start:
{
if (lean_ptr_tag(v_e_3755_) == 6)
{
lean_object* v_binderName_3762_; lean_object* v_binderType_3763_; lean_object* v_body_3764_; uint8_t v_binderInfo_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___f_3769_; lean_object* v___x_3770_; lean_object* v___y_3771_; uint8_t v___y_3772_; 
v_binderName_3762_ = lean_ctor_get(v_e_3755_, 0);
lean_inc(v_binderName_3762_);
v_binderType_3763_ = lean_ctor_get(v_e_3755_, 1);
lean_inc_ref(v_binderType_3763_);
v_body_3764_ = lean_ctor_get(v_e_3755_, 2);
lean_inc_ref(v_body_3764_);
v_binderInfo_3765_ = lean_ctor_get_uint8(v_e_3755_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_3755_, 3);
v___x_3766_ = lean_box(v_usedLetOnly_3751_);
v___x_3767_ = lean_box(v_skipConstInApp_3752_);
v___x_3768_ = lean_box(v_skipInstances_3753_);
lean_inc_ref(v_post_3750_);
lean_inc_ref(v_pre_3749_);
lean_inc_ref(v_fvars_3754_);
v___f_3769_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0___boxed), 14, 7);
lean_closure_set(v___f_3769_, 0, v_fvars_3754_);
lean_closure_set(v___f_3769_, 1, v_pre_3749_);
lean_closure_set(v___f_3769_, 2, v_post_3750_);
lean_closure_set(v___f_3769_, 3, v___x_3766_);
lean_closure_set(v___f_3769_, 4, v___x_3767_);
lean_closure_set(v___f_3769_, 5, v___x_3768_);
lean_closure_set(v___f_3769_, 6, v_body_3764_);
v___x_3770_ = lean_expr_instantiate_rev(v_binderType_3763_, v_fvars_3754_);
lean_dec_ref(v_fvars_3754_);
lean_dec_ref(v_binderType_3763_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3749_, v_post_3750_, v_usedLetOnly_3751_, v_skipConstInApp_3752_, v_skipInstances_3753_, v___x_3770_, v_a_3756_, v___y_3757_, v___y_3758_, v___y_3759_, v___y_3760_);
v___y_3771_ = _res.v0;
v___y_3772_ = _res.v1;
}
if (v___y_3772_ == 0)
{
uint8_t v___x_3773_; 
v___x_3773_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_binderName_3762_, v_binderInfo_3765_, v___y_3771_, v___f_3769_, v___x_3773_, v_a_3756_, v___y_3757_, v___y_3758_, v___y_3759_, v___y_3760_);
}
else
{
lean_dec_ref(v___f_3769_);
lean_dec(v_binderName_3762_);
struct lean_results_1 _res = {v___y_3771_, v___y_3772_};
return _res;
}
}
else
{
lean_object* v___x_3776_; lean_object* v___y_3777_; uint8_t v___y_3778_; 
v___x_3776_ = lean_expr_instantiate_rev(v_e_3755_, v_fvars_3754_);
lean_dec_ref(v_e_3755_);
lean_inc_ref(v_post_3750_);
lean_inc_ref(v_pre_3749_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3749_, v_post_3750_, v_usedLetOnly_3751_, v_skipConstInApp_3752_, v_skipInstances_3753_, v___x_3776_, v_a_3756_, v___y_3757_, v___y_3758_, v___y_3759_, v___y_3760_);
v___y_3777_ = _res.v0;
v___y_3778_ = _res.v1;
}
if (v___y_3778_ == 0)
{
uint8_t v___x_3779_; uint8_t v___x_3780_; uint8_t v___x_3781_; lean_object* v___y_3782_; uint8_t v___y_3783_; 
v___x_3779_ = 0;
v___x_3780_ = 1;
v___x_3781_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_fvars_3754_, v___y_3777_, v___x_3779_, v_usedLetOnly_3751_, v___x_3779_, v___x_3780_, v___x_3781_, v___y_3757_, v___y_3758_, v___y_3759_, v___y_3760_);
v___y_3782_ = _res.v0;
v___y_3783_ = _res.v1;
}
lean_dec_ref(v_fvars_3754_);
if (v___y_3783_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3749_, v_post_3750_, v_usedLetOnly_3751_, v_skipConstInApp_3752_, v_skipInstances_3753_, v___y_3782_, v_a_3756_, v___y_3757_, v___y_3758_, v___y_3759_, v___y_3760_);
}
else
{
lean_dec_ref(v_post_3750_);
lean_dec_ref(v_pre_3749_);
struct lean_results_1 _res = {v___y_3782_, v___y_3783_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_3754_);
lean_dec_ref(v_post_3750_);
lean_dec_ref(v_pre_3749_);
struct lean_results_1 _res = {v___y_3777_, v___y_3778_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0(lean_object* v_fvars_3786_, lean_object* v_pre_3787_, lean_object* v_post_3788_, uint8_t v_usedLetOnly_3789_, uint8_t v_skipConstInApp_3790_, uint8_t v_skipInstances_3791_, lean_object* v_body_3792_, lean_object* v_x_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_){
_start:
{
lean_object* v___x_3800_; 
v___x_3800_ = lean_array_push(v_fvars_3786_, v_x_3793_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(v_pre_3787_, v_post_3788_, v_usedLetOnly_3789_, v_skipConstInApp_3790_, v_skipInstances_3791_, v___x_3800_, v_body_3792_, v___y_3794_, v___y_3795_, v___y_3796_, v___y_3797_, v___y_3798_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0___boxed(lean_object* v_fvars_3803_, lean_object* v_pre_3804_, lean_object* v_post_3805_, lean_object* v_usedLetOnly_3806_, lean_object* v_skipConstInApp_3807_, lean_object* v_skipInstances_3808_, lean_object* v_body_3809_, lean_object* v_x_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_){
_start:
{
uint8_t v_usedLetOnly_boxed_3817_; uint8_t v_skipConstInApp_boxed_3818_; uint8_t v_skipInstances_boxed_3819_; lean_object* v_res_3820_; 
v_usedLetOnly_boxed_3817_ = lean_unbox(v_usedLetOnly_3806_);
v_skipConstInApp_boxed_3818_ = lean_unbox(v_skipConstInApp_3807_);
v_skipInstances_boxed_3819_ = lean_unbox(v_skipInstances_3808_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0(v_fvars_3803_, v_pre_3804_, v_post_3805_, v_usedLetOnly_boxed_3817_, v_skipConstInApp_boxed_3818_, v_skipInstances_boxed_3819_, v_body_3809_, v_x_3810_, v___y_3811_, v___y_3812_, v___y_3813_, v___y_3814_, v___y_3815_);
v_res_3820_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3820_, 0, _res.v0);
}
lean_dec(v___y_3815_);
lean_dec_ref(v___y_3814_);
lean_dec(v___y_3813_);
lean_dec_ref(v___y_3812_);
lean_dec(v___y_3811_);
return v_res_3820_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(lean_object* v_pre_3821_, lean_object* v_post_3822_, uint8_t v_usedLetOnly_3823_, uint8_t v_skipConstInApp_3824_, uint8_t v_skipInstances_3825_, lean_object* v_fvars_3826_, lean_object* v_e_3827_, lean_object* v_a_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_){
_start:
{
if (lean_ptr_tag(v_e_3827_) == 8)
{
lean_object* v_declName_3834_; lean_object* v_type_3835_; lean_object* v_value_3836_; lean_object* v_body_3837_; uint8_t v_nondep_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; lean_object* v___f_3842_; lean_object* v___x_3843_; lean_object* v___y_3844_; uint8_t v___y_3845_; 
v_declName_3834_ = lean_ctor_get(v_e_3827_, 0);
lean_inc(v_declName_3834_);
v_type_3835_ = lean_ctor_get(v_e_3827_, 1);
lean_inc_ref(v_type_3835_);
v_value_3836_ = lean_ctor_get(v_e_3827_, 2);
lean_inc_ref(v_value_3836_);
v_body_3837_ = lean_ctor_get(v_e_3827_, 3);
lean_inc_ref(v_body_3837_);
v_nondep_3838_ = lean_ctor_get_uint8(v_e_3827_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_3827_, 4);
v___x_3839_ = lean_box(v_usedLetOnly_3823_);
v___x_3840_ = lean_box(v_skipConstInApp_3824_);
v___x_3841_ = lean_box(v_skipInstances_3825_);
lean_inc_ref_n(v_post_3822_, 2);
lean_inc_ref_n(v_pre_3821_, 2);
lean_inc_ref(v_fvars_3826_);
v___f_3842_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0___boxed), 14, 7);
lean_closure_set(v___f_3842_, 0, v_fvars_3826_);
lean_closure_set(v___f_3842_, 1, v_pre_3821_);
lean_closure_set(v___f_3842_, 2, v_post_3822_);
lean_closure_set(v___f_3842_, 3, v___x_3839_);
lean_closure_set(v___f_3842_, 4, v___x_3840_);
lean_closure_set(v___f_3842_, 5, v___x_3841_);
lean_closure_set(v___f_3842_, 6, v_body_3837_);
v___x_3843_ = lean_expr_instantiate_rev(v_type_3835_, v_fvars_3826_);
lean_dec_ref(v_type_3835_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3821_, v_post_3822_, v_usedLetOnly_3823_, v_skipConstInApp_3824_, v_skipInstances_3825_, v___x_3843_, v_a_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_);
v___y_3844_ = _res.v0;
v___y_3845_ = _res.v1;
}
if (v___y_3845_ == 0)
{
lean_object* v___x_3846_; lean_object* v___y_3847_; uint8_t v___y_3848_; 
v___x_3846_ = lean_expr_instantiate_rev(v_value_3836_, v_fvars_3826_);
lean_dec_ref(v_fvars_3826_);
lean_dec_ref(v_value_3836_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3821_, v_post_3822_, v_usedLetOnly_3823_, v_skipConstInApp_3824_, v_skipInstances_3825_, v___x_3846_, v_a_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_);
v___y_3847_ = _res.v0;
v___y_3848_ = _res.v1;
}
if (v___y_3848_ == 0)
{
uint8_t v___x_3849_; 
v___x_3849_ = 0;
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(v_declName_3834_, v___y_3844_, v___y_3847_, v___f_3842_, v_nondep_3838_, v___x_3849_, v_a_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_);
}
else
{
lean_dec(v___y_3844_);
lean_dec_ref(v___f_3842_);
lean_dec(v_declName_3834_);
struct lean_results_1 _res = {v___y_3847_, v___y_3848_};
return _res;
}
}
else
{
lean_dec_ref(v___f_3842_);
lean_dec_ref(v_value_3836_);
lean_dec(v_declName_3834_);
lean_dec_ref(v_fvars_3826_);
lean_dec_ref(v_post_3822_);
lean_dec_ref(v_pre_3821_);
struct lean_results_1 _res = {v___y_3844_, v___y_3845_};
return _res;
}
}
else
{
lean_object* v___x_3852_; lean_object* v___y_3853_; uint8_t v___y_3854_; 
v___x_3852_ = lean_expr_instantiate_rev(v_e_3827_, v_fvars_3826_);
lean_dec_ref(v_e_3827_);
lean_inc_ref(v_post_3822_);
lean_inc_ref(v_pre_3821_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3821_, v_post_3822_, v_usedLetOnly_3823_, v_skipConstInApp_3824_, v_skipInstances_3825_, v___x_3852_, v_a_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_);
v___y_3853_ = _res.v0;
v___y_3854_ = _res.v1;
}
if (v___y_3854_ == 0)
{
uint8_t v___x_3855_; uint8_t v___x_3856_; lean_object* v___y_3857_; uint8_t v___y_3858_; 
v___x_3855_ = 0;
v___x_3856_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_3826_, v___y_3853_, v_usedLetOnly_3823_, v___x_3855_, v___x_3856_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_);
v___y_3857_ = _res.v0;
v___y_3858_ = _res.v1;
}
lean_dec_ref(v_fvars_3826_);
if (v___y_3858_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3821_, v_post_3822_, v_usedLetOnly_3823_, v_skipConstInApp_3824_, v_skipInstances_3825_, v___y_3857_, v_a_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_);
}
else
{
lean_dec_ref(v_post_3822_);
lean_dec_ref(v_pre_3821_);
struct lean_results_1 _res = {v___y_3857_, v___y_3858_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_3826_);
lean_dec_ref(v_post_3822_);
lean_dec_ref(v_pre_3821_);
struct lean_results_1 _res = {v___y_3853_, v___y_3854_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1(uint8_t v_skipInstances_3861_, lean_object* v_pre_3862_, lean_object* v_post_3863_, uint8_t v_usedLetOnly_3864_, uint8_t v_skipConstInApp_3865_, lean_object* v___x_3866_, lean_object* v_e_3867_, lean_object* v___y_3868_, lean_object* v___y_3869_, lean_object* v___y_3870_, lean_object* v___y_3871_, lean_object* v___y_3872_){
_start:
{
lean_object* v___y_3875_; lean_object* v_f_3876_; lean_object* v___y_3877_; lean_object* v___y_3898_; uint8_t v___y_3899_; 
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_3866_, v___y_3871_, v___y_3872_);
v___y_3898_ = _res.v0;
v___y_3899_ = _res.v1;
}
if (v___y_3899_ == 0)
{
lean_object* v___x_3900_; 
lean_dec(v___y_3898_);
lean_inc_ref(v_pre_3862_);
lean_inc(v___y_3872_);
lean_inc_ref(v___y_3871_);
lean_inc(v___y_3870_);
lean_inc_ref(v___y_3869_);
lean_inc_ref(v_e_3867_);
v___x_3900_ = lean_apply_6(v_pre_3862_, v_e_3867_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_, lean_box(0));
if (lean_ptr_tag(v___x_3900_) == 0)
{
lean_object* v_a_3901_; lean_object* v___y_3903_; lean_object* v___y_3904_; lean_object* v___y_3905_; lean_object* v_f_3909_; lean_object* v_args_3910_; lean_object* v___y_3911_; lean_object* v___y_3914_; 
v_a_3901_ = lean_ctor_get(v___x_3900_, 0);
lean_inc(v_a_3901_);
lean_dec_ref_known(v___x_3900_, 1);
switch(lean_obj_tag(v_a_3901_))
{
case 0:
{
lean_object* v_e_3956_; uint8_t v_tag_3957_; 
lean_dec_ref(v_e_3867_);
lean_dec_ref(v_post_3863_);
lean_dec_ref(v_pre_3862_);
v_e_3956_ = lean_ctor_get(v_a_3901_, 0);
lean_inc_ref(v_e_3956_);
lean_dec_ref_known(v_a_3901_, 1);
v_tag_3957_ = 0;
struct lean_results_1 _res = {v_e_3956_, v_tag_3957_};
return _res;
}
case 1:
{
lean_object* v_e_3958_; 
lean_dec_ref(v_e_3867_);
v_e_3958_ = lean_ctor_get(v_a_3901_, 0);
lean_inc_ref(v_e_3958_);
lean_dec_ref_known(v_a_3901_, 1);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v_e_3958_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
case 2:
{
lean_object* v_e_x3f_3961_; 
v_e_x3f_3961_ = lean_ctor_get(v_a_3901_, 0);
lean_inc(v_e_x3f_3961_);
lean_dec_ref_known(v_a_3901_, 1);
if (!lean_is_scalar(v_e_x3f_3961_))
{
lean_object* v_val_3962_; 
lean_dec_ref(v_e_3867_);
v_val_3962_ = lean_ctor_get(v_e_x3f_3961_, 0);
lean_inc(v_val_3962_);
lean_dec_ref_known(v_e_x3f_3961_, 1);
v___y_3914_ = v_val_3962_;
goto v___jp_3913_;
}
else
{
v___y_3914_ = v_e_3867_;
goto v___jp_3913_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_3902_:
{
lean_object* v___y_3906_; uint8_t v___y_3907_; 
lean_inc_ref(v_post_3863_);
lean_inc_ref(v_pre_3862_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___y_3905_, v___y_3903_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
v___y_3906_ = _res.v0;
v___y_3907_ = _res.v1;
}
if (v___y_3907_ == 0)
{
v___y_3875_ = v___y_3904_;
v_f_3876_ = v___y_3906_;
v___y_3877_ = v___y_3903_;
goto v___jp_3874_;
}
else
{
lean_dec_ref(v___y_3904_);
lean_dec_ref(v_post_3863_);
lean_dec_ref(v_pre_3862_);
struct lean_results_1 _res = {v___y_3906_, v___y_3907_};
return _res;
}
}
v___jp_3908_:
{
if (v_skipConstInApp_3865_ == 0)
{
v___y_3903_ = v___y_3911_;
v___y_3904_ = v_args_3910_;
v___y_3905_ = v_f_3909_;
goto v___jp_3902_;
}
else
{
uint8_t v___x_3912_; 
v___x_3912_ = l_Lean_Expr_isConst(v_f_3909_);
if (v___x_3912_ == 0)
{
v___y_3903_ = v___y_3911_;
v___y_3904_ = v_args_3910_;
v___y_3905_ = v_f_3909_;
goto v___jp_3902_;
}
else
{
v___y_3875_ = v_args_3910_;
v_f_3876_ = v_f_3909_;
v___y_3877_ = v___y_3911_;
goto v___jp_3874_;
}
}
}
v___jp_3913_:
{
switch(lean_ptr_tag(v___y_3914_))
{
case 7:
{
lean_object* v___x_3915_; 
v___x_3915_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___x_3915_, v___y_3914_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
case 6:
{
lean_object* v___x_3918_; 
v___x_3918_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___x_3918_, v___y_3914_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
case 8:
{
lean_object* v___x_3921_; 
v___x_3921_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___x_3921_, v___y_3914_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
case 5:
{
lean_object* v___x_3924_; uint8_t v___x_3925_; 
v___x_3924_ = l_Lean_Expr_getAppFn(v___y_3914_);
v___x_3925_ = l_Lean_Expr_isApp(v___y_3914_);
if (v___x_3925_ == 0)
{
lean_object* v___x_3926_; 
lean_dec_ref_known(v___y_3914_, 2);
v___x_3926_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v_f_3909_ = v___x_3924_;
v_args_3910_ = v___x_3926_;
v___y_3911_ = v___y_3868_;
goto v___jp_3908_;
}
else
{
lean_object* v___x_3927_; lean_object* v___x_3928_; 
v___x_3927_ = l_Lean_Expr_getAppNumArgs(v___y_3914_);
v___x_3928_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3927_, v___y_3914_);
lean_dec_ref_known(v___y_3914_, 2);
lean_dec(v___x_3927_);
v_f_3909_ = v___x_3924_;
v_args_3910_ = v___x_3928_;
v___y_3911_ = v___y_3868_;
goto v___jp_3908_;
}
}
case 10:
{
lean_object* v_data_3929_; lean_object* v_expr_3930_; lean_object* v___y_3931_; uint8_t v___y_3932_; 
v_data_3929_ = lean_ctor_get(v___y_3914_, 0);
v_expr_3930_ = lean_ctor_get(v___y_3914_, 1);
lean_inc_ref(v_expr_3930_);
lean_inc_ref(v_post_3863_);
lean_inc_ref(v_pre_3862_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v_expr_3930_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
v___y_3931_ = _res.v0;
v___y_3932_ = _res.v1;
}
if (v___y_3932_ == 0)
{
size_t v___x_3933_; size_t v___x_3934_; uint8_t v___x_3935_; 
v___x_3933_ = lean_ptr_addr(v_expr_3930_);
v___x_3934_ = lean_ptr_addr(v___y_3931_);
v___x_3935_ = lean_usize_dec_eq(v___x_3933_, v___x_3934_);
if (v___x_3935_ == 0)
{
lean_object* v___x_3936_; 
lean_inc(v_data_3929_);
lean_dec_ref_known(v___y_3914_, 2);
v___x_3936_ = l_Lean_Expr_mdata___override(v_data_3929_, v___y_3931_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___x_3936_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
else
{
lean_dec(v___y_3931_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___y_3914_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
}
else
{
lean_dec_ref_known(v___y_3914_, 2);
lean_dec_ref(v_post_3863_);
lean_dec_ref(v_pre_3862_);
struct lean_results_1 _res = {v___y_3931_, v___y_3932_};
return _res;
}
}
case 11:
{
lean_object* v_typeName_3941_; lean_object* v_idx_3942_; lean_object* v_struct_3943_; lean_object* v___y_3944_; uint8_t v___y_3945_; 
v_typeName_3941_ = lean_ctor_get(v___y_3914_, 0);
v_idx_3942_ = lean_ctor_get(v___y_3914_, 1);
v_struct_3943_ = lean_ctor_get(v___y_3914_, 2);
lean_inc_ref(v_struct_3943_);
lean_inc_ref(v_post_3863_);
lean_inc_ref(v_pre_3862_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v_struct_3943_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
v___y_3944_ = _res.v0;
v___y_3945_ = _res.v1;
}
if (v___y_3945_ == 0)
{
size_t v___x_3946_; size_t v___x_3947_; uint8_t v___x_3948_; 
v___x_3946_ = lean_ptr_addr(v_struct_3943_);
v___x_3947_ = lean_ptr_addr(v___y_3944_);
v___x_3948_ = lean_usize_dec_eq(v___x_3946_, v___x_3947_);
if (v___x_3948_ == 0)
{
lean_object* v___x_3949_; 
lean_inc(v_idx_3942_);
lean_inc(v_typeName_3941_);
lean_dec_ref_known(v___y_3914_, 3);
v___x_3949_ = l_Lean_Expr_proj___override(v_typeName_3941_, v_idx_3942_, v___y_3944_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___x_3949_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
else
{
lean_dec(v___y_3944_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___y_3914_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
}
else
{
lean_dec_ref_known(v___y_3914_, 3);
lean_dec_ref(v_post_3863_);
lean_dec_ref(v_pre_3862_);
struct lean_results_1 _res = {v___y_3944_, v___y_3945_};
return _res;
}
}
default: 
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___y_3914_, v___y_3868_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
}
}
}
else
{
lean_object* v_a_3963_; uint8_t v_tag_3964_; 
lean_dec_ref(v_e_3867_);
lean_dec_ref(v_post_3863_);
lean_dec_ref(v_pre_3862_);
v_a_3963_ = lean_ctor_get(v___x_3900_, 0);
lean_inc(v_a_3963_);
lean_dec_ref_known(v___x_3900_, 1);
v_tag_3964_ = 1;
struct lean_results_1 _res = {v_a_3963_, v_tag_3964_};
return _res;
}
}
else
{
uint8_t v_tag_3965_; 
lean_dec_ref(v_e_3867_);
lean_dec_ref(v_post_3863_);
lean_dec_ref(v_pre_3862_);
v_tag_3965_ = 1;
struct lean_results_1 _res = {v___y_3898_, v_tag_3965_};
return _res;
}
v___jp_3874_:
{
if (v_skipInstances_3861_ == 0)
{
size_t v_sz_3878_; size_t v___x_3879_; lean_object* v___y_3880_; uint8_t v___y_3881_; 
v_sz_3878_ = lean_array_size(v___y_3875_);
v___x_3879_ = ((size_t)0ULL);
lean_inc_ref(v_post_3863_);
lean_inc_ref(v_pre_3862_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v_sz_3878_, v___x_3879_, v___y_3875_, v___y_3877_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
v___y_3880_ = _res.v0;
v___y_3881_ = _res.v1;
}
if (v___y_3881_ == 0)
{
lean_object* v___x_3882_; 
v___x_3882_ = l_Lean_mkAppN(v_f_3876_, v___y_3880_);
lean_dec(v___y_3880_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___x_3882_, v___y_3877_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
else
{
uint8_t v_tag_3885_; 
lean_dec_ref(v_f_3876_);
lean_dec_ref(v_post_3863_);
lean_dec_ref(v_pre_3862_);
v_tag_3885_ = 1;
struct lean_results_1 _res = {v___y_3880_, v_tag_3885_};
return _res;
}
}
else
{
lean_object* v___x_3886_; lean_object* v___y_3887_; uint8_t v___y_3888_; 
v___x_3886_ = lean_array_get_size(v___y_3875_);
lean_inc_ref(v_f_3876_);
{
struct lean_results_1 _res = l_Lean_Meta_getFunInfoNArgs(v_f_3876_, v___x_3886_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
v___y_3887_ = _res.v0;
v___y_3888_ = _res.v1;
}
if (v___y_3888_ == 0)
{
lean_object* v_paramInfo_3889_; lean_object* v___x_3890_; lean_object* v___y_3891_; uint8_t v___y_3892_; 
v_paramInfo_3889_ = lean_ctor_get(v___y_3887_, 0);
lean_inc_ref(v_paramInfo_3889_);
lean_dec(v___y_3887_);
v___x_3890_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_3863_);
lean_inc_ref(v_pre_3862_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(v___x_3886_, v_paramInfo_3889_, v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___x_3890_, v___y_3875_, v___y_3877_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
v___y_3891_ = _res.v0;
v___y_3892_ = _res.v1;
}
lean_dec_ref(v_paramInfo_3889_);
if (v___y_3892_ == 0)
{
lean_object* v___x_3893_; 
v___x_3893_ = l_Lean_mkAppN(v_f_3876_, v___y_3891_);
lean_dec(v___y_3891_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3862_, v_post_3863_, v_usedLetOnly_3864_, v_skipConstInApp_3865_, v_skipInstances_3861_, v___x_3893_, v___y_3877_, v___y_3869_, v___y_3870_, v___y_3871_, v___y_3872_);
}
else
{
uint8_t v_tag_3896_; 
lean_dec_ref(v_f_3876_);
lean_dec_ref(v_post_3863_);
lean_dec_ref(v_pre_3862_);
v_tag_3896_ = 1;
struct lean_results_1 _res = {v___y_3891_, v_tag_3896_};
return _res;
}
}
else
{
uint8_t v_tag_3897_; 
lean_dec_ref(v_f_3876_);
lean_dec_ref(v___y_3875_);
lean_dec_ref(v_post_3863_);
lean_dec_ref(v_pre_3862_);
v_tag_3897_ = 1;
struct lean_results_1 _res = {v___y_3887_, v_tag_3897_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1___boxed(lean_object* v_skipInstances_3966_, lean_object* v_pre_3967_, lean_object* v_post_3968_, lean_object* v_usedLetOnly_3969_, lean_object* v_skipConstInApp_3970_, lean_object* v___x_3971_, lean_object* v_e_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_){
_start:
{
uint8_t v_skipInstances_boxed_3979_; uint8_t v_usedLetOnly_boxed_3980_; uint8_t v_skipConstInApp_boxed_3981_; lean_object* v_res_3982_; 
v_skipInstances_boxed_3979_ = lean_unbox(v_skipInstances_3966_);
v_usedLetOnly_boxed_3980_ = lean_unbox(v_usedLetOnly_3969_);
v_skipConstInApp_boxed_3981_ = lean_unbox(v_skipConstInApp_3970_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1(v_skipInstances_boxed_3979_, v_pre_3967_, v_post_3968_, v_usedLetOnly_boxed_3980_, v_skipConstInApp_boxed_3981_, v___x_3971_, v_e_3972_, v___y_3973_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_);
v_res_3982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3982_, 0, _res.v0);
}
lean_dec(v___y_3977_);
lean_dec_ref(v___y_3976_);
lean_dec(v___y_3975_);
lean_dec_ref(v___y_3974_);
lean_dec(v___y_3973_);
return v_res_3982_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(lean_object* v_pre_3983_, lean_object* v_post_3984_, uint8_t v_usedLetOnly_3985_, uint8_t v_skipConstInApp_3986_, uint8_t v_skipInstances_3987_, lean_object* v_e_3988_, lean_object* v_a_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_, lean_object* v___y_3992_, lean_object* v___y_3993_){
_start:
{
lean_object* v___x_3995_; lean_object* v___y_3996_; uint8_t v___y_3997_; 
lean_inc(v_a_3989_);
v___x_3995_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_3995_, 0, lean_box(0));
lean_closure_set(v___x_3995_, 1, lean_box(0));
lean_closure_set(v___x_3995_, 2, v_a_3989_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_box(0), v___x_3995_, v___y_3990_, v___y_3991_, v___y_3992_, v___y_3993_);
v___y_3996_ = _res.v0;
v___y_3997_ = _res.v1;
}
if (v___y_3997_ == 0)
{
lean_object* v___x_3998_; 
v___x_3998_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v___y_3996_, v_e_3988_);
lean_dec(v___y_3996_);
if (!lean_is_scalar(v___x_3998_))
{
lean_object* v_val_4011_; uint8_t v_tag_4012_; 
lean_dec_ref(v_e_3988_);
lean_dec_ref(v_post_3984_);
lean_dec_ref(v_pre_3983_);
v_val_4011_ = lean_ctor_get(v___x_3998_, 0);
lean_inc(v_val_4011_);
lean_dec_ref_known(v___x_3998_, 1);
v_tag_4012_ = 0;
struct lean_results_1 _res = {v_val_4011_, v_tag_4012_};
return _res;
}
else
{
lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; lean_object* v___f_4003_; lean_object* v___y_4004_; uint8_t v___y_4005_; 
v___x_3999_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0));
v___x_4000_ = lean_box(v_skipInstances_3987_);
v___x_4001_ = lean_box(v_usedLetOnly_3985_);
v___x_4002_ = lean_box(v_skipConstInApp_3986_);
lean_inc_ref(v_e_3988_);
v___f_4003_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1___boxed), 13, 7);
lean_closure_set(v___f_4003_, 0, v___x_4000_);
lean_closure_set(v___f_4003_, 1, v_pre_3983_);
lean_closure_set(v___f_4003_, 2, v_post_3984_);
lean_closure_set(v___f_4003_, 3, v___x_4001_);
lean_closure_set(v___f_4003_, 4, v___x_4002_);
lean_closure_set(v___f_4003_, 5, v___x_3999_);
lean_closure_set(v___f_4003_, 6, v_e_3988_);
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(v___f_4003_, v_a_3989_, v___y_3990_, v___y_3991_, v___y_3992_, v___y_3993_);
v___y_4004_ = _res.v0;
v___y_4005_ = _res.v1;
}
if (v___y_4005_ == 0)
{
lean_object* v___f_4006_; lean_object* v___y_4007_; uint8_t v___y_4008_; 
lean_inc(v___y_4004_);
lean_inc(v_a_3989_);
v___f_4006_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_4006_, 0, v_a_3989_);
lean_closure_set(v___f_4006_, 1, v_e_3988_);
lean_closure_set(v___f_4006_, 2, v___y_4004_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_box(0), v___f_4006_, v___y_3990_, v___y_3991_, v___y_3992_, v___y_3993_);
v___y_4007_ = _res.v0;
v___y_4008_ = _res.v1;
}
if (v___y_4008_ == 0)
{
uint8_t v_tag_4009_; 
lean_dec(v___y_4007_);
v_tag_4009_ = 0;
struct lean_results_1 _res = {v___y_4004_, v_tag_4009_};
return _res;
}
else
{
uint8_t v_tag_4010_; 
lean_dec(v___y_4004_);
v_tag_4010_ = 1;
struct lean_results_1 _res = {v___y_4007_, v_tag_4010_};
return _res;
}
}
else
{
lean_dec_ref(v_e_3988_);
struct lean_results_1 _res = {v___y_4004_, v___y_4005_};
return _res;
}
}
}
else
{
uint8_t v_tag_4013_; 
lean_dec_ref(v_e_3988_);
lean_dec_ref(v_post_3984_);
lean_dec_ref(v_pre_3983_);
v_tag_4013_ = 1;
struct lean_results_1 _res = {v___y_3996_, v_tag_4013_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(lean_object* v_pre_4014_, lean_object* v_post_4015_, uint8_t v_usedLetOnly_4016_, uint8_t v_skipConstInApp_4017_, uint8_t v_skipInstances_4018_, lean_object* v_fvars_4019_, lean_object* v_e_4020_, lean_object* v_a_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_){
_start:
{
if (lean_ptr_tag(v_e_4020_) == 7)
{
lean_object* v_binderName_4027_; lean_object* v_binderType_4028_; lean_object* v_body_4029_; uint8_t v_binderInfo_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___f_4034_; lean_object* v___x_4035_; lean_object* v___y_4036_; uint8_t v___y_4037_; 
v_binderName_4027_ = lean_ctor_get(v_e_4020_, 0);
lean_inc(v_binderName_4027_);
v_binderType_4028_ = lean_ctor_get(v_e_4020_, 1);
lean_inc_ref(v_binderType_4028_);
v_body_4029_ = lean_ctor_get(v_e_4020_, 2);
lean_inc_ref(v_body_4029_);
v_binderInfo_4030_ = lean_ctor_get_uint8(v_e_4020_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4020_, 3);
v___x_4031_ = lean_box(v_usedLetOnly_4016_);
v___x_4032_ = lean_box(v_skipConstInApp_4017_);
v___x_4033_ = lean_box(v_skipInstances_4018_);
lean_inc_ref(v_post_4015_);
lean_inc_ref(v_pre_4014_);
lean_inc_ref(v_fvars_4019_);
v___f_4034_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0___boxed), 14, 7);
lean_closure_set(v___f_4034_, 0, v_fvars_4019_);
lean_closure_set(v___f_4034_, 1, v_pre_4014_);
lean_closure_set(v___f_4034_, 2, v_post_4015_);
lean_closure_set(v___f_4034_, 3, v___x_4031_);
lean_closure_set(v___f_4034_, 4, v___x_4032_);
lean_closure_set(v___f_4034_, 5, v___x_4033_);
lean_closure_set(v___f_4034_, 6, v_body_4029_);
v___x_4035_ = lean_expr_instantiate_rev(v_binderType_4028_, v_fvars_4019_);
lean_dec_ref(v_fvars_4019_);
lean_dec_ref(v_binderType_4028_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4014_, v_post_4015_, v_usedLetOnly_4016_, v_skipConstInApp_4017_, v_skipInstances_4018_, v___x_4035_, v_a_4021_, v___y_4022_, v___y_4023_, v___y_4024_, v___y_4025_);
v___y_4036_ = _res.v0;
v___y_4037_ = _res.v1;
}
if (v___y_4037_ == 0)
{
uint8_t v___x_4038_; 
v___x_4038_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_binderName_4027_, v_binderInfo_4030_, v___y_4036_, v___f_4034_, v___x_4038_, v_a_4021_, v___y_4022_, v___y_4023_, v___y_4024_, v___y_4025_);
}
else
{
lean_dec_ref(v___f_4034_);
lean_dec(v_binderName_4027_);
struct lean_results_1 _res = {v___y_4036_, v___y_4037_};
return _res;
}
}
else
{
lean_object* v___x_4041_; lean_object* v___y_4042_; uint8_t v___y_4043_; 
v___x_4041_ = lean_expr_instantiate_rev(v_e_4020_, v_fvars_4019_);
lean_dec_ref(v_e_4020_);
lean_inc_ref(v_post_4015_);
lean_inc_ref(v_pre_4014_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4014_, v_post_4015_, v_usedLetOnly_4016_, v_skipConstInApp_4017_, v_skipInstances_4018_, v___x_4041_, v_a_4021_, v___y_4022_, v___y_4023_, v___y_4024_, v___y_4025_);
v___y_4042_ = _res.v0;
v___y_4043_ = _res.v1;
}
if (v___y_4043_ == 0)
{
uint8_t v___x_4044_; uint8_t v___x_4045_; uint8_t v___x_4046_; lean_object* v___y_4047_; uint8_t v___y_4048_; 
v___x_4044_ = 0;
v___x_4045_ = 1;
v___x_4046_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkForallFVars(v_fvars_4019_, v___y_4042_, v___x_4044_, v_usedLetOnly_4016_, v___x_4045_, v___x_4046_, v___y_4022_, v___y_4023_, v___y_4024_, v___y_4025_);
v___y_4047_ = _res.v0;
v___y_4048_ = _res.v1;
}
lean_dec_ref(v_fvars_4019_);
if (v___y_4048_ == 0)
{
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4014_, v_post_4015_, v_usedLetOnly_4016_, v_skipConstInApp_4017_, v_skipInstances_4018_, v___y_4047_, v_a_4021_, v___y_4022_, v___y_4023_, v___y_4024_, v___y_4025_);
}
else
{
lean_dec_ref(v_post_4015_);
lean_dec_ref(v_pre_4014_);
struct lean_results_1 _res = {v___y_4047_, v___y_4048_};
return _res;
}
}
else
{
lean_dec_ref(v_fvars_4019_);
lean_dec_ref(v_post_4015_);
lean_dec_ref(v_pre_4014_);
struct lean_results_1 _res = {v___y_4042_, v___y_4043_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0(lean_object* v_fvars_4051_, lean_object* v_pre_4052_, lean_object* v_post_4053_, uint8_t v_usedLetOnly_4054_, uint8_t v_skipConstInApp_4055_, uint8_t v_skipInstances_4056_, lean_object* v_body_4057_, lean_object* v_x_4058_, lean_object* v___y_4059_, lean_object* v___y_4060_, lean_object* v___y_4061_, lean_object* v___y_4062_, lean_object* v___y_4063_){
_start:
{
lean_object* v___x_4065_; 
v___x_4065_ = lean_array_push(v_fvars_4051_, v_x_4058_);
return l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(v_pre_4052_, v_post_4053_, v_usedLetOnly_4054_, v_skipConstInApp_4055_, v_skipInstances_4056_, v___x_4065_, v_body_4057_, v___y_4059_, v___y_4060_, v___y_4061_, v___y_4062_, v___y_4063_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3___boxed(lean_object* v_pre_4068_, lean_object* v_post_4069_, lean_object* v_usedLetOnly_4070_, lean_object* v_skipConstInApp_4071_, lean_object* v_skipInstances_4072_, lean_object* v_e_4073_, lean_object* v_a_4074_, lean_object* v___y_4075_, lean_object* v___y_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_){
_start:
{
uint8_t v_usedLetOnly_boxed_4080_; uint8_t v_skipConstInApp_boxed_4081_; uint8_t v_skipInstances_boxed_4082_; lean_object* v_res_4083_; 
v_usedLetOnly_boxed_4080_ = lean_unbox(v_usedLetOnly_4070_);
v_skipConstInApp_boxed_4081_ = lean_unbox(v_skipConstInApp_4071_);
v_skipInstances_boxed_4082_ = lean_unbox(v_skipInstances_4072_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4068_, v_post_4069_, v_usedLetOnly_boxed_4080_, v_skipConstInApp_boxed_4081_, v_skipInstances_boxed_4082_, v_e_4073_, v_a_4074_, v___y_4075_, v___y_4076_, v___y_4077_, v___y_4078_);
v_res_4083_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4083_, 0, _res.v0);
}
lean_dec(v___y_4078_);
lean_dec_ref(v___y_4077_);
lean_dec(v___y_4076_);
lean_dec_ref(v___y_4075_);
lean_dec(v_a_4074_);
return v_res_4083_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2___boxed(lean_object* v_pre_4084_, lean_object* v_post_4085_, lean_object* v_usedLetOnly_4086_, lean_object* v_skipConstInApp_4087_, lean_object* v_skipInstances_4088_, lean_object* v_sz_4089_, lean_object* v_i_4090_, lean_object* v_bs_4091_, lean_object* v___y_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_){
_start:
{
uint8_t v_usedLetOnly_boxed_4098_; uint8_t v_skipConstInApp_boxed_4099_; uint8_t v_skipInstances_boxed_4100_; size_t v_sz_boxed_4101_; size_t v_i_boxed_4102_; lean_object* v_res_4103_; 
v_usedLetOnly_boxed_4098_ = lean_unbox(v_usedLetOnly_4086_);
v_skipConstInApp_boxed_4099_ = lean_unbox(v_skipConstInApp_4087_);
v_skipInstances_boxed_4100_ = lean_unbox(v_skipInstances_4088_);
v_sz_boxed_4101_ = lean_unbox_usize(v_sz_4089_);
lean_dec(v_sz_4089_);
v_i_boxed_4102_ = lean_unbox_usize(v_i_4090_);
lean_dec(v_i_4090_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(v_pre_4084_, v_post_4085_, v_usedLetOnly_boxed_4098_, v_skipConstInApp_boxed_4099_, v_skipInstances_boxed_4100_, v_sz_boxed_4101_, v_i_boxed_4102_, v_bs_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_, v___y_4096_);
v_res_4103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4103_, 0, _res.v0);
}
lean_dec(v___y_4096_);
lean_dec_ref(v___y_4095_);
lean_dec(v___y_4094_);
lean_dec_ref(v___y_4093_);
lean_dec(v___y_4092_);
return v_res_4103_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___boxed(lean_object* v_pre_4104_, lean_object* v_post_4105_, lean_object* v_usedLetOnly_4106_, lean_object* v_skipConstInApp_4107_, lean_object* v_skipInstances_4108_, lean_object* v_e_4109_, lean_object* v_a_4110_, lean_object* v___y_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_, lean_object* v___y_4114_, lean_object* v___y_4115_){
_start:
{
uint8_t v_usedLetOnly_boxed_4116_; uint8_t v_skipConstInApp_boxed_4117_; uint8_t v_skipInstances_boxed_4118_; lean_object* v_res_4119_; 
v_usedLetOnly_boxed_4116_ = lean_unbox(v_usedLetOnly_4106_);
v_skipConstInApp_boxed_4117_ = lean_unbox(v_skipConstInApp_4107_);
v_skipInstances_boxed_4118_ = lean_unbox(v_skipInstances_4108_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4104_, v_post_4105_, v_usedLetOnly_boxed_4116_, v_skipConstInApp_boxed_4117_, v_skipInstances_boxed_4118_, v_e_4109_, v_a_4110_, v___y_4111_, v___y_4112_, v___y_4113_, v___y_4114_);
v_res_4119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4119_, 0, _res.v0);
}
lean_dec(v___y_4114_);
lean_dec_ref(v___y_4113_);
lean_dec(v___y_4112_);
lean_dec_ref(v___y_4111_);
lean_dec(v_a_4110_);
return v_res_4119_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___boxed(lean_object* v_pre_4120_, lean_object* v_post_4121_, lean_object* v_usedLetOnly_4122_, lean_object* v_skipConstInApp_4123_, lean_object* v_skipInstances_4124_, lean_object* v_fvars_4125_, lean_object* v_e_4126_, lean_object* v_a_4127_, lean_object* v___y_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_){
_start:
{
uint8_t v_usedLetOnly_boxed_4133_; uint8_t v_skipConstInApp_boxed_4134_; uint8_t v_skipInstances_boxed_4135_; lean_object* v_res_4136_; 
v_usedLetOnly_boxed_4133_ = lean_unbox(v_usedLetOnly_4122_);
v_skipConstInApp_boxed_4134_ = lean_unbox(v_skipConstInApp_4123_);
v_skipInstances_boxed_4135_ = lean_unbox(v_skipInstances_4124_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(v_pre_4120_, v_post_4121_, v_usedLetOnly_boxed_4133_, v_skipConstInApp_boxed_4134_, v_skipInstances_boxed_4135_, v_fvars_4125_, v_e_4126_, v_a_4127_, v___y_4128_, v___y_4129_, v___y_4130_, v___y_4131_);
v_res_4136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4136_, 0, _res.v0);
}
lean_dec(v___y_4131_);
lean_dec_ref(v___y_4130_);
lean_dec(v___y_4129_);
lean_dec_ref(v___y_4128_);
lean_dec(v_a_4127_);
return v_res_4136_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___boxed(lean_object* v_pre_4137_, lean_object* v_post_4138_, lean_object* v_usedLetOnly_4139_, lean_object* v_skipConstInApp_4140_, lean_object* v_skipInstances_4141_, lean_object* v_fvars_4142_, lean_object* v_e_4143_, lean_object* v_a_4144_, lean_object* v___y_4145_, lean_object* v___y_4146_, lean_object* v___y_4147_, lean_object* v___y_4148_, lean_object* v___y_4149_){
_start:
{
uint8_t v_usedLetOnly_boxed_4150_; uint8_t v_skipConstInApp_boxed_4151_; uint8_t v_skipInstances_boxed_4152_; lean_object* v_res_4153_; 
v_usedLetOnly_boxed_4150_ = lean_unbox(v_usedLetOnly_4139_);
v_skipConstInApp_boxed_4151_ = lean_unbox(v_skipConstInApp_4140_);
v_skipInstances_boxed_4152_ = lean_unbox(v_skipInstances_4141_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(v_pre_4137_, v_post_4138_, v_usedLetOnly_boxed_4150_, v_skipConstInApp_boxed_4151_, v_skipInstances_boxed_4152_, v_fvars_4142_, v_e_4143_, v_a_4144_, v___y_4145_, v___y_4146_, v___y_4147_, v___y_4148_);
v_res_4153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4153_, 0, _res.v0);
}
lean_dec(v___y_4148_);
lean_dec_ref(v___y_4147_);
lean_dec(v___y_4146_);
lean_dec_ref(v___y_4145_);
lean_dec(v_a_4144_);
return v_res_4153_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___boxed(lean_object* v_pre_4154_, lean_object* v_post_4155_, lean_object* v_usedLetOnly_4156_, lean_object* v_skipConstInApp_4157_, lean_object* v_skipInstances_4158_, lean_object* v_fvars_4159_, lean_object* v_e_4160_, lean_object* v_a_4161_, lean_object* v___y_4162_, lean_object* v___y_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_){
_start:
{
uint8_t v_usedLetOnly_boxed_4167_; uint8_t v_skipConstInApp_boxed_4168_; uint8_t v_skipInstances_boxed_4169_; lean_object* v_res_4170_; 
v_usedLetOnly_boxed_4167_ = lean_unbox(v_usedLetOnly_4156_);
v_skipConstInApp_boxed_4168_ = lean_unbox(v_skipConstInApp_4157_);
v_skipInstances_boxed_4169_ = lean_unbox(v_skipInstances_4158_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(v_pre_4154_, v_post_4155_, v_usedLetOnly_boxed_4167_, v_skipConstInApp_boxed_4168_, v_skipInstances_boxed_4169_, v_fvars_4159_, v_e_4160_, v_a_4161_, v___y_4162_, v___y_4163_, v___y_4164_, v___y_4165_);
v_res_4170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4170_, 0, _res.v0);
}
lean_dec(v___y_4165_);
lean_dec_ref(v___y_4164_);
lean_dec(v___y_4163_);
lean_dec_ref(v___y_4162_);
lean_dec(v_a_4161_);
return v_res_4170_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_upperBound_4171_, lean_object* v___x_4172_, lean_object* v_pre_4173_, lean_object* v_post_4174_, lean_object* v_usedLetOnly_4175_, lean_object* v_skipConstInApp_4176_, lean_object* v_skipInstances_4177_, lean_object* v_a_4178_, lean_object* v_b_4179_, lean_object* v___y_4180_, lean_object* v___y_4181_, lean_object* v___y_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_){
_start:
{
uint8_t v_usedLetOnly_boxed_4186_; uint8_t v_skipConstInApp_boxed_4187_; uint8_t v_skipInstances_boxed_4188_; lean_object* v_res_4189_; 
v_usedLetOnly_boxed_4186_ = lean_unbox(v_usedLetOnly_4175_);
v_skipConstInApp_boxed_4187_ = lean_unbox(v_skipConstInApp_4176_);
v_skipInstances_boxed_4188_ = lean_unbox(v_skipInstances_4177_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(v_upperBound_4171_, v___x_4172_, v_pre_4173_, v_post_4174_, v_usedLetOnly_boxed_4186_, v_skipConstInApp_boxed_4187_, v_skipInstances_boxed_4188_, v_a_4178_, v_b_4179_, v___y_4180_, v___y_4181_, v___y_4182_, v___y_4183_, v___y_4184_);
v_res_4189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4189_, 0, _res.v0);
}
lean_dec(v___y_4184_);
lean_dec_ref(v___y_4183_);
lean_dec(v___y_4182_);
lean_dec_ref(v___y_4181_);
lean_dec(v___y_4180_);
lean_dec_ref(v___x_4172_);
lean_dec(v_upperBound_4171_);
return v_res_4189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(lean_object* v_input_4190_, lean_object* v_pre_4191_, lean_object* v_post_4192_, uint8_t v_usedLetOnly_4193_, uint8_t v_skipConstInApp_4194_, lean_object* v___y_4195_, lean_object* v___y_4196_, lean_object* v___y_4197_, lean_object* v___y_4198_){
_start:
{
uint8_t v___x_4200_; lean_object* v___x_4201_; lean_object* v___y_4202_; uint8_t v___y_4203_; lean_object* v___y_4204_; uint8_t v___y_4205_; 
v___x_4200_ = 0;
v___x_4201_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__2, &l_Lean_Core_transform___redArg___closed__2_once, _init_l_Lean_Core_transform___redArg___closed__2);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_box(0), v___x_4201_, v___y_4195_, v___y_4196_, v___y_4197_, v___y_4198_);
v___y_4202_ = _res.v0;
v___y_4203_ = _res.v1;
}
{
struct lean_results_1 _res = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4191_, v_post_4192_, v_usedLetOnly_4193_, v_skipConstInApp_4194_, v___x_4200_, v_input_4190_, v___y_4202_, v___y_4195_, v___y_4196_, v___y_4197_, v___y_4198_);
v___y_4204_ = _res.v0;
v___y_4205_ = _res.v1;
}
if (v___y_4205_ == 0)
{
lean_object* v___x_4206_; lean_object* v___y_4207_; uint8_t v___y_4208_; uint8_t v_tag_4209_; 
v___x_4206_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_4206_, 0, lean_box(0));
lean_closure_set(v___x_4206_, 1, lean_box(0));
lean_closure_set(v___x_4206_, 2, v___y_4202_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_box(0), v___x_4206_, v___y_4195_, v___y_4196_, v___y_4197_, v___y_4198_);
v___y_4207_ = _res.v0;
v___y_4208_ = _res.v1;
}
lean_dec(v___y_4207_);
v_tag_4209_ = 0;
struct lean_results_1 _res = {v___y_4204_, v_tag_4209_};
return _res;
}
else
{
lean_dec(v___y_4202_);
struct lean_results_1 _res = {v___y_4204_, v___y_4205_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___boxed(lean_object* v_input_4210_, lean_object* v_pre_4211_, lean_object* v_post_4212_, lean_object* v_usedLetOnly_4213_, lean_object* v_skipConstInApp_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_){
_start:
{
uint8_t v_usedLetOnly_boxed_4220_; uint8_t v_skipConstInApp_boxed_4221_; lean_object* v_res_4222_; 
v_usedLetOnly_boxed_4220_ = lean_unbox(v_usedLetOnly_4213_);
v_skipConstInApp_boxed_4221_ = lean_unbox(v_skipConstInApp_4214_);
{
struct lean_results_1 _res = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_input_4210_, v_pre_4211_, v_post_4212_, v_usedLetOnly_boxed_4220_, v_skipConstInApp_boxed_4221_, v___y_4215_, v___y_4216_, v___y_4217_, v___y_4218_);
v_res_4222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4222_, 0, _res.v0);
}
lean_dec(v___y_4218_);
lean_dec_ref(v___y_4217_);
lean_dec(v___y_4216_);
lean_dec_ref(v___y_4215_);
return v_res_4222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaReduce(lean_object* v_e_4224_, uint8_t v_zetaDelta_4225_, uint8_t v_zetaHave_4226_, uint8_t v_beta_4227_, lean_object* v_a_4228_, lean_object* v_a_4229_, lean_object* v_a_4230_, lean_object* v_a_4231_){
_start:
{
lean_object* v_lctx_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___f_4237_; uint8_t v___x_4238_; 
v_lctx_4233_ = lean_ctor_get(v_a_4228_, 2);
v___x_4234_ = lean_local_ctx_num_indices(v_lctx_4233_);
v___x_4235_ = lean_box(v_zetaHave_4226_);
v___x_4236_ = lean_box(v_zetaDelta_4225_);
v___f_4237_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaReduce___lam__0___boxed), 9, 3);
lean_closure_set(v___f_4237_, 0, v___x_4235_);
lean_closure_set(v___f_4237_, 1, v___x_4234_);
lean_closure_set(v___f_4237_, 2, v___x_4236_);
v___x_4238_ = 1;
if (v_beta_4227_ == 0)
{
lean_object* v___f_4239_; lean_object* v___f_4240_; 
v___f_4239_ = ((lean_object*)(l_Lean_Meta_zetaReduce___closed__0));
v___f_4240_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaReduce___lam__2___boxed), 7, 1);
lean_closure_set(v___f_4240_, 0, v___f_4237_);
return l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_e_4224_, v___f_4240_, v___f_4239_, v___x_4238_, v_beta_4227_, v_a_4228_, v_a_4229_, v_a_4230_, v_a_4231_);
}
else
{
lean_object* v___f_4243_; lean_object* v___f_4244_; uint8_t v___x_4245_; 
v___f_4243_ = ((lean_object*)(l_Lean_Meta_zetaReduce___closed__0));
v___f_4244_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaReduce___lam__4___boxed), 7, 1);
lean_closure_set(v___f_4244_, 0, v___f_4237_);
v___x_4245_ = 0;
return l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_e_4224_, v___f_4244_, v___f_4243_, v___x_4238_, v___x_4245_, v_a_4228_, v_a_4229_, v_a_4230_, v_a_4231_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___boxed(lean_object* v_e_4248_, lean_object* v_zetaDelta_4249_, lean_object* v_zetaHave_4250_, lean_object* v_beta_4251_, lean_object* v_a_4252_, lean_object* v_a_4253_, lean_object* v_a_4254_, lean_object* v_a_4255_, lean_object* v_a_4256_){
_start:
{
uint8_t v_zetaDelta_boxed_4257_; uint8_t v_zetaHave_boxed_4258_; uint8_t v_beta_boxed_4259_; lean_object* v_res_4260_; 
v_zetaDelta_boxed_4257_ = lean_unbox(v_zetaDelta_4249_);
v_zetaHave_boxed_4258_ = lean_unbox(v_zetaHave_4250_);
v_beta_boxed_4259_ = lean_unbox(v_beta_4251_);
{
struct lean_results_1 _res = l_Lean_Meta_zetaReduce(v_e_4248_, v_zetaDelta_boxed_4257_, v_zetaHave_boxed_4258_, v_beta_boxed_4259_, v_a_4252_, v_a_4253_, v_a_4254_, v_a_4255_);
v_res_4260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4260_, 0, _res.v0);
}
lean_dec(v_a_4255_);
lean_dec_ref(v_a_4254_);
lean_dec(v_a_4253_);
lean_dec_ref(v_a_4252_);
return v_res_4260_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4(lean_object* v_upperBound_4261_, lean_object* v___x_4262_, lean_object* v_pre_4263_, lean_object* v_post_4264_, uint8_t v_usedLetOnly_4265_, uint8_t v_skipConstInApp_4266_, uint8_t v_skipInstances_4267_, lean_object* v___x_4268_, lean_object* v_inst_4269_, lean_object* v_R_4270_, lean_object* v_a_4271_, lean_object* v_b_4272_, lean_object* v_c_4273_, lean_object* v___y_4274_, lean_object* v___y_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(v_upperBound_4261_, v___x_4262_, v_pre_4263_, v_post_4264_, v_usedLetOnly_4265_, v_skipConstInApp_4266_, v_skipInstances_4267_, v_a_4271_, v_b_4272_, v___y_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___boxed(lean_object** _args){
lean_object* v_upperBound_4282_ = _args[0];
lean_object* v___x_4283_ = _args[1];
lean_object* v_pre_4284_ = _args[2];
lean_object* v_post_4285_ = _args[3];
lean_object* v_usedLetOnly_4286_ = _args[4];
lean_object* v_skipConstInApp_4287_ = _args[5];
lean_object* v_skipInstances_4288_ = _args[6];
lean_object* v___x_4289_ = _args[7];
lean_object* v_inst_4290_ = _args[8];
lean_object* v_R_4291_ = _args[9];
lean_object* v_a_4292_ = _args[10];
lean_object* v_b_4293_ = _args[11];
lean_object* v_c_4294_ = _args[12];
lean_object* v___y_4295_ = _args[13];
lean_object* v___y_4296_ = _args[14];
lean_object* v___y_4297_ = _args[15];
lean_object* v___y_4298_ = _args[16];
lean_object* v___y_4299_ = _args[17];
lean_object* v___y_4300_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_4301_; uint8_t v_skipConstInApp_boxed_4302_; uint8_t v_skipInstances_boxed_4303_; lean_object* v_res_4304_; 
v_usedLetOnly_boxed_4301_ = lean_unbox(v_usedLetOnly_4286_);
v_skipConstInApp_boxed_4302_ = lean_unbox(v_skipConstInApp_4287_);
v_skipInstances_boxed_4303_ = lean_unbox(v_skipInstances_4288_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4(v_upperBound_4282_, v___x_4283_, v_pre_4284_, v_post_4285_, v_usedLetOnly_boxed_4301_, v_skipConstInApp_boxed_4302_, v_skipInstances_boxed_4303_, v___x_4289_, v_inst_4290_, v_R_4291_, v_a_4292_, v_b_4293_, v_c_4294_, v___y_4295_, v___y_4296_, v___y_4297_, v___y_4298_, v___y_4299_);
v_res_4304_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4304_, 0, _res.v0);
}
lean_dec(v___y_4299_);
lean_dec_ref(v___y_4298_);
lean_dec(v___y_4297_);
lean_dec_ref(v___y_4296_);
lean_dec(v___y_4295_);
lean_dec(v___x_4289_);
lean_dec_ref(v___x_4283_);
lean_dec(v_upperBound_4282_);
return v_res_4304_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6(lean_object* v_00_u03b1_4305_, lean_object* v_name_4306_, uint8_t v_bi_4307_, lean_object* v_type_4308_, lean_object* v_k_4309_, uint8_t v_kind_4310_, lean_object* v___y_4311_, lean_object* v___y_4312_, lean_object* v___y_4313_, lean_object* v___y_4314_, lean_object* v___y_4315_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_name_4306_, v_bi_4307_, v_type_4308_, v_k_4309_, v_kind_4310_, v___y_4311_, v___y_4312_, v___y_4313_, v___y_4314_, v___y_4315_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___boxed(lean_object* v_00_u03b1_4319_, lean_object* v_name_4320_, lean_object* v_bi_4321_, lean_object* v_type_4322_, lean_object* v_k_4323_, lean_object* v_kind_4324_, lean_object* v___y_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_, lean_object* v___y_4329_, lean_object* v___y_4330_){
_start:
{
uint8_t v_bi_boxed_4331_; uint8_t v_kind_boxed_4332_; lean_object* v_res_4333_; 
v_bi_boxed_4331_ = lean_unbox(v_bi_4321_);
v_kind_boxed_4332_ = lean_unbox(v_kind_4324_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6(v_00_u03b1_4319_, v_name_4320_, v_bi_boxed_4331_, v_type_4322_, v_k_4323_, v_kind_boxed_4332_, v___y_4325_, v___y_4326_, v___y_4327_, v___y_4328_, v___y_4329_);
v_res_4333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4333_, 0, _res.v0);
}
lean_dec(v___y_4329_);
lean_dec_ref(v___y_4328_);
lean_dec(v___y_4327_);
lean_dec_ref(v___y_4326_);
lean_dec(v___y_4325_);
return v_res_4333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9(lean_object* v_00_u03b1_4334_, lean_object* v_name_4335_, lean_object* v_type_4336_, lean_object* v_val_4337_, lean_object* v_k_4338_, uint8_t v_nondep_4339_, uint8_t v_kind_4340_, lean_object* v___y_4341_, lean_object* v___y_4342_, lean_object* v___y_4343_, lean_object* v___y_4344_, lean_object* v___y_4345_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(v_name_4335_, v_type_4336_, v_val_4337_, v_k_4338_, v_nondep_4339_, v_kind_4340_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_, v___y_4345_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___boxed(lean_object* v_00_u03b1_4349_, lean_object* v_name_4350_, lean_object* v_type_4351_, lean_object* v_val_4352_, lean_object* v_k_4353_, lean_object* v_nondep_4354_, lean_object* v_kind_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_){
_start:
{
uint8_t v_nondep_boxed_4362_; uint8_t v_kind_boxed_4363_; lean_object* v_res_4364_; 
v_nondep_boxed_4362_ = lean_unbox(v_nondep_4354_);
v_kind_boxed_4363_ = lean_unbox(v_kind_4355_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9(v_00_u03b1_4349_, v_name_4350_, v_type_4351_, v_val_4352_, v_k_4353_, v_nondep_boxed_4362_, v_kind_boxed_4363_, v___y_4356_, v___y_4357_, v___y_4358_, v___y_4359_, v___y_4360_);
v_res_4364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4364_, 0, _res.v0);
}
lean_dec(v___y_4360_);
lean_dec_ref(v___y_4359_);
lean_dec(v___y_4358_);
lean_dec_ref(v___y_4357_);
lean_dec(v___y_4356_);
return v_res_4364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11(lean_object* v_00_u03b1_4365_, lean_object* v_ref_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_ref_4366_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___boxed(lean_object* v_00_u03b1_4374_, lean_object* v_ref_4375_, lean_object* v___y_4376_, lean_object* v___y_4377_, lean_object* v___y_4378_, lean_object* v___y_4379_, lean_object* v___y_4380_){
_start:
{
lean_object* v_res_4381_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11(v_00_u03b1_4374_, v_ref_4375_, v___y_4376_, v___y_4377_, v___y_4378_, v___y_4379_);
v_res_4381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4381_, 0, _res.v0);
}
lean_dec(v___y_4379_);
lean_dec_ref(v___y_4378_);
lean_dec(v___y_4377_);
lean_dec_ref(v___y_4376_);
return v_res_4381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8(lean_object* v_00_u03b1_4382_, lean_object* v_x_4383_, lean_object* v___y_4384_, lean_object* v___y_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_){
_start:
{
return l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(v_x_4383_, v___y_4384_, v___y_4385_, v___y_4386_, v___y_4387_, v___y_4388_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___boxed(lean_object* v_00_u03b1_4392_, lean_object* v_x_4393_, lean_object* v___y_4394_, lean_object* v___y_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_){
_start:
{
lean_object* v_res_4400_; 
{
struct lean_results_1 _res = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8(v_00_u03b1_4392_, v_x_4393_, v___y_4394_, v___y_4395_, v___y_4396_, v___y_4397_, v___y_4398_);
v_res_4400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4400_, 0, _res.v0);
}
lean_dec(v___y_4398_);
lean_dec_ref(v___y_4397_);
lean_dec(v___y_4396_);
lean_dec_ref(v___y_4395_);
lean_dec(v___y_4394_);
return v_res_4400_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(lean_object* v_a_4401_, lean_object* v_as_4402_, size_t v_i_4403_, size_t v_stop_4404_){
_start:
{
uint8_t v___x_4405_; 
v___x_4405_ = lean_usize_dec_eq(v_i_4403_, v_stop_4404_);
if (v___x_4405_ == 0)
{
lean_object* v___x_4406_; uint8_t v___x_4407_; 
v___x_4406_ = lean_array_uget_borrowed(v_as_4402_, v_i_4403_);
v___x_4407_ = l_Lean_instBEqFVarId_beq(v_a_4401_, v___x_4406_);
if (v___x_4407_ == 0)
{
size_t v___x_4408_; size_t v___x_4409_; 
v___x_4408_ = ((size_t)1ULL);
v___x_4409_ = lean_usize_add(v_i_4403_, v___x_4408_);
v_i_4403_ = v___x_4409_;
goto _start;
}
else
{
return v___x_4407_;
}
}
else
{
uint8_t v___x_4411_; 
v___x_4411_ = 0;
return v___x_4411_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0___boxed(lean_object* v_a_4412_, lean_object* v_as_4413_, lean_object* v_i_4414_, lean_object* v_stop_4415_){
_start:
{
size_t v_i_boxed_4416_; size_t v_stop_boxed_4417_; uint8_t v_res_4418_; lean_object* v_r_4419_; 
v_i_boxed_4416_ = lean_unbox_usize(v_i_4414_);
lean_dec(v_i_4414_);
v_stop_boxed_4417_ = lean_unbox_usize(v_stop_4415_);
lean_dec(v_stop_4415_);
v_res_4418_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(v_a_4412_, v_as_4413_, v_i_boxed_4416_, v_stop_boxed_4417_);
lean_dec_ref(v_as_4413_);
lean_dec(v_a_4412_);
v_r_4419_ = lean_box(v_res_4418_);
return v_r_4419_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(lean_object* v_as_4420_, lean_object* v_a_4421_){
_start:
{
lean_object* v___x_4422_; lean_object* v___x_4423_; uint8_t v___x_4424_; 
v___x_4422_ = lean_unsigned_to_nat(0u);
v___x_4423_ = lean_array_get_size(v_as_4420_);
v___x_4424_ = lean_nat_dec_lt(v___x_4422_, v___x_4423_);
if (v___x_4424_ == 0)
{
return v___x_4424_;
}
else
{
size_t v___x_4425_; size_t v___x_4426_; uint8_t v___x_4427_; 
v___x_4425_ = ((size_t)0ULL);
v___x_4426_ = lean_usize_of_nat(v___x_4423_);
v___x_4427_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(v_a_4421_, v_as_4420_, v___x_4425_, v___x_4426_);
return v___x_4427_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0___boxed(lean_object* v_as_4428_, lean_object* v_a_4429_){
_start:
{
uint8_t v_res_4430_; lean_object* v_r_4431_; 
v_res_4430_ = l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(v_as_4428_, v_a_4429_);
lean_dec(v_a_4429_);
lean_dec_ref(v_as_4428_);
v_r_4431_ = lean_box(v_res_4430_);
return v_r_4431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaFVars___lam__1(lean_object* v_fvars_4432_, lean_object* v_e_4433_, lean_object* v___y_4434_, lean_object* v___y_4435_, lean_object* v___y_4436_, lean_object* v___y_4437_){
_start:
{
lean_object* v___x_4442_; 
v___x_4442_ = l_Lean_Expr_getAppFn(v_e_4433_);
if (lean_ptr_tag(v___x_4442_) == 1)
{
lean_object* v_fvarId_4443_; uint8_t v___x_4444_; 
v_fvarId_4443_ = lean_ctor_get(v___x_4442_, 0);
lean_inc(v_fvarId_4443_);
lean_dec_ref_known(v___x_4442_, 1);
v___x_4444_ = l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(v_fvars_4432_, v_fvarId_4443_);
if (v___x_4444_ == 0)
{
lean_dec(v_fvarId_4443_);
goto v___jp_4439_;
}
else
{
uint8_t v___x_4445_; lean_object* v___y_4446_; uint8_t v___y_4447_; 
v___x_4445_ = 0;
{
struct lean_results_1 _res = l_Lean_FVarId_getValue_x3f___redArg(v_fvarId_4443_, v___x_4445_, v___y_4434_, v___y_4436_, v___y_4437_);
v___y_4446_ = _res.v0;
v___y_4447_ = _res.v1;
}
if (v___y_4447_ == 0)
{
if (lean_obj_tag(v___y_4446_) == 1)
{
lean_object* v_val_4448_; lean_object* v___x_4450_; uint8_t v_isShared_4451_; uint8_t v_isSharedCheck_4465_; 
v_val_4448_ = lean_ctor_get(v___y_4446_, 0);
v_isSharedCheck_4465_ = !lean_is_exclusive(v___y_4446_);
if (v_isSharedCheck_4465_ == 0)
{
v___x_4450_ = v___y_4446_;
v_isShared_4451_ = v_isSharedCheck_4465_;
goto v_resetjp_4449_;
}
else
{
lean_inc(v_val_4448_);
lean_dec(v___y_4446_);
v___x_4450_ = lean_box(0);
v_isShared_4451_ = v_isSharedCheck_4465_;
goto v_resetjp_4449_;
}
v_resetjp_4449_:
{
lean_object* v___y_4452_; uint8_t v___y_4453_; lean_object* v___y_4455_; uint8_t v___x_4461_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_val_4448_, v___y_4435_);
v___y_4452_ = _res.v0;
v___y_4453_ = _res.v1;
}
v___x_4461_ = l_Lean_Expr_isApp(v_e_4433_);
if (v___x_4461_ == 0)
{
lean_object* v___x_4462_; 
v___x_4462_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_4455_ = v___x_4462_;
goto v___jp_4454_;
}
else
{
lean_object* v___x_4463_; lean_object* v___x_4464_; 
v___x_4463_ = l_Lean_Expr_getAppNumArgs(v_e_4433_);
v___x_4464_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4463_, v_e_4433_);
lean_dec(v___x_4463_);
v___y_4455_ = v___x_4464_;
goto v___jp_4454_;
}
v___jp_4454_:
{
lean_object* v___x_4456_; lean_object* v___x_4458_; 
v___x_4456_ = l_Lean_Expr_beta(v___y_4452_, v___y_4455_);
if (v_isShared_4451_ == 0)
{
lean_ctor_set(v___x_4450_, 0, v___x_4456_);
v___x_4458_ = v___x_4450_;
goto v_reusejp_4457_;
}
else
{
lean_object* v_reuseFailAlloc_4460_; 
v_reuseFailAlloc_4460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4460_, 0, v___x_4456_);
v___x_4458_ = v_reuseFailAlloc_4460_;
goto v_reusejp_4457_;
}
v_reusejp_4457_:
{
uint8_t v_tag_4459_; 
v_tag_4459_ = 0;
struct lean_results_1 _res = {v___x_4458_, v_tag_4459_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_4446_);
goto v___jp_4439_;
}
}
else
{
uint8_t v_tag_4466_; 
v_tag_4466_ = 1;
struct lean_results_1 _res = {v___y_4446_, v_tag_4466_};
return _res;
}
}
}
else
{
lean_object* v___x_4467_; uint8_t v_tag_4468_; 
lean_dec_ref(v___x_4442_);
v___x_4467_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_4468_ = 0;
struct lean_results_1 _res = {v___x_4467_, v_tag_4468_};
return _res;
}
v___jp_4439_:
{
lean_object* v___x_4440_; uint8_t v_tag_4441_; 
v___x_4440_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_4441_ = 0;
struct lean_results_1 _res = {v___x_4440_, v_tag_4441_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___lam__1___boxed(lean_object* v_fvars_4469_, lean_object* v_e_4470_, lean_object* v___y_4471_, lean_object* v___y_4472_, lean_object* v___y_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_){
_start:
{
lean_object* v_res_4476_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaDeltaFVars___lam__1(v_fvars_4469_, v_e_4470_, v___y_4471_, v___y_4472_, v___y_4473_, v___y_4474_);
v_res_4476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4476_, 0, _res.v0);
}
lean_dec(v___y_4474_);
lean_dec_ref(v___y_4473_);
lean_dec(v___y_4472_);
lean_dec_ref(v___y_4471_);
lean_dec_ref(v_e_4470_);
lean_dec_ref(v_fvars_4469_);
return v_res_4476_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_zetaDeltaFVars(lean_object* v_e_4477_, lean_object* v_fvars_4478_, lean_object* v_a_4479_, lean_object* v_a_4480_, lean_object* v_a_4481_, lean_object* v_a_4482_){
_start:
{
lean_object* v___f_4484_; lean_object* v_pre_4485_; uint8_t v___x_4486_; 
v___f_4484_ = ((lean_object*)(l_Lean_Meta_zetaReduce___closed__0));
v_pre_4485_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaDeltaFVars___lam__1___boxed), 7, 1);
lean_closure_set(v_pre_4485_, 0, v_fvars_4478_);
v___x_4486_ = 0;
return l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_e_4477_, v_pre_4485_, v___f_4484_, v___x_4486_, v___x_4486_, v_a_4479_, v_a_4480_, v_a_4481_, v_a_4482_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___boxed(lean_object* v_e_4489_, lean_object* v_fvars_4490_, lean_object* v_a_4491_, lean_object* v_a_4492_, lean_object* v_a_4493_, lean_object* v_a_4494_, lean_object* v_a_4495_){
_start:
{
lean_object* v_res_4496_; 
{
struct lean_results_1 _res = l_Lean_Meta_zetaDeltaFVars(v_e_4489_, v_fvars_4490_, v_a_4491_, v_a_4492_, v_a_4493_, v_a_4494_);
v_res_4496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4496_, 0, _res.v0);
}
lean_dec(v_a_4494_);
lean_dec_ref(v_a_4493_);
lean_dec(v_a_4492_);
lean_dec_ref(v_a_4491_);
return v_res_4496_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4497_; 
v___x_4497_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4497_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_4498_; lean_object* v___x_4499_; 
v___x_4498_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0);
v___x_4499_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4499_, 0, v___x_4498_);
return v___x_4499_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_4500_; lean_object* v___x_4501_; 
v___x_4500_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1);
v___x_4501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4501_, 0, v___x_4500_);
lean_ctor_set(v___x_4501_, 1, v___x_4500_);
return v___x_4501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(lean_object* v_env_4502_, lean_object* v___y_4503_){
_start:
{
lean_object* v___x_4505_; lean_object* v_nextMacroScope_4506_; lean_object* v_ngen_4507_; lean_object* v_auxDeclNGen_4508_; lean_object* v_traceState_4509_; lean_object* v_recordedDeps_4510_; lean_object* v_messages_4511_; lean_object* v_infoState_4512_; lean_object* v_snapshotTasks_4513_; lean_object* v___x_4515_; uint8_t v_isShared_4516_; uint8_t v_isSharedCheck_4524_; 
v___x_4505_ = lean_st_ref_take(v___y_4503_);
v_nextMacroScope_4506_ = lean_ctor_get(v___x_4505_, 1);
v_ngen_4507_ = lean_ctor_get(v___x_4505_, 2);
v_auxDeclNGen_4508_ = lean_ctor_get(v___x_4505_, 3);
v_traceState_4509_ = lean_ctor_get(v___x_4505_, 4);
v_recordedDeps_4510_ = lean_ctor_get(v___x_4505_, 6);
v_messages_4511_ = lean_ctor_get(v___x_4505_, 7);
v_infoState_4512_ = lean_ctor_get(v___x_4505_, 8);
v_snapshotTasks_4513_ = lean_ctor_get(v___x_4505_, 9);
v_isSharedCheck_4524_ = !lean_is_exclusive(v___x_4505_);
if (v_isSharedCheck_4524_ == 0)
{
lean_object* v_unused_4525_; lean_object* v_unused_4526_; 
v_unused_4525_ = lean_ctor_get(v___x_4505_, 5);
lean_dec(v_unused_4525_);
v_unused_4526_ = lean_ctor_get(v___x_4505_, 0);
lean_dec(v_unused_4526_);
v___x_4515_ = v___x_4505_;
v_isShared_4516_ = v_isSharedCheck_4524_;
goto v_resetjp_4514_;
}
else
{
lean_inc(v_snapshotTasks_4513_);
lean_inc(v_infoState_4512_);
lean_inc(v_messages_4511_);
lean_inc(v_recordedDeps_4510_);
lean_inc(v_traceState_4509_);
lean_inc(v_auxDeclNGen_4508_);
lean_inc(v_ngen_4507_);
lean_inc(v_nextMacroScope_4506_);
lean_dec(v___x_4505_);
v___x_4515_ = lean_box(0);
v_isShared_4516_ = v_isSharedCheck_4524_;
goto v_resetjp_4514_;
}
v_resetjp_4514_:
{
lean_object* v___x_4517_; lean_object* v___x_4518_; lean_object* v___x_4520_; 
v___x_4517_ = lean_box(0);
v___x_4518_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2);
if (v_isShared_4516_ == 0)
{
lean_ctor_set(v___x_4515_, 5, v___x_4518_);
lean_ctor_set(v___x_4515_, 0, v_env_4502_);
v___x_4520_ = v___x_4515_;
goto v_reusejp_4519_;
}
else
{
lean_object* v_reuseFailAlloc_4523_; 
v_reuseFailAlloc_4523_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4523_, 0, v_env_4502_);
lean_ctor_set(v_reuseFailAlloc_4523_, 1, v_nextMacroScope_4506_);
lean_ctor_set(v_reuseFailAlloc_4523_, 2, v_ngen_4507_);
lean_ctor_set(v_reuseFailAlloc_4523_, 3, v_auxDeclNGen_4508_);
lean_ctor_set(v_reuseFailAlloc_4523_, 4, v_traceState_4509_);
lean_ctor_set(v_reuseFailAlloc_4523_, 5, v___x_4518_);
lean_ctor_set(v_reuseFailAlloc_4523_, 6, v_recordedDeps_4510_);
lean_ctor_set(v_reuseFailAlloc_4523_, 7, v_messages_4511_);
lean_ctor_set(v_reuseFailAlloc_4523_, 8, v_infoState_4512_);
lean_ctor_set(v_reuseFailAlloc_4523_, 9, v_snapshotTasks_4513_);
v___x_4520_ = v_reuseFailAlloc_4523_;
goto v_reusejp_4519_;
}
v_reusejp_4519_:
{
lean_object* v___x_4521_; uint8_t v_tag_4522_; 
v___x_4521_ = lean_st_ref_put(v___y_4503_, v___x_4520_);
v_tag_4522_ = 0;
struct lean_results_1 _res = {v___x_4517_, v_tag_4522_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___boxed(lean_object* v_env_4527_, lean_object* v___y_4528_, lean_object* v___y_4529_){
_start:
{
lean_object* v_res_4530_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4527_, v___y_4528_);
v_res_4530_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4530_, 0, _res.v0);
}
lean_dec(v___y_4528_);
return v_res_4530_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0(lean_object* v_env_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_){
_start:
{
return l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4531_, v___y_4533_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___boxed(lean_object* v_env_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_){
_start:
{
lean_object* v_res_4541_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0(v_env_4537_, v___y_4538_, v___y_4539_);
v_res_4541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4541_, 0, _res.v0);
}
lean_dec(v___y_4539_);
lean_dec_ref(v___y_4538_);
return v_res_4541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldDeclsFrom___lam__1(lean_object* v_env_4542_, lean_object* v___x_4543_, uint8_t v___x_4544_, lean_object* v_e_4545_, lean_object* v___y_4546_, lean_object* v___y_4547_){
_start:
{
lean_object* v___x_4549_; 
v___x_4549_ = l_Lean_Expr_getAppFn(v_e_4545_);
if (lean_ptr_tag(v___x_4549_) == 4)
{
lean_object* v_declName_4550_; lean_object* v_us_4551_; uint8_t v___x_4552_; uint8_t v___x_4553_; 
v_declName_4550_ = lean_ctor_get(v___x_4549_, 0);
lean_inc(v_declName_4550_);
v_us_4551_ = lean_ctor_get(v___x_4549_, 1);
lean_inc(v_us_4551_);
lean_dec_ref_known(v___x_4549_, 2);
v___x_4552_ = 1;
v___x_4553_ = l_Lean_Environment_contains(v_env_4542_, v_declName_4550_, v___x_4552_);
if (v___x_4553_ == 0)
{
lean_object* v___x_4554_; 
v___x_4554_ = l_Lean_Environment_find_x3f(v___x_4543_, v_declName_4550_, v___x_4544_);
lean_dec(v_declName_4550_);
if (lean_obj_tag(v___x_4554_) == 1)
{
lean_object* v_val_4555_; lean_object* v___x_4557_; uint8_t v_isShared_4558_; uint8_t v_isSharedCheck_4576_; 
v_val_4555_ = lean_ctor_get(v___x_4554_, 0);
v_isSharedCheck_4576_ = !lean_is_exclusive(v___x_4554_);
if (v_isSharedCheck_4576_ == 0)
{
v___x_4557_ = v___x_4554_;
v_isShared_4558_ = v_isSharedCheck_4576_;
goto v_resetjp_4556_;
}
else
{
lean_inc(v_val_4555_);
lean_dec(v___x_4554_);
v___x_4557_ = lean_box(0);
v_isShared_4558_ = v_isSharedCheck_4576_;
goto v_resetjp_4556_;
}
v_resetjp_4556_:
{
uint8_t v___x_4559_; 
v___x_4559_ = l_Lean_ConstantInfo_hasValue(v_val_4555_, v___x_4552_);
if (v___x_4559_ == 0)
{
lean_object* v___x_4560_; uint8_t v_tag_4561_; 
lean_del_object(v___x_4557_);
lean_dec(v_val_4555_);
lean_dec(v_us_4551_);
v___x_4560_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_4561_ = 0;
struct lean_results_1 _res = {v___x_4560_, v_tag_4561_};
return _res;
}
else
{
lean_object* v___y_4562_; uint8_t v___y_4563_; 
{
struct lean_results_1 _res = l_Lean_Core_instantiateValueLevelParams(v_val_4555_, v_us_4551_, v___x_4552_, v___y_4546_, v___y_4547_);
v___y_4562_ = _res.v0;
v___y_4563_ = _res.v1;
}
lean_dec(v_val_4555_);
if (v___y_4563_ == 0)
{
lean_object* v___y_4565_; uint8_t v___x_4571_; 
v___x_4571_ = l_Lean_Expr_isApp(v_e_4545_);
if (v___x_4571_ == 0)
{
lean_object* v___x_4572_; 
v___x_4572_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_4565_ = v___x_4572_;
goto v___jp_4564_;
}
else
{
lean_object* v___x_4573_; lean_object* v___x_4574_; 
v___x_4573_ = l_Lean_Expr_getAppNumArgs(v_e_4545_);
v___x_4574_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4573_, v_e_4545_);
lean_dec(v___x_4573_);
v___y_4565_ = v___x_4574_;
goto v___jp_4564_;
}
v___jp_4564_:
{
lean_object* v___x_4566_; lean_object* v___x_4568_; 
v___x_4566_ = l_Lean_Expr_beta(v___y_4562_, v___y_4565_);
if (v_isShared_4558_ == 0)
{
lean_ctor_set(v___x_4557_, 0, v___x_4566_);
v___x_4568_ = v___x_4557_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4570_; 
v_reuseFailAlloc_4570_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4570_, 0, v___x_4566_);
v___x_4568_ = v_reuseFailAlloc_4570_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
uint8_t v_tag_4569_; 
v_tag_4569_ = 0;
struct lean_results_1 _res = {v___x_4568_, v_tag_4569_};
return _res;
}
}
}
else
{
uint8_t v_tag_4575_; 
lean_del_object(v___x_4557_);
v_tag_4575_ = 1;
struct lean_results_1 _res = {v___y_4562_, v_tag_4575_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4577_; uint8_t v_tag_4578_; 
lean_dec(v___x_4554_);
lean_dec(v_us_4551_);
v___x_4577_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_4578_ = 0;
struct lean_results_1 _res = {v___x_4577_, v_tag_4578_};
return _res;
}
}
else
{
lean_object* v___x_4579_; uint8_t v_tag_4580_; 
lean_dec(v_us_4551_);
lean_dec(v_declName_4550_);
v___x_4579_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_4580_ = 0;
struct lean_results_1 _res = {v___x_4579_, v_tag_4580_};
return _res;
}
}
else
{
lean_object* v___x_4581_; uint8_t v_tag_4582_; 
lean_dec_ref(v___x_4549_);
v___x_4581_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_4582_ = 0;
struct lean_results_1 _res = {v___x_4581_, v_tag_4582_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__1___boxed(lean_object* v_env_4583_, lean_object* v___x_4584_, lean_object* v___x_4585_, lean_object* v_e_4586_, lean_object* v___y_4587_, lean_object* v___y_4588_, lean_object* v___y_4589_){
_start:
{
uint8_t v___x_1594__boxed_4590_; lean_object* v_res_4591_; 
v___x_1594__boxed_4590_ = lean_unbox(v___x_4585_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDeclsFrom___lam__1(v_env_4583_, v___x_4584_, v___x_1594__boxed_4590_, v_e_4586_, v___y_4587_, v___y_4588_);
v_res_4591_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4591_, 0, _res.v0);
}
lean_dec(v___y_4588_);
lean_dec_ref(v___y_4587_);
lean_dec_ref(v_e_4586_);
lean_dec_ref(v___x_4584_);
lean_dec_ref(v_env_4583_);
return v_res_4591_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldDeclsFrom___lam__0(lean_object* v_biggerEnv_4592_, lean_object* v_e_4593_, lean_object* v___f_4594_, lean_object* v___y_4595_, lean_object* v___y_4596_){
_start:
{
lean_object* v___x_4598_; lean_object* v_env_4599_; uint8_t v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4602_; lean_object* v___f_4603_; lean_object* v___y_4604_; uint8_t v___y_4605_; 
v___x_4598_ = lean_st_ref_get(v___y_4596_);
v_env_4599_ = lean_ctor_get(v___x_4598_, 0);
lean_inc_ref(v_env_4599_);
lean_dec(v___x_4598_);
v___x_4600_ = 0;
v___x_4601_ = l_Lean_Environment_setExporting(v_biggerEnv_4592_, v___x_4600_);
v___x_4602_ = lean_box(v___x_4600_);
lean_inc_ref(v___x_4601_);
v___f_4603_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldDeclsFrom___lam__1___boxed), 7, 3);
lean_closure_set(v___f_4603_, 0, v_env_4599_);
lean_closure_set(v___f_4603_, 1, v___x_4601_);
lean_closure_set(v___f_4603_, 2, v___x_4602_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v___x_4601_, v___y_4596_);
v___y_4604_ = _res.v0;
v___y_4605_ = _res.v1;
}
lean_dec(v___y_4604_);
return l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_4593_, v___f_4603_, v___f_4594_, v___y_4595_, v___y_4596_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__0___boxed(lean_object* v_biggerEnv_4608_, lean_object* v_e_4609_, lean_object* v___f_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_, lean_object* v___y_4613_){
_start:
{
lean_object* v_res_4614_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDeclsFrom___lam__0(v_biggerEnv_4608_, v_e_4609_, v___f_4610_, v___y_4611_, v___y_4612_);
v_res_4614_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4614_, 0, _res.v0);
}
lean_dec(v___y_4612_);
lean_dec_ref(v___y_4611_);
return v_res_4614_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(lean_object* v_env_4615_, lean_object* v_x_4616_, lean_object* v___y_4617_, lean_object* v___y_4618_){
_start:
{
lean_object* v___x_4620_; lean_object* v_env_4621_; lean_object* v_a_4623_; lean_object* v___y_4627_; uint8_t v___y_4628_; lean_object* v___x_4629_; 
v___x_4620_ = lean_st_ref_get(v___y_4618_);
v_env_4621_ = lean_ctor_get(v___x_4620_, 0);
lean_inc_ref(v_env_4621_);
lean_dec(v___x_4620_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4615_, v___y_4618_);
v___y_4627_ = _res.v0;
v___y_4628_ = _res.v1;
}
lean_dec(v___y_4627_);
lean_inc(v___y_4618_);
lean_inc_ref(v___y_4617_);
v___x_4629_ = lean_apply_3(v_x_4616_, v___y_4617_, v___y_4618_, lean_box(0));
if (lean_ptr_tag(v___x_4629_) == 0)
{
lean_object* v_a_4630_; lean_object* v___y_4631_; uint8_t v___y_4632_; uint8_t v_tag_4633_; 
v_a_4630_ = lean_ctor_get(v___x_4629_, 0);
lean_inc(v_a_4630_);
lean_dec_ref_known(v___x_4629_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4621_, v___y_4618_);
v___y_4631_ = _res.v0;
v___y_4632_ = _res.v1;
}
lean_dec(v___y_4631_);
v_tag_4633_ = 0;
struct lean_results_1 _res = {v_a_4630_, v_tag_4633_};
return _res;
}
else
{
lean_object* v_a_4634_; 
v_a_4634_ = lean_ctor_get(v___x_4629_, 0);
lean_inc(v_a_4634_);
lean_dec_ref_known(v___x_4629_, 1);
v_a_4623_ = v_a_4634_;
goto v___jp_4622_;
}
v___jp_4622_:
{
lean_object* v___y_4624_; uint8_t v___y_4625_; uint8_t v_tag_4626_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4621_, v___y_4618_);
v___y_4624_ = _res.v0;
v___y_4625_ = _res.v1;
}
lean_dec(v___y_4624_);
v_tag_4626_ = 1;
struct lean_results_1 _res = {v_a_4623_, v_tag_4626_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg___boxed(lean_object* v_env_4635_, lean_object* v_x_4636_, lean_object* v___y_4637_, lean_object* v___y_4638_, lean_object* v___y_4639_){
_start:
{
lean_object* v_res_4640_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(v_env_4635_, v_x_4636_, v___y_4637_, v___y_4638_);
v_res_4640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4640_, 0, _res.v0);
}
lean_dec(v___y_4638_);
lean_dec_ref(v___y_4637_);
return v_res_4640_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldDeclsFrom(lean_object* v_biggerEnv_4641_, lean_object* v_e_4642_, lean_object* v_a_4643_, lean_object* v_a_4644_){
_start:
{
lean_object* v___f_4646_; lean_object* v___f_4647_; lean_object* v___x_4648_; lean_object* v_env_4649_; lean_object* v___x_4650_; 
v___f_4646_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__1));
v___f_4647_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldDeclsFrom___lam__0___boxed), 6, 3);
lean_closure_set(v___f_4647_, 0, v_biggerEnv_4641_);
lean_closure_set(v___f_4647_, 1, v_e_4642_);
lean_closure_set(v___f_4647_, 2, v___f_4646_);
v___x_4648_ = lean_st_ref_get(v_a_4644_);
v_env_4649_ = lean_ctor_get(v___x_4648_, 0);
lean_inc_ref(v_env_4649_);
lean_dec(v___x_4648_);
v___x_4650_ = l_Lean_Environment_unlockAsync(v_env_4649_);
return l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(v___x_4650_, v___f_4647_, v_a_4643_, v_a_4644_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___boxed(lean_object* v_biggerEnv_4653_, lean_object* v_e_4654_, lean_object* v_a_4655_, lean_object* v_a_4656_, lean_object* v_a_4657_){
_start:
{
lean_object* v_res_4658_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDeclsFrom(v_biggerEnv_4653_, v_e_4654_, v_a_4655_, v_a_4656_);
v_res_4658_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4658_, 0, _res.v0);
}
lean_dec(v_a_4656_);
lean_dec_ref(v_a_4655_);
return v_res_4658_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1(lean_object* v_00_u03b1_4659_, lean_object* v_env_4660_, lean_object* v_x_4661_, lean_object* v___y_4662_, lean_object* v___y_4663_){
_start:
{
return l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(v_env_4660_, v_x_4661_, v___y_4662_, v___y_4663_);
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___boxed(lean_object* v_00_u03b1_4667_, lean_object* v_env_4668_, lean_object* v_x_4669_, lean_object* v___y_4670_, lean_object* v___y_4671_, lean_object* v___y_4672_){
_start:
{
lean_object* v_res_4673_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1(v_00_u03b1_4667_, v_env_4668_, v_x_4669_, v___y_4670_, v___y_4671_);
v_res_4673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4673_, 0, _res.v0);
}
lean_dec(v___y_4671_);
lean_dec_ref(v___y_4670_);
return v_res_4673_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(lean_object* v_af_4674_, lean_object* v_axs_4675_, lean_object* v_as_4676_, size_t v_i_4677_, size_t v_stop_4678_){
_start:
{
uint8_t v___x_4683_; 
v___x_4683_ = lean_usize_dec_eq(v_i_4677_, v_stop_4678_);
if (v___x_4683_ == 0)
{
lean_object* v___x_4684_; lean_object* v_fst_4685_; lean_object* v_snd_4686_; lean_object* v___x_4687_; uint8_t v___x_4688_; 
v___x_4684_ = lean_array_uget_borrowed(v_as_4676_, v_i_4677_);
v_fst_4685_ = lean_ctor_get(v___x_4684_, 0);
v_snd_4686_ = lean_ctor_get(v___x_4684_, 1);
v___x_4687_ = l_Lean_Expr_constName_x21(v_af_4674_);
v___x_4688_ = lean_name_eq(v___x_4687_, v_fst_4685_);
lean_dec(v___x_4687_);
if (v___x_4688_ == 0)
{
goto v___jp_4679_;
}
else
{
lean_object* v___x_4689_; uint8_t v___x_4690_; 
v___x_4689_ = lean_array_get_size(v_axs_4675_);
v___x_4690_ = lean_nat_dec_le(v___x_4689_, v_snd_4686_);
if (v___x_4690_ == 0)
{
goto v___jp_4679_;
}
else
{
return v___x_4690_;
}
}
}
else
{
uint8_t v___x_4691_; 
v___x_4691_ = 0;
return v___x_4691_;
}
v___jp_4679_:
{
size_t v___x_4680_; size_t v___x_4681_; 
v___x_4680_ = ((size_t)1ULL);
v___x_4681_ = lean_usize_add(v_i_4677_, v___x_4680_);
v_i_4677_ = v___x_4681_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0___boxed(lean_object* v_af_4692_, lean_object* v_axs_4693_, lean_object* v_as_4694_, lean_object* v_i_4695_, lean_object* v_stop_4696_){
_start:
{
size_t v_i_boxed_4697_; size_t v_stop_boxed_4698_; uint8_t v_res_4699_; lean_object* v_r_4700_; 
v_i_boxed_4697_ = lean_unbox_usize(v_i_4695_);
lean_dec(v_i_4695_);
v_stop_boxed_4698_ = lean_unbox_usize(v_stop_4696_);
lean_dec(v_stop_4696_);
v_res_4699_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(v_af_4692_, v_axs_4693_, v_as_4694_, v_i_boxed_4697_, v_stop_boxed_4698_);
lean_dec_ref(v_as_4694_);
lean_dec_ref(v_axs_4693_);
lean_dec_ref(v_af_4692_);
v_r_4700_ = lean_box(v_res_4699_);
return v_r_4700_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(lean_object* v_fns_4701_, lean_object* v_a_4702_){
_start:
{
lean_object* v_af_4704_; lean_object* v_axs_4705_; lean_object* v___x_4713_; uint8_t v___x_4714_; 
v___x_4713_ = l_Lean_Expr_getAppFn(v_a_4702_);
v___x_4714_ = l_Lean_Expr_isApp(v_a_4702_);
if (v___x_4714_ == 0)
{
lean_object* v___x_4715_; 
v___x_4715_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v_af_4704_ = v___x_4713_;
v_axs_4705_ = v___x_4715_;
goto v___jp_4703_;
}
else
{
lean_object* v___x_4716_; lean_object* v___x_4717_; 
v___x_4716_ = l_Lean_Expr_getAppNumArgs(v_a_4702_);
v___x_4717_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4716_, v_a_4702_);
lean_dec(v___x_4716_);
v_af_4704_ = v___x_4713_;
v_axs_4705_ = v___x_4717_;
goto v___jp_4703_;
}
v___jp_4703_:
{
uint8_t v___x_4706_; 
v___x_4706_ = l_Lean_Expr_isConst(v_af_4704_);
if (v___x_4706_ == 0)
{
lean_dec_ref(v_axs_4705_);
lean_dec_ref(v_af_4704_);
return v___x_4706_;
}
else
{
lean_object* v___x_4707_; lean_object* v___x_4708_; uint8_t v___x_4709_; 
v___x_4707_ = lean_unsigned_to_nat(0u);
v___x_4708_ = lean_array_get_size(v_fns_4701_);
v___x_4709_ = lean_nat_dec_lt(v___x_4707_, v___x_4708_);
if (v___x_4709_ == 0)
{
lean_dec_ref(v_axs_4705_);
lean_dec_ref(v_af_4704_);
return v___x_4709_;
}
else
{
if (v___x_4709_ == 0)
{
lean_dec_ref(v_axs_4705_);
lean_dec_ref(v_af_4704_);
return v___x_4709_;
}
else
{
size_t v___x_4710_; size_t v___x_4711_; uint8_t v___x_4712_; 
v___x_4710_ = ((size_t)0ULL);
v___x_4711_ = lean_usize_of_nat(v___x_4708_);
v___x_4712_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(v_af_4704_, v_axs_4705_, v_fns_4701_, v___x_4710_, v___x_4711_);
lean_dec_ref(v_axs_4705_);
lean_dec_ref(v_af_4704_);
return v___x_4712_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg___boxed(lean_object* v_fns_4718_, lean_object* v_a_4719_){
_start:
{
uint8_t v_res_4720_; lean_object* v_r_4721_; 
v_res_4720_ = l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(v_fns_4718_, v_a_4719_);
lean_dec_ref(v_a_4719_);
lean_dec_ref(v_fns_4718_);
v_r_4721_ = lean_box(v_res_4720_);
return v_r_4721_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(lean_object* v_fns_4722_, lean_object* v_as_4723_, size_t v_i_4724_, size_t v_stop_4725_){
_start:
{
uint8_t v___x_4726_; 
v___x_4726_ = lean_usize_dec_eq(v_i_4724_, v_stop_4725_);
if (v___x_4726_ == 0)
{
lean_object* v___x_4727_; uint8_t v___x_4728_; 
v___x_4727_ = lean_array_uget_borrowed(v_as_4723_, v_i_4724_);
v___x_4728_ = l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(v_fns_4722_, v___x_4727_);
if (v___x_4728_ == 0)
{
size_t v___x_4729_; size_t v___x_4730_; 
v___x_4729_ = ((size_t)1ULL);
v___x_4730_ = lean_usize_add(v_i_4724_, v___x_4729_);
v_i_4724_ = v___x_4730_;
goto _start;
}
else
{
return v___x_4728_;
}
}
else
{
uint8_t v___x_4732_; 
v___x_4732_ = 0;
return v___x_4732_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0___boxed(lean_object* v_fns_4733_, lean_object* v_as_4734_, lean_object* v_i_4735_, lean_object* v_stop_4736_){
_start:
{
size_t v_i_boxed_4737_; size_t v_stop_boxed_4738_; uint8_t v_res_4739_; lean_object* v_r_4740_; 
v_i_boxed_4737_ = lean_unbox_usize(v_i_4735_);
lean_dec(v_i_4735_);
v_stop_boxed_4738_ = lean_unbox_usize(v_stop_4736_);
lean_dec(v_stop_4736_);
v_res_4739_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(v_fns_4733_, v_as_4734_, v_i_boxed_4737_, v_stop_boxed_4738_);
lean_dec_ref(v_as_4734_);
lean_dec_ref(v_fns_4733_);
v_r_4740_ = lean_box(v_res_4739_);
return v_r_4740_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(lean_object* v_fns_4741_, lean_object* v___x_4742_, lean_object* v_x_4743_, lean_object* v_x_4744_, lean_object* v___y_4745_, lean_object* v___y_4746_){
_start:
{
if (lean_ptr_tag(v_x_4743_) == 5)
{
lean_object* v_fn_4751_; lean_object* v_arg_4752_; lean_object* v___x_4753_; 
v_fn_4751_ = lean_ctor_get(v_x_4743_, 0);
v_arg_4752_ = lean_ctor_get(v_x_4743_, 1);
lean_inc_ref(v_arg_4752_);
v___x_4753_ = lean_array_push(v_x_4744_, v_arg_4752_);
v_x_4743_ = v_fn_4751_;
v_x_4744_ = v___x_4753_;
goto _start;
}
else
{
uint8_t v___x_4756_; 
v___x_4756_ = l_Lean_Expr_isConst(v_x_4743_);
if (v___x_4756_ == 0)
{
lean_dec_ref(v_x_4744_);
goto v___jp_4748_;
}
else
{
lean_object* v___x_4757_; lean_object* v___x_4758_; uint8_t v___x_4759_; 
v___x_4757_ = lean_unsigned_to_nat(0u);
v___x_4758_ = lean_array_get_size(v_x_4744_);
v___x_4759_ = lean_nat_dec_lt(v___x_4757_, v___x_4758_);
if (v___x_4759_ == 0)
{
lean_dec_ref(v_x_4744_);
goto v___jp_4748_;
}
else
{
if (v___x_4759_ == 0)
{
lean_dec_ref(v_x_4744_);
goto v___jp_4748_;
}
else
{
size_t v___x_4760_; size_t v___x_4761_; uint8_t v___x_4762_; 
v___x_4760_ = ((size_t)0ULL);
v___x_4761_ = lean_usize_of_nat(v___x_4758_);
v___x_4762_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(v_fns_4741_, v_x_4744_, v___x_4760_, v___x_4761_);
if (v___x_4762_ == 0)
{
lean_dec_ref(v_x_4744_);
goto v___jp_4748_;
}
else
{
lean_object* v___x_4763_; uint8_t v___x_4764_; lean_object* v___x_4765_; 
v___x_4763_ = l_Lean_Expr_constName_x21(v_x_4743_);
v___x_4764_ = 0;
v___x_4765_ = l_Lean_Environment_find_x3f(v___x_4742_, v___x_4763_, v___x_4764_);
lean_dec(v___x_4763_);
if (lean_obj_tag(v___x_4765_) == 1)
{
lean_object* v_val_4766_; 
v_val_4766_ = lean_ctor_get(v___x_4765_, 0);
lean_inc(v_val_4766_);
lean_dec_ref_known(v___x_4765_, 1);
if (lean_obj_tag(v_val_4766_) == 2)
{
lean_object* v___x_4767_; lean_object* v___y_4768_; uint8_t v___y_4769_; lean_object* v___x_4771_; uint8_t v_isShared_4772_; uint8_t v_isSharedCheck_4779_; 
v___x_4767_ = l_Lean_Expr_constLevels_x21(v_x_4743_);
{
struct lean_results_1 _res = l_Lean_Core_instantiateValueLevelParams(v_val_4766_, v___x_4767_, v___x_4759_, v___y_4745_, v___y_4746_);
v___y_4768_ = _res.v0;
v___y_4769_ = _res.v1;
}
v_isSharedCheck_4779_ = !lean_is_exclusive(v_val_4766_);
if (v_isSharedCheck_4779_ == 0)
{
lean_object* v_unused_4780_; 
v_unused_4780_ = lean_ctor_get(v_val_4766_, 0);
lean_dec(v_unused_4780_);
v___x_4771_ = v_val_4766_;
v_isShared_4772_ = v_isSharedCheck_4779_;
goto v_resetjp_4770_;
}
else
{
lean_dec(v_val_4766_);
v___x_4771_ = lean_box(0);
v_isShared_4772_ = v_isSharedCheck_4779_;
goto v_resetjp_4770_;
}
v_resetjp_4770_:
{
if (v___y_4769_ == 0)
{
lean_object* v___x_4773_; lean_object* v___x_4775_; 
v___x_4773_ = l_Lean_Expr_betaRev(v___y_4768_, v_x_4744_, v___x_4764_, v___x_4764_);
lean_dec_ref(v_x_4744_);
if (v_isShared_4772_ == 0)
{
lean_ctor_set_tag(v___x_4771_, 1);
lean_ctor_set(v___x_4771_, 0, v___x_4773_);
v___x_4775_ = v___x_4771_;
goto v_reusejp_4774_;
}
else
{
lean_object* v_reuseFailAlloc_4777_; 
v_reuseFailAlloc_4777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4777_, 0, v___x_4773_);
v___x_4775_ = v_reuseFailAlloc_4777_;
goto v_reusejp_4774_;
}
v_reusejp_4774_:
{
uint8_t v_tag_4776_; 
v_tag_4776_ = 0;
struct lean_results_1 _res = {v___x_4775_, v_tag_4776_};
return _res;
}
}
else
{
uint8_t v_tag_4778_; 
lean_del_object(v___x_4771_);
lean_dec_ref(v_x_4744_);
v_tag_4778_ = 1;
struct lean_results_1 _res = {v___y_4768_, v_tag_4778_};
return _res;
}
}
}
else
{
lean_dec(v_val_4766_);
lean_dec_ref(v_x_4744_);
goto v___jp_4748_;
}
}
else
{
lean_dec(v___x_4765_);
lean_dec_ref(v_x_4744_);
goto v___jp_4748_;
}
}
}
}
}
}
v___jp_4748_:
{
lean_object* v___x_4749_; uint8_t v_tag_4750_; 
v___x_4749_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_4750_ = 0;
struct lean_results_1 _res = {v___x_4749_, v_tag_4750_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1___boxed(lean_object* v_fns_4781_, lean_object* v___x_4782_, lean_object* v_x_4783_, lean_object* v_x_4784_, lean_object* v___y_4785_, lean_object* v___y_4786_, lean_object* v___y_4787_){
_start:
{
lean_object* v_res_4788_; 
{
struct lean_results_1 _res = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(v_fns_4781_, v___x_4782_, v_x_4783_, v_x_4784_, v___y_4785_, v___y_4786_);
v_res_4788_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4788_, 0, _res.v0);
}
lean_dec(v___y_4786_);
lean_dec_ref(v___y_4785_);
lean_dec_ref(v_x_4783_);
lean_dec_ref(v___x_4782_);
lean_dec_ref(v_fns_4781_);
return v_res_4788_;
}
}
static lean_object* _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0(void){
_start:
{
lean_object* v___x_4789_; lean_object* v___x_4790_; 
v___x_4789_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_4790_ = lean_array_get_size(v___x_4789_);
return v___x_4790_;
}
}
static uint8_t _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1(void){
_start:
{
lean_object* v___x_4791_; lean_object* v___x_4792_; uint8_t v___x_4793_; 
v___x_4791_ = lean_obj_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0);
v___x_4792_ = lean_unsigned_to_nat(0u);
v___x_4793_ = lean_nat_dec_lt(v___x_4792_, v___x_4791_);
return v___x_4793_;
}
}
static size_t _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2(void){
_start:
{
lean_object* v___x_4794_; size_t v___x_4795_; 
v___x_4794_ = lean_obj_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0);
v___x_4795_ = lean_usize_of_nat(v___x_4794_);
return v___x_4795_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldIfArgIsAppOf___lam__1(lean_object* v_fns_4796_, lean_object* v_env_4797_, lean_object* v_e_4798_, lean_object* v___y_4799_, lean_object* v___y_4800_){
_start:
{
uint8_t v___x_4805_; 
v___x_4805_ = l_Lean_Expr_isApp(v_e_4798_);
if (v___x_4805_ == 0)
{
uint8_t v___x_4806_; 
v___x_4806_ = l_Lean_Expr_isConst(v_e_4798_);
if (v___x_4806_ == 0)
{
goto v___jp_4802_;
}
else
{
lean_object* v___x_4807_; uint8_t v___x_4808_; 
v___x_4807_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_4808_ = lean_uint8_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1);
if (v___x_4808_ == 0)
{
goto v___jp_4802_;
}
else
{
if (v___x_4808_ == 0)
{
goto v___jp_4802_;
}
else
{
size_t v___x_4809_; size_t v___x_4810_; uint8_t v___x_4811_; 
v___x_4809_ = ((size_t)0ULL);
v___x_4810_ = lean_usize_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2);
v___x_4811_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(v_fns_4796_, v___x_4807_, v___x_4809_, v___x_4810_);
if (v___x_4811_ == 0)
{
goto v___jp_4802_;
}
else
{
lean_object* v___x_4812_; lean_object* v___x_4813_; 
v___x_4812_ = l_Lean_Expr_constName_x21(v_e_4798_);
v___x_4813_ = l_Lean_Environment_find_x3f(v_env_4797_, v___x_4812_, v___x_4805_);
lean_dec(v___x_4812_);
if (lean_obj_tag(v___x_4813_) == 1)
{
lean_object* v_val_4814_; 
v_val_4814_ = lean_ctor_get(v___x_4813_, 0);
lean_inc(v_val_4814_);
lean_dec_ref_known(v___x_4813_, 1);
if (lean_obj_tag(v_val_4814_) == 2)
{
lean_object* v___x_4815_; lean_object* v___y_4816_; uint8_t v___y_4817_; lean_object* v___x_4819_; uint8_t v_isShared_4820_; uint8_t v_isSharedCheck_4827_; 
v___x_4815_ = l_Lean_Expr_constLevels_x21(v_e_4798_);
{
struct lean_results_1 _res = l_Lean_Core_instantiateValueLevelParams(v_val_4814_, v___x_4815_, v___x_4808_, v___y_4799_, v___y_4800_);
v___y_4816_ = _res.v0;
v___y_4817_ = _res.v1;
}
v_isSharedCheck_4827_ = !lean_is_exclusive(v_val_4814_);
if (v_isSharedCheck_4827_ == 0)
{
lean_object* v_unused_4828_; 
v_unused_4828_ = lean_ctor_get(v_val_4814_, 0);
lean_dec(v_unused_4828_);
v___x_4819_ = v_val_4814_;
v_isShared_4820_ = v_isSharedCheck_4827_;
goto v_resetjp_4818_;
}
else
{
lean_dec(v_val_4814_);
v___x_4819_ = lean_box(0);
v_isShared_4820_ = v_isSharedCheck_4827_;
goto v_resetjp_4818_;
}
v_resetjp_4818_:
{
if (v___y_4817_ == 0)
{
lean_object* v___x_4821_; lean_object* v___x_4823_; 
v___x_4821_ = l_Lean_Expr_betaRev(v___y_4816_, v___x_4807_, v___x_4805_, v___x_4805_);
if (v_isShared_4820_ == 0)
{
lean_ctor_set_tag(v___x_4819_, 1);
lean_ctor_set(v___x_4819_, 0, v___x_4821_);
v___x_4823_ = v___x_4819_;
goto v_reusejp_4822_;
}
else
{
lean_object* v_reuseFailAlloc_4825_; 
v_reuseFailAlloc_4825_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4825_, 0, v___x_4821_);
v___x_4823_ = v_reuseFailAlloc_4825_;
goto v_reusejp_4822_;
}
v_reusejp_4822_:
{
uint8_t v_tag_4824_; 
v_tag_4824_ = 0;
struct lean_results_1 _res = {v___x_4823_, v_tag_4824_};
return _res;
}
}
else
{
uint8_t v_tag_4826_; 
lean_del_object(v___x_4819_);
v_tag_4826_ = 1;
struct lean_results_1 _res = {v___y_4816_, v_tag_4826_};
return _res;
}
}
}
else
{
lean_dec(v_val_4814_);
goto v___jp_4802_;
}
}
else
{
lean_dec(v___x_4813_);
goto v___jp_4802_;
}
}
}
}
}
}
else
{
lean_object* v___x_4829_; lean_object* v___x_4830_; 
v___x_4829_ = l_Lean_Expr_getAppNumArgs(v_e_4798_);
v___x_4830_ = lean_mk_empty_array_with_capacity(v___x_4829_);
lean_dec(v___x_4829_);
return l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(v_fns_4796_, v_env_4797_, v_e_4798_, v___x_4830_, v___y_4799_, v___y_4800_);
}
v___jp_4802_:
{
lean_object* v___x_4803_; uint8_t v_tag_4804_; 
v___x_4803_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_4804_ = 0;
struct lean_results_1 _res = {v___x_4803_, v_tag_4804_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___boxed(lean_object* v_fns_4833_, lean_object* v_env_4834_, lean_object* v_e_4835_, lean_object* v___y_4836_, lean_object* v___y_4837_, lean_object* v___y_4838_){
_start:
{
lean_object* v_res_4839_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldIfArgIsAppOf___lam__1(v_fns_4833_, v_env_4834_, v_e_4835_, v___y_4836_, v___y_4837_);
v_res_4839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4839_, 0, _res.v0);
}
lean_dec(v___y_4837_);
lean_dec_ref(v___y_4836_);
lean_dec_ref(v_e_4835_);
lean_dec_ref(v_env_4834_);
lean_dec_ref(v_fns_4833_);
return v_res_4839_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldIfArgIsAppOf___lam__0(lean_object* v_fns_4840_, lean_object* v_e_4841_, lean_object* v___f_4842_, lean_object* v___y_4843_, lean_object* v___y_4844_){
_start:
{
lean_object* v___x_4846_; lean_object* v_env_4847_; lean_object* v___f_4848_; 
v___x_4846_ = lean_st_ref_get(v___y_4844_);
v_env_4847_ = lean_ctor_get(v___x_4846_, 0);
lean_inc_ref(v_env_4847_);
lean_dec(v___x_4846_);
v___f_4848_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___boxed), 6, 2);
lean_closure_set(v___f_4848_, 0, v_fns_4840_);
lean_closure_set(v___f_4848_, 1, v_env_4847_);
return l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_4841_, v___f_4848_, v___f_4842_, v___y_4843_, v___y_4844_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__0___boxed(lean_object* v_fns_4851_, lean_object* v_e_4852_, lean_object* v___f_4853_, lean_object* v___y_4854_, lean_object* v___y_4855_, lean_object* v___y_4856_){
_start:
{
lean_object* v_res_4857_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldIfArgIsAppOf___lam__0(v_fns_4851_, v_e_4852_, v___f_4853_, v___y_4854_, v___y_4855_);
v_res_4857_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4857_, 0, _res.v0);
}
lean_dec(v___y_4855_);
lean_dec_ref(v___y_4854_);
return v_res_4857_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(lean_object* v___y_4858_, uint8_t v_isExporting_4859_, lean_object* v___x_4860_, lean_object* v_a_x3f_4861_){
_start:
{
lean_object* v___x_4863_; lean_object* v_env_4864_; lean_object* v_nextMacroScope_4865_; lean_object* v_ngen_4866_; lean_object* v_auxDeclNGen_4867_; lean_object* v_traceState_4868_; lean_object* v_recordedDeps_4869_; lean_object* v_messages_4870_; lean_object* v_infoState_4871_; lean_object* v_snapshotTasks_4872_; lean_object* v___x_4874_; uint8_t v_isShared_4875_; uint8_t v_isSharedCheck_4883_; 
v___x_4863_ = lean_st_ref_take(v___y_4858_);
v_env_4864_ = lean_ctor_get(v___x_4863_, 0);
v_nextMacroScope_4865_ = lean_ctor_get(v___x_4863_, 1);
v_ngen_4866_ = lean_ctor_get(v___x_4863_, 2);
v_auxDeclNGen_4867_ = lean_ctor_get(v___x_4863_, 3);
v_traceState_4868_ = lean_ctor_get(v___x_4863_, 4);
v_recordedDeps_4869_ = lean_ctor_get(v___x_4863_, 6);
v_messages_4870_ = lean_ctor_get(v___x_4863_, 7);
v_infoState_4871_ = lean_ctor_get(v___x_4863_, 8);
v_snapshotTasks_4872_ = lean_ctor_get(v___x_4863_, 9);
v_isSharedCheck_4883_ = !lean_is_exclusive(v___x_4863_);
if (v_isSharedCheck_4883_ == 0)
{
lean_object* v_unused_4884_; 
v_unused_4884_ = lean_ctor_get(v___x_4863_, 5);
lean_dec(v_unused_4884_);
v___x_4874_ = v___x_4863_;
v_isShared_4875_ = v_isSharedCheck_4883_;
goto v_resetjp_4873_;
}
else
{
lean_inc(v_snapshotTasks_4872_);
lean_inc(v_infoState_4871_);
lean_inc(v_messages_4870_);
lean_inc(v_recordedDeps_4869_);
lean_inc(v_traceState_4868_);
lean_inc(v_auxDeclNGen_4867_);
lean_inc(v_ngen_4866_);
lean_inc(v_nextMacroScope_4865_);
lean_inc(v_env_4864_);
lean_dec(v___x_4863_);
v___x_4874_ = lean_box(0);
v_isShared_4875_ = v_isSharedCheck_4883_;
goto v_resetjp_4873_;
}
v_resetjp_4873_:
{
lean_object* v___x_4876_; lean_object* v___x_4877_; lean_object* v___x_4879_; 
v___x_4876_ = lean_box(0);
v___x_4877_ = l_Lean_Environment_setExporting(v_env_4864_, v_isExporting_4859_);
if (v_isShared_4875_ == 0)
{
lean_ctor_set(v___x_4874_, 5, v___x_4860_);
lean_ctor_set(v___x_4874_, 0, v___x_4877_);
v___x_4879_ = v___x_4874_;
goto v_reusejp_4878_;
}
else
{
lean_object* v_reuseFailAlloc_4882_; 
v_reuseFailAlloc_4882_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4882_, 0, v___x_4877_);
lean_ctor_set(v_reuseFailAlloc_4882_, 1, v_nextMacroScope_4865_);
lean_ctor_set(v_reuseFailAlloc_4882_, 2, v_ngen_4866_);
lean_ctor_set(v_reuseFailAlloc_4882_, 3, v_auxDeclNGen_4867_);
lean_ctor_set(v_reuseFailAlloc_4882_, 4, v_traceState_4868_);
lean_ctor_set(v_reuseFailAlloc_4882_, 5, v___x_4860_);
lean_ctor_set(v_reuseFailAlloc_4882_, 6, v_recordedDeps_4869_);
lean_ctor_set(v_reuseFailAlloc_4882_, 7, v_messages_4870_);
lean_ctor_set(v_reuseFailAlloc_4882_, 8, v_infoState_4871_);
lean_ctor_set(v_reuseFailAlloc_4882_, 9, v_snapshotTasks_4872_);
v___x_4879_ = v_reuseFailAlloc_4882_;
goto v_reusejp_4878_;
}
v_reusejp_4878_:
{
lean_object* v___x_4880_; uint8_t v_tag_4881_; 
v___x_4880_ = lean_st_ref_put(v___y_4858_, v___x_4879_);
v_tag_4881_ = 0;
struct lean_results_1 _res = {v___x_4876_, v_tag_4881_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v___y_4885_, lean_object* v_isExporting_4886_, lean_object* v___x_4887_, lean_object* v_a_x3f_4888_, lean_object* v___y_4889_){
_start:
{
uint8_t v_isExporting_boxed_4890_; lean_object* v_res_4891_; 
v_isExporting_boxed_4890_ = lean_unbox(v_isExporting_4886_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(v___y_4885_, v_isExporting_boxed_4890_, v___x_4887_, v_a_x3f_4888_);
v_res_4891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4891_, 0, _res.v0);
}
lean_dec(v_a_x3f_4888_);
lean_dec(v___y_4885_);
return v_res_4891_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(lean_object* v_x_4892_, uint8_t v_isExporting_4893_, lean_object* v___y_4894_, lean_object* v___y_4895_){
_start:
{
lean_object* v___x_4897_; lean_object* v_env_4898_; lean_object* v___x_4899_; uint8_t v_isModule_4900_; 
v___x_4897_ = lean_st_ref_get(v___y_4895_);
v_env_4898_ = lean_ctor_get(v___x_4897_, 0);
lean_inc_ref(v_env_4898_);
lean_dec(v___x_4897_);
v___x_4899_ = l_Lean_Environment_header(v_env_4898_);
v_isModule_4900_ = lean_ctor_get_uint8(v___x_4899_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_4899_);
if (v_isModule_4900_ == 0)
{
lean_object* v___x_4901_; 
lean_dec_ref(v_env_4898_);
lean_inc(v___y_4895_);
lean_inc_ref(v___y_4894_);
v___x_4901_ = lean_apply_3(v_x_4892_, v___y_4894_, v___y_4895_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4901_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4901_);
lean_dec_ref(v___x_4901_);
return _res;
}
else
{
uint8_t v_isExporting_4902_; 
v_isExporting_4902_ = lean_ctor_get_uint8(v_env_4898_, sizeof(void*)*13);
lean_dec_ref(v_env_4898_);
if (v_isExporting_4893_ == 0)
{
if (v_isExporting_4902_ == 0)
{
lean_object* v___x_4942_; 
lean_inc(v___y_4895_);
lean_inc_ref(v___y_4894_);
v___x_4942_ = lean_apply_3(v_x_4892_, v___y_4894_, v___y_4895_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4942_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4942_);
lean_dec_ref(v___x_4942_);
return _res;
}
else
{
goto v___jp_4903_;
}
}
else
{
if (v_isExporting_4902_ == 0)
{
goto v___jp_4903_;
}
else
{
lean_object* v___x_4943_; 
lean_inc(v___y_4895_);
lean_inc_ref(v___y_4894_);
v___x_4943_ = lean_apply_3(v_x_4892_, v___y_4894_, v___y_4895_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4943_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4943_);
lean_dec_ref(v___x_4943_);
return _res;
}
}
v___jp_4903_:
{
lean_object* v___x_4904_; lean_object* v_env_4905_; lean_object* v_nextMacroScope_4906_; lean_object* v_ngen_4907_; lean_object* v_auxDeclNGen_4908_; lean_object* v_traceState_4909_; lean_object* v_recordedDeps_4910_; lean_object* v_messages_4911_; lean_object* v_infoState_4912_; lean_object* v_snapshotTasks_4913_; lean_object* v___x_4915_; uint8_t v_isShared_4916_; uint8_t v_isSharedCheck_4940_; 
v___x_4904_ = lean_st_ref_take(v___y_4895_);
v_env_4905_ = lean_ctor_get(v___x_4904_, 0);
v_nextMacroScope_4906_ = lean_ctor_get(v___x_4904_, 1);
v_ngen_4907_ = lean_ctor_get(v___x_4904_, 2);
v_auxDeclNGen_4908_ = lean_ctor_get(v___x_4904_, 3);
v_traceState_4909_ = lean_ctor_get(v___x_4904_, 4);
v_recordedDeps_4910_ = lean_ctor_get(v___x_4904_, 6);
v_messages_4911_ = lean_ctor_get(v___x_4904_, 7);
v_infoState_4912_ = lean_ctor_get(v___x_4904_, 8);
v_snapshotTasks_4913_ = lean_ctor_get(v___x_4904_, 9);
v_isSharedCheck_4940_ = !lean_is_exclusive(v___x_4904_);
if (v_isSharedCheck_4940_ == 0)
{
lean_object* v_unused_4941_; 
v_unused_4941_ = lean_ctor_get(v___x_4904_, 5);
lean_dec(v_unused_4941_);
v___x_4915_ = v___x_4904_;
v_isShared_4916_ = v_isSharedCheck_4940_;
goto v_resetjp_4914_;
}
else
{
lean_inc(v_snapshotTasks_4913_);
lean_inc(v_infoState_4912_);
lean_inc(v_messages_4911_);
lean_inc(v_recordedDeps_4910_);
lean_inc(v_traceState_4909_);
lean_inc(v_auxDeclNGen_4908_);
lean_inc(v_ngen_4907_);
lean_inc(v_nextMacroScope_4906_);
lean_inc(v_env_4905_);
lean_dec(v___x_4904_);
v___x_4915_ = lean_box(0);
v_isShared_4916_ = v_isSharedCheck_4940_;
goto v_resetjp_4914_;
}
v_resetjp_4914_:
{
lean_object* v___x_4917_; lean_object* v___x_4918_; lean_object* v___x_4920_; 
v___x_4917_ = l_Lean_Environment_setExporting(v_env_4905_, v_isExporting_4893_);
v___x_4918_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2);
if (v_isShared_4916_ == 0)
{
lean_ctor_set(v___x_4915_, 5, v___x_4918_);
lean_ctor_set(v___x_4915_, 0, v___x_4917_);
v___x_4920_ = v___x_4915_;
goto v_reusejp_4919_;
}
else
{
lean_object* v_reuseFailAlloc_4939_; 
v_reuseFailAlloc_4939_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4939_, 0, v___x_4917_);
lean_ctor_set(v_reuseFailAlloc_4939_, 1, v_nextMacroScope_4906_);
lean_ctor_set(v_reuseFailAlloc_4939_, 2, v_ngen_4907_);
lean_ctor_set(v_reuseFailAlloc_4939_, 3, v_auxDeclNGen_4908_);
lean_ctor_set(v_reuseFailAlloc_4939_, 4, v_traceState_4909_);
lean_ctor_set(v_reuseFailAlloc_4939_, 5, v___x_4918_);
lean_ctor_set(v_reuseFailAlloc_4939_, 6, v_recordedDeps_4910_);
lean_ctor_set(v_reuseFailAlloc_4939_, 7, v_messages_4911_);
lean_ctor_set(v_reuseFailAlloc_4939_, 8, v_infoState_4912_);
lean_ctor_set(v_reuseFailAlloc_4939_, 9, v_snapshotTasks_4913_);
v___x_4920_ = v_reuseFailAlloc_4939_;
goto v_reusejp_4919_;
}
v_reusejp_4919_:
{
lean_object* v___x_4921_; lean_object* v_r_4922_; 
v___x_4921_ = lean_st_ref_put(v___y_4895_, v___x_4920_);
lean_inc(v___y_4895_);
lean_inc_ref(v___y_4894_);
v_r_4922_ = lean_apply_3(v_x_4892_, v___y_4894_, v___y_4895_, lean_box(0));
if (lean_ptr_tag(v_r_4922_) == 0)
{
lean_object* v_a_4923_; lean_object* v___x_4925_; uint8_t v_isShared_4926_; uint8_t v_isSharedCheck_4933_; 
v_a_4923_ = lean_ctor_get(v_r_4922_, 0);
v_isSharedCheck_4933_ = !lean_is_exclusive(v_r_4922_);
if (v_isSharedCheck_4933_ == 0)
{
v___x_4925_ = v_r_4922_;
v_isShared_4926_ = v_isSharedCheck_4933_;
goto v_resetjp_4924_;
}
else
{
lean_inc(v_a_4923_);
lean_dec(v_r_4922_);
v___x_4925_ = lean_box(0);
v_isShared_4926_ = v_isSharedCheck_4933_;
goto v_resetjp_4924_;
}
v_resetjp_4924_:
{
lean_object* v___x_4928_; 
lean_inc(v_a_4923_);
if (v_isShared_4926_ == 0)
{
lean_ctor_set_tag(v___x_4925_, 1);
v___x_4928_ = v___x_4925_;
goto v_reusejp_4927_;
}
else
{
lean_object* v_reuseFailAlloc_4932_; 
v_reuseFailAlloc_4932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4932_, 0, v_a_4923_);
v___x_4928_ = v_reuseFailAlloc_4932_;
goto v_reusejp_4927_;
}
v_reusejp_4927_:
{
lean_object* v___y_4929_; uint8_t v___y_4930_; uint8_t v_tag_4931_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(v___y_4895_, v_isExporting_4902_, v___x_4918_, v___x_4928_);
v___y_4929_ = _res.v0;
v___y_4930_ = _res.v1;
}
lean_dec_ref(v___x_4928_);
lean_dec(v___y_4929_);
v_tag_4931_ = 0;
struct lean_results_1 _res = {v_a_4923_, v_tag_4931_};
return _res;
}
}
}
else
{
lean_object* v_a_4934_; lean_object* v___x_4935_; lean_object* v___y_4936_; uint8_t v___y_4937_; uint8_t v_tag_4938_; 
v_a_4934_ = lean_ctor_get(v_r_4922_, 0);
lean_inc(v_a_4934_);
lean_dec_ref_known(v_r_4922_, 1);
v___x_4935_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(v___y_4895_, v_isExporting_4902_, v___x_4918_, v___x_4935_);
v___y_4936_ = _res.v0;
v___y_4937_ = _res.v1;
}
lean_dec(v___y_4936_);
v_tag_4938_ = 1;
struct lean_results_1 _res = {v_a_4934_, v_tag_4938_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___boxed(lean_object* v_x_4944_, lean_object* v_isExporting_4945_, lean_object* v___y_4946_, lean_object* v___y_4947_, lean_object* v___y_4948_){
_start:
{
uint8_t v_isExporting_boxed_4949_; lean_object* v_res_4950_; 
v_isExporting_boxed_4949_ = lean_unbox(v_isExporting_4945_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(v_x_4944_, v_isExporting_boxed_4949_, v___y_4946_, v___y_4947_);
v_res_4950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4950_, 0, _res.v0);
}
lean_dec(v___y_4947_);
lean_dec_ref(v___y_4946_);
return v_res_4950_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(lean_object* v_x_4951_, uint8_t v_when_4952_, lean_object* v___y_4953_, lean_object* v___y_4954_){
_start:
{
if (v_when_4952_ == 0)
{
lean_object* v___x_4956_; 
lean_inc(v___y_4954_);
lean_inc_ref(v___y_4953_);
v___x_4956_ = lean_apply_3(v_x_4951_, v___y_4953_, v___y_4954_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4956_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4956_);
lean_dec_ref(v___x_4956_);
return _res;
}
else
{
uint8_t v___x_4957_; 
v___x_4957_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(v_x_4951_, v___x_4957_, v___y_4953_, v___y_4954_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg___boxed(lean_object* v_x_4960_, lean_object* v_when_4961_, lean_object* v___y_4962_, lean_object* v___y_4963_, lean_object* v___y_4964_){
_start:
{
uint8_t v_when_boxed_4965_; lean_object* v_res_4966_; 
v_when_boxed_4965_ = lean_unbox(v_when_4961_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(v_x_4960_, v_when_boxed_4965_, v___y_4962_, v___y_4963_);
v_res_4966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4966_, 0, _res.v0);
}
lean_dec(v___y_4963_);
lean_dec_ref(v___y_4962_);
return v_res_4966_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_unfoldIfArgIsAppOf(lean_object* v_fns_4967_, lean_object* v_e_4968_, lean_object* v_a_4969_, lean_object* v_a_4970_){
_start:
{
lean_object* v___f_4972_; lean_object* v___f_4973_; uint8_t v___x_4974_; 
v___f_4972_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__1));
v___f_4973_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldIfArgIsAppOf___lam__0___boxed), 6, 3);
lean_closure_set(v___f_4973_, 0, v_fns_4967_);
lean_closure_set(v___f_4973_, 1, v_e_4968_);
lean_closure_set(v___f_4973_, 2, v___f_4972_);
v___x_4974_ = 1;
return l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(v___f_4973_, v___x_4974_, v_a_4969_, v_a_4970_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___boxed(lean_object* v_fns_4977_, lean_object* v_e_4978_, lean_object* v_a_4979_, lean_object* v_a_4980_, lean_object* v_a_4981_){
_start:
{
lean_object* v_res_4982_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldIfArgIsAppOf(v_fns_4977_, v_e_4978_, v_a_4979_, v_a_4980_);
v_res_4982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4982_, 0, _res.v0);
}
lean_dec(v_a_4980_);
lean_dec_ref(v_a_4979_);
return v_res_4982_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2(lean_object* v_00_u03b1_4983_, lean_object* v_x_4984_, uint8_t v_isExporting_4985_, lean_object* v___y_4986_, lean_object* v___y_4987_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(v_x_4984_, v_isExporting_4985_, v___y_4986_, v___y_4987_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___boxed(lean_object* v_00_u03b1_4991_, lean_object* v_x_4992_, lean_object* v_isExporting_4993_, lean_object* v___y_4994_, lean_object* v___y_4995_, lean_object* v___y_4996_){
_start:
{
uint8_t v_isExporting_boxed_4997_; lean_object* v_res_4998_; 
v_isExporting_boxed_4997_ = lean_unbox(v_isExporting_4993_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2(v_00_u03b1_4991_, v_x_4992_, v_isExporting_boxed_4997_, v___y_4994_, v___y_4995_);
v_res_4998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4998_, 0, _res.v0);
}
lean_dec(v___y_4995_);
lean_dec_ref(v___y_4994_);
return v_res_4998_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2(lean_object* v_00_u03b1_4999_, lean_object* v_x_5000_, uint8_t v_when_5001_, lean_object* v___y_5002_, lean_object* v___y_5003_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(v_x_5000_, v_when_5001_, v___y_5002_, v___y_5003_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___boxed(lean_object* v_00_u03b1_5007_, lean_object* v_x_5008_, lean_object* v_when_5009_, lean_object* v___y_5010_, lean_object* v___y_5011_, lean_object* v___y_5012_){
_start:
{
uint8_t v_when_boxed_5013_; lean_object* v_res_5014_; 
v_when_boxed_5013_ = lean_unbox(v_when_5009_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2(v_00_u03b1_5007_, v_x_5008_, v_when_boxed_5013_, v___y_5010_, v___y_5011_);
v_res_5014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5014_, 0, _res.v0);
}
lean_dec(v___y_5011_);
lean_dec_ref(v___y_5010_);
return v_res_5014_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_eraseInaccessibleAnnotations___lam__0(lean_object* v_x_5015_, lean_object* v___y_5016_, lean_object* v___y_5017_){
_start:
{
lean_object* v___x_5019_; uint8_t v_tag_5020_; 
v___x_5019_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v_tag_5020_ = 0;
struct lean_results_1 _res = {v___x_5019_, v_tag_5020_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__0___boxed(lean_object* v_x_5021_, lean_object* v___y_5022_, lean_object* v___y_5023_, lean_object* v___y_5024_){
_start:
{
lean_object* v_res_5025_; 
{
struct lean_results_1 _res = l_Lean_Meta_eraseInaccessibleAnnotations___lam__0(v_x_5021_, v___y_5022_, v___y_5023_);
v_res_5025_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5025_, 0, _res.v0);
}
lean_dec(v___y_5023_);
lean_dec_ref(v___y_5022_);
lean_dec_ref(v_x_5021_);
return v_res_5025_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_eraseInaccessibleAnnotations___lam__1(lean_object* v_e_5026_, lean_object* v___y_5027_, lean_object* v___y_5028_){
_start:
{
lean_object* v___y_5031_; lean_object* v___x_5034_; 
v___x_5034_ = l_Lean_inaccessible_x3f(v_e_5026_);
if (lean_obj_tag(v___x_5034_) == 1)
{
lean_object* v_val_5035_; 
lean_dec_ref(v_e_5026_);
v_val_5035_ = lean_ctor_get(v___x_5034_, 0);
lean_inc(v_val_5035_);
lean_dec_ref_known(v___x_5034_, 1);
v___y_5031_ = v_val_5035_;
goto v___jp_5030_;
}
else
{
lean_dec(v___x_5034_);
v___y_5031_ = v_e_5026_;
goto v___jp_5030_;
}
v___jp_5030_:
{
lean_object* v___x_5032_; uint8_t v_tag_5033_; 
v___x_5032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5032_, 0, v___y_5031_);
v_tag_5033_ = 0;
struct lean_results_1 _res = {v___x_5032_, v_tag_5033_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__1___boxed(lean_object* v_e_5036_, lean_object* v___y_5037_, lean_object* v___y_5038_, lean_object* v___y_5039_){
_start:
{
lean_object* v_res_5040_; 
{
struct lean_results_1 _res = l_Lean_Meta_eraseInaccessibleAnnotations___lam__1(v_e_5036_, v___y_5037_, v___y_5038_);
v_res_5040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5040_, 0, _res.v0);
}
lean_dec(v___y_5038_);
lean_dec_ref(v___y_5037_);
return v_res_5040_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_eraseInaccessibleAnnotations(lean_object* v_e_5043_, lean_object* v_a_5044_, lean_object* v_a_5045_){
_start:
{
lean_object* v___f_5047_; lean_object* v___f_5048_; 
v___f_5047_ = ((lean_object*)(l_Lean_Meta_eraseInaccessibleAnnotations___closed__0));
v___f_5048_ = ((lean_object*)(l_Lean_Meta_eraseInaccessibleAnnotations___closed__1));
return l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_5043_, v___f_5047_, v___f_5048_, v_a_5044_, v_a_5045_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___boxed(lean_object* v_e_5051_, lean_object* v_a_5052_, lean_object* v_a_5053_, lean_object* v_a_5054_){
_start:
{
lean_object* v_res_5055_; 
{
struct lean_results_1 _res = l_Lean_Meta_eraseInaccessibleAnnotations(v_e_5051_, v_a_5052_, v_a_5053_);
v_res_5055_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5055_, 0, _res.v0);
}
lean_dec(v_a_5053_);
lean_dec_ref(v_a_5052_);
return v_res_5055_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_erasePatternRefAnnotations___lam__1(lean_object* v_e_5056_, lean_object* v___y_5057_, lean_object* v___y_5058_){
_start:
{
lean_object* v___y_5061_; lean_object* v___x_5064_; 
v___x_5064_ = l_Lean_patternWithRef_x3f(v_e_5056_);
if (lean_obj_tag(v___x_5064_) == 1)
{
lean_object* v_val_5065_; lean_object* v_snd_5066_; 
lean_dec_ref(v_e_5056_);
v_val_5065_ = lean_ctor_get(v___x_5064_, 0);
lean_inc(v_val_5065_);
lean_dec_ref_known(v___x_5064_, 1);
v_snd_5066_ = lean_ctor_get(v_val_5065_, 1);
lean_inc(v_snd_5066_);
lean_dec(v_val_5065_);
v___y_5061_ = v_snd_5066_;
goto v___jp_5060_;
}
else
{
lean_dec(v___x_5064_);
v___y_5061_ = v_e_5056_;
goto v___jp_5060_;
}
v___jp_5060_:
{
lean_object* v___x_5062_; uint8_t v_tag_5063_; 
v___x_5062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5062_, 0, v___y_5061_);
v_tag_5063_ = 0;
struct lean_results_1 _res = {v___x_5062_, v_tag_5063_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___lam__1___boxed(lean_object* v_e_5067_, lean_object* v___y_5068_, lean_object* v___y_5069_, lean_object* v___y_5070_){
_start:
{
lean_object* v_res_5071_; 
{
struct lean_results_1 _res = l_Lean_Meta_erasePatternRefAnnotations___lam__1(v_e_5067_, v___y_5068_, v___y_5069_);
v_res_5071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5071_, 0, _res.v0);
}
lean_dec(v___y_5069_);
lean_dec_ref(v___y_5068_);
return v_res_5071_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_erasePatternRefAnnotations(lean_object* v_e_5073_, lean_object* v_a_5074_, lean_object* v_a_5075_){
_start:
{
lean_object* v___f_5077_; lean_object* v___f_5078_; 
v___f_5077_ = ((lean_object*)(l_Lean_Meta_eraseInaccessibleAnnotations___closed__0));
v___f_5078_ = ((lean_object*)(l_Lean_Meta_erasePatternRefAnnotations___closed__0));
return l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_5073_, v___f_5077_, v___f_5078_, v_a_5074_, v_a_5075_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___boxed(lean_object* v_e_5081_, lean_object* v_a_5082_, lean_object* v_a_5083_, lean_object* v_a_5084_){
_start:
{
lean_object* v_res_5085_; 
{
struct lean_results_1 _res = l_Lean_Meta_erasePatternRefAnnotations(v_e_5081_, v_a_5082_, v_a_5083_);
v_res_5085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5085_, 0, _res.v0);
}
lean_dec(v_a_5083_);
lean_dec_ref(v_a_5082_);
return v_res_5085_;
}
}
lean_object* runtime_initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_RangeIterator(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Transform(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_RangeIterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_instInhabitedTransformStep_default = _init_l_Lean_instInhabitedTransformStep_default();
lean_mark_persistent(l_Lean_instInhabitedTransformStep_default);
l_Lean_instInhabitedTransformStep = _init_l_Lean_instInhabitedTransformStep();
lean_mark_persistent(l_Lean_instInhabitedTransformStep);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Transform(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_FunInfo(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_RangeIterator(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Transform(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_FunInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_RangeIterator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Transform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Transform(builtin);
}
#ifdef __cplusplus
}
#endif
