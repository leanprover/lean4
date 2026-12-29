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
lean_object* l_Lean_Meta_getFunInfoNArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConst(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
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
lean_object* l_Lean_Meta_mkForallFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Core_instantiateValueLevelParams(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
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
lean_object* l_Lean_FVarId_findDecl_x3f___redArg(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
lean_object* l_Lean_LocalDecl_index(lean_object*);
lean_object* l_Lean_Environment_unlockAsync(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t l_Lean_Expr_isHeadBetaTarget(lean_object*, uint8_t);
lean_object* l_Lean_Expr_headBeta(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getValue_x3f___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__0(lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__1(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Core_betaReduce___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_betaReduce___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Core_betaReduce___closed__0 = (const lean_object*)&l_Lean_Core_betaReduce___closed__0_value;
static const lean_closure_object l_Lean_Core_betaReduce___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_betaReduce___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Core_betaReduce___closed__1 = (const lean_object*)&l_Lean_Core_betaReduce___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__0(uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_zetaReduce___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_zetaReduce___lam__1___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_zetaReduce___closed__0 = (const lean_object*)&l_Lean_Meta_zetaReduce___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0;
static lean_once_cell_t l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1;
static lean_once_cell_t l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2;
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_eraseInaccessibleAnnotations___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_eraseInaccessibleAnnotations___lam__0___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___closed__0 = (const lean_object*)&l_Lean_Meta_eraseInaccessibleAnnotations___closed__0_value;
static const lean_closure_object l_Lean_Meta_eraseInaccessibleAnnotations___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_eraseInaccessibleAnnotations___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___closed__1 = (const lean_object*)&l_Lean_Meta_eraseInaccessibleAnnotations___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_erasePatternRefAnnotations___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_erasePatternRefAnnotations___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_erasePatternRefAnnotations___closed__0 = (const lean_object*)&l_Lean_Meta_erasePatternRefAnnotations___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations(lean_object*, lean_object*, lean_object*);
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
default: 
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
default: 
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
default: 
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
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__0(lean_object* v_x_934_){
_start:
{
lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_936_ = lean_apply_1(v_x_934_, lean_box(0));
v___x_937_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_937_, 0, v___x_936_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___redArg___lam__0___boxed(lean_object* v_x_938_, lean_object* v___y_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l_Lean_Core_transform___redArg___lam__0(v_x_938_);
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
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__0(lean_object* v_e_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
uint8_t v___x_1018_; uint8_t v___x_1019_; 
v___x_1018_ = 0;
v___x_1019_ = l_Lean_Expr_isHeadBetaTarget(v_e_1014_, v___x_1018_);
if (v___x_1019_ == 0)
{
lean_object* v___x_1020_; lean_object* v___x_1021_; 
v___x_1020_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_1021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1020_);
return v___x_1021_;
}
else
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v___x_1022_ = l_Lean_Expr_headBeta(v_e_1014_);
v___x_1023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1022_);
v___x_1024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
return v___x_1024_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__0___boxed(lean_object* v_e_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_){
_start:
{
lean_object* v_res_1029_; 
v_res_1029_ = l_Lean_Core_betaReduce___lam__0(v_e_1025_, v___y_1026_, v___y_1027_);
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec_ref(v_e_1025_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__1(lean_object* v_e_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_){
_start:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1034_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1034_, 0, v_e_1030_);
v___x_1035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1034_);
return v___x_1035_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___lam__1___boxed(lean_object* v_e_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v_res_1040_; 
v_res_1040_ = l_Lean_Core_betaReduce___lam__1(v_e_1036_, v___y_1037_, v___y_1038_);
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
v___x_1049_ = l_Lean_MessageData_ofFormat(v___x_1048_);
return v___x_1049_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; 
v___x_1050_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__4);
v___x_1051_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__2));
v___x_1052_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1052_, 0, v___x_1051_);
lean_ctor_set(v___x_1052_, 1, v___x_1050_);
return v___x_1052_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(lean_object* v_ref_1053_){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; 
v___x_1055_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_1056_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1056_, 0, v_ref_1053_);
lean_ctor_set(v___x_1056_, 1, v___x_1055_);
v___x_1057_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1057_, 0, v___x_1056_);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___boxed(lean_object* v_ref_1058_, lean_object* v___y_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1058_);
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
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg(){
_start:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; 
v___x_1065_ = lean_obj_once(&l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0, &l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0_once, _init_l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___closed__0);
v___x_1066_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1066_, 0, v___x_1065_);
return v___x_1066_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg___boxed(lean_object* v___y_1067_){
_start:
{
lean_object* v_res_1068_; 
v_res_1068_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg();
return v_res_1068_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(lean_object* v_x_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_){
_start:
{
lean_object* v___y_1075_; lean_object* v___y_1085_; lean_object* v___y_1086_; uint8_t v___y_1087_; lean_object* v___y_1088_; uint8_t v___y_1089_; uint8_t v___y_1090_; uint16_t v___y_1091_; lean_object* v_toCold_1096_; lean_object* v_currRecDepth_1097_; lean_object* v_ref_1098_; uint16_t v_optionFlags_1099_; uint8_t v_suppressElabErrors_1100_; uint8_t v_checkDeprecated_1101_; uint8_t v_isRecordingDeps_1102_; lean_object* v_maxRecDepth_1103_; lean_object* v_cancelTk_x3f_1104_; 
v_toCold_1096_ = lean_ctor_get(v___y_1071_, 0);
v_currRecDepth_1097_ = lean_ctor_get(v___y_1071_, 1);
v_ref_1098_ = lean_ctor_get(v___y_1071_, 2);
v_optionFlags_1099_ = lean_ctor_get_uint16(v___y_1071_, sizeof(void*)*3);
v_suppressElabErrors_1100_ = lean_ctor_get_uint8(v___y_1071_, sizeof(void*)*3 + 2);
v_checkDeprecated_1101_ = lean_ctor_get_uint8(v___y_1071_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1102_ = lean_ctor_get_uint8(v___y_1071_, sizeof(void*)*3 + 4);
v_maxRecDepth_1103_ = lean_ctor_get(v_toCold_1096_, 3);
v_cancelTk_x3f_1104_ = lean_ctor_get(v_toCold_1096_, 10);
if (lean_obj_tag(v_cancelTk_x3f_1104_) == 1)
{
lean_object* v_val_1110_; uint8_t v___x_1111_; 
v_val_1110_ = lean_ctor_get(v_cancelTk_x3f_1104_, 0);
v___x_1111_ = l_IO_CancelToken_isSet(v_val_1110_);
if (v___x_1111_ == 0)
{
goto v___jp_1105_;
}
else
{
lean_object* v___x_1112_; lean_object* v_a_1113_; lean_object* v___x_1115_; uint8_t v_isShared_1116_; uint8_t v_isSharedCheck_1120_; 
lean_dec_ref(v_x_1069_);
v___x_1112_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg();
v_a_1113_ = lean_ctor_get(v___x_1112_, 0);
v_isSharedCheck_1120_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1120_ == 0)
{
v___x_1115_ = v___x_1112_;
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
else
{
lean_inc(v_a_1113_);
lean_dec(v___x_1112_);
v___x_1115_ = lean_box(0);
v_isShared_1116_ = v_isSharedCheck_1120_;
goto v_resetjp_1114_;
}
v_resetjp_1114_:
{
lean_object* v___x_1118_; 
if (v_isShared_1116_ == 0)
{
v___x_1118_ = v___x_1115_;
goto v_reusejp_1117_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v_a_1113_);
v___x_1118_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1117_;
}
v_reusejp_1117_:
{
return v___x_1118_;
}
}
}
}
else
{
goto v___jp_1105_;
}
v___jp_1074_:
{
if (lean_ptr_tag(v___y_1075_) == 0)
{
return v___y_1075_;
}
else
{
lean_object* v_a_1076_; lean_object* v___x_1078_; uint8_t v_isShared_1079_; uint8_t v_isSharedCheck_1083_; 
v_a_1076_ = lean_ctor_get(v___y_1075_, 0);
v_isSharedCheck_1083_ = !lean_is_exclusive(v___y_1075_);
if (v_isSharedCheck_1083_ == 0)
{
v___x_1078_ = v___y_1075_;
v_isShared_1079_ = v_isSharedCheck_1083_;
goto v_resetjp_1077_;
}
else
{
lean_inc(v_a_1076_);
lean_dec(v___y_1075_);
v___x_1078_ = lean_box(0);
v_isShared_1079_ = v_isSharedCheck_1083_;
goto v_resetjp_1077_;
}
v_resetjp_1077_:
{
lean_object* v___x_1081_; 
if (v_isShared_1079_ == 0)
{
v___x_1081_ = v___x_1078_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v_a_1076_);
v___x_1081_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
return v___x_1081_;
}
}
}
}
v___jp_1084_:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1092_ = lean_unsigned_to_nat(1u);
v___x_1093_ = lean_nat_add(v___y_1085_, v___x_1092_);
lean_inc_ref(v___y_1088_);
v___x_1094_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1094_, 0, v___y_1088_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
lean_ctor_set(v___x_1094_, 2, v___y_1086_);
lean_ctor_set_uint16(v___x_1094_, sizeof(void*)*3, v___y_1091_);
lean_ctor_set_uint8(v___x_1094_, sizeof(void*)*3 + 2, v___y_1090_);
lean_ctor_set_uint8(v___x_1094_, sizeof(void*)*3 + 3, v___y_1087_);
lean_ctor_set_uint8(v___x_1094_, sizeof(void*)*3 + 4, v___y_1089_);
lean_inc(v___y_1072_);
lean_inc(v___y_1070_);
v___x_1095_ = lean_apply_4(v_x_1069_, v___y_1070_, v___x_1094_, v___y_1072_, lean_box(0));
v___y_1075_ = v___x_1095_;
goto v___jp_1074_;
}
v___jp_1105_:
{
lean_object* v___x_1106_; uint8_t v___x_1107_; 
v___x_1106_ = lean_unsigned_to_nat(0u);
v___x_1107_ = lean_nat_dec_eq(v_maxRecDepth_1103_, v___x_1106_);
if (v___x_1107_ == 0)
{
uint8_t v___x_1108_; 
v___x_1108_ = lean_nat_dec_eq(v_currRecDepth_1097_, v_maxRecDepth_1103_);
if (v___x_1108_ == 0)
{
lean_inc(v_ref_1098_);
v___y_1085_ = v_currRecDepth_1097_;
v___y_1086_ = v_ref_1098_;
v___y_1087_ = v_checkDeprecated_1101_;
v___y_1088_ = v_toCold_1096_;
v___y_1089_ = v_isRecordingDeps_1102_;
v___y_1090_ = v_suppressElabErrors_1100_;
v___y_1091_ = v_optionFlags_1099_;
goto v___jp_1084_;
}
else
{
lean_object* v___x_1109_; 
lean_dec_ref(v_x_1069_);
lean_inc(v_ref_1098_);
v___x_1109_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1098_);
v___y_1075_ = v___x_1109_;
goto v___jp_1074_;
}
}
else
{
lean_inc(v_ref_1098_);
v___y_1085_ = v_currRecDepth_1097_;
v___y_1086_ = v_ref_1098_;
v___y_1087_ = v_checkDeprecated_1101_;
v___y_1088_ = v_toCold_1096_;
v___y_1089_ = v_isRecordingDeps_1102_;
v___y_1090_ = v_suppressElabErrors_1100_;
v___y_1091_ = v_optionFlags_1099_;
goto v___jp_1084_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg___boxed(lean_object* v_x_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_){
_start:
{
lean_object* v_res_1126_; 
v_res_1126_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(v_x_1121_, v___y_1122_, v___y_1123_, v___y_1124_);
lean_dec(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_dec(v___y_1122_);
return v_res_1126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(lean_object* v_00_u03b1_1127_, lean_object* v_x_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_){
_start:
{
lean_object* v___x_1132_; lean_object* v___x_1133_; 
v___x_1132_ = lean_apply_1(v_x_1128_, lean_box(0));
v___x_1133_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1133_, 0, v___x_1132_);
return v___x_1133_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1134_, lean_object* v_x_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_){
_start:
{
lean_object* v_res_1139_; 
v_res_1139_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(v_00_u03b1_1134_, v_x_1135_, v___y_1136_, v___y_1137_);
lean_dec(v___y_1137_);
lean_dec_ref(v___y_1136_);
return v_res_1139_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(lean_object* v_a_1140_, lean_object* v_x_1141_){
_start:
{
if (!lean_is_scalar(v_x_1141_))
{
lean_object* v_key_1143_; lean_object* v_tail_1144_; uint8_t v___x_1145_; 
v_key_1143_ = lean_ctor_get(v_x_1141_, 0);
v_tail_1144_ = lean_ctor_get(v_x_1141_, 2);
v___x_1145_ = l_Lean_ExprStructEq_beq(v_key_1143_, v_a_1140_);
if (v___x_1145_ == 0)
{
v_x_1141_ = v_tail_1144_;
goto _start;
}
else
{
return v___x_1145_;
}
}
else
{
uint8_t v___x_1142_; 
v___x_1142_ = 0;
return v___x_1142_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg___boxed(lean_object* v_a_1147_, lean_object* v_x_1148_){
_start:
{
uint8_t v_res_1149_; lean_object* v_r_1150_; 
v_res_1149_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1147_, v_x_1148_);
lean_dec(v_x_1148_);
lean_dec_ref(v_a_1147_);
v_r_1150_ = lean_box(v_res_1149_);
return v_r_1150_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(lean_object* v_a_1151_, lean_object* v_b_1152_, lean_object* v_x_1153_){
_start:
{
if (!lean_is_scalar(v_x_1153_))
{
lean_object* v_key_1154_; lean_object* v_value_1155_; lean_object* v_tail_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1168_; 
v_key_1154_ = lean_ctor_get(v_x_1153_, 0);
v_value_1155_ = lean_ctor_get(v_x_1153_, 1);
v_tail_1156_ = lean_ctor_get(v_x_1153_, 2);
v_isSharedCheck_1168_ = !lean_is_exclusive(v_x_1153_);
if (v_isSharedCheck_1168_ == 0)
{
v___x_1158_ = v_x_1153_;
v_isShared_1159_ = v_isSharedCheck_1168_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_tail_1156_);
lean_inc(v_value_1155_);
lean_inc(v_key_1154_);
lean_dec(v_x_1153_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1168_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
uint8_t v___x_1160_; 
v___x_1160_ = l_Lean_ExprStructEq_beq(v_key_1154_, v_a_1151_);
if (v___x_1160_ == 0)
{
lean_object* v___x_1161_; lean_object* v___x_1163_; 
v___x_1161_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1151_, v_b_1152_, v_tail_1156_);
if (v_isShared_1159_ == 0)
{
lean_ctor_set(v___x_1158_, 2, v___x_1161_);
v___x_1163_ = v___x_1158_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v_key_1154_);
lean_ctor_set(v_reuseFailAlloc_1164_, 1, v_value_1155_);
lean_ctor_set(v_reuseFailAlloc_1164_, 2, v___x_1161_);
v___x_1163_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
return v___x_1163_;
}
}
else
{
lean_object* v___x_1166_; 
lean_dec(v_value_1155_);
lean_dec(v_key_1154_);
if (v_isShared_1159_ == 0)
{
lean_ctor_set(v___x_1158_, 1, v_b_1152_);
lean_ctor_set(v___x_1158_, 0, v_a_1151_);
v___x_1166_ = v___x_1158_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_a_1151_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v_b_1152_);
lean_ctor_set(v_reuseFailAlloc_1167_, 2, v_tail_1156_);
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
else
{
lean_dec(v_b_1152_);
lean_dec_ref(v_a_1151_);
return v_x_1153_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object* v_x_1169_, lean_object* v_x_1170_){
_start:
{
if (!lean_is_scalar(v_x_1170_))
{
lean_object* v_key_1171_; lean_object* v_value_1172_; lean_object* v_tail_1173_; lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1196_; 
v_key_1171_ = lean_ctor_get(v_x_1170_, 0);
v_value_1172_ = lean_ctor_get(v_x_1170_, 1);
v_tail_1173_ = lean_ctor_get(v_x_1170_, 2);
v_isSharedCheck_1196_ = !lean_is_exclusive(v_x_1170_);
if (v_isSharedCheck_1196_ == 0)
{
v___x_1175_ = v_x_1170_;
v_isShared_1176_ = v_isSharedCheck_1196_;
goto v_resetjp_1174_;
}
else
{
lean_inc(v_tail_1173_);
lean_inc(v_value_1172_);
lean_inc(v_key_1171_);
lean_dec(v_x_1170_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1196_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v___x_1177_; uint64_t v___x_1178_; uint64_t v___x_1179_; uint64_t v___x_1180_; uint64_t v_fold_1181_; uint64_t v___x_1182_; uint64_t v___x_1183_; uint64_t v___x_1184_; size_t v___x_1185_; size_t v___x_1186_; size_t v___x_1187_; size_t v___x_1188_; size_t v___x_1189_; lean_object* v___x_1190_; lean_object* v___x_1192_; 
v___x_1177_ = lean_array_get_size(v_x_1169_);
v___x_1178_ = l_Lean_ExprStructEq_hash(v_key_1171_);
v___x_1179_ = 32ULL;
v___x_1180_ = lean_uint64_shift_right(v___x_1178_, v___x_1179_);
v_fold_1181_ = lean_uint64_xor(v___x_1178_, v___x_1180_);
v___x_1182_ = 16ULL;
v___x_1183_ = lean_uint64_shift_right(v_fold_1181_, v___x_1182_);
v___x_1184_ = lean_uint64_xor(v_fold_1181_, v___x_1183_);
v___x_1185_ = lean_uint64_to_usize(v___x_1184_);
v___x_1186_ = lean_usize_of_nat(v___x_1177_);
v___x_1187_ = ((size_t)1ULL);
v___x_1188_ = lean_usize_sub(v___x_1186_, v___x_1187_);
v___x_1189_ = lean_usize_land(v___x_1185_, v___x_1188_);
v___x_1190_ = lean_array_uget_borrowed(v_x_1169_, v___x_1189_);
lean_inc(v___x_1190_);
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 2, v___x_1190_);
v___x_1192_ = v___x_1175_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1195_; 
v_reuseFailAlloc_1195_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1195_, 0, v_key_1171_);
lean_ctor_set(v_reuseFailAlloc_1195_, 1, v_value_1172_);
lean_ctor_set(v_reuseFailAlloc_1195_, 2, v___x_1190_);
v___x_1192_ = v_reuseFailAlloc_1195_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
lean_object* v___x_1193_; 
v___x_1193_ = lean_array_uset(v_x_1169_, v___x_1189_, v___x_1192_);
v_x_1169_ = v___x_1193_;
v_x_1170_ = v_tail_1173_;
goto _start;
}
}
}
else
{
return v_x_1169_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(lean_object* v_i_1197_, lean_object* v_source_1198_, lean_object* v_target_1199_){
_start:
{
lean_object* v___x_1200_; uint8_t v___x_1201_; 
v___x_1200_ = lean_array_get_size(v_source_1198_);
v___x_1201_ = lean_nat_dec_lt(v_i_1197_, v___x_1200_);
if (v___x_1201_ == 0)
{
lean_dec_ref(v_source_1198_);
lean_dec(v_i_1197_);
return v_target_1199_;
}
else
{
lean_object* v_xs_1202_; lean_object* v_es_1203_; lean_object* v___x_1204_; lean_object* v_source_1205_; lean_object* v_target_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; 
v_xs_1202_ = lean_ensure_exclusive_array(v_source_1198_);
v_es_1203_ = lean_array_fget_borrowed(v_xs_1202_, v_i_1197_);
v___x_1204_ = lean_box(0);
v_source_1205_ = lean_array_fset_exclusive_no_dec(v_xs_1202_, v_i_1197_, v___x_1204_);
v_target_1206_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_1199_, v_es_1203_);
v___x_1207_ = lean_unsigned_to_nat(1u);
v___x_1208_ = lean_nat_add(v_i_1197_, v___x_1207_);
lean_dec(v_i_1197_);
v_i_1197_ = v___x_1208_;
v_source_1198_ = v_source_1205_;
v_target_1199_ = v_target_1206_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_1210_){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; lean_object* v_nbuckets_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; 
v___x_1211_ = lean_array_get_size(v_data_1210_);
v___x_1212_ = lean_unsigned_to_nat(2u);
v_nbuckets_1213_ = lean_nat_mul(v___x_1211_, v___x_1212_);
v___x_1214_ = lean_unsigned_to_nat(0u);
v___x_1215_ = lean_box(0);
v___x_1216_ = lean_mk_array(v_nbuckets_1213_, v___x_1215_);
v___x_1217_ = lean_array_propagate_mark(v_data_1210_, v___x_1216_);
v___x_1218_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_1214_, v_data_1210_, v___x_1217_);
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5___redArg(lean_object* v_m_1219_, lean_object* v_a_1220_, lean_object* v_b_1221_){
_start:
{
lean_object* v_size_1222_; lean_object* v_buckets_1223_; lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1266_; 
v_size_1222_ = lean_ctor_get(v_m_1219_, 0);
v_buckets_1223_ = lean_ctor_get(v_m_1219_, 1);
v_isSharedCheck_1266_ = !lean_is_exclusive(v_m_1219_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1225_ = v_m_1219_;
v_isShared_1226_ = v_isSharedCheck_1266_;
goto v_resetjp_1224_;
}
else
{
lean_inc(v_buckets_1223_);
lean_inc(v_size_1222_);
lean_dec(v_m_1219_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1266_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
lean_object* v___x_1227_; uint64_t v___x_1228_; uint64_t v___x_1229_; uint64_t v___x_1230_; uint64_t v_fold_1231_; uint64_t v___x_1232_; uint64_t v___x_1233_; uint64_t v___x_1234_; size_t v___x_1235_; size_t v___x_1236_; size_t v___x_1237_; size_t v___x_1238_; size_t v___x_1239_; lean_object* v_bkt_1240_; uint8_t v___x_1241_; 
v___x_1227_ = lean_array_get_size(v_buckets_1223_);
v___x_1228_ = l_Lean_ExprStructEq_hash(v_a_1220_);
v___x_1229_ = 32ULL;
v___x_1230_ = lean_uint64_shift_right(v___x_1228_, v___x_1229_);
v_fold_1231_ = lean_uint64_xor(v___x_1228_, v___x_1230_);
v___x_1232_ = 16ULL;
v___x_1233_ = lean_uint64_shift_right(v_fold_1231_, v___x_1232_);
v___x_1234_ = lean_uint64_xor(v_fold_1231_, v___x_1233_);
v___x_1235_ = lean_uint64_to_usize(v___x_1234_);
v___x_1236_ = lean_usize_of_nat(v___x_1227_);
v___x_1237_ = ((size_t)1ULL);
v___x_1238_ = lean_usize_sub(v___x_1236_, v___x_1237_);
v___x_1239_ = lean_usize_land(v___x_1235_, v___x_1238_);
v_bkt_1240_ = lean_array_uget_borrowed(v_buckets_1223_, v___x_1239_);
v___x_1241_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1220_, v_bkt_1240_);
if (v___x_1241_ == 0)
{
lean_object* v___x_1242_; lean_object* v_size_x27_1243_; lean_object* v___x_1244_; lean_object* v_buckets_x27_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; uint8_t v___x_1251_; 
v___x_1242_ = lean_unsigned_to_nat(1u);
v_size_x27_1243_ = lean_nat_add(v_size_1222_, v___x_1242_);
lean_dec(v_size_1222_);
lean_inc(v_bkt_1240_);
v___x_1244_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1244_, 0, v_a_1220_);
lean_ctor_set(v___x_1244_, 1, v_b_1221_);
lean_ctor_set(v___x_1244_, 2, v_bkt_1240_);
v_buckets_x27_1245_ = lean_array_uset(v_buckets_1223_, v___x_1239_, v___x_1244_);
v___x_1246_ = lean_unsigned_to_nat(4u);
v___x_1247_ = lean_nat_mul(v_size_x27_1243_, v___x_1246_);
v___x_1248_ = lean_unsigned_to_nat(3u);
v___x_1249_ = lean_nat_div(v___x_1247_, v___x_1248_);
lean_dec(v___x_1247_);
v___x_1250_ = lean_array_get_size(v_buckets_x27_1245_);
v___x_1251_ = lean_nat_dec_le(v___x_1249_, v___x_1250_);
lean_dec(v___x_1249_);
if (v___x_1251_ == 0)
{
lean_object* v_val_1252_; lean_object* v___x_1254_; 
v_val_1252_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_1245_);
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 1, v_val_1252_);
lean_ctor_set(v___x_1225_, 0, v_size_x27_1243_);
v___x_1254_ = v___x_1225_;
goto v_reusejp_1253_;
}
else
{
lean_object* v_reuseFailAlloc_1255_; 
v_reuseFailAlloc_1255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1255_, 0, v_size_x27_1243_);
lean_ctor_set(v_reuseFailAlloc_1255_, 1, v_val_1252_);
v___x_1254_ = v_reuseFailAlloc_1255_;
goto v_reusejp_1253_;
}
v_reusejp_1253_:
{
return v___x_1254_;
}
}
else
{
lean_object* v___x_1257_; 
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 1, v_buckets_x27_1245_);
lean_ctor_set(v___x_1225_, 0, v_size_x27_1243_);
v___x_1257_ = v___x_1225_;
goto v_reusejp_1256_;
}
else
{
lean_object* v_reuseFailAlloc_1258_; 
v_reuseFailAlloc_1258_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1258_, 0, v_size_x27_1243_);
lean_ctor_set(v_reuseFailAlloc_1258_, 1, v_buckets_x27_1245_);
v___x_1257_ = v_reuseFailAlloc_1258_;
goto v_reusejp_1256_;
}
v_reusejp_1256_:
{
return v___x_1257_;
}
}
}
else
{
lean_object* v___x_1259_; lean_object* v_buckets_x27_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1264_; 
lean_inc(v_bkt_1240_);
v___x_1259_ = lean_box(0);
v_buckets_x27_1260_ = lean_array_uset(v_buckets_1223_, v___x_1239_, v___x_1259_);
v___x_1261_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1220_, v_b_1221_, v_bkt_1240_);
v___x_1262_ = lean_array_uset(v_buckets_x27_1260_, v___x_1239_, v___x_1261_);
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 1, v___x_1262_);
v___x_1264_ = v___x_1225_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v_size_1222_);
lean_ctor_set(v_reuseFailAlloc_1265_, 1, v___x_1262_);
v___x_1264_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
return v___x_1264_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2(lean_object* v_a_1267_, lean_object* v_e_1268_, lean_object* v_a_1269_){
_start:
{
lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; 
v___x_1271_ = lean_st_ref_take(v_a_1267_);
v___x_1272_ = lean_box(0);
v___x_1273_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5___redArg(v___x_1271_, v_e_1268_, v_a_1269_);
v___x_1274_ = lean_st_ref_put(v_a_1267_, v___x_1273_);
return v___x_1272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2___boxed(lean_object* v_a_1275_, lean_object* v_e_1276_, lean_object* v_a_1277_, lean_object* v___y_1278_){
_start:
{
lean_object* v_res_1279_; 
v_res_1279_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2(v_a_1275_, v_e_1276_, v_a_1277_);
lean_dec(v_a_1275_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_1280_, lean_object* v_x_1281_){
_start:
{
if (!lean_is_scalar(v_x_1281_))
{
lean_object* v_key_1283_; lean_object* v_value_1284_; lean_object* v_tail_1285_; uint8_t v___x_1286_; 
v_key_1283_ = lean_ctor_get(v_x_1281_, 0);
v_value_1284_ = lean_ctor_get(v_x_1281_, 1);
v_tail_1285_ = lean_ctor_get(v_x_1281_, 2);
v___x_1286_ = l_Lean_ExprStructEq_beq(v_key_1283_, v_a_1280_);
if (v___x_1286_ == 0)
{
v_x_1281_ = v_tail_1285_;
goto _start;
}
else
{
lean_object* v___x_1288_; 
lean_inc(v_value_1284_);
v___x_1288_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1288_, 0, v_value_1284_);
return v___x_1288_;
}
}
else
{
lean_object* v___x_1282_; 
v___x_1282_ = lean_box(0);
return v___x_1282_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_1289_, lean_object* v_x_1290_){
_start:
{
lean_object* v_res_1291_; 
v_res_1291_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1289_, v_x_1290_);
lean_dec(v_x_1290_);
lean_dec_ref(v_a_1289_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(lean_object* v_m_1292_, lean_object* v_a_1293_){
_start:
{
lean_object* v_buckets_1294_; lean_object* v___x_1295_; uint64_t v___x_1296_; uint64_t v___x_1297_; uint64_t v___x_1298_; uint64_t v_fold_1299_; uint64_t v___x_1300_; uint64_t v___x_1301_; uint64_t v___x_1302_; size_t v___x_1303_; size_t v___x_1304_; size_t v___x_1305_; size_t v___x_1306_; size_t v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v_buckets_1294_ = lean_ctor_get(v_m_1292_, 1);
v___x_1295_ = lean_array_get_size(v_buckets_1294_);
v___x_1296_ = l_Lean_ExprStructEq_hash(v_a_1293_);
v___x_1297_ = 32ULL;
v___x_1298_ = lean_uint64_shift_right(v___x_1296_, v___x_1297_);
v_fold_1299_ = lean_uint64_xor(v___x_1296_, v___x_1298_);
v___x_1300_ = 16ULL;
v___x_1301_ = lean_uint64_shift_right(v_fold_1299_, v___x_1300_);
v___x_1302_ = lean_uint64_xor(v_fold_1299_, v___x_1301_);
v___x_1303_ = lean_uint64_to_usize(v___x_1302_);
v___x_1304_ = lean_usize_of_nat(v___x_1295_);
v___x_1305_ = ((size_t)1ULL);
v___x_1306_ = lean_usize_sub(v___x_1304_, v___x_1305_);
v___x_1307_ = lean_usize_land(v___x_1303_, v___x_1306_);
v___x_1308_ = lean_array_uget_borrowed(v_buckets_1294_, v___x_1307_);
v___x_1309_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1293_, v___x_1308_);
return v___x_1309_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_1310_, lean_object* v_a_1311_){
_start:
{
lean_object* v_res_1312_; 
v_res_1312_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v_m_1310_, v_a_1311_);
lean_dec_ref(v_a_1311_);
lean_dec_ref(v_m_1310_);
return v_res_1312_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(lean_object* v_pre_1313_, lean_object* v_post_1314_, size_t v_sz_1315_, size_t v_i_1316_, lean_object* v_bs_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_){
_start:
{
uint8_t v___x_1322_; 
v___x_1322_ = lean_usize_dec_lt(v_i_1316_, v_sz_1315_);
if (v___x_1322_ == 0)
{
lean_object* v___x_1323_; 
lean_dec_ref(v_post_1314_);
lean_dec_ref(v_pre_1313_);
v___x_1323_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1323_, 0, v_bs_1317_);
return v___x_1323_;
}
else
{
lean_object* v_v_1324_; lean_object* v___x_1325_; lean_object* v_bs_x27_1326_; lean_object* v___x_1327_; 
v_v_1324_ = lean_array_uget(v_bs_1317_, v_i_1316_);
v___x_1325_ = lean_unsigned_to_nat(0u);
v_bs_x27_1326_ = lean_array_uset(v_bs_1317_, v_i_1316_, v___x_1325_);
lean_inc_ref(v_post_1314_);
lean_inc_ref(v_pre_1313_);
v___x_1327_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1313_, v_post_1314_, v_v_1324_, v___y_1318_, v___y_1319_, v___y_1320_);
if (lean_ptr_tag(v___x_1327_) == 0)
{
lean_object* v_a_1328_; size_t v___x_1329_; size_t v___x_1330_; lean_object* v___x_1331_; 
v_a_1328_ = lean_ctor_get(v___x_1327_, 0);
lean_inc(v_a_1328_);
lean_dec_ref_known(v___x_1327_, 1);
v___x_1329_ = ((size_t)1ULL);
v___x_1330_ = lean_usize_add(v_i_1316_, v___x_1329_);
v___x_1331_ = lean_array_uset(v_bs_x27_1326_, v_i_1316_, v_a_1328_);
v_i_1316_ = v___x_1330_;
v_bs_1317_ = v___x_1331_;
goto _start;
}
else
{
lean_object* v_a_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1340_; 
lean_dec_ref(v_bs_x27_1326_);
lean_dec_ref(v_post_1314_);
lean_dec_ref(v_pre_1313_);
v_a_1333_ = lean_ctor_get(v___x_1327_, 0);
v_isSharedCheck_1340_ = !lean_is_exclusive(v___x_1327_);
if (v_isSharedCheck_1340_ == 0)
{
v___x_1335_ = v___x_1327_;
v_isShared_1336_ = v_isSharedCheck_1340_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_a_1333_);
lean_dec(v___x_1327_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1340_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
lean_object* v___x_1338_; 
if (v_isShared_1336_ == 0)
{
v___x_1338_ = v___x_1335_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1339_; 
v_reuseFailAlloc_1339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1339_, 0, v_a_1333_);
v___x_1338_ = v_reuseFailAlloc_1339_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
return v___x_1338_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1(lean_object* v___x_1341_, lean_object* v_pre_1342_, lean_object* v_e_1343_, lean_object* v_post_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_){
_start:
{
lean_object* v___x_1349_; 
v___x_1349_ = l_Lean_Core_checkSystem(v___x_1341_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1349_) == 0)
{
lean_object* v___x_1350_; 
lean_dec_ref_known(v___x_1349_, 1);
lean_inc_ref(v_pre_1342_);
lean_inc(v___y_1347_);
lean_inc_ref(v___y_1346_);
lean_inc_ref(v_e_1343_);
v___x_1350_ = lean_apply_4(v_pre_1342_, v_e_1343_, v___y_1346_, v___y_1347_, lean_box(0));
if (lean_ptr_tag(v___x_1350_) == 0)
{
lean_object* v_a_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1485_; 
v_a_1351_ = lean_ctor_get(v___x_1350_, 0);
v_isSharedCheck_1485_ = !lean_is_exclusive(v___x_1350_);
if (v_isSharedCheck_1485_ == 0)
{
v___x_1353_ = v___x_1350_;
v_isShared_1354_ = v_isSharedCheck_1485_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_a_1351_);
lean_dec(v___x_1350_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1485_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___y_1356_; lean_object* v_f_1357_; lean_object* v_args_1358_; lean_object* v___y_1376_; 
switch(lean_obj_tag(v_a_1351_))
{
case 0:
{
lean_object* v_e_1475_; lean_object* v___x_1477_; 
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_e_1343_);
lean_dec_ref(v_pre_1342_);
v_e_1475_ = lean_ctor_get(v_a_1351_, 0);
lean_inc_ref(v_e_1475_);
lean_dec_ref_known(v_a_1351_, 1);
if (v_isShared_1354_ == 0)
{
lean_ctor_set(v___x_1353_, 0, v_e_1475_);
v___x_1477_ = v___x_1353_;
goto v_reusejp_1476_;
}
else
{
lean_object* v_reuseFailAlloc_1478_; 
v_reuseFailAlloc_1478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1478_, 0, v_e_1475_);
v___x_1477_ = v_reuseFailAlloc_1478_;
goto v_reusejp_1476_;
}
v_reusejp_1476_:
{
return v___x_1477_;
}
}
case 1:
{
lean_object* v_e_1479_; lean_object* v___x_1480_; 
lean_del_object(v___x_1353_);
lean_dec_ref(v_e_1343_);
v_e_1479_ = lean_ctor_get(v_a_1351_, 0);
lean_inc_ref(v_e_1479_);
lean_dec_ref_known(v_a_1351_, 1);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1480_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_e_1479_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1480_) == 0)
{
lean_object* v_a_1481_; lean_object* v___x_1482_; 
v_a_1481_ = lean_ctor_get(v___x_1480_, 0);
lean_inc(v_a_1481_);
lean_dec_ref_known(v___x_1480_, 1);
v___x_1482_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v_a_1481_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1482_;
}
else
{
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1480_;
}
}
default: 
{
lean_object* v_e_x3f_1483_; 
lean_del_object(v___x_1353_);
v_e_x3f_1483_ = lean_ctor_get(v_a_1351_, 0);
lean_inc(v_e_x3f_1483_);
lean_dec_ref_known(v_a_1351_, 1);
if (!lean_is_scalar(v_e_x3f_1483_))
{
lean_object* v_val_1484_; 
lean_dec_ref(v_e_1343_);
v_val_1484_ = lean_ctor_get(v_e_x3f_1483_, 0);
lean_inc(v_val_1484_);
lean_dec_ref_known(v_e_x3f_1483_, 1);
v___y_1376_ = v_val_1484_;
goto v___jp_1375_;
}
else
{
v___y_1376_ = v_e_1343_;
goto v___jp_1375_;
}
}
}
v___jp_1355_:
{
lean_object* v___x_1359_; 
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1359_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_f_1357_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1359_) == 0)
{
lean_object* v_a_1360_; size_t v_sz_1361_; size_t v___x_1362_; lean_object* v___x_1363_; 
v_a_1360_ = lean_ctor_get(v___x_1359_, 0);
lean_inc(v_a_1360_);
lean_dec_ref_known(v___x_1359_, 1);
v_sz_1361_ = lean_array_size(v_args_1358_);
v___x_1362_ = ((size_t)0ULL);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1363_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(v_pre_1342_, v_post_1344_, v_sz_1361_, v___x_1362_, v_args_1358_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1363_) == 0)
{
lean_object* v_a_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; 
v_a_1364_ = lean_ctor_get(v___x_1363_, 0);
lean_inc(v_a_1364_);
lean_dec_ref_known(v___x_1363_, 1);
v___x_1365_ = l_Lean_Expr_updateAppN(v___y_1356_, v_a_1360_, v_a_1364_);
lean_dec(v_a_1364_);
lean_dec_ref(v___y_1356_);
v___x_1366_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1365_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1366_;
}
else
{
lean_object* v_a_1367_; lean_object* v___x_1369_; uint8_t v_isShared_1370_; uint8_t v_isSharedCheck_1374_; 
lean_dec(v_a_1360_);
lean_dec_ref(v___y_1356_);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
v_a_1367_ = lean_ctor_get(v___x_1363_, 0);
v_isSharedCheck_1374_ = !lean_is_exclusive(v___x_1363_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1369_ = v___x_1363_;
v_isShared_1370_ = v_isSharedCheck_1374_;
goto v_resetjp_1368_;
}
else
{
lean_inc(v_a_1367_);
lean_dec(v___x_1363_);
v___x_1369_ = lean_box(0);
v_isShared_1370_ = v_isSharedCheck_1374_;
goto v_resetjp_1368_;
}
v_resetjp_1368_:
{
lean_object* v___x_1372_; 
if (v_isShared_1370_ == 0)
{
v___x_1372_ = v___x_1369_;
goto v_reusejp_1371_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_a_1367_);
v___x_1372_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1371_;
}
v_reusejp_1371_:
{
return v___x_1372_;
}
}
}
}
else
{
lean_dec_ref(v_args_1358_);
lean_dec_ref(v___y_1356_);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1359_;
}
}
v___jp_1375_:
{
switch(lean_ptr_tag(v___y_1376_))
{
case 7:
{
lean_object* v_binderName_1377_; lean_object* v_binderType_1378_; lean_object* v_body_1379_; uint8_t v_binderInfo_1380_; lean_object* v___x_1381_; 
v_binderName_1377_ = lean_ctor_get(v___y_1376_, 0);
v_binderType_1378_ = lean_ctor_get(v___y_1376_, 1);
v_body_1379_ = lean_ctor_get(v___y_1376_, 2);
v_binderInfo_1380_ = lean_ctor_get_uint8(v___y_1376_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1378_);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1381_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_binderType_1378_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1381_) == 0)
{
lean_object* v_a_1382_; lean_object* v___x_1383_; 
v_a_1382_ = lean_ctor_get(v___x_1381_, 0);
lean_inc(v_a_1382_);
lean_dec_ref_known(v___x_1381_, 1);
lean_inc_ref(v_body_1379_);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1383_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_body_1379_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1383_) == 0)
{
lean_object* v_a_1384_; size_t v___x_1385_; size_t v___x_1386_; uint8_t v___x_1387_; 
v_a_1384_ = lean_ctor_get(v___x_1383_, 0);
lean_inc(v_a_1384_);
lean_dec_ref_known(v___x_1383_, 1);
v___x_1385_ = lean_ptr_addr(v_binderType_1378_);
v___x_1386_ = lean_ptr_addr(v_a_1382_);
v___x_1387_ = lean_usize_dec_eq(v___x_1385_, v___x_1386_);
if (v___x_1387_ == 0)
{
lean_object* v___x_1388_; lean_object* v___x_1389_; 
lean_inc(v_binderName_1377_);
lean_dec_ref_known(v___y_1376_, 3);
v___x_1388_ = l_Lean_Expr_forallE___override(v_binderName_1377_, v_a_1382_, v_a_1384_, v_binderInfo_1380_);
v___x_1389_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1388_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1389_;
}
else
{
size_t v___x_1390_; size_t v___x_1391_; uint8_t v___x_1392_; 
v___x_1390_ = lean_ptr_addr(v_body_1379_);
v___x_1391_ = lean_ptr_addr(v_a_1384_);
v___x_1392_ = lean_usize_dec_eq(v___x_1390_, v___x_1391_);
if (v___x_1392_ == 0)
{
lean_object* v___x_1393_; lean_object* v___x_1394_; 
lean_inc(v_binderName_1377_);
lean_dec_ref_known(v___y_1376_, 3);
v___x_1393_ = l_Lean_Expr_forallE___override(v_binderName_1377_, v_a_1382_, v_a_1384_, v_binderInfo_1380_);
v___x_1394_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1393_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1394_;
}
else
{
uint8_t v___x_1395_; 
v___x_1395_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1380_, v_binderInfo_1380_);
if (v___x_1395_ == 0)
{
lean_object* v___x_1396_; lean_object* v___x_1397_; 
lean_inc(v_binderName_1377_);
lean_dec_ref_known(v___y_1376_, 3);
v___x_1396_ = l_Lean_Expr_forallE___override(v_binderName_1377_, v_a_1382_, v_a_1384_, v_binderInfo_1380_);
v___x_1397_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1396_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1397_;
}
else
{
lean_object* v___x_1398_; 
lean_dec(v_a_1384_);
lean_dec(v_a_1382_);
v___x_1398_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___y_1376_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1398_;
}
}
}
}
else
{
lean_dec(v_a_1382_);
lean_dec_ref_known(v___y_1376_, 3);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1383_;
}
}
else
{
lean_dec_ref_known(v___y_1376_, 3);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1381_;
}
}
case 6:
{
lean_object* v_binderName_1399_; lean_object* v_binderType_1400_; lean_object* v_body_1401_; uint8_t v_binderInfo_1402_; lean_object* v___x_1403_; 
v_binderName_1399_ = lean_ctor_get(v___y_1376_, 0);
v_binderType_1400_ = lean_ctor_get(v___y_1376_, 1);
v_body_1401_ = lean_ctor_get(v___y_1376_, 2);
v_binderInfo_1402_ = lean_ctor_get_uint8(v___y_1376_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1400_);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1403_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_binderType_1400_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1403_) == 0)
{
lean_object* v_a_1404_; lean_object* v___x_1405_; 
v_a_1404_ = lean_ctor_get(v___x_1403_, 0);
lean_inc(v_a_1404_);
lean_dec_ref_known(v___x_1403_, 1);
lean_inc_ref(v_body_1401_);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1405_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_body_1401_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1405_) == 0)
{
lean_object* v_a_1406_; size_t v___x_1407_; size_t v___x_1408_; uint8_t v___x_1409_; 
v_a_1406_ = lean_ctor_get(v___x_1405_, 0);
lean_inc(v_a_1406_);
lean_dec_ref_known(v___x_1405_, 1);
v___x_1407_ = lean_ptr_addr(v_binderType_1400_);
v___x_1408_ = lean_ptr_addr(v_a_1404_);
v___x_1409_ = lean_usize_dec_eq(v___x_1407_, v___x_1408_);
if (v___x_1409_ == 0)
{
lean_object* v___x_1410_; lean_object* v___x_1411_; 
lean_inc(v_binderName_1399_);
lean_dec_ref_known(v___y_1376_, 3);
v___x_1410_ = l_Lean_Expr_lam___override(v_binderName_1399_, v_a_1404_, v_a_1406_, v_binderInfo_1402_);
v___x_1411_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1410_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1411_;
}
else
{
size_t v___x_1412_; size_t v___x_1413_; uint8_t v___x_1414_; 
v___x_1412_ = lean_ptr_addr(v_body_1401_);
v___x_1413_ = lean_ptr_addr(v_a_1406_);
v___x_1414_ = lean_usize_dec_eq(v___x_1412_, v___x_1413_);
if (v___x_1414_ == 0)
{
lean_object* v___x_1415_; lean_object* v___x_1416_; 
lean_inc(v_binderName_1399_);
lean_dec_ref_known(v___y_1376_, 3);
v___x_1415_ = l_Lean_Expr_lam___override(v_binderName_1399_, v_a_1404_, v_a_1406_, v_binderInfo_1402_);
v___x_1416_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1415_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1416_;
}
else
{
uint8_t v___x_1417_; 
v___x_1417_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1402_, v_binderInfo_1402_);
if (v___x_1417_ == 0)
{
lean_object* v___x_1418_; lean_object* v___x_1419_; 
lean_inc(v_binderName_1399_);
lean_dec_ref_known(v___y_1376_, 3);
v___x_1418_ = l_Lean_Expr_lam___override(v_binderName_1399_, v_a_1404_, v_a_1406_, v_binderInfo_1402_);
v___x_1419_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1418_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1419_;
}
else
{
lean_object* v___x_1420_; 
lean_dec(v_a_1406_);
lean_dec(v_a_1404_);
v___x_1420_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___y_1376_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1420_;
}
}
}
}
else
{
lean_dec(v_a_1404_);
lean_dec_ref_known(v___y_1376_, 3);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1405_;
}
}
else
{
lean_dec_ref_known(v___y_1376_, 3);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1403_;
}
}
case 8:
{
lean_object* v_declName_1421_; lean_object* v_type_1422_; lean_object* v_value_1423_; lean_object* v_body_1424_; uint8_t v_nondep_1425_; lean_object* v___x_1426_; 
v_declName_1421_ = lean_ctor_get(v___y_1376_, 0);
v_type_1422_ = lean_ctor_get(v___y_1376_, 1);
v_value_1423_ = lean_ctor_get(v___y_1376_, 2);
v_body_1424_ = lean_ctor_get(v___y_1376_, 3);
v_nondep_1425_ = lean_ctor_get_uint8(v___y_1376_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1422_);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1426_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_type_1422_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1426_) == 0)
{
lean_object* v_a_1427_; lean_object* v___x_1428_; 
v_a_1427_ = lean_ctor_get(v___x_1426_, 0);
lean_inc(v_a_1427_);
lean_dec_ref_known(v___x_1426_, 1);
lean_inc_ref(v_value_1423_);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1428_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_value_1423_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1428_) == 0)
{
lean_object* v_a_1429_; lean_object* v___x_1430_; 
v_a_1429_ = lean_ctor_get(v___x_1428_, 0);
lean_inc(v_a_1429_);
lean_dec_ref_known(v___x_1428_, 1);
lean_inc_ref(v_body_1424_);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1430_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_body_1424_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1430_) == 0)
{
lean_object* v_a_1431_; size_t v___x_1432_; size_t v___x_1433_; uint8_t v___x_1434_; 
v_a_1431_ = lean_ctor_get(v___x_1430_, 0);
lean_inc(v_a_1431_);
lean_dec_ref_known(v___x_1430_, 1);
v___x_1432_ = lean_ptr_addr(v_type_1422_);
v___x_1433_ = lean_ptr_addr(v_a_1427_);
v___x_1434_ = lean_usize_dec_eq(v___x_1432_, v___x_1433_);
if (v___x_1434_ == 0)
{
lean_object* v___x_1435_; lean_object* v___x_1436_; 
lean_inc(v_declName_1421_);
lean_dec_ref_known(v___y_1376_, 4);
v___x_1435_ = l_Lean_Expr_letE___override(v_declName_1421_, v_a_1427_, v_a_1429_, v_a_1431_, v_nondep_1425_);
v___x_1436_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1435_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1436_;
}
else
{
size_t v___x_1437_; size_t v___x_1438_; uint8_t v___x_1439_; 
v___x_1437_ = lean_ptr_addr(v_value_1423_);
v___x_1438_ = lean_ptr_addr(v_a_1429_);
v___x_1439_ = lean_usize_dec_eq(v___x_1437_, v___x_1438_);
if (v___x_1439_ == 0)
{
lean_object* v___x_1440_; lean_object* v___x_1441_; 
lean_inc(v_declName_1421_);
lean_dec_ref_known(v___y_1376_, 4);
v___x_1440_ = l_Lean_Expr_letE___override(v_declName_1421_, v_a_1427_, v_a_1429_, v_a_1431_, v_nondep_1425_);
v___x_1441_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1440_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1441_;
}
else
{
size_t v___x_1442_; size_t v___x_1443_; uint8_t v___x_1444_; 
v___x_1442_ = lean_ptr_addr(v_body_1424_);
v___x_1443_ = lean_ptr_addr(v_a_1431_);
v___x_1444_ = lean_usize_dec_eq(v___x_1442_, v___x_1443_);
if (v___x_1444_ == 0)
{
lean_object* v___x_1445_; lean_object* v___x_1446_; 
lean_inc(v_declName_1421_);
lean_dec_ref_known(v___y_1376_, 4);
v___x_1445_ = l_Lean_Expr_letE___override(v_declName_1421_, v_a_1427_, v_a_1429_, v_a_1431_, v_nondep_1425_);
v___x_1446_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1445_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1446_;
}
else
{
lean_object* v___x_1447_; 
lean_dec(v_a_1431_);
lean_dec(v_a_1429_);
lean_dec(v_a_1427_);
v___x_1447_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___y_1376_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1447_;
}
}
}
}
else
{
lean_dec(v_a_1429_);
lean_dec(v_a_1427_);
lean_dec_ref_known(v___y_1376_, 4);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1430_;
}
}
else
{
lean_dec(v_a_1427_);
lean_dec_ref_known(v___y_1376_, 4);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1428_;
}
}
else
{
lean_dec_ref_known(v___y_1376_, 4);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1426_;
}
}
case 5:
{
lean_object* v___x_1448_; uint8_t v___x_1449_; 
v___x_1448_ = l_Lean_Expr_getAppFn(v___y_1376_);
v___x_1449_ = l_Lean_Expr_isApp(v___y_1376_);
if (v___x_1449_ == 0)
{
lean_object* v___x_1450_; 
v___x_1450_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_1356_ = v___y_1376_;
v_f_1357_ = v___x_1448_;
v_args_1358_ = v___x_1450_;
goto v___jp_1355_;
}
else
{
lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1451_ = l_Lean_Expr_getAppNumArgs(v___y_1376_);
v___x_1452_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1451_, v___y_1376_);
lean_dec(v___x_1451_);
v___y_1356_ = v___y_1376_;
v_f_1357_ = v___x_1448_;
v_args_1358_ = v___x_1452_;
goto v___jp_1355_;
}
}
case 10:
{
lean_object* v_data_1453_; lean_object* v_expr_1454_; lean_object* v___x_1455_; 
v_data_1453_ = lean_ctor_get(v___y_1376_, 0);
v_expr_1454_ = lean_ctor_get(v___y_1376_, 1);
lean_inc_ref(v_expr_1454_);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1455_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_expr_1454_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1455_) == 0)
{
lean_object* v_a_1456_; size_t v___x_1457_; size_t v___x_1458_; uint8_t v___x_1459_; 
v_a_1456_ = lean_ctor_get(v___x_1455_, 0);
lean_inc(v_a_1456_);
lean_dec_ref_known(v___x_1455_, 1);
v___x_1457_ = lean_ptr_addr(v_expr_1454_);
v___x_1458_ = lean_ptr_addr(v_a_1456_);
v___x_1459_ = lean_usize_dec_eq(v___x_1457_, v___x_1458_);
if (v___x_1459_ == 0)
{
lean_object* v___x_1460_; lean_object* v___x_1461_; 
lean_inc(v_data_1453_);
lean_dec_ref_known(v___y_1376_, 2);
v___x_1460_ = l_Lean_Expr_mdata___override(v_data_1453_, v_a_1456_);
v___x_1461_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1460_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1461_;
}
else
{
lean_object* v___x_1462_; 
lean_dec(v_a_1456_);
v___x_1462_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___y_1376_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1462_;
}
}
else
{
lean_dec_ref_known(v___y_1376_, 2);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1455_;
}
}
case 11:
{
lean_object* v_typeName_1463_; lean_object* v_idx_1464_; lean_object* v_struct_1465_; lean_object* v___x_1466_; 
v_typeName_1463_ = lean_ctor_get(v___y_1376_, 0);
v_idx_1464_ = lean_ctor_get(v___y_1376_, 1);
v_struct_1465_ = lean_ctor_get(v___y_1376_, 2);
lean_inc_ref(v_struct_1465_);
lean_inc_ref(v_post_1344_);
lean_inc_ref(v_pre_1342_);
v___x_1466_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1342_, v_post_1344_, v_struct_1465_, v___y_1345_, v___y_1346_, v___y_1347_);
if (lean_ptr_tag(v___x_1466_) == 0)
{
lean_object* v_a_1467_; size_t v___x_1468_; size_t v___x_1469_; uint8_t v___x_1470_; 
v_a_1467_ = lean_ctor_get(v___x_1466_, 0);
lean_inc(v_a_1467_);
lean_dec_ref_known(v___x_1466_, 1);
v___x_1468_ = lean_ptr_addr(v_struct_1465_);
v___x_1469_ = lean_ptr_addr(v_a_1467_);
v___x_1470_ = lean_usize_dec_eq(v___x_1468_, v___x_1469_);
if (v___x_1470_ == 0)
{
lean_object* v___x_1471_; lean_object* v___x_1472_; 
lean_inc(v_idx_1464_);
lean_inc(v_typeName_1463_);
lean_dec_ref_known(v___y_1376_, 3);
v___x_1471_ = l_Lean_Expr_proj___override(v_typeName_1463_, v_idx_1464_, v_a_1467_);
v___x_1472_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___x_1471_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1472_;
}
else
{
lean_object* v___x_1473_; 
lean_dec(v_a_1467_);
v___x_1473_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___y_1376_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1473_;
}
}
else
{
lean_dec_ref_known(v___y_1376_, 3);
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_pre_1342_);
return v___x_1466_;
}
}
default: 
{
lean_object* v___x_1474_; 
v___x_1474_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1342_, v_post_1344_, v___y_1376_, v___y_1345_, v___y_1346_, v___y_1347_);
return v___x_1474_;
}
}
}
}
}
else
{
lean_object* v_a_1486_; lean_object* v___x_1488_; uint8_t v_isShared_1489_; uint8_t v_isSharedCheck_1493_; 
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_e_1343_);
lean_dec_ref(v_pre_1342_);
v_a_1486_ = lean_ctor_get(v___x_1350_, 0);
v_isSharedCheck_1493_ = !lean_is_exclusive(v___x_1350_);
if (v_isSharedCheck_1493_ == 0)
{
v___x_1488_ = v___x_1350_;
v_isShared_1489_ = v_isSharedCheck_1493_;
goto v_resetjp_1487_;
}
else
{
lean_inc(v_a_1486_);
lean_dec(v___x_1350_);
v___x_1488_ = lean_box(0);
v_isShared_1489_ = v_isSharedCheck_1493_;
goto v_resetjp_1487_;
}
v_resetjp_1487_:
{
lean_object* v___x_1491_; 
if (v_isShared_1489_ == 0)
{
v___x_1491_ = v___x_1488_;
goto v_reusejp_1490_;
}
else
{
lean_object* v_reuseFailAlloc_1492_; 
v_reuseFailAlloc_1492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1492_, 0, v_a_1486_);
v___x_1491_ = v_reuseFailAlloc_1492_;
goto v_reusejp_1490_;
}
v_reusejp_1490_:
{
return v___x_1491_;
}
}
}
}
else
{
lean_object* v_a_1494_; lean_object* v___x_1496_; uint8_t v_isShared_1497_; uint8_t v_isSharedCheck_1501_; 
lean_dec_ref(v_post_1344_);
lean_dec_ref(v_e_1343_);
lean_dec_ref(v_pre_1342_);
v_a_1494_ = lean_ctor_get(v___x_1349_, 0);
v_isSharedCheck_1501_ = !lean_is_exclusive(v___x_1349_);
if (v_isSharedCheck_1501_ == 0)
{
v___x_1496_ = v___x_1349_;
v_isShared_1497_ = v_isSharedCheck_1501_;
goto v_resetjp_1495_;
}
else
{
lean_inc(v_a_1494_);
lean_dec(v___x_1349_);
v___x_1496_ = lean_box(0);
v_isShared_1497_ = v_isSharedCheck_1501_;
goto v_resetjp_1495_;
}
v_resetjp_1495_:
{
lean_object* v___x_1499_; 
if (v_isShared_1497_ == 0)
{
v___x_1499_ = v___x_1496_;
goto v_reusejp_1498_;
}
else
{
lean_object* v_reuseFailAlloc_1500_; 
v_reuseFailAlloc_1500_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1500_, 0, v_a_1494_);
v___x_1499_ = v_reuseFailAlloc_1500_;
goto v_reusejp_1498_;
}
v_reusejp_1498_:
{
return v___x_1499_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1___boxed(lean_object* v___x_1502_, lean_object* v_pre_1503_, lean_object* v_e_1504_, lean_object* v_post_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_){
_start:
{
lean_object* v_res_1510_; 
v_res_1510_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1(v___x_1502_, v_pre_1503_, v_e_1504_, v_post_1505_, v___y_1506_, v___y_1507_, v___y_1508_);
lean_dec(v___y_1508_);
lean_dec_ref(v___y_1507_);
lean_dec(v___y_1506_);
return v_res_1510_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(lean_object* v_pre_1511_, lean_object* v_post_1512_, lean_object* v_e_1513_, lean_object* v_a_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_){
_start:
{
lean_object* v___x_1518_; lean_object* v___x_1519_; 
lean_inc(v_a_1514_);
v___x_1518_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1518_, 0, lean_box(0));
lean_closure_set(v___x_1518_, 1, lean_box(0));
lean_closure_set(v___x_1518_, 2, v_a_1514_);
v___x_1519_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(lean_box(0), v___x_1518_, v___y_1515_, v___y_1516_);
if (lean_ptr_tag(v___x_1519_) == 0)
{
lean_object* v_a_1520_; lean_object* v___x_1522_; uint8_t v_isShared_1523_; uint8_t v_isSharedCheck_1551_; 
v_a_1520_ = lean_ctor_get(v___x_1519_, 0);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1519_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1522_ = v___x_1519_;
v_isShared_1523_ = v_isSharedCheck_1551_;
goto v_resetjp_1521_;
}
else
{
lean_inc(v_a_1520_);
lean_dec(v___x_1519_);
v___x_1522_ = lean_box(0);
v_isShared_1523_ = v_isSharedCheck_1551_;
goto v_resetjp_1521_;
}
v_resetjp_1521_:
{
lean_object* v___x_1524_; 
v___x_1524_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v_a_1520_, v_e_1513_);
lean_dec(v_a_1520_);
if (!lean_is_scalar(v___x_1524_))
{
lean_object* v_val_1547_; lean_object* v___x_1549_; 
lean_dec_ref(v_e_1513_);
lean_dec_ref(v_post_1512_);
lean_dec_ref(v_pre_1511_);
v_val_1547_ = lean_ctor_get(v___x_1524_, 0);
lean_inc(v_val_1547_);
lean_dec_ref_known(v___x_1524_, 1);
if (v_isShared_1523_ == 0)
{
lean_ctor_set(v___x_1522_, 0, v_val_1547_);
v___x_1549_ = v___x_1522_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_val_1547_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
else
{
lean_object* v___x_1525_; lean_object* v___f_1526_; lean_object* v___x_1527_; 
lean_del_object(v___x_1522_);
v___x_1525_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0));
lean_inc_ref(v_e_1513_);
v___f_1526_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_1526_, 0, v___x_1525_);
lean_closure_set(v___f_1526_, 1, v_pre_1511_);
lean_closure_set(v___f_1526_, 2, v_e_1513_);
lean_closure_set(v___f_1526_, 3, v_post_1512_);
v___x_1527_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(v___f_1526_, v_a_1514_, v___y_1515_, v___y_1516_);
if (lean_ptr_tag(v___x_1527_) == 0)
{
lean_object* v_a_1528_; lean_object* v___f_1529_; lean_object* v___x_1530_; 
v_a_1528_ = lean_ctor_get(v___x_1527_, 0);
lean_inc_n(v_a_1528_, 2);
lean_dec_ref_known(v___x_1527_, 1);
lean_inc(v_a_1514_);
v___f_1529_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1529_, 0, v_a_1514_);
lean_closure_set(v___f_1529_, 1, v_e_1513_);
lean_closure_set(v___f_1529_, 2, v_a_1528_);
v___x_1530_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(lean_box(0), v___f_1529_, v___y_1515_, v___y_1516_);
if (lean_ptr_tag(v___x_1530_) == 0)
{
lean_object* v___x_1532_; uint8_t v_isShared_1533_; uint8_t v_isSharedCheck_1537_; 
v_isSharedCheck_1537_ = !lean_is_exclusive(v___x_1530_);
if (v_isSharedCheck_1537_ == 0)
{
lean_object* v_unused_1538_; 
v_unused_1538_ = lean_ctor_get(v___x_1530_, 0);
lean_dec(v_unused_1538_);
v___x_1532_ = v___x_1530_;
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
else
{
lean_dec(v___x_1530_);
v___x_1532_ = lean_box(0);
v_isShared_1533_ = v_isSharedCheck_1537_;
goto v_resetjp_1531_;
}
v_resetjp_1531_:
{
lean_object* v___x_1535_; 
if (v_isShared_1533_ == 0)
{
lean_ctor_set(v___x_1532_, 0, v_a_1528_);
v___x_1535_ = v___x_1532_;
goto v_reusejp_1534_;
}
else
{
lean_object* v_reuseFailAlloc_1536_; 
v_reuseFailAlloc_1536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1536_, 0, v_a_1528_);
v___x_1535_ = v_reuseFailAlloc_1536_;
goto v_reusejp_1534_;
}
v_reusejp_1534_:
{
return v___x_1535_;
}
}
}
else
{
lean_object* v_a_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1546_; 
lean_dec(v_a_1528_);
v_a_1539_ = lean_ctor_get(v___x_1530_, 0);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1530_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1541_ = v___x_1530_;
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_a_1539_);
lean_dec(v___x_1530_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1544_; 
if (v_isShared_1542_ == 0)
{
v___x_1544_ = v___x_1541_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_a_1539_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
return v___x_1544_;
}
}
}
}
else
{
lean_dec_ref(v_e_1513_);
return v___x_1527_;
}
}
}
}
else
{
lean_object* v_a_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1559_; 
lean_dec_ref(v_e_1513_);
lean_dec_ref(v_post_1512_);
lean_dec_ref(v_pre_1511_);
v_a_1552_ = lean_ctor_get(v___x_1519_, 0);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1519_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1554_ = v___x_1519_;
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_a_1552_);
lean_dec(v___x_1519_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1557_; 
if (v_isShared_1555_ == 0)
{
v___x_1557_ = v___x_1554_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_a_1552_);
v___x_1557_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
return v___x_1557_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(lean_object* v_pre_1560_, lean_object* v_post_1561_, lean_object* v_e_1562_, lean_object* v_a_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v___x_1567_; 
lean_inc_ref(v_post_1561_);
lean_inc(v___y_1565_);
lean_inc_ref(v___y_1564_);
lean_inc_ref(v_e_1562_);
v___x_1567_ = lean_apply_4(v_post_1561_, v_e_1562_, v___y_1564_, v___y_1565_, lean_box(0));
if (lean_ptr_tag(v___x_1567_) == 0)
{
lean_object* v_a_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1586_; 
v_a_1568_ = lean_ctor_get(v___x_1567_, 0);
v_isSharedCheck_1586_ = !lean_is_exclusive(v___x_1567_);
if (v_isSharedCheck_1586_ == 0)
{
v___x_1570_ = v___x_1567_;
v_isShared_1571_ = v_isSharedCheck_1586_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_a_1568_);
lean_dec(v___x_1567_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1586_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
switch(lean_obj_tag(v_a_1568_))
{
case 0:
{
lean_object* v_e_1572_; lean_object* v___x_1574_; 
lean_dec_ref(v_e_1562_);
lean_dec_ref(v_post_1561_);
lean_dec_ref(v_pre_1560_);
v_e_1572_ = lean_ctor_get(v_a_1568_, 0);
lean_inc_ref(v_e_1572_);
lean_dec_ref_known(v_a_1568_, 1);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 0, v_e_1572_);
v___x_1574_ = v___x_1570_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v_e_1572_);
v___x_1574_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
return v___x_1574_;
}
}
case 1:
{
lean_object* v_e_1576_; lean_object* v___x_1577_; 
lean_del_object(v___x_1570_);
lean_dec_ref(v_e_1562_);
v_e_1576_ = lean_ctor_get(v_a_1568_, 0);
lean_inc_ref(v_e_1576_);
lean_dec_ref_known(v_a_1568_, 1);
v___x_1577_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1560_, v_post_1561_, v_e_1576_, v_a_1563_, v___y_1564_, v___y_1565_);
return v___x_1577_;
}
default: 
{
lean_object* v_e_x3f_1578_; 
lean_dec_ref(v_post_1561_);
lean_dec_ref(v_pre_1560_);
v_e_x3f_1578_ = lean_ctor_get(v_a_1568_, 0);
lean_inc(v_e_x3f_1578_);
lean_dec_ref_known(v_a_1568_, 1);
if (!lean_is_scalar(v_e_x3f_1578_))
{
lean_object* v_val_1582_; lean_object* v___x_1584_; 
lean_dec_ref(v_e_1562_);
v_val_1582_ = lean_ctor_get(v_e_x3f_1578_, 0);
lean_inc(v_val_1582_);
lean_dec_ref_known(v_e_x3f_1578_, 1);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 0, v_val_1582_);
v___x_1584_ = v___x_1570_;
goto v_reusejp_1583_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_val_1582_);
v___x_1584_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1583_;
}
v_reusejp_1583_:
{
return v___x_1584_;
}
}
else
{
lean_object* v___x_1580_; 
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 0, v_e_1562_);
v___x_1580_ = v___x_1570_;
goto v_reusejp_1579_;
}
else
{
lean_object* v_reuseFailAlloc_1581_; 
v_reuseFailAlloc_1581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1581_, 0, v_e_1562_);
v___x_1580_ = v_reuseFailAlloc_1581_;
goto v_reusejp_1579_;
}
v_reusejp_1579_:
{
return v___x_1580_;
}
}
}
}
}
}
else
{
lean_object* v_a_1587_; lean_object* v___x_1589_; uint8_t v_isShared_1590_; uint8_t v_isSharedCheck_1594_; 
lean_dec_ref(v_e_1562_);
lean_dec_ref(v_post_1561_);
lean_dec_ref(v_pre_1560_);
v_a_1587_ = lean_ctor_get(v___x_1567_, 0);
v_isSharedCheck_1594_ = !lean_is_exclusive(v___x_1567_);
if (v_isSharedCheck_1594_ == 0)
{
v___x_1589_ = v___x_1567_;
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
else
{
lean_inc(v_a_1587_);
lean_dec(v___x_1567_);
v___x_1589_ = lean_box(0);
v_isShared_1590_ = v_isSharedCheck_1594_;
goto v_resetjp_1588_;
}
v_resetjp_1588_:
{
lean_object* v___x_1592_; 
if (v_isShared_1590_ == 0)
{
v___x_1592_ = v___x_1589_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1593_; 
v_reuseFailAlloc_1593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1593_, 0, v_a_1587_);
v___x_1592_ = v_reuseFailAlloc_1593_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
return v___x_1592_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_1595_, lean_object* v_post_1596_, lean_object* v_e_1597_, lean_object* v_a_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_){
_start:
{
lean_object* v_res_1602_; 
v_res_1602_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1595_, v_post_1596_, v_e_1597_, v_a_1598_, v___y_1599_, v___y_1600_);
lean_dec(v___y_1600_);
lean_dec_ref(v___y_1599_);
lean_dec(v_a_1598_);
return v_res_1602_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_1603_, lean_object* v_post_1604_, lean_object* v_sz_1605_, lean_object* v_i_1606_, lean_object* v_bs_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_){
_start:
{
size_t v_sz_boxed_1612_; size_t v_i_boxed_1613_; lean_object* v_res_1614_; 
v_sz_boxed_1612_ = lean_unbox_usize(v_sz_1605_);
lean_dec(v_sz_1605_);
v_i_boxed_1613_ = lean_unbox_usize(v_i_1606_);
lean_dec(v_i_1606_);
v_res_1614_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(v_pre_1603_, v_post_1604_, v_sz_boxed_1612_, v_i_boxed_1613_, v_bs_1607_, v___y_1608_, v___y_1609_, v___y_1610_);
lean_dec(v___y_1610_);
lean_dec_ref(v___y_1609_);
lean_dec(v___y_1608_);
return v_res_1614_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___boxed(lean_object* v_pre_1615_, lean_object* v_post_1616_, lean_object* v_e_1617_, lean_object* v_a_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_){
_start:
{
lean_object* v_res_1622_; 
v_res_1622_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1615_, v_post_1616_, v_e_1617_, v_a_1618_, v___y_1619_, v___y_1620_);
lean_dec(v___y_1620_);
lean_dec_ref(v___y_1619_);
lean_dec(v_a_1618_);
return v_res_1622_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_object* v_00_u03b1_1623_, lean_object* v_x_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_){
_start:
{
lean_object* v___x_1628_; lean_object* v___x_1629_; 
v___x_1628_ = lean_apply_1(v_x_1624_, lean_box(0));
v___x_1629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1629_, 0, v___x_1628_);
return v___x_1629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1630_, lean_object* v_x_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_){
_start:
{
lean_object* v_res_1635_; 
v_res_1635_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(v_00_u03b1_1630_, v_x_1631_, v___y_1632_, v___y_1633_);
lean_dec(v___y_1633_);
lean_dec_ref(v___y_1632_);
return v_res_1635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(lean_object* v_input_1636_, lean_object* v_pre_1637_, lean_object* v_post_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v_a_1644_; lean_object* v___x_1645_; 
v___x_1642_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__2, &l_Lean_Core_transform___redArg___closed__2_once, _init_l_Lean_Core_transform___redArg___closed__2);
v___x_1643_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_box(0), v___x_1642_, v___y_1639_, v___y_1640_);
v_a_1644_ = lean_ctor_get(v___x_1643_, 0);
lean_inc(v_a_1644_);
lean_dec_ref(v___x_1643_);
v___x_1645_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1637_, v_post_1638_, v_input_1636_, v_a_1644_, v___y_1639_, v___y_1640_);
if (lean_ptr_tag(v___x_1645_) == 0)
{
lean_object* v_a_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1650_; uint8_t v_isShared_1651_; uint8_t v_isSharedCheck_1655_; 
v_a_1646_ = lean_ctor_get(v___x_1645_, 0);
lean_inc(v_a_1646_);
lean_dec_ref_known(v___x_1645_, 1);
v___x_1647_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1647_, 0, lean_box(0));
lean_closure_set(v___x_1647_, 1, lean_box(0));
lean_closure_set(v___x_1647_, 2, v_a_1644_);
v___x_1648_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_box(0), v___x_1647_, v___y_1639_, v___y_1640_);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1648_);
if (v_isSharedCheck_1655_ == 0)
{
lean_object* v_unused_1656_; 
v_unused_1656_ = lean_ctor_get(v___x_1648_, 0);
lean_dec(v_unused_1656_);
v___x_1650_ = v___x_1648_;
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
else
{
lean_dec(v___x_1648_);
v___x_1650_ = lean_box(0);
v_isShared_1651_ = v_isSharedCheck_1655_;
goto v_resetjp_1649_;
}
v_resetjp_1649_:
{
lean_object* v___x_1653_; 
if (v_isShared_1651_ == 0)
{
lean_ctor_set(v___x_1650_, 0, v_a_1646_);
v___x_1653_ = v___x_1650_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_a_1646_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
return v___x_1653_;
}
}
}
else
{
lean_dec(v_a_1644_);
return v___x_1645_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___boxed(lean_object* v_input_1657_, lean_object* v_pre_1658_, lean_object* v_post_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_){
_start:
{
lean_object* v_res_1663_; 
v_res_1663_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_input_1657_, v_pre_1658_, v_post_1659_, v___y_1660_, v___y_1661_);
lean_dec(v___y_1661_);
lean_dec_ref(v___y_1660_);
return v_res_1663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce(lean_object* v_e_1666_, lean_object* v_a_1667_, lean_object* v_a_1668_){
_start:
{
lean_object* v___f_1670_; lean_object* v___f_1671_; lean_object* v___x_1672_; 
v___f_1670_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__0));
v___f_1671_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__1));
v___x_1672_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_1666_, v___f_1670_, v___f_1671_, v_a_1667_, v_a_1668_);
return v___x_1672_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___boxed(lean_object* v_e_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_){
_start:
{
lean_object* v_res_1677_; 
v_res_1677_ = l_Lean_Core_betaReduce(v_e_1673_, v_a_1674_, v_a_1675_);
lean_dec(v_a_1675_);
lean_dec_ref(v_a_1674_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1678_, lean_object* v_m_1679_, lean_object* v_a_1680_){
_start:
{
lean_object* v___x_1681_; 
v___x_1681_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v_m_1679_, v_a_1680_);
return v___x_1681_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1682_, lean_object* v_m_1683_, lean_object* v_a_1684_){
_start:
{
lean_object* v_res_1685_; 
v_res_1685_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1(v_00_u03b2_1682_, v_m_1683_, v_a_1684_);
lean_dec_ref(v_a_1684_);
lean_dec_ref(v_m_1683_);
return v_res_1685_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_1686_, lean_object* v_ref_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_){
_start:
{
lean_object* v___x_1691_; 
v___x_1691_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1687_);
return v___x_1691_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1692_, lean_object* v_ref_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
lean_object* v_res_1697_; 
v_res_1697_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_1692_, v_ref_1693_, v___y_1694_, v___y_1695_);
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
return v_res_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg();
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v_res_1707_; 
v_res_1707_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_1703_, v___y_1704_, v___y_1705_);
lean_dec(v___y_1705_);
lean_dec_ref(v___y_1704_);
return v_res_1707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_1708_, lean_object* v_x_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_){
_start:
{
lean_object* v___x_1714_; 
v___x_1714_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(v_x_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
return v___x_1714_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_1715_, lean_object* v_x_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_){
_start:
{
lean_object* v_res_1721_; 
v_res_1721_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4(v_00_u03b1_1715_, v_x_1716_, v___y_1717_, v___y_1718_, v___y_1719_);
lean_dec(v___y_1719_);
lean_dec_ref(v___y_1718_);
lean_dec(v___y_1717_);
return v_res_1721_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_1722_, lean_object* v_m_1723_, lean_object* v_a_1724_, lean_object* v_b_1725_){
_start:
{
lean_object* v___x_1726_; 
v___x_1726_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5___redArg(v_m_1723_, v_a_1724_, v_b_1725_);
return v___x_1726_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1727_, lean_object* v_a_1728_, lean_object* v_x_1729_){
_start:
{
lean_object* v___x_1730_; 
v___x_1730_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1728_, v_x_1729_);
return v___x_1730_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1731_, lean_object* v_a_1732_, lean_object* v_x_1733_){
_start:
{
lean_object* v_res_1734_; 
v_res_1734_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_1731_, v_a_1732_, v_x_1733_);
lean_dec(v_x_1733_);
lean_dec_ref(v_a_1732_);
return v_res_1734_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_1735_, lean_object* v_a_1736_, lean_object* v_x_1737_){
_start:
{
uint8_t v___x_1738_; 
v___x_1738_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1736_, v_x_1737_);
return v___x_1738_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1739_, lean_object* v_a_1740_, lean_object* v_x_1741_){
_start:
{
uint8_t v_res_1742_; lean_object* v_r_1743_; 
v_res_1742_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_1739_, v_a_1740_, v_x_1741_);
lean_dec(v_x_1741_);
lean_dec_ref(v_a_1740_);
v_r_1743_ = lean_box(v_res_1742_);
return v_r_1743_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_1744_, lean_object* v_data_1745_){
_start:
{
lean_object* v___x_1746_; 
v___x_1746_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10___redArg(v_data_1745_);
return v___x_1746_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_1747_, lean_object* v_a_1748_, lean_object* v_b_1749_, lean_object* v_x_1750_){
_start:
{
lean_object* v___x_1751_; 
v___x_1751_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1748_, v_b_1749_, v_x_1750_);
return v___x_1751_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_1752_, lean_object* v_i_1753_, lean_object* v_source_1754_, lean_object* v_target_1755_){
_start:
{
lean_object* v___x_1756_; 
v___x_1756_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_1753_, v_source_1754_, v_target_1755_);
return v___x_1756_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_1757_, lean_object* v_x_1758_, lean_object* v_x_1759_){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_1758_, v_x_1759_);
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__0(lean_object* v_toApplicative_1761_, lean_object* v_a_1762_){
_start:
{
lean_object* v_toPure_1763_; lean_object* v___x_1764_; 
v_toPure_1763_ = lean_ctor_get(v_toApplicative_1761_, 1);
lean_inc(v_toPure_1763_);
lean_dec_ref(v_toApplicative_1761_);
v___x_1764_ = lean_apply_2(v_toPure_1763_, lean_box(0), v_a_1762_);
return v___x_1764_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12(lean_object* v___x_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_){
_start:
{
lean_object* v___x_1771_; 
v___x_1771_ = l_Lean_Core_checkSystem(v___x_1765_, v___y_1768_, v___y_1769_);
return v___x_1771_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12___boxed(lean_object* v___x_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12(v___x_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_);
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
lean_dec(v___y_1774_);
lean_dec_ref(v___y_1773_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13(lean_object* v_inst_1781_, lean_object* v_x_1782_, lean_object* v___x_1783_, lean_object* v___x_1784_, lean_object* v_inst_1785_, lean_object* v___f_1786_, lean_object* v___x_1787_, lean_object* v___x_1788_, lean_object* v_a_1789_, lean_object* v_toBind_1790_, lean_object* v___f_1791_, lean_object* v_toApplicative_1792_, lean_object* v_a_1793_){
_start:
{
if (!lean_is_scalar(v_a_1793_))
{
lean_object* v_val_1801_; lean_object* v_toPure_1802_; lean_object* v___x_1803_; 
lean_dec(v___f_1791_);
lean_dec(v_toBind_1790_);
lean_dec_ref(v___x_1788_);
lean_dec_ref(v___x_1787_);
lean_dec(v___f_1786_);
lean_dec_ref(v_inst_1785_);
lean_dec_ref(v___x_1784_);
lean_dec_ref(v___x_1783_);
lean_dec(v_inst_1781_);
v_val_1801_ = lean_ctor_get(v_a_1793_, 0);
lean_inc(v_val_1801_);
lean_dec_ref_known(v_a_1793_, 1);
v_toPure_1802_ = lean_ctor_get(v_toApplicative_1792_, 1);
lean_inc(v_toPure_1802_);
lean_dec_ref(v_toApplicative_1792_);
v___x_1803_ = lean_apply_2(v_toPure_1802_, lean_box(0), v_val_1801_);
return v___x_1803_;
}
else
{
lean_object* v___f_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_3048__overap_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
lean_dec_ref(v_toApplicative_1792_);
v___f_1794_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___closed__0));
v___x_1795_ = lean_apply_2(v_inst_1781_, lean_box(0), v___f_1794_);
lean_inc_ref(v___x_1784_);
lean_inc_ref(v___x_1783_);
v___x_1796_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadLift___aux__1___boxed), 10, 9);
lean_closure_set(v___x_1796_, 0, lean_box(0));
lean_closure_set(v___x_1796_, 1, lean_box(0));
lean_closure_set(v___x_1796_, 2, lean_box(0));
lean_closure_set(v___x_1796_, 3, lean_box(0));
lean_closure_set(v___x_1796_, 4, v_x_1782_);
lean_closure_set(v___x_1796_, 5, v___x_1783_);
lean_closure_set(v___x_1796_, 6, v___x_1784_);
lean_closure_set(v___x_1796_, 7, lean_box(0));
lean_closure_set(v___x_1796_, 8, v___x_1795_);
v___x_1797_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__13___boxed), 13, 12);
lean_closure_set(v___x_1797_, 0, lean_box(0));
lean_closure_set(v___x_1797_, 1, lean_box(0));
lean_closure_set(v___x_1797_, 2, lean_box(0));
lean_closure_set(v___x_1797_, 3, lean_box(0));
lean_closure_set(v___x_1797_, 4, v_x_1782_);
lean_closure_set(v___x_1797_, 5, v___x_1783_);
lean_closure_set(v___x_1797_, 6, v___x_1784_);
lean_closure_set(v___x_1797_, 7, v_inst_1785_);
lean_closure_set(v___x_1797_, 8, lean_box(0));
lean_closure_set(v___x_1797_, 9, lean_box(0));
lean_closure_set(v___x_1797_, 10, v___x_1796_);
lean_closure_set(v___x_1797_, 11, v___f_1786_);
v___x_3048__overap_1798_ = l_Lean_Meta_withIncRecDepth___redArg(v___x_1787_, v___x_1788_, v___x_1797_);
lean_inc(v_a_1789_);
v___x_1799_ = lean_apply_1(v___x_3048__overap_1798_, v_a_1789_);
v___x_1800_ = lean_apply_4(v_toBind_1790_, lean_box(0), lean_box(0), v___x_1799_, v___f_1791_);
return v___x_1800_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___boxed(lean_object* v_inst_1804_, lean_object* v_x_1805_, lean_object* v___x_1806_, lean_object* v___x_1807_, lean_object* v_inst_1808_, lean_object* v___f_1809_, lean_object* v___x_1810_, lean_object* v___x_1811_, lean_object* v_a_1812_, lean_object* v_toBind_1813_, lean_object* v___f_1814_, lean_object* v_toApplicative_1815_, lean_object* v_a_1816_){
_start:
{
lean_object* v_res_1817_; 
v_res_1817_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13(v_inst_1804_, v_x_1805_, v___x_1806_, v___x_1807_, v_inst_1808_, v___f_1809_, v___x_1810_, v___x_1811_, v_a_1812_, v_toBind_1813_, v___f_1814_, v_toApplicative_1815_, v_a_1816_);
lean_dec(v_a_1812_);
return v_res_1817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1(lean_object* v___x_1818_, lean_object* v___x_1819_, lean_object* v_declName_1820_, lean_object* v_a_1821_, lean_object* v___f_1822_, uint8_t v_nondep_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_){
_start:
{
uint8_t v___x_1826_; lean_object* v___x_3067__overap_1827_; lean_object* v___x_1828_; 
v___x_1826_ = 0;
v___x_3067__overap_1827_ = l_Lean_Meta_withLetDecl___redArg(v___x_1818_, v___x_1819_, v_declName_1820_, v_a_1821_, v_a_1825_, v___f_1822_, v_nondep_1823_, v___x_1826_);
lean_inc(v_a_1824_);
v___x_1828_ = lean_apply_1(v___x_3067__overap_1827_, v_a_1824_);
return v___x_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1___boxed(lean_object* v___x_1829_, lean_object* v___x_1830_, lean_object* v_declName_1831_, lean_object* v_a_1832_, lean_object* v___f_1833_, lean_object* v_nondep_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_){
_start:
{
uint8_t v_nondep_3246__boxed_1837_; lean_object* v_res_1838_; 
v_nondep_3246__boxed_1837_ = lean_unbox(v_nondep_1834_);
v_res_1838_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1(v___x_1829_, v___x_1830_, v_declName_1831_, v_a_1832_, v___f_1833_, v_nondep_3246__boxed_1837_, v_a_1835_, v_a_1836_);
lean_dec(v_a_1835_);
return v_res_1838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4(lean_object* v_fvars_1839_, uint8_t v_usedLetOnly_1840_, lean_object* v_inst_1841_, lean_object* v_toBind_1842_, lean_object* v___f_1843_, lean_object* v_a_1844_){
_start:
{
uint8_t v___x_1845_; uint8_t v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; 
v___x_1845_ = 0;
v___x_1846_ = 1;
v___x_1847_ = lean_box(v_usedLetOnly_1840_);
v___x_1848_ = lean_box(v___x_1845_);
v___x_1849_ = lean_box(v___x_1846_);
v___x_1850_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLetFVars___boxed), 10, 5);
lean_closure_set(v___x_1850_, 0, v_fvars_1839_);
lean_closure_set(v___x_1850_, 1, v_a_1844_);
lean_closure_set(v___x_1850_, 2, v___x_1847_);
lean_closure_set(v___x_1850_, 3, v___x_1848_);
lean_closure_set(v___x_1850_, 4, v___x_1849_);
v___x_1851_ = lean_apply_2(v_inst_1841_, lean_box(0), v___x_1850_);
v___x_1852_ = lean_apply_4(v_toBind_1842_, lean_box(0), lean_box(0), v___x_1851_, v___f_1843_);
return v___x_1852_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4___boxed(lean_object* v_fvars_1853_, lean_object* v_usedLetOnly_1854_, lean_object* v_inst_1855_, lean_object* v_toBind_1856_, lean_object* v___f_1857_, lean_object* v_a_1858_){
_start:
{
uint8_t v_usedLetOnly_boxed_1859_; lean_object* v_res_1860_; 
v_usedLetOnly_boxed_1859_ = lean_unbox(v_usedLetOnly_1854_);
v_res_1860_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4(v_fvars_1853_, v_usedLetOnly_boxed_1859_, v_inst_1855_, v_toBind_1856_, v___f_1857_, v_a_1858_);
return v_res_1860_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7(lean_object* v___f_1861_, lean_object* v___y_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v___x_1864_; 
lean_inc(v___y_1862_);
v___x_1864_ = lean_apply_2(v___f_1861_, v_a_1863_, v___y_1862_);
return v___x_1864_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7___boxed(lean_object* v___f_1865_, lean_object* v___y_1866_, lean_object* v_a_1867_){
_start:
{
lean_object* v_res_1868_; 
v_res_1868_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7(v___f_1865_, v___y_1866_, v_a_1867_);
lean_dec(v___y_1866_);
return v_res_1868_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1(lean_object* v_toApplicative_1869_, lean_object* v_acc_1870_, lean_object* v_next_1871_, lean_object* v_a_1872_){
_start:
{
lean_object* v_toPure_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v_toPure_1873_ = lean_ctor_get(v_toApplicative_1869_, 1);
lean_inc(v_toPure_1873_);
lean_dec_ref(v_toApplicative_1869_);
v___x_1874_ = lean_array_fset(v_acc_1870_, v_next_1871_, v_a_1872_);
v___x_1875_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1875_, 0, v___x_1874_);
v___x_1876_ = lean_apply_2(v_toPure_1873_, lean_box(0), v___x_1875_);
return v___x_1876_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1___boxed(lean_object* v_toApplicative_1877_, lean_object* v_acc_1878_, lean_object* v_next_1879_, lean_object* v_a_1880_){
_start:
{
lean_object* v_res_1881_; 
v_res_1881_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1(v_toApplicative_1877_, v_acc_1878_, v_next_1879_, v_a_1880_);
lean_dec(v_next_1879_);
return v_res_1881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2(lean_object* v_toApplicative_1882_, lean_object* v_next_1883_, lean_object* v_G_1884_, lean_object* v___y_1885_, lean_object* v_a_1886_){
_start:
{
if (lean_ptr_tag(v_a_1886_) == 0)
{
lean_object* v_a_1887_; lean_object* v_toPure_1888_; lean_object* v___x_1889_; 
lean_dec(v_G_1884_);
v_a_1887_ = lean_ctor_get(v_a_1886_, 0);
lean_inc(v_a_1887_);
lean_dec_ref_known(v_a_1886_, 1);
v_toPure_1888_ = lean_ctor_get(v_toApplicative_1882_, 1);
lean_inc(v_toPure_1888_);
lean_dec_ref(v_toApplicative_1882_);
v___x_1889_ = lean_apply_2(v_toPure_1888_, lean_box(0), v_a_1887_);
return v___x_1889_;
}
else
{
lean_object* v_a_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___x_1893_; 
lean_dec_ref(v_toApplicative_1882_);
v_a_1890_ = lean_ctor_get(v_a_1886_, 0);
lean_inc(v_a_1890_);
lean_dec_ref_known(v_a_1886_, 1);
v___x_1891_ = lean_unsigned_to_nat(1u);
v___x_1892_ = lean_nat_add(v_next_1883_, v___x_1891_);
lean_inc(v___y_1885_);
v___x_1893_ = lean_apply_5(v_G_1884_, v___x_1892_, v_a_1890_, lean_box(0), lean_box(0), v___y_1885_);
return v___x_1893_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2___boxed(lean_object* v_toApplicative_1894_, lean_object* v_next_1895_, lean_object* v_G_1896_, lean_object* v___y_1897_, lean_object* v_a_1898_){
_start:
{
lean_object* v_res_1899_; 
v_res_1899_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2(v_toApplicative_1894_, v_next_1895_, v_G_1896_, v___y_1897_, v_a_1898_);
lean_dec(v___y_1897_);
lean_dec(v_next_1895_);
return v_res_1899_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3(lean_object* v_fvars_1900_, uint8_t v_usedLetOnly_1901_, lean_object* v_inst_1902_, lean_object* v_toBind_1903_, lean_object* v___f_1904_, lean_object* v_a_1905_){
_start:
{
uint8_t v___x_1906_; uint8_t v___x_1907_; uint8_t v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1906_ = 0;
v___x_1907_ = 1;
v___x_1908_ = 1;
v___x_1909_ = lean_box(v___x_1906_);
v___x_1910_ = lean_box(v_usedLetOnly_1901_);
v___x_1911_ = lean_box(v___x_1906_);
v___x_1912_ = lean_box(v___x_1907_);
v___x_1913_ = lean_box(v___x_1908_);
v___x_1914_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_1914_, 0, v_fvars_1900_);
lean_closure_set(v___x_1914_, 1, v_a_1905_);
lean_closure_set(v___x_1914_, 2, v___x_1909_);
lean_closure_set(v___x_1914_, 3, v___x_1910_);
lean_closure_set(v___x_1914_, 4, v___x_1911_);
lean_closure_set(v___x_1914_, 5, v___x_1912_);
lean_closure_set(v___x_1914_, 6, v___x_1913_);
v___x_1915_ = lean_apply_2(v_inst_1902_, lean_box(0), v___x_1914_);
v___x_1916_ = lean_apply_4(v_toBind_1903_, lean_box(0), lean_box(0), v___x_1915_, v___f_1904_);
return v___x_1916_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3___boxed(lean_object* v_fvars_1917_, lean_object* v_usedLetOnly_1918_, lean_object* v_inst_1919_, lean_object* v_toBind_1920_, lean_object* v___f_1921_, lean_object* v_a_1922_){
_start:
{
uint8_t v_usedLetOnly_boxed_1923_; lean_object* v_res_1924_; 
v_usedLetOnly_boxed_1923_ = lean_unbox(v_usedLetOnly_1918_);
v_res_1924_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3(v_fvars_1917_, v_usedLetOnly_boxed_1923_, v_inst_1919_, v_toBind_1920_, v___f_1921_, v_a_1922_);
return v_res_1924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1(lean_object* v___x_1925_, lean_object* v___x_1926_, lean_object* v_binderName_1927_, uint8_t v_binderInfo_1928_, lean_object* v___f_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_){
_start:
{
uint8_t v___x_1932_; lean_object* v___x_3125__overap_1933_; lean_object* v___x_1934_; 
v___x_1932_ = 0;
v___x_3125__overap_1933_ = l_Lean_Meta_withLocalDecl___redArg(v___x_1925_, v___x_1926_, v_binderName_1927_, v_binderInfo_1928_, v_a_1931_, v___f_1929_, v___x_1932_);
lean_inc(v_a_1930_);
v___x_1934_ = lean_apply_1(v___x_3125__overap_1933_, v_a_1930_);
return v___x_1934_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1___boxed(lean_object* v___x_1935_, lean_object* v___x_1936_, lean_object* v_binderName_1937_, lean_object* v_binderInfo_1938_, lean_object* v___f_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_){
_start:
{
uint8_t v_binderInfo_3343__boxed_1942_; lean_object* v_res_1943_; 
v_binderInfo_3343__boxed_1942_ = lean_unbox(v_binderInfo_1938_);
v_res_1943_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1(v___x_1935_, v___x_1936_, v_binderName_1937_, v_binderInfo_3343__boxed_1942_, v___f_1939_, v_a_1940_, v_a_1941_);
lean_dec(v_a_1940_);
return v_res_1943_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3(lean_object* v_fvars_1944_, uint8_t v_usedLetOnly_1945_, lean_object* v_inst_1946_, lean_object* v_toBind_1947_, lean_object* v___f_1948_, lean_object* v_a_1949_){
_start:
{
uint8_t v___x_1950_; uint8_t v___x_1951_; uint8_t v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; 
v___x_1950_ = 0;
v___x_1951_ = 1;
v___x_1952_ = 1;
v___x_1953_ = lean_box(v___x_1950_);
v___x_1954_ = lean_box(v_usedLetOnly_1945_);
v___x_1955_ = lean_box(v___x_1951_);
v___x_1956_ = lean_box(v___x_1952_);
v___x_1957_ = lean_alloc_closure((void*)(l_Lean_Meta_mkForallFVars___boxed), 11, 6);
lean_closure_set(v___x_1957_, 0, v_fvars_1944_);
lean_closure_set(v___x_1957_, 1, v_a_1949_);
lean_closure_set(v___x_1957_, 2, v___x_1953_);
lean_closure_set(v___x_1957_, 3, v___x_1954_);
lean_closure_set(v___x_1957_, 4, v___x_1955_);
lean_closure_set(v___x_1957_, 5, v___x_1956_);
v___x_1958_ = lean_apply_2(v_inst_1946_, lean_box(0), v___x_1957_);
v___x_1959_ = lean_apply_4(v_toBind_1947_, lean_box(0), lean_box(0), v___x_1958_, v___f_1948_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3___boxed(lean_object* v_fvars_1960_, lean_object* v_usedLetOnly_1961_, lean_object* v_inst_1962_, lean_object* v_toBind_1963_, lean_object* v___f_1964_, lean_object* v_a_1965_){
_start:
{
uint8_t v_usedLetOnly_boxed_1966_; lean_object* v_res_1967_; 
v_usedLetOnly_boxed_1966_ = lean_unbox(v_usedLetOnly_1961_);
v_res_1967_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3(v_fvars_1960_, v_usedLetOnly_boxed_1966_, v_inst_1962_, v_toBind_1963_, v___f_1964_, v_a_1965_);
return v_res_1967_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5(lean_object* v_f_1968_, lean_object* v_inst_1969_, lean_object* v_inst_1970_, lean_object* v_inst_1971_, lean_object* v_pre_1972_, lean_object* v_post_1973_, uint8_t v_usedLetOnly_1974_, uint8_t v_skipConstInApp_1975_, uint8_t v_skipInstances_1976_, lean_object* v_x_1977_, lean_object* v_x_1978_, lean_object* v___y_1979_, lean_object* v_a_1980_){
_start:
{
lean_object* v___x_1981_; lean_object* v___x_1982_; 
v___x_1981_ = l_Lean_mkAppN(v_f_1968_, v_a_1980_);
v___x_1982_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_1969_, v_inst_1970_, v_inst_1971_, v_pre_1972_, v_post_1973_, v_usedLetOnly_1974_, v_skipConstInApp_1975_, v_skipInstances_1976_, v_x_1977_, v_x_1978_, v___x_1981_, v___y_1979_);
return v___x_1982_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5___boxed(lean_object* v_f_1983_, lean_object* v_inst_1984_, lean_object* v_inst_1985_, lean_object* v_inst_1986_, lean_object* v_pre_1987_, lean_object* v_post_1988_, lean_object* v_usedLetOnly_1989_, lean_object* v_skipConstInApp_1990_, lean_object* v_skipInstances_1991_, lean_object* v_x_1992_, lean_object* v_x_1993_, lean_object* v___y_1994_, lean_object* v_a_1995_){
_start:
{
uint8_t v_usedLetOnly_boxed_1996_; uint8_t v_skipConstInApp_boxed_1997_; uint8_t v_skipInstances_boxed_1998_; lean_object* v_res_1999_; 
v_usedLetOnly_boxed_1996_ = lean_unbox(v_usedLetOnly_1989_);
v_skipConstInApp_boxed_1997_ = lean_unbox(v_skipConstInApp_1990_);
v_skipInstances_boxed_1998_ = lean_unbox(v_skipInstances_1991_);
v_res_1999_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5(v_f_1983_, v_inst_1984_, v_inst_1985_, v_inst_1986_, v_pre_1987_, v_post_1988_, v_usedLetOnly_boxed_1996_, v_skipConstInApp_boxed_1997_, v_skipInstances_boxed_1998_, v_x_1992_, v_x_1993_, v___y_1994_, v_a_1995_);
lean_dec_ref(v_a_1995_);
lean_dec(v___y_1994_);
return v_res_1999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___boxed(lean_object* v_inst_2000_, lean_object* v_inst_2001_, lean_object* v_inst_2002_, lean_object* v_pre_2003_, lean_object* v_post_2004_, lean_object* v_usedLetOnly_2005_, lean_object* v_skipConstInApp_2006_, lean_object* v_skipInstances_2007_, lean_object* v_x_2008_, lean_object* v_x_2009_, lean_object* v_e_2010_, lean_object* v_a_2011_){
_start:
{
uint8_t v_usedLetOnly_boxed_2012_; uint8_t v_skipConstInApp_boxed_2013_; uint8_t v_skipInstances_boxed_2014_; lean_object* v_res_2015_; 
v_usedLetOnly_boxed_2012_ = lean_unbox(v_usedLetOnly_2005_);
v_skipConstInApp_boxed_2013_ = lean_unbox(v_skipConstInApp_2006_);
v_skipInstances_boxed_2014_ = lean_unbox(v_skipInstances_2007_);
v_res_2015_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2000_, v_inst_2001_, v_inst_2002_, v_pre_2003_, v_post_2004_, v_usedLetOnly_boxed_2012_, v_skipConstInApp_boxed_2013_, v_skipInstances_boxed_2014_, v_x_2008_, v_x_2009_, v_e_2010_, v_a_2011_);
lean_dec(v_a_2011_);
return v_res_2015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4(lean_object* v___x_2016_, lean_object* v_toApplicative_2017_, lean_object* v_toBind_2018_, lean_object* v___f_2019_, lean_object* v_paramInfo_2020_, lean_object* v_inst_2021_, lean_object* v_inst_2022_, lean_object* v_inst_2023_, lean_object* v_pre_2024_, lean_object* v_post_2025_, uint8_t v_usedLetOnly_2026_, uint8_t v_skipConstInApp_2027_, uint8_t v_skipInstances_2028_, lean_object* v_x_2029_, lean_object* v_x_2030_, lean_object* v_next_2031_, lean_object* v_acc_2032_, lean_object* v_h_2033_, lean_object* v_G_2034_, lean_object* v___y_2035_){
_start:
{
uint8_t v___x_2036_; 
v___x_2036_ = lean_nat_dec_lt(v_next_2031_, v___x_2016_);
if (v___x_2036_ == 0)
{
lean_object* v_toPure_2037_; lean_object* v___x_2038_; 
lean_dec(v_G_2034_);
lean_dec(v_next_2031_);
lean_dec(v_x_2030_);
lean_dec(v_post_2025_);
lean_dec(v_pre_2024_);
lean_dec_ref(v_inst_2023_);
lean_dec(v_inst_2022_);
lean_dec_ref(v_inst_2021_);
lean_dec(v___f_2019_);
lean_dec(v_toBind_2018_);
v_toPure_2037_ = lean_ctor_get(v_toApplicative_2017_, 1);
lean_inc(v_toPure_2037_);
lean_dec_ref(v_toApplicative_2017_);
v___x_2038_ = lean_apply_2(v_toPure_2037_, lean_box(0), v_acc_2032_);
return v___x_2038_;
}
else
{
lean_object* v___f_2039_; lean_object* v___y_2041_; lean_object* v___x_2044_; lean_object* v___x_2045_; uint8_t v___x_2046_; 
lean_inc(v___y_2035_);
lean_inc(v_next_2031_);
lean_inc_ref(v_toApplicative_2017_);
v___f_2039_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_2039_, 0, v_toApplicative_2017_);
lean_closure_set(v___f_2039_, 1, v_next_2031_);
lean_closure_set(v___f_2039_, 2, v_G_2034_);
lean_closure_set(v___f_2039_, 3, v___y_2035_);
v___x_2044_ = lean_array_fget_borrowed(v_acc_2032_, v_next_2031_);
v___x_2045_ = lean_array_get_size(v_paramInfo_2020_);
v___x_2046_ = lean_nat_dec_lt(v_next_2031_, v___x_2045_);
if (v___x_2046_ == 0)
{
lean_object* v___f_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; 
lean_inc(v___x_2044_);
v___f_2047_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2047_, 0, v_toApplicative_2017_);
lean_closure_set(v___f_2047_, 1, v_acc_2032_);
lean_closure_set(v___f_2047_, 2, v_next_2031_);
v___x_2048_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2021_, v_inst_2022_, v_inst_2023_, v_pre_2024_, v_post_2025_, v_usedLetOnly_2026_, v_skipConstInApp_2027_, v_skipInstances_2028_, v_x_2029_, v_x_2030_, v___x_2044_, v___y_2035_);
lean_inc(v_toBind_2018_);
v___x_2049_ = lean_apply_4(v_toBind_2018_, lean_box(0), lean_box(0), v___x_2048_, v___f_2047_);
v___y_2041_ = v___x_2049_;
goto v___jp_2040_;
}
else
{
lean_object* v___x_2050_; uint8_t v_isInstance_2051_; 
v___x_2050_ = lean_array_fget_borrowed(v_paramInfo_2020_, v_next_2031_);
v_isInstance_2051_ = lean_ctor_get_uint8(v___x_2050_, sizeof(void*)*1 + 4);
if (v_isInstance_2051_ == 0)
{
lean_object* v___f_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; 
lean_inc(v___x_2044_);
v___f_2052_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2052_, 0, v_toApplicative_2017_);
lean_closure_set(v___f_2052_, 1, v_acc_2032_);
lean_closure_set(v___f_2052_, 2, v_next_2031_);
v___x_2053_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2021_, v_inst_2022_, v_inst_2023_, v_pre_2024_, v_post_2025_, v_usedLetOnly_2026_, v_skipConstInApp_2027_, v_skipInstances_2028_, v_x_2029_, v_x_2030_, v___x_2044_, v___y_2035_);
lean_inc(v_toBind_2018_);
v___x_2054_ = lean_apply_4(v_toBind_2018_, lean_box(0), lean_box(0), v___x_2053_, v___f_2052_);
v___y_2041_ = v___x_2054_;
goto v___jp_2040_;
}
else
{
lean_object* v_toPure_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; 
lean_dec(v_next_2031_);
lean_dec(v_x_2030_);
lean_dec(v_post_2025_);
lean_dec(v_pre_2024_);
lean_dec_ref(v_inst_2023_);
lean_dec(v_inst_2022_);
lean_dec_ref(v_inst_2021_);
v_toPure_2055_ = lean_ctor_get(v_toApplicative_2017_, 1);
lean_inc(v_toPure_2055_);
lean_dec_ref(v_toApplicative_2017_);
v___x_2056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2056_, 0, v_acc_2032_);
v___x_2057_ = lean_apply_2(v_toPure_2055_, lean_box(0), v___x_2056_);
v___y_2041_ = v___x_2057_;
goto v___jp_2040_;
}
}
v___jp_2040_:
{
lean_object* v___x_2042_; lean_object* v___x_2043_; 
lean_inc(v_toBind_2018_);
v___x_2042_ = lean_apply_4(v_toBind_2018_, lean_box(0), lean_box(0), v___y_2041_, v___f_2019_);
v___x_2043_ = lean_apply_4(v_toBind_2018_, lean_box(0), lean_box(0), v___x_2042_, v___f_2039_);
return v___x_2043_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4___boxed(lean_object** _args){
lean_object* v___x_2058_ = _args[0];
lean_object* v_toApplicative_2059_ = _args[1];
lean_object* v_toBind_2060_ = _args[2];
lean_object* v___f_2061_ = _args[3];
lean_object* v_paramInfo_2062_ = _args[4];
lean_object* v_inst_2063_ = _args[5];
lean_object* v_inst_2064_ = _args[6];
lean_object* v_inst_2065_ = _args[7];
lean_object* v_pre_2066_ = _args[8];
lean_object* v_post_2067_ = _args[9];
lean_object* v_usedLetOnly_2068_ = _args[10];
lean_object* v_skipConstInApp_2069_ = _args[11];
lean_object* v_skipInstances_2070_ = _args[12];
lean_object* v_x_2071_ = _args[13];
lean_object* v_x_2072_ = _args[14];
lean_object* v_next_2073_ = _args[15];
lean_object* v_acc_2074_ = _args[16];
lean_object* v_h_2075_ = _args[17];
lean_object* v_G_2076_ = _args[18];
lean_object* v___y_2077_ = _args[19];
_start:
{
uint8_t v_usedLetOnly_boxed_2078_; uint8_t v_skipConstInApp_boxed_2079_; uint8_t v_skipInstances_boxed_2080_; lean_object* v_res_2081_; 
v_usedLetOnly_boxed_2078_ = lean_unbox(v_usedLetOnly_2068_);
v_skipConstInApp_boxed_2079_ = lean_unbox(v_skipConstInApp_2069_);
v_skipInstances_boxed_2080_ = lean_unbox(v_skipInstances_2070_);
v_res_2081_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4(v___x_2058_, v_toApplicative_2059_, v_toBind_2060_, v___f_2061_, v_paramInfo_2062_, v_inst_2063_, v_inst_2064_, v_inst_2065_, v_pre_2066_, v_post_2067_, v_usedLetOnly_boxed_2078_, v_skipConstInApp_boxed_2079_, v_skipInstances_boxed_2080_, v_x_2071_, v_x_2072_, v_next_2073_, v_acc_2074_, v_h_2075_, v_G_2076_, v___y_2077_);
lean_dec(v___y_2077_);
lean_dec_ref(v_paramInfo_2062_);
lean_dec(v___x_2058_);
return v_res_2081_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3(lean_object* v___x_2082_, lean_object* v_toApplicative_2083_, lean_object* v_toBind_2084_, lean_object* v___f_2085_, lean_object* v_inst_2086_, lean_object* v_inst_2087_, lean_object* v_inst_2088_, lean_object* v_pre_2089_, lean_object* v_post_2090_, uint8_t v_usedLetOnly_2091_, uint8_t v_skipConstInApp_2092_, uint8_t v_skipInstances_2093_, lean_object* v_x_2094_, lean_object* v_x_2095_, lean_object* v_args_2096_, lean_object* v___y_2097_, lean_object* v___f_2098_, lean_object* v_a_2099_){
_start:
{
lean_object* v_paramInfo_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___f_2105_; lean_object* v___x_2885__overap_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; 
v_paramInfo_2100_ = lean_ctor_get(v_a_2099_, 0);
lean_inc_ref(v_paramInfo_2100_);
lean_dec_ref(v_a_2099_);
v___x_2101_ = lean_unsigned_to_nat(0u);
v___x_2102_ = lean_box(v_usedLetOnly_2091_);
v___x_2103_ = lean_box(v_skipConstInApp_2092_);
v___x_2104_ = lean_box(v_skipInstances_2093_);
lean_inc(v_toBind_2084_);
v___f_2105_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4___boxed), 20, 15);
lean_closure_set(v___f_2105_, 0, v___x_2082_);
lean_closure_set(v___f_2105_, 1, v_toApplicative_2083_);
lean_closure_set(v___f_2105_, 2, v_toBind_2084_);
lean_closure_set(v___f_2105_, 3, v___f_2085_);
lean_closure_set(v___f_2105_, 4, v_paramInfo_2100_);
lean_closure_set(v___f_2105_, 5, v_inst_2086_);
lean_closure_set(v___f_2105_, 6, v_inst_2087_);
lean_closure_set(v___f_2105_, 7, v_inst_2088_);
lean_closure_set(v___f_2105_, 8, v_pre_2089_);
lean_closure_set(v___f_2105_, 9, v_post_2090_);
lean_closure_set(v___f_2105_, 10, v___x_2102_);
lean_closure_set(v___f_2105_, 11, v___x_2103_);
lean_closure_set(v___f_2105_, 12, v___x_2104_);
lean_closure_set(v___f_2105_, 13, v_x_2094_);
lean_closure_set(v___f_2105_, 14, v_x_2095_);
v___x_2885__overap_2106_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2105_, v___x_2101_, v_args_2096_, lean_box(0));
lean_inc(v___y_2097_);
v___x_2107_ = lean_apply_1(v___x_2885__overap_2106_, v___y_2097_);
v___x_2108_ = lean_apply_4(v_toBind_2084_, lean_box(0), lean_box(0), v___x_2107_, v___f_2098_);
return v___x_2108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_2109_ = _args[0];
lean_object* v_toApplicative_2110_ = _args[1];
lean_object* v_toBind_2111_ = _args[2];
lean_object* v___f_2112_ = _args[3];
lean_object* v_inst_2113_ = _args[4];
lean_object* v_inst_2114_ = _args[5];
lean_object* v_inst_2115_ = _args[6];
lean_object* v_pre_2116_ = _args[7];
lean_object* v_post_2117_ = _args[8];
lean_object* v_usedLetOnly_2118_ = _args[9];
lean_object* v_skipConstInApp_2119_ = _args[10];
lean_object* v_skipInstances_2120_ = _args[11];
lean_object* v_x_2121_ = _args[12];
lean_object* v_x_2122_ = _args[13];
lean_object* v_args_2123_ = _args[14];
lean_object* v___y_2124_ = _args[15];
lean_object* v___f_2125_ = _args[16];
lean_object* v_a_2126_ = _args[17];
_start:
{
uint8_t v_usedLetOnly_boxed_2127_; uint8_t v_skipConstInApp_boxed_2128_; uint8_t v_skipInstances_boxed_2129_; lean_object* v_res_2130_; 
v_usedLetOnly_boxed_2127_ = lean_unbox(v_usedLetOnly_2118_);
v_skipConstInApp_boxed_2128_ = lean_unbox(v_skipConstInApp_2119_);
v_skipInstances_boxed_2129_ = lean_unbox(v_skipInstances_2120_);
v_res_2130_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3(v___x_2109_, v_toApplicative_2110_, v_toBind_2111_, v___f_2112_, v_inst_2113_, v_inst_2114_, v_inst_2115_, v_pre_2116_, v_post_2117_, v_usedLetOnly_boxed_2127_, v_skipConstInApp_boxed_2128_, v_skipInstances_boxed_2129_, v_x_2121_, v_x_2122_, v_args_2123_, v___y_2124_, v___f_2125_, v_a_2126_);
lean_dec(v___y_2124_);
return v_res_2130_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6(uint8_t v_skipInstances_2131_, lean_object* v_inst_2132_, lean_object* v_inst_2133_, lean_object* v_inst_2134_, lean_object* v_pre_2135_, lean_object* v_post_2136_, uint8_t v_usedLetOnly_2137_, uint8_t v_skipConstInApp_2138_, lean_object* v_x_2139_, lean_object* v_x_2140_, lean_object* v_args_2141_, lean_object* v___x_2142_, lean_object* v_toBind_2143_, lean_object* v_toApplicative_2144_, lean_object* v___f_2145_, lean_object* v_f_2146_, lean_object* v___y_2147_){
_start:
{
if (v_skipInstances_2131_ == 0)
{
lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___x_2150_; lean_object* v___f_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; size_t v_sz_2156_; size_t v___x_2157_; lean_object* v___x_2898__overap_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; 
lean_dec(v___f_2145_);
lean_dec_ref(v_toApplicative_2144_);
v___x_2148_ = lean_box(v_usedLetOnly_2137_);
v___x_2149_ = lean_box(v_skipConstInApp_2138_);
v___x_2150_ = lean_box(v_skipInstances_2131_);
lean_inc_n(v___y_2147_, 2);
lean_inc(v_x_2140_);
lean_inc(v_post_2136_);
lean_inc(v_pre_2135_);
lean_inc_ref(v_inst_2134_);
lean_inc(v_inst_2133_);
lean_inc_ref(v_inst_2132_);
v___f_2151_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5___boxed), 13, 12);
lean_closure_set(v___f_2151_, 0, v_f_2146_);
lean_closure_set(v___f_2151_, 1, v_inst_2132_);
lean_closure_set(v___f_2151_, 2, v_inst_2133_);
lean_closure_set(v___f_2151_, 3, v_inst_2134_);
lean_closure_set(v___f_2151_, 4, v_pre_2135_);
lean_closure_set(v___f_2151_, 5, v_post_2136_);
lean_closure_set(v___f_2151_, 6, v___x_2148_);
lean_closure_set(v___f_2151_, 7, v___x_2149_);
lean_closure_set(v___f_2151_, 8, v___x_2150_);
lean_closure_set(v___f_2151_, 9, v_x_2139_);
lean_closure_set(v___f_2151_, 10, v_x_2140_);
lean_closure_set(v___f_2151_, 11, v___y_2147_);
v___x_2152_ = lean_box(v_usedLetOnly_2137_);
v___x_2153_ = lean_box(v_skipConstInApp_2138_);
v___x_2154_ = lean_box(v_skipInstances_2131_);
v___x_2155_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___boxed), 12, 10);
lean_closure_set(v___x_2155_, 0, v_inst_2132_);
lean_closure_set(v___x_2155_, 1, v_inst_2133_);
lean_closure_set(v___x_2155_, 2, v_inst_2134_);
lean_closure_set(v___x_2155_, 3, v_pre_2135_);
lean_closure_set(v___x_2155_, 4, v_post_2136_);
lean_closure_set(v___x_2155_, 5, v___x_2152_);
lean_closure_set(v___x_2155_, 6, v___x_2153_);
lean_closure_set(v___x_2155_, 7, v___x_2154_);
lean_closure_set(v___x_2155_, 8, v_x_2139_);
lean_closure_set(v___x_2155_, 9, v_x_2140_);
v_sz_2156_ = lean_array_size(v_args_2141_);
v___x_2157_ = ((size_t)0ULL);
v___x_2898__overap_2158_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2142_, v___x_2155_, v_sz_2156_, v___x_2157_, v_args_2141_);
v___x_2159_ = lean_apply_1(v___x_2898__overap_2158_, v___y_2147_);
v___x_2160_ = lean_apply_4(v_toBind_2143_, lean_box(0), lean_box(0), v___x_2159_, v___f_2151_);
return v___x_2160_;
}
else
{
lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___f_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___f_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; 
lean_dec_ref(v___x_2142_);
v___x_2161_ = lean_box(v_usedLetOnly_2137_);
v___x_2162_ = lean_box(v_skipConstInApp_2138_);
v___x_2163_ = lean_box(v_skipInstances_2131_);
lean_inc_n(v___y_2147_, 2);
lean_inc(v_x_2140_);
lean_inc(v_post_2136_);
lean_inc(v_pre_2135_);
lean_inc_ref(v_inst_2134_);
lean_inc_n(v_inst_2133_, 2);
lean_inc_ref(v_inst_2132_);
lean_inc_ref(v_f_2146_);
v___f_2164_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5___boxed), 13, 12);
lean_closure_set(v___f_2164_, 0, v_f_2146_);
lean_closure_set(v___f_2164_, 1, v_inst_2132_);
lean_closure_set(v___f_2164_, 2, v_inst_2133_);
lean_closure_set(v___f_2164_, 3, v_inst_2134_);
lean_closure_set(v___f_2164_, 4, v_pre_2135_);
lean_closure_set(v___f_2164_, 5, v_post_2136_);
lean_closure_set(v___f_2164_, 6, v___x_2161_);
lean_closure_set(v___f_2164_, 7, v___x_2162_);
lean_closure_set(v___f_2164_, 8, v___x_2163_);
lean_closure_set(v___f_2164_, 9, v_x_2139_);
lean_closure_set(v___f_2164_, 10, v_x_2140_);
lean_closure_set(v___f_2164_, 11, v___y_2147_);
v___x_2165_ = lean_array_get_size(v_args_2141_);
v___x_2166_ = lean_box(v_usedLetOnly_2137_);
v___x_2167_ = lean_box(v_skipConstInApp_2138_);
v___x_2168_ = lean_box(v_skipInstances_2131_);
lean_inc(v_toBind_2143_);
v___f_2169_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_2169_, 0, v___x_2165_);
lean_closure_set(v___f_2169_, 1, v_toApplicative_2144_);
lean_closure_set(v___f_2169_, 2, v_toBind_2143_);
lean_closure_set(v___f_2169_, 3, v___f_2145_);
lean_closure_set(v___f_2169_, 4, v_inst_2132_);
lean_closure_set(v___f_2169_, 5, v_inst_2133_);
lean_closure_set(v___f_2169_, 6, v_inst_2134_);
lean_closure_set(v___f_2169_, 7, v_pre_2135_);
lean_closure_set(v___f_2169_, 8, v_post_2136_);
lean_closure_set(v___f_2169_, 9, v___x_2166_);
lean_closure_set(v___f_2169_, 10, v___x_2167_);
lean_closure_set(v___f_2169_, 11, v___x_2168_);
lean_closure_set(v___f_2169_, 12, v_x_2139_);
lean_closure_set(v___f_2169_, 13, v_x_2140_);
lean_closure_set(v___f_2169_, 14, v_args_2141_);
lean_closure_set(v___f_2169_, 15, v___y_2147_);
lean_closure_set(v___f_2169_, 16, v___f_2164_);
v___x_2170_ = lean_alloc_closure((void*)(l_Lean_Meta_getFunInfoNArgs___boxed), 7, 2);
lean_closure_set(v___x_2170_, 0, v_f_2146_);
lean_closure_set(v___x_2170_, 1, v___x_2165_);
v___x_2171_ = lean_apply_2(v_inst_2133_, lean_box(0), v___x_2170_);
v___x_2172_ = lean_apply_4(v_toBind_2143_, lean_box(0), lean_box(0), v___x_2171_, v___f_2169_);
return v___x_2172_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_skipInstances_2173_ = _args[0];
lean_object* v_inst_2174_ = _args[1];
lean_object* v_inst_2175_ = _args[2];
lean_object* v_inst_2176_ = _args[3];
lean_object* v_pre_2177_ = _args[4];
lean_object* v_post_2178_ = _args[5];
lean_object* v_usedLetOnly_2179_ = _args[6];
lean_object* v_skipConstInApp_2180_ = _args[7];
lean_object* v_x_2181_ = _args[8];
lean_object* v_x_2182_ = _args[9];
lean_object* v_args_2183_ = _args[10];
lean_object* v___x_2184_ = _args[11];
lean_object* v_toBind_2185_ = _args[12];
lean_object* v_toApplicative_2186_ = _args[13];
lean_object* v___f_2187_ = _args[14];
lean_object* v_f_2188_ = _args[15];
lean_object* v___y_2189_ = _args[16];
_start:
{
uint8_t v_skipInstances_boxed_2190_; uint8_t v_usedLetOnly_boxed_2191_; uint8_t v_skipConstInApp_boxed_2192_; lean_object* v_res_2193_; 
v_skipInstances_boxed_2190_ = lean_unbox(v_skipInstances_2173_);
v_usedLetOnly_boxed_2191_ = lean_unbox(v_usedLetOnly_2179_);
v_skipConstInApp_boxed_2192_ = lean_unbox(v_skipConstInApp_2180_);
v_res_2193_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6(v_skipInstances_boxed_2190_, v_inst_2174_, v_inst_2175_, v_inst_2176_, v_pre_2177_, v_post_2178_, v_usedLetOnly_boxed_2191_, v_skipConstInApp_boxed_2192_, v_x_2181_, v_x_2182_, v_args_2183_, v___x_2184_, v_toBind_2185_, v_toApplicative_2186_, v___f_2187_, v_f_2188_, v___y_2189_);
lean_dec(v___y_2189_);
return v_res_2193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0(lean_object* v_fvars_2194_, lean_object* v_inst_2195_, lean_object* v_inst_2196_, lean_object* v_inst_2197_, lean_object* v_pre_2198_, lean_object* v_post_2199_, uint8_t v_usedLetOnly_2200_, uint8_t v_skipConstInApp_2201_, uint8_t v_skipInstances_2202_, lean_object* v_x_2203_, lean_object* v_x_2204_, lean_object* v_body_2205_, lean_object* v_x_2206_, lean_object* v___y_2207_){
_start:
{
lean_object* v___x_2208_; lean_object* v___x_2209_; 
v___x_2208_ = lean_array_push(v_fvars_2194_, v_x_2206_);
v___x_2209_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_2195_, v_inst_2196_, v_inst_2197_, v_pre_2198_, v_post_2199_, v_usedLetOnly_2200_, v_skipConstInApp_2201_, v_skipInstances_2202_, v_x_2203_, v_x_2204_, v___x_2208_, v_body_2205_, v___y_2207_);
return v___x_2209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0___boxed(lean_object* v_fvars_2210_, lean_object* v_inst_2211_, lean_object* v_inst_2212_, lean_object* v_inst_2213_, lean_object* v_pre_2214_, lean_object* v_post_2215_, lean_object* v_usedLetOnly_2216_, lean_object* v_skipConstInApp_2217_, lean_object* v_skipInstances_2218_, lean_object* v_x_2219_, lean_object* v_x_2220_, lean_object* v_body_2221_, lean_object* v_x_2222_, lean_object* v___y_2223_){
_start:
{
uint8_t v_usedLetOnly_boxed_2224_; uint8_t v_skipConstInApp_boxed_2225_; uint8_t v_skipInstances_boxed_2226_; lean_object* v_res_2227_; 
v_usedLetOnly_boxed_2224_ = lean_unbox(v_usedLetOnly_2216_);
v_skipConstInApp_boxed_2225_ = lean_unbox(v_skipConstInApp_2217_);
v_skipInstances_boxed_2226_ = lean_unbox(v_skipInstances_2218_);
v_res_2227_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0(v_fvars_2210_, v_inst_2211_, v_inst_2212_, v_inst_2213_, v_pre_2214_, v_post_2215_, v_usedLetOnly_boxed_2224_, v_skipConstInApp_boxed_2225_, v_skipInstances_boxed_2226_, v_x_2219_, v_x_2220_, v_body_2221_, v_x_2222_, v___y_2223_);
lean_dec(v___y_2223_);
return v_res_2227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed(lean_object* v_inst_2228_, lean_object* v_inst_2229_, lean_object* v_inst_2230_, lean_object* v_pre_2231_, lean_object* v_post_2232_, lean_object* v_usedLetOnly_2233_, lean_object* v_skipConstInApp_2234_, lean_object* v_skipInstances_2235_, lean_object* v_x_2236_, lean_object* v_x_2237_, lean_object* v_a_2238_, lean_object* v_a_2239_){
_start:
{
uint8_t v_usedLetOnly_boxed_2240_; uint8_t v_skipConstInApp_boxed_2241_; uint8_t v_skipInstances_boxed_2242_; lean_object* v_res_2243_; 
v_usedLetOnly_boxed_2240_ = lean_unbox(v_usedLetOnly_2233_);
v_skipConstInApp_boxed_2241_ = lean_unbox(v_skipConstInApp_2234_);
v_skipInstances_boxed_2242_ = lean_unbox(v_skipInstances_2235_);
v_res_2243_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3(v_inst_2228_, v_inst_2229_, v_inst_2230_, v_pre_2231_, v_post_2232_, v_usedLetOnly_boxed_2240_, v_skipConstInApp_boxed_2241_, v_skipInstances_boxed_2242_, v_x_2236_, v_x_2237_, v_a_2238_, v_a_2239_);
lean_dec(v_a_2238_);
return v_res_2243_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(lean_object* v_inst_2244_, lean_object* v_inst_2245_, lean_object* v_inst_2246_, lean_object* v_pre_2247_, lean_object* v_post_2248_, uint8_t v_usedLetOnly_2249_, uint8_t v_skipConstInApp_2250_, uint8_t v_skipInstances_2251_, lean_object* v_x_2252_, lean_object* v_x_2253_, lean_object* v_fvars_2254_, lean_object* v_e_2255_, lean_object* v_a_2256_){
_start:
{
lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___f_2261_; lean_object* v___f_2262_; lean_object* v___x_2263_; 
v___x_2257_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2258_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref(v_inst_2244_);
v___x_2259_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2252_, v___x_2257_, v___x_2258_, v_inst_2244_);
v___x_2260_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2252_, v___x_2257_, v___x_2258_);
lean_inc_ref_n(v_inst_2246_, 2);
lean_inc_ref(v___x_2260_);
v___f_2261_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2261_, 0, v___x_2260_);
lean_closure_set(v___f_2261_, 1, v_inst_2246_);
v___f_2262_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2262_, 0, v___x_2260_);
lean_closure_set(v___f_2262_, 1, v_inst_2246_);
v___x_2263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2263_, 0, v___f_2261_);
lean_ctor_set(v___x_2263_, 1, v___f_2262_);
if (lean_ptr_tag(v_e_2255_) == 7)
{
lean_object* v_binderName_2264_; lean_object* v_binderType_2265_; lean_object* v_body_2266_; uint8_t v_binderInfo_2267_; lean_object* v_toBind_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___f_2272_; lean_object* v___x_2273_; lean_object* v___f_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; 
v_binderName_2264_ = lean_ctor_get(v_e_2255_, 0);
lean_inc(v_binderName_2264_);
v_binderType_2265_ = lean_ctor_get(v_e_2255_, 1);
lean_inc_ref(v_binderType_2265_);
v_body_2266_ = lean_ctor_get(v_e_2255_, 2);
lean_inc_ref(v_body_2266_);
v_binderInfo_2267_ = lean_ctor_get_uint8(v_e_2255_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2255_, 3);
v_toBind_2268_ = lean_ctor_get(v_inst_2244_, 1);
lean_inc(v_toBind_2268_);
v___x_2269_ = lean_box(v_usedLetOnly_2249_);
v___x_2270_ = lean_box(v_skipConstInApp_2250_);
v___x_2271_ = lean_box(v_skipInstances_2251_);
lean_inc(v_x_2253_);
lean_inc(v_post_2248_);
lean_inc(v_pre_2247_);
lean_inc_ref(v_inst_2246_);
lean_inc(v_inst_2245_);
lean_inc_ref(v_inst_2244_);
lean_inc_ref(v_fvars_2254_);
v___f_2272_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0___boxed), 14, 12);
lean_closure_set(v___f_2272_, 0, v_fvars_2254_);
lean_closure_set(v___f_2272_, 1, v_inst_2244_);
lean_closure_set(v___f_2272_, 2, v_inst_2245_);
lean_closure_set(v___f_2272_, 3, v_inst_2246_);
lean_closure_set(v___f_2272_, 4, v_pre_2247_);
lean_closure_set(v___f_2272_, 5, v_post_2248_);
lean_closure_set(v___f_2272_, 6, v___x_2269_);
lean_closure_set(v___f_2272_, 7, v___x_2270_);
lean_closure_set(v___f_2272_, 8, v___x_2271_);
lean_closure_set(v___f_2272_, 9, v_x_2252_);
lean_closure_set(v___f_2272_, 10, v_x_2253_);
lean_closure_set(v___f_2272_, 11, v_body_2266_);
v___x_2273_ = lean_box(v_binderInfo_2267_);
lean_inc(v_a_2256_);
v___f_2274_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_2274_, 0, v___x_2263_);
lean_closure_set(v___f_2274_, 1, v___x_2259_);
lean_closure_set(v___f_2274_, 2, v_binderName_2264_);
lean_closure_set(v___f_2274_, 3, v___x_2273_);
lean_closure_set(v___f_2274_, 4, v___f_2272_);
lean_closure_set(v___f_2274_, 5, v_a_2256_);
v___x_2275_ = lean_expr_instantiate_rev(v_binderType_2265_, v_fvars_2254_);
lean_dec_ref(v_fvars_2254_);
lean_dec_ref(v_binderType_2265_);
v___x_2276_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2244_, v_inst_2245_, v_inst_2246_, v_pre_2247_, v_post_2248_, v_usedLetOnly_2249_, v_skipConstInApp_2250_, v_skipInstances_2251_, v_x_2252_, v_x_2253_, v___x_2275_, v_a_2256_);
v___x_2277_ = lean_apply_4(v_toBind_2268_, lean_box(0), lean_box(0), v___x_2276_, v___f_2274_);
return v___x_2277_;
}
else
{
lean_object* v_toBind_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___f_2282_; lean_object* v___x_2283_; lean_object* v___f_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2287_; 
lean_dec_ref_known(v___x_2263_, 2);
lean_dec_ref(v___x_2259_);
v_toBind_2278_ = lean_ctor_get(v_inst_2244_, 1);
lean_inc_n(v_toBind_2278_, 2);
v___x_2279_ = lean_box(v_usedLetOnly_2249_);
v___x_2280_ = lean_box(v_skipConstInApp_2250_);
v___x_2281_ = lean_box(v_skipInstances_2251_);
lean_inc(v_a_2256_);
lean_inc(v_x_2253_);
lean_inc(v_post_2248_);
lean_inc(v_pre_2247_);
lean_inc_ref(v_inst_2246_);
lean_inc_n(v_inst_2245_, 2);
lean_inc_ref(v_inst_2244_);
v___f_2282_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed), 12, 11);
lean_closure_set(v___f_2282_, 0, v_inst_2244_);
lean_closure_set(v___f_2282_, 1, v_inst_2245_);
lean_closure_set(v___f_2282_, 2, v_inst_2246_);
lean_closure_set(v___f_2282_, 3, v_pre_2247_);
lean_closure_set(v___f_2282_, 4, v_post_2248_);
lean_closure_set(v___f_2282_, 5, v___x_2279_);
lean_closure_set(v___f_2282_, 6, v___x_2280_);
lean_closure_set(v___f_2282_, 7, v___x_2281_);
lean_closure_set(v___f_2282_, 8, v_x_2252_);
lean_closure_set(v___f_2282_, 9, v_x_2253_);
lean_closure_set(v___f_2282_, 10, v_a_2256_);
v___x_2283_ = lean_box(v_usedLetOnly_2249_);
lean_inc_ref(v_fvars_2254_);
v___f_2284_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_2284_, 0, v_fvars_2254_);
lean_closure_set(v___f_2284_, 1, v___x_2283_);
lean_closure_set(v___f_2284_, 2, v_inst_2245_);
lean_closure_set(v___f_2284_, 3, v_toBind_2278_);
lean_closure_set(v___f_2284_, 4, v___f_2282_);
v___x_2285_ = lean_expr_instantiate_rev(v_e_2255_, v_fvars_2254_);
lean_dec_ref(v_fvars_2254_);
lean_dec_ref(v_e_2255_);
v___x_2286_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2244_, v_inst_2245_, v_inst_2246_, v_pre_2247_, v_post_2248_, v_usedLetOnly_2249_, v_skipConstInApp_2250_, v_skipInstances_2251_, v_x_2252_, v_x_2253_, v___x_2285_, v_a_2256_);
v___x_2287_ = lean_apply_4(v_toBind_2278_, lean_box(0), lean_box(0), v___x_2286_, v___f_2284_);
return v___x_2287_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0(lean_object* v_fvars_2288_, lean_object* v_inst_2289_, lean_object* v_inst_2290_, lean_object* v_inst_2291_, lean_object* v_pre_2292_, lean_object* v_post_2293_, uint8_t v_usedLetOnly_2294_, uint8_t v_skipConstInApp_2295_, uint8_t v_skipInstances_2296_, lean_object* v_x_2297_, lean_object* v_x_2298_, lean_object* v_body_2299_, lean_object* v_x_2300_, lean_object* v___y_2301_){
_start:
{
lean_object* v___x_2302_; lean_object* v___x_2303_; 
v___x_2302_ = lean_array_push(v_fvars_2288_, v_x_2300_);
v___x_2303_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2289_, v_inst_2290_, v_inst_2291_, v_pre_2292_, v_post_2293_, v_usedLetOnly_2294_, v_skipConstInApp_2295_, v_skipInstances_2296_, v_x_2297_, v_x_2298_, v___x_2302_, v_body_2299_, v___y_2301_);
return v___x_2303_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0___boxed(lean_object* v_fvars_2304_, lean_object* v_inst_2305_, lean_object* v_inst_2306_, lean_object* v_inst_2307_, lean_object* v_pre_2308_, lean_object* v_post_2309_, lean_object* v_usedLetOnly_2310_, lean_object* v_skipConstInApp_2311_, lean_object* v_skipInstances_2312_, lean_object* v_x_2313_, lean_object* v_x_2314_, lean_object* v_body_2315_, lean_object* v_x_2316_, lean_object* v___y_2317_){
_start:
{
uint8_t v_usedLetOnly_boxed_2318_; uint8_t v_skipConstInApp_boxed_2319_; uint8_t v_skipInstances_boxed_2320_; lean_object* v_res_2321_; 
v_usedLetOnly_boxed_2318_ = lean_unbox(v_usedLetOnly_2310_);
v_skipConstInApp_boxed_2319_ = lean_unbox(v_skipConstInApp_2311_);
v_skipInstances_boxed_2320_ = lean_unbox(v_skipInstances_2312_);
v_res_2321_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0(v_fvars_2304_, v_inst_2305_, v_inst_2306_, v_inst_2307_, v_pre_2308_, v_post_2309_, v_usedLetOnly_boxed_2318_, v_skipConstInApp_boxed_2319_, v_skipInstances_boxed_2320_, v_x_2313_, v_x_2314_, v_body_2315_, v_x_2316_, v___y_2317_);
lean_dec(v___y_2317_);
return v_res_2321_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(lean_object* v_inst_2322_, lean_object* v_inst_2323_, lean_object* v_inst_2324_, lean_object* v_pre_2325_, lean_object* v_post_2326_, uint8_t v_usedLetOnly_2327_, uint8_t v_skipConstInApp_2328_, uint8_t v_skipInstances_2329_, lean_object* v_x_2330_, lean_object* v_x_2331_, lean_object* v_fvars_2332_, lean_object* v_e_2333_, lean_object* v_a_2334_){
_start:
{
lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___f_2339_; lean_object* v___f_2340_; lean_object* v___x_2341_; 
v___x_2335_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2336_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref(v_inst_2322_);
v___x_2337_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2330_, v___x_2335_, v___x_2336_, v_inst_2322_);
v___x_2338_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2330_, v___x_2335_, v___x_2336_);
lean_inc_ref_n(v_inst_2324_, 2);
lean_inc_ref(v___x_2338_);
v___f_2339_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2339_, 0, v___x_2338_);
lean_closure_set(v___f_2339_, 1, v_inst_2324_);
v___f_2340_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2340_, 0, v___x_2338_);
lean_closure_set(v___f_2340_, 1, v_inst_2324_);
v___x_2341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2341_, 0, v___f_2339_);
lean_ctor_set(v___x_2341_, 1, v___f_2340_);
if (lean_ptr_tag(v_e_2333_) == 6)
{
lean_object* v_binderName_2342_; lean_object* v_binderType_2343_; lean_object* v_body_2344_; uint8_t v_binderInfo_2345_; lean_object* v_toBind_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___x_2349_; lean_object* v___f_2350_; lean_object* v___x_2351_; lean_object* v___f_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; 
v_binderName_2342_ = lean_ctor_get(v_e_2333_, 0);
lean_inc(v_binderName_2342_);
v_binderType_2343_ = lean_ctor_get(v_e_2333_, 1);
lean_inc_ref(v_binderType_2343_);
v_body_2344_ = lean_ctor_get(v_e_2333_, 2);
lean_inc_ref(v_body_2344_);
v_binderInfo_2345_ = lean_ctor_get_uint8(v_e_2333_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2333_, 3);
v_toBind_2346_ = lean_ctor_get(v_inst_2322_, 1);
lean_inc(v_toBind_2346_);
v___x_2347_ = lean_box(v_usedLetOnly_2327_);
v___x_2348_ = lean_box(v_skipConstInApp_2328_);
v___x_2349_ = lean_box(v_skipInstances_2329_);
lean_inc(v_x_2331_);
lean_inc(v_post_2326_);
lean_inc(v_pre_2325_);
lean_inc_ref(v_inst_2324_);
lean_inc(v_inst_2323_);
lean_inc_ref(v_inst_2322_);
lean_inc_ref(v_fvars_2332_);
v___f_2350_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0___boxed), 14, 12);
lean_closure_set(v___f_2350_, 0, v_fvars_2332_);
lean_closure_set(v___f_2350_, 1, v_inst_2322_);
lean_closure_set(v___f_2350_, 2, v_inst_2323_);
lean_closure_set(v___f_2350_, 3, v_inst_2324_);
lean_closure_set(v___f_2350_, 4, v_pre_2325_);
lean_closure_set(v___f_2350_, 5, v_post_2326_);
lean_closure_set(v___f_2350_, 6, v___x_2347_);
lean_closure_set(v___f_2350_, 7, v___x_2348_);
lean_closure_set(v___f_2350_, 8, v___x_2349_);
lean_closure_set(v___f_2350_, 9, v_x_2330_);
lean_closure_set(v___f_2350_, 10, v_x_2331_);
lean_closure_set(v___f_2350_, 11, v_body_2344_);
v___x_2351_ = lean_box(v_binderInfo_2345_);
lean_inc(v_a_2334_);
v___f_2352_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_2352_, 0, v___x_2341_);
lean_closure_set(v___f_2352_, 1, v___x_2337_);
lean_closure_set(v___f_2352_, 2, v_binderName_2342_);
lean_closure_set(v___f_2352_, 3, v___x_2351_);
lean_closure_set(v___f_2352_, 4, v___f_2350_);
lean_closure_set(v___f_2352_, 5, v_a_2334_);
v___x_2353_ = lean_expr_instantiate_rev(v_binderType_2343_, v_fvars_2332_);
lean_dec_ref(v_fvars_2332_);
lean_dec_ref(v_binderType_2343_);
v___x_2354_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2322_, v_inst_2323_, v_inst_2324_, v_pre_2325_, v_post_2326_, v_usedLetOnly_2327_, v_skipConstInApp_2328_, v_skipInstances_2329_, v_x_2330_, v_x_2331_, v___x_2353_, v_a_2334_);
v___x_2355_ = lean_apply_4(v_toBind_2346_, lean_box(0), lean_box(0), v___x_2354_, v___f_2352_);
return v___x_2355_;
}
else
{
lean_object* v_toBind_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___f_2360_; lean_object* v___x_2361_; lean_object* v___f_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; 
lean_dec_ref_known(v___x_2341_, 2);
lean_dec_ref(v___x_2337_);
v_toBind_2356_ = lean_ctor_get(v_inst_2322_, 1);
lean_inc_n(v_toBind_2356_, 2);
v___x_2357_ = lean_box(v_usedLetOnly_2327_);
v___x_2358_ = lean_box(v_skipConstInApp_2328_);
v___x_2359_ = lean_box(v_skipInstances_2329_);
lean_inc(v_a_2334_);
lean_inc(v_x_2331_);
lean_inc(v_post_2326_);
lean_inc(v_pre_2325_);
lean_inc_ref(v_inst_2324_);
lean_inc_n(v_inst_2323_, 2);
lean_inc_ref(v_inst_2322_);
v___f_2360_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed), 12, 11);
lean_closure_set(v___f_2360_, 0, v_inst_2322_);
lean_closure_set(v___f_2360_, 1, v_inst_2323_);
lean_closure_set(v___f_2360_, 2, v_inst_2324_);
lean_closure_set(v___f_2360_, 3, v_pre_2325_);
lean_closure_set(v___f_2360_, 4, v_post_2326_);
lean_closure_set(v___f_2360_, 5, v___x_2357_);
lean_closure_set(v___f_2360_, 6, v___x_2358_);
lean_closure_set(v___f_2360_, 7, v___x_2359_);
lean_closure_set(v___f_2360_, 8, v_x_2330_);
lean_closure_set(v___f_2360_, 9, v_x_2331_);
lean_closure_set(v___f_2360_, 10, v_a_2334_);
v___x_2361_ = lean_box(v_usedLetOnly_2327_);
lean_inc_ref(v_fvars_2332_);
v___f_2362_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_2362_, 0, v_fvars_2332_);
lean_closure_set(v___f_2362_, 1, v___x_2361_);
lean_closure_set(v___f_2362_, 2, v_inst_2323_);
lean_closure_set(v___f_2362_, 3, v_toBind_2356_);
lean_closure_set(v___f_2362_, 4, v___f_2360_);
v___x_2363_ = lean_expr_instantiate_rev(v_e_2333_, v_fvars_2332_);
lean_dec_ref(v_fvars_2332_);
lean_dec_ref(v_e_2333_);
v___x_2364_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2322_, v_inst_2323_, v_inst_2324_, v_pre_2325_, v_post_2326_, v_usedLetOnly_2327_, v_skipConstInApp_2328_, v_skipInstances_2329_, v_x_2330_, v_x_2331_, v___x_2363_, v_a_2334_);
v___x_2365_ = lean_apply_4(v_toBind_2356_, lean_box(0), lean_box(0), v___x_2364_, v___f_2362_);
return v___x_2365_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0(lean_object* v_fvars_2366_, lean_object* v_inst_2367_, lean_object* v_inst_2368_, lean_object* v_inst_2369_, lean_object* v_pre_2370_, lean_object* v_post_2371_, uint8_t v_usedLetOnly_2372_, uint8_t v_skipConstInApp_2373_, uint8_t v_skipInstances_2374_, lean_object* v_x_2375_, lean_object* v_x_2376_, lean_object* v_body_2377_, lean_object* v_x_2378_, lean_object* v___y_2379_){
_start:
{
lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2380_ = lean_array_push(v_fvars_2366_, v_x_2378_);
v___x_2381_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2367_, v_inst_2368_, v_inst_2369_, v_pre_2370_, v_post_2371_, v_usedLetOnly_2372_, v_skipConstInApp_2373_, v_skipInstances_2374_, v_x_2375_, v_x_2376_, v___x_2380_, v_body_2377_, v___y_2379_);
return v___x_2381_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0___boxed(lean_object* v_fvars_2382_, lean_object* v_inst_2383_, lean_object* v_inst_2384_, lean_object* v_inst_2385_, lean_object* v_pre_2386_, lean_object* v_post_2387_, lean_object* v_usedLetOnly_2388_, lean_object* v_skipConstInApp_2389_, lean_object* v_skipInstances_2390_, lean_object* v_x_2391_, lean_object* v_x_2392_, lean_object* v_body_2393_, lean_object* v_x_2394_, lean_object* v___y_2395_){
_start:
{
uint8_t v_usedLetOnly_boxed_2396_; uint8_t v_skipConstInApp_boxed_2397_; uint8_t v_skipInstances_boxed_2398_; lean_object* v_res_2399_; 
v_usedLetOnly_boxed_2396_ = lean_unbox(v_usedLetOnly_2388_);
v_skipConstInApp_boxed_2397_ = lean_unbox(v_skipConstInApp_2389_);
v_skipInstances_boxed_2398_ = lean_unbox(v_skipInstances_2390_);
v_res_2399_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0(v_fvars_2382_, v_inst_2383_, v_inst_2384_, v_inst_2385_, v_pre_2386_, v_post_2387_, v_usedLetOnly_boxed_2396_, v_skipConstInApp_boxed_2397_, v_skipInstances_boxed_2398_, v_x_2391_, v_x_2392_, v_body_2393_, v_x_2394_, v___y_2395_);
lean_dec(v___y_2395_);
return v_res_2399_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2(lean_object* v___x_2400_, lean_object* v___x_2401_, lean_object* v_declName_2402_, lean_object* v___f_2403_, uint8_t v_nondep_2404_, lean_object* v_a_2405_, lean_object* v_value_2406_, lean_object* v_fvars_2407_, lean_object* v_inst_2408_, lean_object* v_inst_2409_, lean_object* v_inst_2410_, lean_object* v_pre_2411_, lean_object* v_post_2412_, uint8_t v_usedLetOnly_2413_, uint8_t v_skipConstInApp_2414_, uint8_t v_skipInstances_2415_, lean_object* v_x_2416_, lean_object* v_x_2417_, lean_object* v_toBind_2418_, lean_object* v_a_2419_){
_start:
{
lean_object* v___x_2420_; lean_object* v___f_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; lean_object* v___x_2424_; 
v___x_2420_ = lean_box(v_nondep_2404_);
lean_inc(v_a_2405_);
v___f_2421_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_2421_, 0, v___x_2400_);
lean_closure_set(v___f_2421_, 1, v___x_2401_);
lean_closure_set(v___f_2421_, 2, v_declName_2402_);
lean_closure_set(v___f_2421_, 3, v_a_2419_);
lean_closure_set(v___f_2421_, 4, v___f_2403_);
lean_closure_set(v___f_2421_, 5, v___x_2420_);
lean_closure_set(v___f_2421_, 6, v_a_2405_);
v___x_2422_ = lean_expr_instantiate_rev(v_value_2406_, v_fvars_2407_);
v___x_2423_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2408_, v_inst_2409_, v_inst_2410_, v_pre_2411_, v_post_2412_, v_usedLetOnly_2413_, v_skipConstInApp_2414_, v_skipInstances_2415_, v_x_2416_, v_x_2417_, v___x_2422_, v_a_2405_);
v___x_2424_ = lean_apply_4(v_toBind_2418_, lean_box(0), lean_box(0), v___x_2423_, v___f_2421_);
return v___x_2424_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_2425_ = _args[0];
lean_object* v___x_2426_ = _args[1];
lean_object* v_declName_2427_ = _args[2];
lean_object* v___f_2428_ = _args[3];
lean_object* v_nondep_2429_ = _args[4];
lean_object* v_a_2430_ = _args[5];
lean_object* v_value_2431_ = _args[6];
lean_object* v_fvars_2432_ = _args[7];
lean_object* v_inst_2433_ = _args[8];
lean_object* v_inst_2434_ = _args[9];
lean_object* v_inst_2435_ = _args[10];
lean_object* v_pre_2436_ = _args[11];
lean_object* v_post_2437_ = _args[12];
lean_object* v_usedLetOnly_2438_ = _args[13];
lean_object* v_skipConstInApp_2439_ = _args[14];
lean_object* v_skipInstances_2440_ = _args[15];
lean_object* v_x_2441_ = _args[16];
lean_object* v_x_2442_ = _args[17];
lean_object* v_toBind_2443_ = _args[18];
lean_object* v_a_2444_ = _args[19];
_start:
{
uint8_t v_nondep_3458__boxed_2445_; uint8_t v_usedLetOnly_boxed_2446_; uint8_t v_skipConstInApp_boxed_2447_; uint8_t v_skipInstances_boxed_2448_; lean_object* v_res_2449_; 
v_nondep_3458__boxed_2445_ = lean_unbox(v_nondep_2429_);
v_usedLetOnly_boxed_2446_ = lean_unbox(v_usedLetOnly_2438_);
v_skipConstInApp_boxed_2447_ = lean_unbox(v_skipConstInApp_2439_);
v_skipInstances_boxed_2448_ = lean_unbox(v_skipInstances_2440_);
v_res_2449_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2(v___x_2425_, v___x_2426_, v_declName_2427_, v___f_2428_, v_nondep_3458__boxed_2445_, v_a_2430_, v_value_2431_, v_fvars_2432_, v_inst_2433_, v_inst_2434_, v_inst_2435_, v_pre_2436_, v_post_2437_, v_usedLetOnly_boxed_2446_, v_skipConstInApp_boxed_2447_, v_skipInstances_boxed_2448_, v_x_2441_, v_x_2442_, v_toBind_2443_, v_a_2444_);
lean_dec_ref(v_fvars_2432_);
lean_dec_ref(v_value_2431_);
lean_dec(v_a_2430_);
return v_res_2449_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(lean_object* v_inst_2450_, lean_object* v_inst_2451_, lean_object* v_inst_2452_, lean_object* v_pre_2453_, lean_object* v_post_2454_, uint8_t v_usedLetOnly_2455_, uint8_t v_skipConstInApp_2456_, uint8_t v_skipInstances_2457_, lean_object* v_x_2458_, lean_object* v_x_2459_, lean_object* v_fvars_2460_, lean_object* v_e_2461_, lean_object* v_a_2462_){
_start:
{
lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___x_2466_; lean_object* v___f_2467_; lean_object* v___f_2468_; lean_object* v___x_2469_; 
v___x_2463_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2464_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref(v_inst_2450_);
v___x_2465_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2458_, v___x_2463_, v___x_2464_, v_inst_2450_);
v___x_2466_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2458_, v___x_2463_, v___x_2464_);
lean_inc_ref_n(v_inst_2452_, 2);
lean_inc_ref(v___x_2466_);
v___f_2467_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2467_, 0, v___x_2466_);
lean_closure_set(v___f_2467_, 1, v_inst_2452_);
v___f_2468_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2468_, 0, v___x_2466_);
lean_closure_set(v___f_2468_, 1, v_inst_2452_);
v___x_2469_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2469_, 0, v___f_2467_);
lean_ctor_set(v___x_2469_, 1, v___f_2468_);
if (lean_ptr_tag(v_e_2461_) == 8)
{
lean_object* v_declName_2470_; lean_object* v_type_2471_; lean_object* v_value_2472_; lean_object* v_body_2473_; uint8_t v_nondep_2474_; lean_object* v_toBind_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___f_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___f_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___x_2487_; 
v_declName_2470_ = lean_ctor_get(v_e_2461_, 0);
lean_inc(v_declName_2470_);
v_type_2471_ = lean_ctor_get(v_e_2461_, 1);
lean_inc_ref(v_type_2471_);
v_value_2472_ = lean_ctor_get(v_e_2461_, 2);
lean_inc_ref(v_value_2472_);
v_body_2473_ = lean_ctor_get(v_e_2461_, 3);
lean_inc_ref(v_body_2473_);
v_nondep_2474_ = lean_ctor_get_uint8(v_e_2461_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_2461_, 4);
v_toBind_2475_ = lean_ctor_get(v_inst_2450_, 1);
lean_inc_n(v_toBind_2475_, 2);
v___x_2476_ = lean_box(v_usedLetOnly_2455_);
v___x_2477_ = lean_box(v_skipConstInApp_2456_);
v___x_2478_ = lean_box(v_skipInstances_2457_);
lean_inc_n(v_x_2459_, 2);
lean_inc_n(v_post_2454_, 2);
lean_inc_n(v_pre_2453_, 2);
lean_inc_ref_n(v_inst_2452_, 2);
lean_inc_n(v_inst_2451_, 2);
lean_inc_ref_n(v_inst_2450_, 2);
lean_inc_ref_n(v_fvars_2460_, 2);
v___f_2479_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0___boxed), 14, 12);
lean_closure_set(v___f_2479_, 0, v_fvars_2460_);
lean_closure_set(v___f_2479_, 1, v_inst_2450_);
lean_closure_set(v___f_2479_, 2, v_inst_2451_);
lean_closure_set(v___f_2479_, 3, v_inst_2452_);
lean_closure_set(v___f_2479_, 4, v_pre_2453_);
lean_closure_set(v___f_2479_, 5, v_post_2454_);
lean_closure_set(v___f_2479_, 6, v___x_2476_);
lean_closure_set(v___f_2479_, 7, v___x_2477_);
lean_closure_set(v___f_2479_, 8, v___x_2478_);
lean_closure_set(v___f_2479_, 9, v_x_2458_);
lean_closure_set(v___f_2479_, 10, v_x_2459_);
lean_closure_set(v___f_2479_, 11, v_body_2473_);
v___x_2480_ = lean_box(v_nondep_2474_);
v___x_2481_ = lean_box(v_usedLetOnly_2455_);
v___x_2482_ = lean_box(v_skipConstInApp_2456_);
v___x_2483_ = lean_box(v_skipInstances_2457_);
lean_inc(v_a_2462_);
v___f_2484_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2___boxed), 20, 19);
lean_closure_set(v___f_2484_, 0, v___x_2469_);
lean_closure_set(v___f_2484_, 1, v___x_2465_);
lean_closure_set(v___f_2484_, 2, v_declName_2470_);
lean_closure_set(v___f_2484_, 3, v___f_2479_);
lean_closure_set(v___f_2484_, 4, v___x_2480_);
lean_closure_set(v___f_2484_, 5, v_a_2462_);
lean_closure_set(v___f_2484_, 6, v_value_2472_);
lean_closure_set(v___f_2484_, 7, v_fvars_2460_);
lean_closure_set(v___f_2484_, 8, v_inst_2450_);
lean_closure_set(v___f_2484_, 9, v_inst_2451_);
lean_closure_set(v___f_2484_, 10, v_inst_2452_);
lean_closure_set(v___f_2484_, 11, v_pre_2453_);
lean_closure_set(v___f_2484_, 12, v_post_2454_);
lean_closure_set(v___f_2484_, 13, v___x_2481_);
lean_closure_set(v___f_2484_, 14, v___x_2482_);
lean_closure_set(v___f_2484_, 15, v___x_2483_);
lean_closure_set(v___f_2484_, 16, v_x_2458_);
lean_closure_set(v___f_2484_, 17, v_x_2459_);
lean_closure_set(v___f_2484_, 18, v_toBind_2475_);
v___x_2485_ = lean_expr_instantiate_rev(v_type_2471_, v_fvars_2460_);
lean_dec_ref(v_fvars_2460_);
lean_dec_ref(v_type_2471_);
v___x_2486_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2450_, v_inst_2451_, v_inst_2452_, v_pre_2453_, v_post_2454_, v_usedLetOnly_2455_, v_skipConstInApp_2456_, v_skipInstances_2457_, v_x_2458_, v_x_2459_, v___x_2485_, v_a_2462_);
v___x_2487_ = lean_apply_4(v_toBind_2475_, lean_box(0), lean_box(0), v___x_2486_, v___f_2484_);
return v___x_2487_;
}
else
{
lean_object* v_toBind_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; lean_object* v___f_2492_; lean_object* v___x_2493_; lean_object* v___f_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; lean_object* v___x_2497_; 
lean_dec_ref_known(v___x_2469_, 2);
lean_dec_ref(v___x_2465_);
v_toBind_2488_ = lean_ctor_get(v_inst_2450_, 1);
lean_inc_n(v_toBind_2488_, 2);
v___x_2489_ = lean_box(v_usedLetOnly_2455_);
v___x_2490_ = lean_box(v_skipConstInApp_2456_);
v___x_2491_ = lean_box(v_skipInstances_2457_);
lean_inc(v_a_2462_);
lean_inc(v_x_2459_);
lean_inc(v_post_2454_);
lean_inc(v_pre_2453_);
lean_inc_ref(v_inst_2452_);
lean_inc_n(v_inst_2451_, 2);
lean_inc_ref(v_inst_2450_);
v___f_2492_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed), 12, 11);
lean_closure_set(v___f_2492_, 0, v_inst_2450_);
lean_closure_set(v___f_2492_, 1, v_inst_2451_);
lean_closure_set(v___f_2492_, 2, v_inst_2452_);
lean_closure_set(v___f_2492_, 3, v_pre_2453_);
lean_closure_set(v___f_2492_, 4, v_post_2454_);
lean_closure_set(v___f_2492_, 5, v___x_2489_);
lean_closure_set(v___f_2492_, 6, v___x_2490_);
lean_closure_set(v___f_2492_, 7, v___x_2491_);
lean_closure_set(v___f_2492_, 8, v_x_2458_);
lean_closure_set(v___f_2492_, 9, v_x_2459_);
lean_closure_set(v___f_2492_, 10, v_a_2462_);
v___x_2493_ = lean_box(v_usedLetOnly_2455_);
lean_inc_ref(v_fvars_2460_);
v___f_2494_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_2494_, 0, v_fvars_2460_);
lean_closure_set(v___f_2494_, 1, v___x_2493_);
lean_closure_set(v___f_2494_, 2, v_inst_2451_);
lean_closure_set(v___f_2494_, 3, v_toBind_2488_);
lean_closure_set(v___f_2494_, 4, v___f_2492_);
v___x_2495_ = lean_expr_instantiate_rev(v_e_2461_, v_fvars_2460_);
lean_dec_ref(v_fvars_2460_);
lean_dec_ref(v_e_2461_);
v___x_2496_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2450_, v_inst_2451_, v_inst_2452_, v_pre_2453_, v_post_2454_, v_usedLetOnly_2455_, v_skipConstInApp_2456_, v_skipInstances_2457_, v_x_2458_, v_x_2459_, v___x_2495_, v_a_2462_);
v___x_2497_ = lean_apply_4(v_toBind_2488_, lean_box(0), lean_box(0), v___x_2496_, v___f_2494_);
return v___x_2497_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9(lean_object* v_expr_2498_, lean_object* v_data_2499_, lean_object* v_inst_2500_, lean_object* v_inst_2501_, lean_object* v_inst_2502_, lean_object* v_pre_2503_, lean_object* v_post_2504_, uint8_t v_usedLetOnly_2505_, uint8_t v_skipConstInApp_2506_, uint8_t v_skipInstances_2507_, lean_object* v_x_2508_, lean_object* v_x_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v_a_2512_){
_start:
{
size_t v___x_2513_; size_t v___x_2514_; uint8_t v___x_2515_; 
v___x_2513_ = lean_ptr_addr(v_expr_2498_);
v___x_2514_ = lean_ptr_addr(v_a_2512_);
v___x_2515_ = lean_usize_dec_eq(v___x_2513_, v___x_2514_);
if (v___x_2515_ == 0)
{
lean_object* v___x_2516_; lean_object* v___x_2517_; 
lean_dec_ref(v___y_2511_);
v___x_2516_ = l_Lean_Expr_mdata___override(v_data_2499_, v_a_2512_);
v___x_2517_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2500_, v_inst_2501_, v_inst_2502_, v_pre_2503_, v_post_2504_, v_usedLetOnly_2505_, v_skipConstInApp_2506_, v_skipInstances_2507_, v_x_2508_, v_x_2509_, v___x_2516_, v___y_2510_);
return v___x_2517_;
}
else
{
lean_object* v___x_2518_; 
lean_dec_ref(v_a_2512_);
lean_dec(v_data_2499_);
v___x_2518_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2500_, v_inst_2501_, v_inst_2502_, v_pre_2503_, v_post_2504_, v_usedLetOnly_2505_, v_skipConstInApp_2506_, v_skipInstances_2507_, v_x_2508_, v_x_2509_, v___y_2511_, v___y_2510_);
return v___x_2518_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9___boxed(lean_object* v_expr_2519_, lean_object* v_data_2520_, lean_object* v_inst_2521_, lean_object* v_inst_2522_, lean_object* v_inst_2523_, lean_object* v_pre_2524_, lean_object* v_post_2525_, lean_object* v_usedLetOnly_2526_, lean_object* v_skipConstInApp_2527_, lean_object* v_skipInstances_2528_, lean_object* v_x_2529_, lean_object* v_x_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v_a_2533_){
_start:
{
uint8_t v_usedLetOnly_boxed_2534_; uint8_t v_skipConstInApp_boxed_2535_; uint8_t v_skipInstances_boxed_2536_; lean_object* v_res_2537_; 
v_usedLetOnly_boxed_2534_ = lean_unbox(v_usedLetOnly_2526_);
v_skipConstInApp_boxed_2535_ = lean_unbox(v_skipConstInApp_2527_);
v_skipInstances_boxed_2536_ = lean_unbox(v_skipInstances_2528_);
v_res_2537_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9(v_expr_2519_, v_data_2520_, v_inst_2521_, v_inst_2522_, v_inst_2523_, v_pre_2524_, v_post_2525_, v_usedLetOnly_boxed_2534_, v_skipConstInApp_boxed_2535_, v_skipInstances_boxed_2536_, v_x_2529_, v_x_2530_, v___y_2531_, v___y_2532_, v_a_2533_);
lean_dec(v___y_2531_);
lean_dec_ref(v_expr_2519_);
return v_res_2537_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8(lean_object* v_struct_2538_, lean_object* v_typeName_2539_, lean_object* v_idx_2540_, lean_object* v_inst_2541_, lean_object* v_inst_2542_, lean_object* v_inst_2543_, lean_object* v_pre_2544_, lean_object* v_post_2545_, uint8_t v_usedLetOnly_2546_, uint8_t v_skipConstInApp_2547_, uint8_t v_skipInstances_2548_, lean_object* v_x_2549_, lean_object* v_x_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v_a_2553_){
_start:
{
size_t v___x_2554_; size_t v___x_2555_; uint8_t v___x_2556_; 
v___x_2554_ = lean_ptr_addr(v_struct_2538_);
v___x_2555_ = lean_ptr_addr(v_a_2553_);
v___x_2556_ = lean_usize_dec_eq(v___x_2554_, v___x_2555_);
if (v___x_2556_ == 0)
{
lean_object* v___x_2557_; lean_object* v___x_2558_; 
lean_dec_ref(v___y_2552_);
v___x_2557_ = l_Lean_Expr_proj___override(v_typeName_2539_, v_idx_2540_, v_a_2553_);
v___x_2558_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2541_, v_inst_2542_, v_inst_2543_, v_pre_2544_, v_post_2545_, v_usedLetOnly_2546_, v_skipConstInApp_2547_, v_skipInstances_2548_, v_x_2549_, v_x_2550_, v___x_2557_, v___y_2551_);
return v___x_2558_;
}
else
{
lean_object* v___x_2559_; 
lean_dec_ref(v_a_2553_);
lean_dec(v_idx_2540_);
lean_dec(v_typeName_2539_);
v___x_2559_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2541_, v_inst_2542_, v_inst_2543_, v_pre_2544_, v_post_2545_, v_usedLetOnly_2546_, v_skipConstInApp_2547_, v_skipInstances_2548_, v_x_2549_, v_x_2550_, v___y_2552_, v___y_2551_);
return v___x_2559_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8___boxed(lean_object* v_struct_2560_, lean_object* v_typeName_2561_, lean_object* v_idx_2562_, lean_object* v_inst_2563_, lean_object* v_inst_2564_, lean_object* v_inst_2565_, lean_object* v_pre_2566_, lean_object* v_post_2567_, lean_object* v_usedLetOnly_2568_, lean_object* v_skipConstInApp_2569_, lean_object* v_skipInstances_2570_, lean_object* v_x_2571_, lean_object* v_x_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v_a_2575_){
_start:
{
uint8_t v_usedLetOnly_boxed_2576_; uint8_t v_skipConstInApp_boxed_2577_; uint8_t v_skipInstances_boxed_2578_; lean_object* v_res_2579_; 
v_usedLetOnly_boxed_2576_ = lean_unbox(v_usedLetOnly_2568_);
v_skipConstInApp_boxed_2577_ = lean_unbox(v_skipConstInApp_2569_);
v_skipInstances_boxed_2578_ = lean_unbox(v_skipInstances_2570_);
v_res_2579_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8(v_struct_2560_, v_typeName_2561_, v_idx_2562_, v_inst_2563_, v_inst_2564_, v_inst_2565_, v_pre_2566_, v_post_2567_, v_usedLetOnly_boxed_2576_, v_skipConstInApp_boxed_2577_, v_skipInstances_boxed_2578_, v_x_2571_, v_x_2572_, v___y_2573_, v___y_2574_, v_a_2575_);
lean_dec(v___y_2573_);
lean_dec_ref(v_struct_2560_);
return v_res_2579_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10(lean_object* v_toApplicative_2580_, lean_object* v_inst_2581_, lean_object* v_inst_2582_, lean_object* v_inst_2583_, lean_object* v_pre_2584_, lean_object* v_post_2585_, uint8_t v_usedLetOnly_2586_, uint8_t v_skipConstInApp_2587_, uint8_t v_skipInstances_2588_, lean_object* v_x_2589_, lean_object* v_x_2590_, lean_object* v___y_2591_, lean_object* v_toBind_2592_, lean_object* v___x_2593_, lean_object* v___f_2594_, lean_object* v_e_2595_, lean_object* v_a_2596_){
_start:
{
lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v_f_2604_; lean_object* v_args_2605_; lean_object* v___y_2606_; lean_object* v___y_2617_; 
switch(lean_ptr_tag(v_a_2596_))
{
case 0:
{
lean_object* v_e_2647_; lean_object* v_toPure_2648_; lean_object* v___x_2649_; 
lean_dec_ref(v_e_2595_);
lean_dec(v___f_2594_);
lean_dec_ref(v___x_2593_);
lean_dec(v_toBind_2592_);
lean_dec(v_x_2590_);
lean_dec(v_post_2585_);
lean_dec(v_pre_2584_);
lean_dec_ref(v_inst_2583_);
lean_dec(v_inst_2582_);
lean_dec_ref(v_inst_2581_);
v_e_2647_ = lean_ctor_get(v_a_2596_, 0);
lean_inc_ref(v_e_2647_);
lean_dec_ref_known(v_a_2596_, 1);
v_toPure_2648_ = lean_ctor_get(v_toApplicative_2580_, 1);
lean_inc(v_toPure_2648_);
lean_dec_ref(v_toApplicative_2580_);
v___x_2649_ = lean_apply_2(v_toPure_2648_, lean_box(0), v_e_2647_);
return v___x_2649_;
}
case 1:
{
lean_object* v_e_2650_; lean_object* v___x_2651_; 
lean_dec_ref(v_e_2595_);
lean_dec(v___f_2594_);
lean_dec_ref(v___x_2593_);
lean_dec(v_toBind_2592_);
lean_dec_ref(v_toApplicative_2580_);
v_e_2650_ = lean_ctor_get(v_a_2596_, 0);
lean_inc_ref(v_e_2650_);
lean_dec_ref_known(v_a_2596_, 1);
v___x_2651_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2581_, v_inst_2582_, v_inst_2583_, v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v_x_2589_, v_x_2590_, v_e_2650_, v___y_2591_);
return v___x_2651_;
}
default: 
{
lean_object* v_e_x3f_2652_; 
v_e_x3f_2652_ = lean_ctor_get(v_a_2596_, 0);
lean_inc(v_e_x3f_2652_);
lean_dec_ref_known(v_a_2596_, 1);
if (!lean_is_scalar(v_e_x3f_2652_))
{
lean_object* v_val_2653_; 
lean_dec_ref(v_e_2595_);
v_val_2653_ = lean_ctor_get(v_e_x3f_2652_, 0);
lean_inc(v_val_2653_);
lean_dec_ref_known(v_e_x3f_2652_, 1);
v___y_2617_ = v_val_2653_;
goto v___jp_2616_;
}
else
{
v___y_2617_ = v_e_2595_;
goto v___jp_2616_;
}
}
}
v___jp_2597_:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; 
v___x_2601_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2581_, v_inst_2582_, v_inst_2583_, v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v_x_2589_, v_x_2590_, v___y_2598_, v___y_2599_);
v___x_2602_ = lean_apply_4(v_toBind_2592_, lean_box(0), lean_box(0), v___x_2601_, v___y_2600_);
return v___x_2602_;
}
v___jp_2603_:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___f_2610_; lean_object* v___f_2611_; 
v___x_2607_ = lean_box(v_skipInstances_2588_);
v___x_2608_ = lean_box(v_usedLetOnly_2586_);
v___x_2609_ = lean_box(v_skipConstInApp_2587_);
lean_inc_ref(v_toApplicative_2580_);
lean_inc(v_toBind_2592_);
lean_inc(v_x_2590_);
lean_inc(v_post_2585_);
lean_inc(v_pre_2584_);
lean_inc_ref(v_inst_2583_);
lean_inc(v_inst_2582_);
lean_inc_ref(v_inst_2581_);
v___f_2610_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6___boxed), 17, 15);
lean_closure_set(v___f_2610_, 0, v___x_2607_);
lean_closure_set(v___f_2610_, 1, v_inst_2581_);
lean_closure_set(v___f_2610_, 2, v_inst_2582_);
lean_closure_set(v___f_2610_, 3, v_inst_2583_);
lean_closure_set(v___f_2610_, 4, v_pre_2584_);
lean_closure_set(v___f_2610_, 5, v_post_2585_);
lean_closure_set(v___f_2610_, 6, v___x_2608_);
lean_closure_set(v___f_2610_, 7, v___x_2609_);
lean_closure_set(v___f_2610_, 8, v_x_2589_);
lean_closure_set(v___f_2610_, 9, v_x_2590_);
lean_closure_set(v___f_2610_, 10, v_args_2605_);
lean_closure_set(v___f_2610_, 11, v___x_2593_);
lean_closure_set(v___f_2610_, 12, v_toBind_2592_);
lean_closure_set(v___f_2610_, 13, v_toApplicative_2580_);
lean_closure_set(v___f_2610_, 14, v___f_2594_);
lean_inc(v___y_2606_);
v___f_2611_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_2611_, 0, v___f_2610_);
lean_closure_set(v___f_2611_, 1, v___y_2606_);
if (v_skipConstInApp_2587_ == 0)
{
lean_dec_ref(v_toApplicative_2580_);
v___y_2598_ = v_f_2604_;
v___y_2599_ = v___y_2606_;
v___y_2600_ = v___f_2611_;
goto v___jp_2597_;
}
else
{
uint8_t v___x_2612_; 
v___x_2612_ = l_Lean_Expr_isConst(v_f_2604_);
if (v___x_2612_ == 0)
{
lean_dec_ref(v_toApplicative_2580_);
v___y_2598_ = v_f_2604_;
v___y_2599_ = v___y_2606_;
v___y_2600_ = v___f_2611_;
goto v___jp_2597_;
}
else
{
lean_object* v_toPure_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; 
lean_dec(v_x_2590_);
lean_dec(v_post_2585_);
lean_dec(v_pre_2584_);
lean_dec_ref(v_inst_2583_);
lean_dec(v_inst_2582_);
lean_dec_ref(v_inst_2581_);
v_toPure_2613_ = lean_ctor_get(v_toApplicative_2580_, 1);
lean_inc(v_toPure_2613_);
lean_dec_ref(v_toApplicative_2580_);
v___x_2614_ = lean_apply_2(v_toPure_2613_, lean_box(0), v_f_2604_);
v___x_2615_ = lean_apply_4(v_toBind_2592_, lean_box(0), lean_box(0), v___x_2614_, v___f_2611_);
return v___x_2615_;
}
}
}
v___jp_2616_:
{
switch(lean_ptr_tag(v___y_2617_))
{
case 7:
{
lean_object* v___x_2618_; lean_object* v___x_2619_; 
lean_dec(v___f_2594_);
lean_dec_ref(v___x_2593_);
lean_dec(v_toBind_2592_);
lean_dec_ref(v_toApplicative_2580_);
v___x_2618_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_2619_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_2581_, v_inst_2582_, v_inst_2583_, v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v_x_2589_, v_x_2590_, v___x_2618_, v___y_2617_, v___y_2591_);
return v___x_2619_;
}
case 6:
{
lean_object* v___x_2620_; lean_object* v___x_2621_; 
lean_dec(v___f_2594_);
lean_dec_ref(v___x_2593_);
lean_dec(v_toBind_2592_);
lean_dec_ref(v_toApplicative_2580_);
v___x_2620_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_2621_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2581_, v_inst_2582_, v_inst_2583_, v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v_x_2589_, v_x_2590_, v___x_2620_, v___y_2617_, v___y_2591_);
return v___x_2621_;
}
case 8:
{
lean_object* v___x_2622_; lean_object* v___x_2623_; 
lean_dec(v___f_2594_);
lean_dec_ref(v___x_2593_);
lean_dec(v_toBind_2592_);
lean_dec_ref(v_toApplicative_2580_);
v___x_2622_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_2623_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2581_, v_inst_2582_, v_inst_2583_, v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v_x_2589_, v_x_2590_, v___x_2622_, v___y_2617_, v___y_2591_);
return v___x_2623_;
}
case 5:
{
lean_object* v___x_2624_; uint8_t v___x_2625_; 
v___x_2624_ = l_Lean_Expr_getAppFn(v___y_2617_);
v___x_2625_ = l_Lean_Expr_isApp(v___y_2617_);
if (v___x_2625_ == 0)
{
lean_object* v___x_2626_; 
lean_dec_ref_known(v___y_2617_, 2);
v___x_2626_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v_f_2604_ = v___x_2624_;
v_args_2605_ = v___x_2626_;
v___y_2606_ = v___y_2591_;
goto v___jp_2603_;
}
else
{
lean_object* v___x_2627_; lean_object* v___x_2628_; 
v___x_2627_ = l_Lean_Expr_getAppNumArgs(v___y_2617_);
v___x_2628_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2627_, v___y_2617_);
lean_dec_ref_known(v___y_2617_, 2);
lean_dec(v___x_2627_);
v_f_2604_ = v___x_2624_;
v_args_2605_ = v___x_2628_;
v___y_2606_ = v___y_2591_;
goto v___jp_2603_;
}
}
case 10:
{
lean_object* v_data_2629_; lean_object* v_expr_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___f_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; 
lean_dec(v___f_2594_);
lean_dec_ref(v___x_2593_);
lean_dec_ref(v_toApplicative_2580_);
v_data_2629_ = lean_ctor_get(v___y_2617_, 0);
lean_inc(v_data_2629_);
v_expr_2630_ = lean_ctor_get(v___y_2617_, 1);
lean_inc_ref_n(v_expr_2630_, 2);
v___x_2631_ = lean_box(v_usedLetOnly_2586_);
v___x_2632_ = lean_box(v_skipConstInApp_2587_);
v___x_2633_ = lean_box(v_skipInstances_2588_);
lean_inc(v___y_2591_);
lean_inc(v_x_2590_);
lean_inc(v_post_2585_);
lean_inc(v_pre_2584_);
lean_inc_ref(v_inst_2583_);
lean_inc(v_inst_2582_);
lean_inc_ref(v_inst_2581_);
v___f_2634_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9___boxed), 15, 14);
lean_closure_set(v___f_2634_, 0, v_expr_2630_);
lean_closure_set(v___f_2634_, 1, v_data_2629_);
lean_closure_set(v___f_2634_, 2, v_inst_2581_);
lean_closure_set(v___f_2634_, 3, v_inst_2582_);
lean_closure_set(v___f_2634_, 4, v_inst_2583_);
lean_closure_set(v___f_2634_, 5, v_pre_2584_);
lean_closure_set(v___f_2634_, 6, v_post_2585_);
lean_closure_set(v___f_2634_, 7, v___x_2631_);
lean_closure_set(v___f_2634_, 8, v___x_2632_);
lean_closure_set(v___f_2634_, 9, v___x_2633_);
lean_closure_set(v___f_2634_, 10, v_x_2589_);
lean_closure_set(v___f_2634_, 11, v_x_2590_);
lean_closure_set(v___f_2634_, 12, v___y_2591_);
lean_closure_set(v___f_2634_, 13, v___y_2617_);
v___x_2635_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2581_, v_inst_2582_, v_inst_2583_, v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v_x_2589_, v_x_2590_, v_expr_2630_, v___y_2591_);
v___x_2636_ = lean_apply_4(v_toBind_2592_, lean_box(0), lean_box(0), v___x_2635_, v___f_2634_);
return v___x_2636_;
}
case 11:
{
lean_object* v_typeName_2637_; lean_object* v_idx_2638_; lean_object* v_struct_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2642_; lean_object* v___f_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
lean_dec(v___f_2594_);
lean_dec_ref(v___x_2593_);
lean_dec_ref(v_toApplicative_2580_);
v_typeName_2637_ = lean_ctor_get(v___y_2617_, 0);
lean_inc(v_typeName_2637_);
v_idx_2638_ = lean_ctor_get(v___y_2617_, 1);
lean_inc(v_idx_2638_);
v_struct_2639_ = lean_ctor_get(v___y_2617_, 2);
lean_inc_ref_n(v_struct_2639_, 2);
v___x_2640_ = lean_box(v_usedLetOnly_2586_);
v___x_2641_ = lean_box(v_skipConstInApp_2587_);
v___x_2642_ = lean_box(v_skipInstances_2588_);
lean_inc(v___y_2591_);
lean_inc(v_x_2590_);
lean_inc(v_post_2585_);
lean_inc(v_pre_2584_);
lean_inc_ref(v_inst_2583_);
lean_inc(v_inst_2582_);
lean_inc_ref(v_inst_2581_);
v___f_2643_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8___boxed), 16, 15);
lean_closure_set(v___f_2643_, 0, v_struct_2639_);
lean_closure_set(v___f_2643_, 1, v_typeName_2637_);
lean_closure_set(v___f_2643_, 2, v_idx_2638_);
lean_closure_set(v___f_2643_, 3, v_inst_2581_);
lean_closure_set(v___f_2643_, 4, v_inst_2582_);
lean_closure_set(v___f_2643_, 5, v_inst_2583_);
lean_closure_set(v___f_2643_, 6, v_pre_2584_);
lean_closure_set(v___f_2643_, 7, v_post_2585_);
lean_closure_set(v___f_2643_, 8, v___x_2640_);
lean_closure_set(v___f_2643_, 9, v___x_2641_);
lean_closure_set(v___f_2643_, 10, v___x_2642_);
lean_closure_set(v___f_2643_, 11, v_x_2589_);
lean_closure_set(v___f_2643_, 12, v_x_2590_);
lean_closure_set(v___f_2643_, 13, v___y_2591_);
lean_closure_set(v___f_2643_, 14, v___y_2617_);
v___x_2644_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2581_, v_inst_2582_, v_inst_2583_, v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v_x_2589_, v_x_2590_, v_struct_2639_, v___y_2591_);
v___x_2645_ = lean_apply_4(v_toBind_2592_, lean_box(0), lean_box(0), v___x_2644_, v___f_2643_);
return v___x_2645_;
}
default: 
{
lean_object* v___x_2646_; 
lean_dec(v___f_2594_);
lean_dec_ref(v___x_2593_);
lean_dec(v_toBind_2592_);
lean_dec_ref(v_toApplicative_2580_);
v___x_2646_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2581_, v_inst_2582_, v_inst_2583_, v_pre_2584_, v_post_2585_, v_usedLetOnly_2586_, v_skipConstInApp_2587_, v_skipInstances_2588_, v_x_2589_, v_x_2590_, v___y_2617_, v___y_2591_);
return v___x_2646_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_toApplicative_2654_ = _args[0];
lean_object* v_inst_2655_ = _args[1];
lean_object* v_inst_2656_ = _args[2];
lean_object* v_inst_2657_ = _args[3];
lean_object* v_pre_2658_ = _args[4];
lean_object* v_post_2659_ = _args[5];
lean_object* v_usedLetOnly_2660_ = _args[6];
lean_object* v_skipConstInApp_2661_ = _args[7];
lean_object* v_skipInstances_2662_ = _args[8];
lean_object* v_x_2663_ = _args[9];
lean_object* v_x_2664_ = _args[10];
lean_object* v___y_2665_ = _args[11];
lean_object* v_toBind_2666_ = _args[12];
lean_object* v___x_2667_ = _args[13];
lean_object* v___f_2668_ = _args[14];
lean_object* v_e_2669_ = _args[15];
lean_object* v_a_2670_ = _args[16];
_start:
{
uint8_t v_usedLetOnly_boxed_2671_; uint8_t v_skipConstInApp_boxed_2672_; uint8_t v_skipInstances_boxed_2673_; lean_object* v_res_2674_; 
v_usedLetOnly_boxed_2671_ = lean_unbox(v_usedLetOnly_2660_);
v_skipConstInApp_boxed_2672_ = lean_unbox(v_skipConstInApp_2661_);
v_skipInstances_boxed_2673_ = lean_unbox(v_skipInstances_2662_);
v_res_2674_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10(v_toApplicative_2654_, v_inst_2655_, v_inst_2656_, v_inst_2657_, v_pre_2658_, v_post_2659_, v_usedLetOnly_boxed_2671_, v_skipConstInApp_boxed_2672_, v_skipInstances_boxed_2673_, v_x_2663_, v_x_2664_, v___y_2665_, v_toBind_2666_, v___x_2667_, v___f_2668_, v_e_2669_, v_a_2670_);
lean_dec(v___y_2665_);
return v_res_2674_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11(lean_object* v_toApplicative_2675_, lean_object* v_inst_2676_, lean_object* v_inst_2677_, lean_object* v_inst_2678_, lean_object* v_pre_2679_, lean_object* v_post_2680_, uint8_t v_usedLetOnly_2681_, uint8_t v_skipConstInApp_2682_, uint8_t v_skipInstances_2683_, lean_object* v_x_2684_, lean_object* v_x_2685_, lean_object* v_toBind_2686_, lean_object* v___x_2687_, lean_object* v___f_2688_, lean_object* v_e_2689_, lean_object* v_____r_2690_, lean_object* v___y_2691_){
_start:
{
lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___x_2694_; lean_object* v___f_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; 
v___x_2692_ = lean_box(v_usedLetOnly_2681_);
v___x_2693_ = lean_box(v_skipConstInApp_2682_);
v___x_2694_ = lean_box(v_skipInstances_2683_);
lean_inc_ref(v_e_2689_);
lean_inc(v_toBind_2686_);
lean_inc(v___y_2691_);
lean_inc(v_pre_2679_);
v___f_2695_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_2695_, 0, v_toApplicative_2675_);
lean_closure_set(v___f_2695_, 1, v_inst_2676_);
lean_closure_set(v___f_2695_, 2, v_inst_2677_);
lean_closure_set(v___f_2695_, 3, v_inst_2678_);
lean_closure_set(v___f_2695_, 4, v_pre_2679_);
lean_closure_set(v___f_2695_, 5, v_post_2680_);
lean_closure_set(v___f_2695_, 6, v___x_2692_);
lean_closure_set(v___f_2695_, 7, v___x_2693_);
lean_closure_set(v___f_2695_, 8, v___x_2694_);
lean_closure_set(v___f_2695_, 9, v_x_2684_);
lean_closure_set(v___f_2695_, 10, v_x_2685_);
lean_closure_set(v___f_2695_, 11, v___y_2691_);
lean_closure_set(v___f_2695_, 12, v_toBind_2686_);
lean_closure_set(v___f_2695_, 13, v___x_2687_);
lean_closure_set(v___f_2695_, 14, v___f_2688_);
lean_closure_set(v___f_2695_, 15, v_e_2689_);
v___x_2696_ = lean_apply_1(v_pre_2679_, v_e_2689_);
v___x_2697_ = lean_apply_4(v_toBind_2686_, lean_box(0), lean_box(0), v___x_2696_, v___f_2695_);
return v___x_2697_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_toApplicative_2698_ = _args[0];
lean_object* v_inst_2699_ = _args[1];
lean_object* v_inst_2700_ = _args[2];
lean_object* v_inst_2701_ = _args[3];
lean_object* v_pre_2702_ = _args[4];
lean_object* v_post_2703_ = _args[5];
lean_object* v_usedLetOnly_2704_ = _args[6];
lean_object* v_skipConstInApp_2705_ = _args[7];
lean_object* v_skipInstances_2706_ = _args[8];
lean_object* v_x_2707_ = _args[9];
lean_object* v_x_2708_ = _args[10];
lean_object* v_toBind_2709_ = _args[11];
lean_object* v___x_2710_ = _args[12];
lean_object* v___f_2711_ = _args[13];
lean_object* v_e_2712_ = _args[14];
lean_object* v_____r_2713_ = _args[15];
lean_object* v___y_2714_ = _args[16];
_start:
{
uint8_t v_usedLetOnly_boxed_2715_; uint8_t v_skipConstInApp_boxed_2716_; uint8_t v_skipInstances_boxed_2717_; lean_object* v_res_2718_; 
v_usedLetOnly_boxed_2715_ = lean_unbox(v_usedLetOnly_2704_);
v_skipConstInApp_boxed_2716_ = lean_unbox(v_skipConstInApp_2705_);
v_skipInstances_boxed_2717_ = lean_unbox(v_skipInstances_2706_);
v_res_2718_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11(v_toApplicative_2698_, v_inst_2699_, v_inst_2700_, v_inst_2701_, v_pre_2702_, v_post_2703_, v_usedLetOnly_boxed_2715_, v_skipConstInApp_boxed_2716_, v_skipInstances_boxed_2717_, v_x_2707_, v_x_2708_, v_toBind_2709_, v___x_2710_, v___f_2711_, v_e_2712_, v_____r_2713_, v___y_2714_);
lean_dec(v___y_2714_);
return v_res_2718_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(lean_object* v_inst_2719_, lean_object* v_inst_2720_, lean_object* v_inst_2721_, lean_object* v_pre_2722_, lean_object* v_post_2723_, uint8_t v_usedLetOnly_2724_, uint8_t v_skipConstInApp_2725_, uint8_t v_skipInstances_2726_, lean_object* v_x_2727_, lean_object* v_x_2728_, lean_object* v_e_2729_, lean_object* v_a_2730_){
_start:
{
lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___f_2735_; lean_object* v___f_2736_; lean_object* v___x_2737_; lean_object* v_toApplicative_2738_; lean_object* v_toBind_2739_; lean_object* v___f_2740_; lean_object* v___f_2741_; lean_object* v___f_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___f_2746_; lean_object* v___f_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; 
v___x_2731_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2732_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref_n(v_inst_2719_, 2);
v___x_2733_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2727_, v___x_2731_, v___x_2732_, v_inst_2719_);
v___x_2734_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2727_, v___x_2731_, v___x_2732_);
lean_inc_ref_n(v_inst_2721_, 2);
lean_inc_ref(v___x_2734_);
v___f_2735_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2735_, 0, v___x_2734_);
lean_closure_set(v___f_2735_, 1, v_inst_2721_);
v___f_2736_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2736_, 0, v___x_2734_);
lean_closure_set(v___f_2736_, 1, v_inst_2721_);
v___x_2737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2737_, 0, v___f_2735_);
lean_ctor_set(v___x_2737_, 1, v___f_2736_);
v_toApplicative_2738_ = lean_ctor_get(v_inst_2719_, 0);
lean_inc_ref_n(v_toApplicative_2738_, 5);
v_toBind_2739_ = lean_ctor_get(v_inst_2719_, 1);
lean_inc_n(v_toBind_2739_, 5);
v___f_2740_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2740_, 0, v_toApplicative_2738_);
lean_inc_ref_n(v_e_2729_, 2);
v___f_2741_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2741_, 0, v_toApplicative_2738_);
lean_closure_set(v___f_2741_, 1, v___x_2731_);
lean_closure_set(v___f_2741_, 2, v___x_2732_);
lean_closure_set(v___f_2741_, 3, v_e_2729_);
lean_inc_n(v_x_2728_, 2);
lean_inc_n(v_a_2730_, 3);
v___f_2742_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_2742_, 0, v_toApplicative_2738_);
lean_closure_set(v___f_2742_, 1, v___x_2731_);
lean_closure_set(v___f_2742_, 2, v___x_2732_);
lean_closure_set(v___f_2742_, 3, v_e_2729_);
lean_closure_set(v___f_2742_, 4, v_a_2730_);
lean_closure_set(v___f_2742_, 5, v_x_2728_);
lean_closure_set(v___f_2742_, 6, v_toBind_2739_);
v___x_2743_ = lean_box(v_usedLetOnly_2724_);
v___x_2744_ = lean_box(v_skipConstInApp_2725_);
v___x_2745_ = lean_box(v_skipInstances_2726_);
lean_inc_ref(v___x_2733_);
lean_inc(v_inst_2720_);
v___f_2746_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11___boxed), 17, 15);
lean_closure_set(v___f_2746_, 0, v_toApplicative_2738_);
lean_closure_set(v___f_2746_, 1, v_inst_2719_);
lean_closure_set(v___f_2746_, 2, v_inst_2720_);
lean_closure_set(v___f_2746_, 3, v_inst_2721_);
lean_closure_set(v___f_2746_, 4, v_pre_2722_);
lean_closure_set(v___f_2746_, 5, v_post_2723_);
lean_closure_set(v___f_2746_, 6, v___x_2743_);
lean_closure_set(v___f_2746_, 7, v___x_2744_);
lean_closure_set(v___f_2746_, 8, v___x_2745_);
lean_closure_set(v___f_2746_, 9, v_x_2727_);
lean_closure_set(v___f_2746_, 10, v_x_2728_);
lean_closure_set(v___f_2746_, 11, v_toBind_2739_);
lean_closure_set(v___f_2746_, 12, v___x_2733_);
lean_closure_set(v___f_2746_, 13, v___f_2740_);
lean_closure_set(v___f_2746_, 14, v_e_2729_);
v___f_2747_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___boxed), 13, 12);
lean_closure_set(v___f_2747_, 0, v_inst_2720_);
lean_closure_set(v___f_2747_, 1, v_x_2727_);
lean_closure_set(v___f_2747_, 2, v___x_2731_);
lean_closure_set(v___f_2747_, 3, v___x_2732_);
lean_closure_set(v___f_2747_, 4, v_inst_2719_);
lean_closure_set(v___f_2747_, 5, v___f_2746_);
lean_closure_set(v___f_2747_, 6, v___x_2737_);
lean_closure_set(v___f_2747_, 7, v___x_2733_);
lean_closure_set(v___f_2747_, 8, v_a_2730_);
lean_closure_set(v___f_2747_, 9, v_toBind_2739_);
lean_closure_set(v___f_2747_, 10, v___f_2742_);
lean_closure_set(v___f_2747_, 11, v_toApplicative_2738_);
v___x_2748_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2748_, 0, lean_box(0));
lean_closure_set(v___x_2748_, 1, lean_box(0));
lean_closure_set(v___x_2748_, 2, v_a_2730_);
v___x_2749_ = lean_apply_2(v_x_2728_, lean_box(0), v___x_2748_);
v___x_2750_ = lean_apply_4(v_toBind_2739_, lean_box(0), lean_box(0), v___x_2749_, v___f_2741_);
v___x_2751_ = lean_apply_4(v_toBind_2739_, lean_box(0), lean_box(0), v___x_2750_, v___f_2747_);
return v___x_2751_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0(lean_object* v_toApplicative_2752_, lean_object* v_inst_2753_, lean_object* v_inst_2754_, lean_object* v_inst_2755_, lean_object* v_pre_2756_, lean_object* v_post_2757_, uint8_t v_usedLetOnly_2758_, uint8_t v_skipConstInApp_2759_, uint8_t v_skipInstances_2760_, lean_object* v_x_2761_, lean_object* v_x_2762_, lean_object* v_a_2763_, lean_object* v_e_2764_, lean_object* v_a_2765_){
_start:
{
lean_object* v___y_2767_; 
switch(lean_ptr_tag(v_a_2765_))
{
case 0:
{
lean_object* v_e_2770_; lean_object* v_toPure_2771_; lean_object* v___x_2772_; 
lean_dec_ref(v_e_2764_);
lean_dec(v_x_2762_);
lean_dec(v_post_2757_);
lean_dec(v_pre_2756_);
lean_dec_ref(v_inst_2755_);
lean_dec(v_inst_2754_);
lean_dec_ref(v_inst_2753_);
v_e_2770_ = lean_ctor_get(v_a_2765_, 0);
lean_inc_ref(v_e_2770_);
lean_dec_ref_known(v_a_2765_, 1);
v_toPure_2771_ = lean_ctor_get(v_toApplicative_2752_, 1);
lean_inc(v_toPure_2771_);
lean_dec_ref(v_toApplicative_2752_);
v___x_2772_ = lean_apply_2(v_toPure_2771_, lean_box(0), v_e_2770_);
return v___x_2772_;
}
case 1:
{
lean_object* v_e_2773_; lean_object* v___x_2774_; 
lean_dec_ref(v_e_2764_);
lean_dec_ref(v_toApplicative_2752_);
v_e_2773_ = lean_ctor_get(v_a_2765_, 0);
lean_inc_ref(v_e_2773_);
lean_dec_ref_known(v_a_2765_, 1);
v___x_2774_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2753_, v_inst_2754_, v_inst_2755_, v_pre_2756_, v_post_2757_, v_usedLetOnly_2758_, v_skipConstInApp_2759_, v_skipInstances_2760_, v_x_2761_, v_x_2762_, v_e_2773_, v_a_2763_);
return v___x_2774_;
}
default: 
{
lean_object* v_e_x3f_2775_; 
lean_dec(v_x_2762_);
lean_dec(v_post_2757_);
lean_dec(v_pre_2756_);
lean_dec_ref(v_inst_2755_);
lean_dec(v_inst_2754_);
lean_dec_ref(v_inst_2753_);
v_e_x3f_2775_ = lean_ctor_get(v_a_2765_, 0);
lean_inc(v_e_x3f_2775_);
lean_dec_ref_known(v_a_2765_, 1);
if (!lean_is_scalar(v_e_x3f_2775_))
{
lean_object* v_val_2776_; 
lean_dec_ref(v_e_2764_);
v_val_2776_ = lean_ctor_get(v_e_x3f_2775_, 0);
lean_inc(v_val_2776_);
lean_dec_ref_known(v_e_x3f_2775_, 1);
v___y_2767_ = v_val_2776_;
goto v___jp_2766_;
}
else
{
v___y_2767_ = v_e_2764_;
goto v___jp_2766_;
}
}
}
v___jp_2766_:
{
lean_object* v_toPure_2768_; lean_object* v___x_2769_; 
v_toPure_2768_ = lean_ctor_get(v_toApplicative_2752_, 1);
lean_inc(v_toPure_2768_);
lean_dec_ref(v_toApplicative_2752_);
v___x_2769_ = lean_apply_2(v_toPure_2768_, lean_box(0), v___y_2767_);
return v___x_2769_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0___boxed(lean_object* v_toApplicative_2777_, lean_object* v_inst_2778_, lean_object* v_inst_2779_, lean_object* v_inst_2780_, lean_object* v_pre_2781_, lean_object* v_post_2782_, lean_object* v_usedLetOnly_2783_, lean_object* v_skipConstInApp_2784_, lean_object* v_skipInstances_2785_, lean_object* v_x_2786_, lean_object* v_x_2787_, lean_object* v_a_2788_, lean_object* v_e_2789_, lean_object* v_a_2790_){
_start:
{
uint8_t v_usedLetOnly_boxed_2791_; uint8_t v_skipConstInApp_boxed_2792_; uint8_t v_skipInstances_boxed_2793_; lean_object* v_res_2794_; 
v_usedLetOnly_boxed_2791_ = lean_unbox(v_usedLetOnly_2783_);
v_skipConstInApp_boxed_2792_ = lean_unbox(v_skipConstInApp_2784_);
v_skipInstances_boxed_2793_ = lean_unbox(v_skipInstances_2785_);
v_res_2794_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0(v_toApplicative_2777_, v_inst_2778_, v_inst_2779_, v_inst_2780_, v_pre_2781_, v_post_2782_, v_usedLetOnly_boxed_2791_, v_skipConstInApp_boxed_2792_, v_skipInstances_boxed_2793_, v_x_2786_, v_x_2787_, v_a_2788_, v_e_2789_, v_a_2790_);
lean_dec(v_a_2788_);
return v_res_2794_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(lean_object* v_inst_2795_, lean_object* v_inst_2796_, lean_object* v_inst_2797_, lean_object* v_pre_2798_, lean_object* v_post_2799_, uint8_t v_usedLetOnly_2800_, uint8_t v_skipConstInApp_2801_, uint8_t v_skipInstances_2802_, lean_object* v_x_2803_, lean_object* v_x_2804_, lean_object* v_e_2805_, lean_object* v_a_2806_){
_start:
{
lean_object* v_toApplicative_2807_; lean_object* v_toBind_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___x_2811_; lean_object* v___f_2812_; lean_object* v___x_2813_; lean_object* v___x_2814_; 
v_toApplicative_2807_ = lean_ctor_get(v_inst_2795_, 0);
lean_inc_ref(v_toApplicative_2807_);
v_toBind_2808_ = lean_ctor_get(v_inst_2795_, 1);
lean_inc(v_toBind_2808_);
v___x_2809_ = lean_box(v_usedLetOnly_2800_);
v___x_2810_ = lean_box(v_skipConstInApp_2801_);
v___x_2811_ = lean_box(v_skipInstances_2802_);
lean_inc_ref(v_e_2805_);
lean_inc(v_a_2806_);
lean_inc(v_post_2799_);
v___f_2812_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0___boxed), 14, 13);
lean_closure_set(v___f_2812_, 0, v_toApplicative_2807_);
lean_closure_set(v___f_2812_, 1, v_inst_2795_);
lean_closure_set(v___f_2812_, 2, v_inst_2796_);
lean_closure_set(v___f_2812_, 3, v_inst_2797_);
lean_closure_set(v___f_2812_, 4, v_pre_2798_);
lean_closure_set(v___f_2812_, 5, v_post_2799_);
lean_closure_set(v___f_2812_, 6, v___x_2809_);
lean_closure_set(v___f_2812_, 7, v___x_2810_);
lean_closure_set(v___f_2812_, 8, v___x_2811_);
lean_closure_set(v___f_2812_, 9, v_x_2803_);
lean_closure_set(v___f_2812_, 10, v_x_2804_);
lean_closure_set(v___f_2812_, 11, v_a_2806_);
lean_closure_set(v___f_2812_, 12, v_e_2805_);
v___x_2813_ = lean_apply_1(v_post_2799_, v_e_2805_);
v___x_2814_ = lean_apply_4(v_toBind_2808_, lean_box(0), lean_box(0), v___x_2813_, v___f_2812_);
return v___x_2814_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3(lean_object* v_inst_2815_, lean_object* v_inst_2816_, lean_object* v_inst_2817_, lean_object* v_pre_2818_, lean_object* v_post_2819_, uint8_t v_usedLetOnly_2820_, uint8_t v_skipConstInApp_2821_, uint8_t v_skipInstances_2822_, lean_object* v_x_2823_, lean_object* v_x_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_){
_start:
{
lean_object* v___x_2827_; 
v___x_2827_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2815_, v_inst_2816_, v_inst_2817_, v_pre_2818_, v_post_2819_, v_usedLetOnly_2820_, v_skipConstInApp_2821_, v_skipInstances_2822_, v_x_2823_, v_x_2824_, v_a_2826_, v_a_2825_);
return v___x_2827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___boxed(lean_object* v_inst_2828_, lean_object* v_inst_2829_, lean_object* v_inst_2830_, lean_object* v_pre_2831_, lean_object* v_post_2832_, lean_object* v_usedLetOnly_2833_, lean_object* v_skipConstInApp_2834_, lean_object* v_skipInstances_2835_, lean_object* v_x_2836_, lean_object* v_x_2837_, lean_object* v_e_2838_, lean_object* v_a_2839_){
_start:
{
uint8_t v_usedLetOnly_boxed_2840_; uint8_t v_skipConstInApp_boxed_2841_; uint8_t v_skipInstances_boxed_2842_; lean_object* v_res_2843_; 
v_usedLetOnly_boxed_2840_ = lean_unbox(v_usedLetOnly_2833_);
v_skipConstInApp_boxed_2841_ = lean_unbox(v_skipConstInApp_2834_);
v_skipInstances_boxed_2842_ = lean_unbox(v_skipInstances_2835_);
v_res_2843_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2828_, v_inst_2829_, v_inst_2830_, v_pre_2831_, v_post_2832_, v_usedLetOnly_boxed_2840_, v_skipConstInApp_boxed_2841_, v_skipInstances_boxed_2842_, v_x_2836_, v_x_2837_, v_e_2838_, v_a_2839_);
lean_dec(v_a_2839_);
return v_res_2843_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___boxed(lean_object* v_inst_2844_, lean_object* v_inst_2845_, lean_object* v_inst_2846_, lean_object* v_pre_2847_, lean_object* v_post_2848_, lean_object* v_usedLetOnly_2849_, lean_object* v_skipConstInApp_2850_, lean_object* v_skipInstances_2851_, lean_object* v_x_2852_, lean_object* v_x_2853_, lean_object* v_fvars_2854_, lean_object* v_e_2855_, lean_object* v_a_2856_){
_start:
{
uint8_t v_usedLetOnly_boxed_2857_; uint8_t v_skipConstInApp_boxed_2858_; uint8_t v_skipInstances_boxed_2859_; lean_object* v_res_2860_; 
v_usedLetOnly_boxed_2857_ = lean_unbox(v_usedLetOnly_2849_);
v_skipConstInApp_boxed_2858_ = lean_unbox(v_skipConstInApp_2850_);
v_skipInstances_boxed_2859_ = lean_unbox(v_skipInstances_2851_);
v_res_2860_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_2844_, v_inst_2845_, v_inst_2846_, v_pre_2847_, v_post_2848_, v_usedLetOnly_boxed_2857_, v_skipConstInApp_boxed_2858_, v_skipInstances_boxed_2859_, v_x_2852_, v_x_2853_, v_fvars_2854_, v_e_2855_, v_a_2856_);
lean_dec(v_a_2856_);
return v_res_2860_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___boxed(lean_object* v_inst_2861_, lean_object* v_inst_2862_, lean_object* v_inst_2863_, lean_object* v_pre_2864_, lean_object* v_post_2865_, lean_object* v_usedLetOnly_2866_, lean_object* v_skipConstInApp_2867_, lean_object* v_skipInstances_2868_, lean_object* v_x_2869_, lean_object* v_x_2870_, lean_object* v_fvars_2871_, lean_object* v_e_2872_, lean_object* v_a_2873_){
_start:
{
uint8_t v_usedLetOnly_boxed_2874_; uint8_t v_skipConstInApp_boxed_2875_; uint8_t v_skipInstances_boxed_2876_; lean_object* v_res_2877_; 
v_usedLetOnly_boxed_2874_ = lean_unbox(v_usedLetOnly_2866_);
v_skipConstInApp_boxed_2875_ = lean_unbox(v_skipConstInApp_2867_);
v_skipInstances_boxed_2876_ = lean_unbox(v_skipInstances_2868_);
v_res_2877_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2861_, v_inst_2862_, v_inst_2863_, v_pre_2864_, v_post_2865_, v_usedLetOnly_boxed_2874_, v_skipConstInApp_boxed_2875_, v_skipInstances_boxed_2876_, v_x_2869_, v_x_2870_, v_fvars_2871_, v_e_2872_, v_a_2873_);
lean_dec(v_a_2873_);
return v_res_2877_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___boxed(lean_object* v_inst_2878_, lean_object* v_inst_2879_, lean_object* v_inst_2880_, lean_object* v_pre_2881_, lean_object* v_post_2882_, lean_object* v_usedLetOnly_2883_, lean_object* v_skipConstInApp_2884_, lean_object* v_skipInstances_2885_, lean_object* v_x_2886_, lean_object* v_x_2887_, lean_object* v_fvars_2888_, lean_object* v_e_2889_, lean_object* v_a_2890_){
_start:
{
uint8_t v_usedLetOnly_boxed_2891_; uint8_t v_skipConstInApp_boxed_2892_; uint8_t v_skipInstances_boxed_2893_; lean_object* v_res_2894_; 
v_usedLetOnly_boxed_2891_ = lean_unbox(v_usedLetOnly_2883_);
v_skipConstInApp_boxed_2892_ = lean_unbox(v_skipConstInApp_2884_);
v_skipInstances_boxed_2893_ = lean_unbox(v_skipInstances_2885_);
v_res_2894_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2878_, v_inst_2879_, v_inst_2880_, v_pre_2881_, v_post_2882_, v_usedLetOnly_boxed_2891_, v_skipConstInApp_boxed_2892_, v_skipInstances_boxed_2893_, v_x_2886_, v_x_2887_, v_fvars_2888_, v_e_2889_, v_a_2890_);
lean_dec(v_a_2890_);
return v_res_2894_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit(lean_object* v_m_2895_, lean_object* v_inst_2896_, lean_object* v_inst_2897_, lean_object* v_inst_2898_, lean_object* v_pre_2899_, lean_object* v_post_2900_, uint8_t v_usedLetOnly_2901_, uint8_t v_skipConstInApp_2902_, uint8_t v_skipInstances_2903_, lean_object* v_x_2904_, lean_object* v_x_2905_, lean_object* v_e_2906_, lean_object* v_a_2907_){
_start:
{
lean_object* v___x_2908_; 
v___x_2908_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2896_, v_inst_2897_, v_inst_2898_, v_pre_2899_, v_post_2900_, v_usedLetOnly_2901_, v_skipConstInApp_2902_, v_skipInstances_2903_, v_x_2904_, v_x_2905_, v_e_2906_, v_a_2907_);
return v___x_2908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___boxed(lean_object* v_m_2909_, lean_object* v_inst_2910_, lean_object* v_inst_2911_, lean_object* v_inst_2912_, lean_object* v_pre_2913_, lean_object* v_post_2914_, lean_object* v_usedLetOnly_2915_, lean_object* v_skipConstInApp_2916_, lean_object* v_skipInstances_2917_, lean_object* v_x_2918_, lean_object* v_x_2919_, lean_object* v_e_2920_, lean_object* v_a_2921_){
_start:
{
uint8_t v_usedLetOnly_boxed_2922_; uint8_t v_skipConstInApp_boxed_2923_; uint8_t v_skipInstances_boxed_2924_; lean_object* v_res_2925_; 
v_usedLetOnly_boxed_2922_ = lean_unbox(v_usedLetOnly_2915_);
v_skipConstInApp_boxed_2923_ = lean_unbox(v_skipConstInApp_2916_);
v_skipInstances_boxed_2924_ = lean_unbox(v_skipInstances_2917_);
v_res_2925_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit(v_m_2909_, v_inst_2910_, v_inst_2911_, v_inst_2912_, v_pre_2913_, v_post_2914_, v_usedLetOnly_boxed_2922_, v_skipConstInApp_boxed_2923_, v_skipInstances_boxed_2924_, v_x_2918_, v_x_2919_, v_e_2920_, v_a_2921_);
lean_dec(v_a_2921_);
return v_res_2925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet(lean_object* v_m_2926_, lean_object* v_inst_2927_, lean_object* v_inst_2928_, lean_object* v_inst_2929_, lean_object* v_pre_2930_, lean_object* v_post_2931_, uint8_t v_usedLetOnly_2932_, uint8_t v_skipConstInApp_2933_, uint8_t v_skipInstances_2934_, lean_object* v_x_2935_, lean_object* v_x_2936_, lean_object* v_fvars_2937_, lean_object* v_e_2938_, lean_object* v_a_2939_){
_start:
{
lean_object* v___x_2940_; 
v___x_2940_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2927_, v_inst_2928_, v_inst_2929_, v_pre_2930_, v_post_2931_, v_usedLetOnly_2932_, v_skipConstInApp_2933_, v_skipInstances_2934_, v_x_2935_, v_x_2936_, v_fvars_2937_, v_e_2938_, v_a_2939_);
return v___x_2940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___boxed(lean_object* v_m_2941_, lean_object* v_inst_2942_, lean_object* v_inst_2943_, lean_object* v_inst_2944_, lean_object* v_pre_2945_, lean_object* v_post_2946_, lean_object* v_usedLetOnly_2947_, lean_object* v_skipConstInApp_2948_, lean_object* v_skipInstances_2949_, lean_object* v_x_2950_, lean_object* v_x_2951_, lean_object* v_fvars_2952_, lean_object* v_e_2953_, lean_object* v_a_2954_){
_start:
{
uint8_t v_usedLetOnly_boxed_2955_; uint8_t v_skipConstInApp_boxed_2956_; uint8_t v_skipInstances_boxed_2957_; lean_object* v_res_2958_; 
v_usedLetOnly_boxed_2955_ = lean_unbox(v_usedLetOnly_2947_);
v_skipConstInApp_boxed_2956_ = lean_unbox(v_skipConstInApp_2948_);
v_skipInstances_boxed_2957_ = lean_unbox(v_skipInstances_2949_);
v_res_2958_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet(v_m_2941_, v_inst_2942_, v_inst_2943_, v_inst_2944_, v_pre_2945_, v_post_2946_, v_usedLetOnly_boxed_2955_, v_skipConstInApp_boxed_2956_, v_skipInstances_boxed_2957_, v_x_2950_, v_x_2951_, v_fvars_2952_, v_e_2953_, v_a_2954_);
lean_dec(v_a_2954_);
return v_res_2958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost(lean_object* v_m_2959_, lean_object* v_inst_2960_, lean_object* v_inst_2961_, lean_object* v_inst_2962_, lean_object* v_pre_2963_, lean_object* v_post_2964_, uint8_t v_usedLetOnly_2965_, uint8_t v_skipConstInApp_2966_, uint8_t v_skipInstances_2967_, lean_object* v_x_2968_, lean_object* v_x_2969_, lean_object* v_e_2970_, lean_object* v_a_2971_){
_start:
{
lean_object* v___x_2972_; 
v___x_2972_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2960_, v_inst_2961_, v_inst_2962_, v_pre_2963_, v_post_2964_, v_usedLetOnly_2965_, v_skipConstInApp_2966_, v_skipInstances_2967_, v_x_2968_, v_x_2969_, v_e_2970_, v_a_2971_);
return v___x_2972_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___boxed(lean_object* v_m_2973_, lean_object* v_inst_2974_, lean_object* v_inst_2975_, lean_object* v_inst_2976_, lean_object* v_pre_2977_, lean_object* v_post_2978_, lean_object* v_usedLetOnly_2979_, lean_object* v_skipConstInApp_2980_, lean_object* v_skipInstances_2981_, lean_object* v_x_2982_, lean_object* v_x_2983_, lean_object* v_e_2984_, lean_object* v_a_2985_){
_start:
{
uint8_t v_usedLetOnly_boxed_2986_; uint8_t v_skipConstInApp_boxed_2987_; uint8_t v_skipInstances_boxed_2988_; lean_object* v_res_2989_; 
v_usedLetOnly_boxed_2986_ = lean_unbox(v_usedLetOnly_2979_);
v_skipConstInApp_boxed_2987_ = lean_unbox(v_skipConstInApp_2980_);
v_skipInstances_boxed_2988_ = lean_unbox(v_skipInstances_2981_);
v_res_2989_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost(v_m_2973_, v_inst_2974_, v_inst_2975_, v_inst_2976_, v_pre_2977_, v_post_2978_, v_usedLetOnly_boxed_2986_, v_skipConstInApp_boxed_2987_, v_skipInstances_boxed_2988_, v_x_2982_, v_x_2983_, v_e_2984_, v_a_2985_);
lean_dec(v_a_2985_);
return v_res_2989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda(lean_object* v_m_2990_, lean_object* v_inst_2991_, lean_object* v_inst_2992_, lean_object* v_inst_2993_, lean_object* v_pre_2994_, lean_object* v_post_2995_, uint8_t v_usedLetOnly_2996_, uint8_t v_skipConstInApp_2997_, uint8_t v_skipInstances_2998_, lean_object* v_x_2999_, lean_object* v_x_3000_, lean_object* v_fvars_3001_, lean_object* v_e_3002_, lean_object* v_a_3003_){
_start:
{
lean_object* v___x_3004_; 
v___x_3004_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2991_, v_inst_2992_, v_inst_2993_, v_pre_2994_, v_post_2995_, v_usedLetOnly_2996_, v_skipConstInApp_2997_, v_skipInstances_2998_, v_x_2999_, v_x_3000_, v_fvars_3001_, v_e_3002_, v_a_3003_);
return v___x_3004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___boxed(lean_object* v_m_3005_, lean_object* v_inst_3006_, lean_object* v_inst_3007_, lean_object* v_inst_3008_, lean_object* v_pre_3009_, lean_object* v_post_3010_, lean_object* v_usedLetOnly_3011_, lean_object* v_skipConstInApp_3012_, lean_object* v_skipInstances_3013_, lean_object* v_x_3014_, lean_object* v_x_3015_, lean_object* v_fvars_3016_, lean_object* v_e_3017_, lean_object* v_a_3018_){
_start:
{
uint8_t v_usedLetOnly_boxed_3019_; uint8_t v_skipConstInApp_boxed_3020_; uint8_t v_skipInstances_boxed_3021_; lean_object* v_res_3022_; 
v_usedLetOnly_boxed_3019_ = lean_unbox(v_usedLetOnly_3011_);
v_skipConstInApp_boxed_3020_ = lean_unbox(v_skipConstInApp_3012_);
v_skipInstances_boxed_3021_ = lean_unbox(v_skipInstances_3013_);
v_res_3022_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda(v_m_3005_, v_inst_3006_, v_inst_3007_, v_inst_3008_, v_pre_3009_, v_post_3010_, v_usedLetOnly_boxed_3019_, v_skipConstInApp_boxed_3020_, v_skipInstances_boxed_3021_, v_x_3014_, v_x_3015_, v_fvars_3016_, v_e_3017_, v_a_3018_);
lean_dec(v_a_3018_);
return v_res_3022_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall(lean_object* v_m_3023_, lean_object* v_inst_3024_, lean_object* v_inst_3025_, lean_object* v_inst_3026_, lean_object* v_pre_3027_, lean_object* v_post_3028_, uint8_t v_usedLetOnly_3029_, uint8_t v_skipConstInApp_3030_, uint8_t v_skipInstances_3031_, lean_object* v_x_3032_, lean_object* v_x_3033_, lean_object* v_fvars_3034_, lean_object* v_e_3035_, lean_object* v_a_3036_){
_start:
{
lean_object* v___x_3037_; 
v___x_3037_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_3024_, v_inst_3025_, v_inst_3026_, v_pre_3027_, v_post_3028_, v_usedLetOnly_3029_, v_skipConstInApp_3030_, v_skipInstances_3031_, v_x_3032_, v_x_3033_, v_fvars_3034_, v_e_3035_, v_a_3036_);
return v___x_3037_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___boxed(lean_object* v_m_3038_, lean_object* v_inst_3039_, lean_object* v_inst_3040_, lean_object* v_inst_3041_, lean_object* v_pre_3042_, lean_object* v_post_3043_, lean_object* v_usedLetOnly_3044_, lean_object* v_skipConstInApp_3045_, lean_object* v_skipInstances_3046_, lean_object* v_x_3047_, lean_object* v_x_3048_, lean_object* v_fvars_3049_, lean_object* v_e_3050_, lean_object* v_a_3051_){
_start:
{
uint8_t v_usedLetOnly_boxed_3052_; uint8_t v_skipConstInApp_boxed_3053_; uint8_t v_skipInstances_boxed_3054_; lean_object* v_res_3055_; 
v_usedLetOnly_boxed_3052_ = lean_unbox(v_usedLetOnly_3044_);
v_skipConstInApp_boxed_3053_ = lean_unbox(v_skipConstInApp_3045_);
v_skipInstances_boxed_3054_ = lean_unbox(v_skipInstances_3046_);
v_res_3055_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall(v_m_3038_, v_inst_3039_, v_inst_3040_, v_inst_3041_, v_pre_3042_, v_post_3043_, v_usedLetOnly_boxed_3052_, v_skipConstInApp_boxed_3053_, v_skipInstances_boxed_3054_, v_x_3047_, v_x_3048_, v_fvars_3049_, v_e_3050_, v_a_3051_);
lean_dec(v_a_3051_);
return v_res_3055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__0(lean_object* v_x_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_){
_start:
{
lean_object* v___x_3062_; lean_object* v___x_3063_; 
v___x_3062_ = lean_apply_1(v_x_3056_, lean_box(0));
v___x_3063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3063_, 0, v___x_3062_);
return v___x_3063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__0___boxed(lean_object* v_x_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_){
_start:
{
lean_object* v_res_3070_; 
v_res_3070_ = l_Lean_Meta_transformWithCache___redArg___lam__0(v_x_3064_, v___y_3065_, v___y_3066_, v___y_3067_, v___y_3068_);
lean_dec(v___y_3068_);
lean_dec_ref(v___y_3067_);
lean_dec(v___y_3066_);
lean_dec_ref(v___y_3065_);
return v_res_3070_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__1(lean_object* v_inst_3071_, lean_object* v_00_u03b1_3072_, lean_object* v_x_3073_){
_start:
{
lean_object* v___f_3074_; lean_object* v___x_3075_; 
v___f_3074_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3074_, 0, v_x_3073_);
v___x_3075_ = lean_apply_2(v_inst_3071_, lean_box(0), v___f_3074_);
return v___x_3075_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__4(lean_object* v_toPure_3076_, lean_object* v_x_3077_, lean_object* v_toBind_3078_, lean_object* v_inst_3079_, lean_object* v_inst_3080_, lean_object* v_inst_3081_, lean_object* v_pre_3082_, lean_object* v_post_3083_, uint8_t v_usedLetOnly_3084_, uint8_t v_skipConstInApp_3085_, uint8_t v_skipInstances_3086_, lean_object* v_x_3087_, lean_object* v_input_3088_, lean_object* v_ref_3089_){
_start:
{
lean_object* v___f_3090_; lean_object* v___x_3091_; lean_object* v___x_3092_; 
lean_inc(v_toBind_3078_);
lean_inc(v_x_3077_);
lean_inc(v_ref_3089_);
v___f_3090_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__4), 5, 4);
lean_closure_set(v___f_3090_, 0, v_toPure_3076_);
lean_closure_set(v___f_3090_, 1, v_ref_3089_);
lean_closure_set(v___f_3090_, 2, v_x_3077_);
lean_closure_set(v___f_3090_, 3, v_toBind_3078_);
v___x_3091_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_3079_, v_inst_3080_, v_inst_3081_, v_pre_3082_, v_post_3083_, v_usedLetOnly_3084_, v_skipConstInApp_3085_, v_skipInstances_3086_, v_x_3087_, v_x_3077_, v_input_3088_, v_ref_3089_);
lean_dec(v_ref_3089_);
v___x_3092_ = lean_apply_4(v_toBind_3078_, lean_box(0), lean_box(0), v___x_3091_, v___f_3090_);
return v___x_3092_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__4___boxed(lean_object* v_toPure_3093_, lean_object* v_x_3094_, lean_object* v_toBind_3095_, lean_object* v_inst_3096_, lean_object* v_inst_3097_, lean_object* v_inst_3098_, lean_object* v_pre_3099_, lean_object* v_post_3100_, lean_object* v_usedLetOnly_3101_, lean_object* v_skipConstInApp_3102_, lean_object* v_skipInstances_3103_, lean_object* v_x_3104_, lean_object* v_input_3105_, lean_object* v_ref_3106_){
_start:
{
uint8_t v_usedLetOnly_boxed_3107_; uint8_t v_skipConstInApp_boxed_3108_; uint8_t v_skipInstances_boxed_3109_; lean_object* v_res_3110_; 
v_usedLetOnly_boxed_3107_ = lean_unbox(v_usedLetOnly_3101_);
v_skipConstInApp_boxed_3108_ = lean_unbox(v_skipConstInApp_3102_);
v_skipInstances_boxed_3109_ = lean_unbox(v_skipInstances_3103_);
v_res_3110_ = l_Lean_Meta_transformWithCache___redArg___lam__4(v_toPure_3093_, v_x_3094_, v_toBind_3095_, v_inst_3096_, v_inst_3097_, v_inst_3098_, v_pre_3099_, v_post_3100_, v_usedLetOnly_boxed_3107_, v_skipConstInApp_boxed_3108_, v_skipInstances_boxed_3109_, v_x_3104_, v_input_3105_, v_ref_3106_);
return v_res_3110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg(lean_object* v_inst_3111_, lean_object* v_inst_3112_, lean_object* v_inst_3113_, lean_object* v_input_3114_, lean_object* v_cache_3115_, lean_object* v_pre_3116_, lean_object* v_post_3117_, uint8_t v_usedLetOnly_3118_, uint8_t v_skipConstInApp_3119_, uint8_t v_skipInstances_3120_){
_start:
{
lean_object* v_x_3121_; lean_object* v_toApplicative_3122_; lean_object* v_toBind_3123_; lean_object* v_toPure_3124_; lean_object* v_x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___x_3130_; lean_object* v___f_3131_; lean_object* v___x_3132_; 
v_x_3121_ = lean_box(0);
v_toApplicative_3122_ = lean_ctor_get(v_inst_3111_, 0);
v_toBind_3123_ = lean_ctor_get(v_inst_3111_, 1);
lean_inc_n(v_toBind_3123_, 2);
v_toPure_3124_ = lean_ctor_get(v_toApplicative_3122_, 1);
lean_inc(v_toPure_3124_);
lean_inc_n(v_inst_3112_, 2);
v_x_3125_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__1), 3, 1);
lean_closure_set(v_x_3125_, 0, v_inst_3112_);
v___x_3126_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_3126_, 0, lean_box(0));
lean_closure_set(v___x_3126_, 1, lean_box(0));
lean_closure_set(v___x_3126_, 2, v_cache_3115_);
v___x_3127_ = l_Lean_Meta_transformWithCache___redArg___lam__1(v_inst_3112_, lean_box(0), v___x_3126_);
v___x_3128_ = lean_box(v_usedLetOnly_3118_);
v___x_3129_ = lean_box(v_skipConstInApp_3119_);
v___x_3130_ = lean_box(v_skipInstances_3120_);
v___f_3131_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__4___boxed), 14, 13);
lean_closure_set(v___f_3131_, 0, v_toPure_3124_);
lean_closure_set(v___f_3131_, 1, v_x_3125_);
lean_closure_set(v___f_3131_, 2, v_toBind_3123_);
lean_closure_set(v___f_3131_, 3, v_inst_3111_);
lean_closure_set(v___f_3131_, 4, v_inst_3112_);
lean_closure_set(v___f_3131_, 5, v_inst_3113_);
lean_closure_set(v___f_3131_, 6, v_pre_3116_);
lean_closure_set(v___f_3131_, 7, v_post_3117_);
lean_closure_set(v___f_3131_, 8, v___x_3128_);
lean_closure_set(v___f_3131_, 9, v___x_3129_);
lean_closure_set(v___f_3131_, 10, v___x_3130_);
lean_closure_set(v___f_3131_, 11, v_x_3121_);
lean_closure_set(v___f_3131_, 12, v_input_3114_);
v___x_3132_ = lean_apply_4(v_toBind_3123_, lean_box(0), lean_box(0), v___x_3127_, v___f_3131_);
return v___x_3132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___boxed(lean_object* v_inst_3133_, lean_object* v_inst_3134_, lean_object* v_inst_3135_, lean_object* v_input_3136_, lean_object* v_cache_3137_, lean_object* v_pre_3138_, lean_object* v_post_3139_, lean_object* v_usedLetOnly_3140_, lean_object* v_skipConstInApp_3141_, lean_object* v_skipInstances_3142_){
_start:
{
uint8_t v_usedLetOnly_boxed_3143_; uint8_t v_skipConstInApp_boxed_3144_; uint8_t v_skipInstances_boxed_3145_; lean_object* v_res_3146_; 
v_usedLetOnly_boxed_3143_ = lean_unbox(v_usedLetOnly_3140_);
v_skipConstInApp_boxed_3144_ = lean_unbox(v_skipConstInApp_3141_);
v_skipInstances_boxed_3145_ = lean_unbox(v_skipInstances_3142_);
v_res_3146_ = l_Lean_Meta_transformWithCache___redArg(v_inst_3133_, v_inst_3134_, v_inst_3135_, v_input_3136_, v_cache_3137_, v_pre_3138_, v_post_3139_, v_usedLetOnly_boxed_3143_, v_skipConstInApp_boxed_3144_, v_skipInstances_boxed_3145_);
return v_res_3146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache(lean_object* v_m_3147_, lean_object* v_inst_3148_, lean_object* v_inst_3149_, lean_object* v_inst_3150_, lean_object* v_input_3151_, lean_object* v_cache_3152_, lean_object* v_pre_3153_, lean_object* v_post_3154_, uint8_t v_usedLetOnly_3155_, uint8_t v_skipConstInApp_3156_, uint8_t v_skipInstances_3157_){
_start:
{
lean_object* v_x_3158_; lean_object* v_toApplicative_3159_; lean_object* v_toBind_3160_; lean_object* v_toPure_3161_; lean_object* v_x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3167_; lean_object* v___f_3168_; lean_object* v___x_3169_; 
v_x_3158_ = lean_box(0);
v_toApplicative_3159_ = lean_ctor_get(v_inst_3148_, 0);
v_toBind_3160_ = lean_ctor_get(v_inst_3148_, 1);
lean_inc_n(v_toBind_3160_, 2);
v_toPure_3161_ = lean_ctor_get(v_toApplicative_3159_, 1);
lean_inc(v_toPure_3161_);
lean_inc_n(v_inst_3149_, 2);
v_x_3162_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__1), 3, 1);
lean_closure_set(v_x_3162_, 0, v_inst_3149_);
v___x_3163_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_3163_, 0, lean_box(0));
lean_closure_set(v___x_3163_, 1, lean_box(0));
lean_closure_set(v___x_3163_, 2, v_cache_3152_);
v___x_3164_ = l_Lean_Meta_transformWithCache___redArg___lam__1(v_inst_3149_, lean_box(0), v___x_3163_);
v___x_3165_ = lean_box(v_usedLetOnly_3155_);
v___x_3166_ = lean_box(v_skipConstInApp_3156_);
v___x_3167_ = lean_box(v_skipInstances_3157_);
v___f_3168_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__4___boxed), 14, 13);
lean_closure_set(v___f_3168_, 0, v_toPure_3161_);
lean_closure_set(v___f_3168_, 1, v_x_3162_);
lean_closure_set(v___f_3168_, 2, v_toBind_3160_);
lean_closure_set(v___f_3168_, 3, v_inst_3148_);
lean_closure_set(v___f_3168_, 4, v_inst_3149_);
lean_closure_set(v___f_3168_, 5, v_inst_3150_);
lean_closure_set(v___f_3168_, 6, v_pre_3153_);
lean_closure_set(v___f_3168_, 7, v_post_3154_);
lean_closure_set(v___f_3168_, 8, v___x_3165_);
lean_closure_set(v___f_3168_, 9, v___x_3166_);
lean_closure_set(v___f_3168_, 10, v___x_3167_);
lean_closure_set(v___f_3168_, 11, v_x_3158_);
lean_closure_set(v___f_3168_, 12, v_input_3151_);
v___x_3169_ = lean_apply_4(v_toBind_3160_, lean_box(0), lean_box(0), v___x_3164_, v___f_3168_);
return v___x_3169_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___boxed(lean_object* v_m_3170_, lean_object* v_inst_3171_, lean_object* v_inst_3172_, lean_object* v_inst_3173_, lean_object* v_input_3174_, lean_object* v_cache_3175_, lean_object* v_pre_3176_, lean_object* v_post_3177_, lean_object* v_usedLetOnly_3178_, lean_object* v_skipConstInApp_3179_, lean_object* v_skipInstances_3180_){
_start:
{
uint8_t v_usedLetOnly_boxed_3181_; uint8_t v_skipConstInApp_boxed_3182_; uint8_t v_skipInstances_boxed_3183_; lean_object* v_res_3184_; 
v_usedLetOnly_boxed_3181_ = lean_unbox(v_usedLetOnly_3178_);
v_skipConstInApp_boxed_3182_ = lean_unbox(v_skipConstInApp_3179_);
v_skipInstances_boxed_3183_ = lean_unbox(v_skipInstances_3180_);
v_res_3184_ = l_Lean_Meta_transformWithCache(v_m_3170_, v_inst_3171_, v_inst_3172_, v_inst_3173_, v_input_3174_, v_cache_3175_, v_pre_3176_, v_post_3177_, v_usedLetOnly_boxed_3181_, v_skipConstInApp_boxed_3182_, v_skipInstances_boxed_3183_);
return v_res_3184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___lam__5(lean_object* v_toPure_3185_, lean_object* v_x_3186_, lean_object* v_toBind_3187_, lean_object* v_inst_3188_, lean_object* v_inst_3189_, lean_object* v_inst_3190_, lean_object* v_pre_3191_, lean_object* v_post_3192_, uint8_t v_usedLetOnly_3193_, uint8_t v_skipConstInApp_3194_, uint8_t v___x_3195_, lean_object* v_x_3196_, lean_object* v_input_3197_, lean_object* v_ref_3198_){
_start:
{
lean_object* v___f_3199_; lean_object* v___x_3200_; lean_object* v___x_3201_; 
lean_inc(v_toBind_3187_);
lean_inc(v_x_3186_);
lean_inc(v_ref_3198_);
v___f_3199_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__4), 5, 4);
lean_closure_set(v___f_3199_, 0, v_toPure_3185_);
lean_closure_set(v___f_3199_, 1, v_ref_3198_);
lean_closure_set(v___f_3199_, 2, v_x_3186_);
lean_closure_set(v___f_3199_, 3, v_toBind_3187_);
v___x_3200_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_3188_, v_inst_3189_, v_inst_3190_, v_pre_3191_, v_post_3192_, v_usedLetOnly_3193_, v_skipConstInApp_3194_, v___x_3195_, v_x_3196_, v_x_3186_, v_input_3197_, v_ref_3198_);
lean_dec(v_ref_3198_);
v___x_3201_ = lean_apply_4(v_toBind_3187_, lean_box(0), lean_box(0), v___x_3200_, v___f_3199_);
return v___x_3201_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___lam__5___boxed(lean_object* v_toPure_3202_, lean_object* v_x_3203_, lean_object* v_toBind_3204_, lean_object* v_inst_3205_, lean_object* v_inst_3206_, lean_object* v_inst_3207_, lean_object* v_pre_3208_, lean_object* v_post_3209_, lean_object* v_usedLetOnly_3210_, lean_object* v_skipConstInApp_3211_, lean_object* v___x_3212_, lean_object* v_x_3213_, lean_object* v_input_3214_, lean_object* v_ref_3215_){
_start:
{
uint8_t v_usedLetOnly_boxed_3216_; uint8_t v_skipConstInApp_boxed_3217_; uint8_t v___x_115__boxed_3218_; lean_object* v_res_3219_; 
v_usedLetOnly_boxed_3216_ = lean_unbox(v_usedLetOnly_3210_);
v_skipConstInApp_boxed_3217_ = lean_unbox(v_skipConstInApp_3211_);
v___x_115__boxed_3218_ = lean_unbox(v___x_3212_);
v_res_3219_ = l_Lean_Meta_transform___redArg___lam__5(v_toPure_3202_, v_x_3203_, v_toBind_3204_, v_inst_3205_, v_inst_3206_, v_inst_3207_, v_pre_3208_, v_post_3209_, v_usedLetOnly_boxed_3216_, v_skipConstInApp_boxed_3217_, v___x_115__boxed_3218_, v_x_3213_, v_input_3214_, v_ref_3215_);
return v_res_3219_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg(lean_object* v_inst_3220_, lean_object* v_inst_3221_, lean_object* v_inst_3222_, lean_object* v_input_3223_, lean_object* v_pre_3224_, lean_object* v_post_3225_, uint8_t v_usedLetOnly_3226_, uint8_t v_skipConstInApp_3227_){
_start:
{
lean_object* v_toApplicative_3228_; lean_object* v_toBind_3229_; lean_object* v_x_3230_; lean_object* v_toPure_3231_; lean_object* v_x_3232_; uint8_t v___x_3233_; lean_object* v___x_3234_; lean_object* v___x_3235_; lean_object* v___f_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___f_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; 
v_toApplicative_3228_ = lean_ctor_get(v_inst_3220_, 0);
v_toBind_3229_ = lean_ctor_get(v_inst_3220_, 1);
lean_inc_n(v_toBind_3229_, 3);
v_x_3230_ = lean_box(0);
v_toPure_3231_ = lean_ctor_get(v_toApplicative_3228_, 1);
lean_inc_n(v_toPure_3231_, 2);
lean_inc_n(v_inst_3221_, 2);
v_x_3232_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__1), 3, 1);
lean_closure_set(v_x_3232_, 0, v_inst_3221_);
v___x_3233_ = 0;
v___x_3234_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__2, &l_Lean_Core_transform___redArg___closed__2_once, _init_l_Lean_Core_transform___redArg___closed__2);
v___x_3235_ = l_Lean_Meta_transformWithCache___redArg___lam__1(v_inst_3221_, lean_box(0), v___x_3234_);
v___f_3236_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3236_, 0, v_toPure_3231_);
v___x_3237_ = lean_box(v_usedLetOnly_3226_);
v___x_3238_ = lean_box(v_skipConstInApp_3227_);
v___x_3239_ = lean_box(v___x_3233_);
v___f_3240_ = lean_alloc_closure((void*)(l_Lean_Meta_transform___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_3240_, 0, v_toPure_3231_);
lean_closure_set(v___f_3240_, 1, v_x_3232_);
lean_closure_set(v___f_3240_, 2, v_toBind_3229_);
lean_closure_set(v___f_3240_, 3, v_inst_3220_);
lean_closure_set(v___f_3240_, 4, v_inst_3221_);
lean_closure_set(v___f_3240_, 5, v_inst_3222_);
lean_closure_set(v___f_3240_, 6, v_pre_3224_);
lean_closure_set(v___f_3240_, 7, v_post_3225_);
lean_closure_set(v___f_3240_, 8, v___x_3237_);
lean_closure_set(v___f_3240_, 9, v___x_3238_);
lean_closure_set(v___f_3240_, 10, v___x_3239_);
lean_closure_set(v___f_3240_, 11, v_x_3230_);
lean_closure_set(v___f_3240_, 12, v_input_3223_);
v___x_3241_ = lean_apply_4(v_toBind_3229_, lean_box(0), lean_box(0), v___x_3235_, v___f_3240_);
v___x_3242_ = lean_apply_4(v_toBind_3229_, lean_box(0), lean_box(0), v___x_3241_, v___f_3236_);
return v___x_3242_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___boxed(lean_object* v_inst_3243_, lean_object* v_inst_3244_, lean_object* v_inst_3245_, lean_object* v_input_3246_, lean_object* v_pre_3247_, lean_object* v_post_3248_, lean_object* v_usedLetOnly_3249_, lean_object* v_skipConstInApp_3250_){
_start:
{
uint8_t v_usedLetOnly_boxed_3251_; uint8_t v_skipConstInApp_boxed_3252_; lean_object* v_res_3253_; 
v_usedLetOnly_boxed_3251_ = lean_unbox(v_usedLetOnly_3249_);
v_skipConstInApp_boxed_3252_ = lean_unbox(v_skipConstInApp_3250_);
v_res_3253_ = l_Lean_Meta_transform___redArg(v_inst_3243_, v_inst_3244_, v_inst_3245_, v_input_3246_, v_pre_3247_, v_post_3248_, v_usedLetOnly_boxed_3251_, v_skipConstInApp_boxed_3252_);
return v_res_3253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform(lean_object* v_m_3254_, lean_object* v_inst_3255_, lean_object* v_inst_3256_, lean_object* v_inst_3257_, lean_object* v_input_3258_, lean_object* v_pre_3259_, lean_object* v_post_3260_, uint8_t v_usedLetOnly_3261_, uint8_t v_skipConstInApp_3262_){
_start:
{
lean_object* v___x_3263_; 
v___x_3263_ = l_Lean_Meta_transform___redArg(v_inst_3255_, v_inst_3256_, v_inst_3257_, v_input_3258_, v_pre_3259_, v_post_3260_, v_usedLetOnly_3261_, v_skipConstInApp_3262_);
return v___x_3263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___boxed(lean_object* v_m_3264_, lean_object* v_inst_3265_, lean_object* v_inst_3266_, lean_object* v_inst_3267_, lean_object* v_input_3268_, lean_object* v_pre_3269_, lean_object* v_post_3270_, lean_object* v_usedLetOnly_3271_, lean_object* v_skipConstInApp_3272_){
_start:
{
uint8_t v_usedLetOnly_boxed_3273_; uint8_t v_skipConstInApp_boxed_3274_; lean_object* v_res_3275_; 
v_usedLetOnly_boxed_3273_ = lean_unbox(v_usedLetOnly_3271_);
v_skipConstInApp_boxed_3274_ = lean_unbox(v_skipConstInApp_3272_);
v_res_3275_ = l_Lean_Meta_transform(v_m_3264_, v_inst_3265_, v_inst_3266_, v_inst_3267_, v_input_3268_, v_pre_3269_, v_post_3270_, v_usedLetOnly_boxed_3273_, v_skipConstInApp_boxed_3274_);
return v_res_3275_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(lean_object* v_e_3276_, lean_object* v___y_3277_){
_start:
{
uint8_t v___x_3279_; 
v___x_3279_ = l_Lean_Expr_hasMVar(v_e_3276_);
if (v___x_3279_ == 0)
{
lean_object* v___x_3280_; 
v___x_3280_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3280_, 0, v_e_3276_);
return v___x_3280_;
}
else
{
lean_object* v___x_3281_; lean_object* v_mctx_3282_; lean_object* v___x_3283_; lean_object* v_fst_3284_; lean_object* v_snd_3285_; lean_object* v___x_3286_; lean_object* v_cache_3287_; lean_object* v_zetaDeltaFVarIds_3288_; lean_object* v_postponed_3289_; lean_object* v_diag_3290_; lean_object* v___x_3292_; uint8_t v_isShared_3293_; uint8_t v_isSharedCheck_3299_; 
v___x_3281_ = lean_st_ref_get(v___y_3277_);
v_mctx_3282_ = lean_ctor_get(v___x_3281_, 0);
lean_inc_ref(v_mctx_3282_);
lean_dec(v___x_3281_);
v___x_3283_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_3276_, v_mctx_3282_);
v_fst_3284_ = lean_ctor_get(v___x_3283_, 0);
lean_inc(v_fst_3284_);
v_snd_3285_ = lean_ctor_get(v___x_3283_, 1);
lean_inc(v_snd_3285_);
lean_dec_ref(v___x_3283_);
v___x_3286_ = lean_st_ref_take(v___y_3277_);
v_cache_3287_ = lean_ctor_get(v___x_3286_, 1);
v_zetaDeltaFVarIds_3288_ = lean_ctor_get(v___x_3286_, 2);
v_postponed_3289_ = lean_ctor_get(v___x_3286_, 3);
v_diag_3290_ = lean_ctor_get(v___x_3286_, 4);
v_isSharedCheck_3299_ = !lean_is_exclusive(v___x_3286_);
if (v_isSharedCheck_3299_ == 0)
{
lean_object* v_unused_3300_; 
v_unused_3300_ = lean_ctor_get(v___x_3286_, 0);
lean_dec(v_unused_3300_);
v___x_3292_ = v___x_3286_;
v_isShared_3293_ = v_isSharedCheck_3299_;
goto v_resetjp_3291_;
}
else
{
lean_inc(v_diag_3290_);
lean_inc(v_postponed_3289_);
lean_inc(v_zetaDeltaFVarIds_3288_);
lean_inc(v_cache_3287_);
lean_dec(v___x_3286_);
v___x_3292_ = lean_box(0);
v_isShared_3293_ = v_isSharedCheck_3299_;
goto v_resetjp_3291_;
}
v_resetjp_3291_:
{
lean_object* v___x_3295_; 
if (v_isShared_3293_ == 0)
{
lean_ctor_set(v___x_3292_, 0, v_snd_3285_);
v___x_3295_ = v___x_3292_;
goto v_reusejp_3294_;
}
else
{
lean_object* v_reuseFailAlloc_3298_; 
v_reuseFailAlloc_3298_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3298_, 0, v_snd_3285_);
lean_ctor_set(v_reuseFailAlloc_3298_, 1, v_cache_3287_);
lean_ctor_set(v_reuseFailAlloc_3298_, 2, v_zetaDeltaFVarIds_3288_);
lean_ctor_set(v_reuseFailAlloc_3298_, 3, v_postponed_3289_);
lean_ctor_set(v_reuseFailAlloc_3298_, 4, v_diag_3290_);
v___x_3295_ = v_reuseFailAlloc_3298_;
goto v_reusejp_3294_;
}
v_reusejp_3294_:
{
lean_object* v___x_3296_; lean_object* v___x_3297_; 
v___x_3296_ = lean_st_ref_put(v___y_3277_, v___x_3295_);
v___x_3297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3297_, 0, v_fst_3284_);
return v___x_3297_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg___boxed(lean_object* v_e_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_){
_start:
{
lean_object* v_res_3304_; 
v_res_3304_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_e_3301_, v___y_3302_);
lean_dec(v___y_3302_);
return v_res_3304_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0(lean_object* v_e_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_, lean_object* v___y_3309_){
_start:
{
lean_object* v___x_3311_; 
v___x_3311_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_e_3305_, v___y_3307_);
return v___x_3311_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___boxed(lean_object* v_e_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_){
_start:
{
lean_object* v_res_3318_; 
v_res_3318_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0(v_e_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_);
lean_dec(v___y_3316_);
lean_dec_ref(v___y_3315_);
lean_dec(v___y_3314_);
lean_dec_ref(v___y_3313_);
return v_res_3318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__0(uint8_t v_zetaHave_3319_, lean_object* v___x_3320_, uint8_t v_zetaDelta_3321_, lean_object* v_fvarId_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_){
_start:
{
lean_object* v___x_3328_; 
v___x_3328_ = l_Lean_FVarId_findDecl_x3f___redArg(v_fvarId_3322_, v___y_3323_);
if (lean_ptr_tag(v___x_3328_) == 0)
{
lean_object* v_a_3329_; lean_object* v___x_3331_; uint8_t v_isShared_3332_; uint8_t v_isSharedCheck_3357_; 
v_a_3329_ = lean_ctor_get(v___x_3328_, 0);
v_isSharedCheck_3357_ = !lean_is_exclusive(v___x_3328_);
if (v_isSharedCheck_3357_ == 0)
{
v___x_3331_ = v___x_3328_;
v_isShared_3332_ = v_isSharedCheck_3357_;
goto v_resetjp_3330_;
}
else
{
lean_inc(v_a_3329_);
lean_dec(v___x_3328_);
v___x_3331_ = lean_box(0);
v_isShared_3332_ = v_isSharedCheck_3357_;
goto v_resetjp_3330_;
}
v_resetjp_3330_:
{
if (lean_obj_tag(v_a_3329_) == 1)
{
lean_object* v_val_3333_; lean_object* v___x_3335_; uint8_t v_isShared_3336_; uint8_t v_isSharedCheck_3352_; 
v_val_3333_ = lean_ctor_get(v_a_3329_, 0);
v_isSharedCheck_3352_ = !lean_is_exclusive(v_a_3329_);
if (v_isSharedCheck_3352_ == 0)
{
v___x_3335_ = v_a_3329_;
v_isShared_3336_ = v_isSharedCheck_3352_;
goto v_resetjp_3334_;
}
else
{
lean_inc(v_val_3333_);
lean_dec(v_a_3329_);
v___x_3335_ = lean_box(0);
v_isShared_3336_ = v_isSharedCheck_3352_;
goto v_resetjp_3334_;
}
v_resetjp_3334_:
{
uint8_t v___y_3338_; 
if (v_zetaDelta_3321_ == 0)
{
lean_object* v___x_3346_; uint8_t v___x_3347_; 
v___x_3346_ = l_Lean_LocalDecl_index(v_val_3333_);
v___x_3347_ = lean_nat_dec_lt(v___x_3346_, v___x_3320_);
lean_dec(v___x_3346_);
if (v___x_3347_ == 0)
{
lean_del_object(v___x_3335_);
goto v___jp_3343_;
}
else
{
lean_object* v___x_3348_; lean_object* v___x_3350_; 
lean_dec(v_val_3333_);
lean_del_object(v___x_3331_);
v___x_3348_ = lean_box(0);
if (v_isShared_3336_ == 0)
{
lean_ctor_set_tag(v___x_3335_, 0);
lean_ctor_set(v___x_3335_, 0, v___x_3348_);
v___x_3350_ = v___x_3335_;
goto v_reusejp_3349_;
}
else
{
lean_object* v_reuseFailAlloc_3351_; 
v_reuseFailAlloc_3351_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3351_, 0, v___x_3348_);
v___x_3350_ = v_reuseFailAlloc_3351_;
goto v_reusejp_3349_;
}
v_reusejp_3349_:
{
return v___x_3350_;
}
}
}
else
{
lean_del_object(v___x_3335_);
goto v___jp_3343_;
}
v___jp_3337_:
{
lean_object* v___x_3339_; lean_object* v___x_3341_; 
v___x_3339_ = l_Lean_LocalDecl_value_x3f(v_val_3333_, v___y_3338_);
lean_dec(v_val_3333_);
if (v_isShared_3332_ == 0)
{
lean_ctor_set(v___x_3331_, 0, v___x_3339_);
v___x_3341_ = v___x_3331_;
goto v_reusejp_3340_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v___x_3339_);
v___x_3341_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3340_;
}
v_reusejp_3340_:
{
return v___x_3341_;
}
}
v___jp_3343_:
{
if (v_zetaHave_3319_ == 0)
{
v___y_3338_ = v_zetaHave_3319_;
goto v___jp_3337_;
}
else
{
lean_object* v___x_3344_; uint8_t v___x_3345_; 
v___x_3344_ = l_Lean_LocalDecl_index(v_val_3333_);
v___x_3345_ = lean_nat_dec_le(v___x_3320_, v___x_3344_);
lean_dec(v___x_3344_);
v___y_3338_ = v___x_3345_;
goto v___jp_3337_;
}
}
}
}
else
{
lean_object* v___x_3353_; lean_object* v___x_3355_; 
lean_dec(v_a_3329_);
v___x_3353_ = lean_box(0);
if (v_isShared_3332_ == 0)
{
lean_ctor_set(v___x_3331_, 0, v___x_3353_);
v___x_3355_ = v___x_3331_;
goto v_reusejp_3354_;
}
else
{
lean_object* v_reuseFailAlloc_3356_; 
v_reuseFailAlloc_3356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3356_, 0, v___x_3353_);
v___x_3355_ = v_reuseFailAlloc_3356_;
goto v_reusejp_3354_;
}
v_reusejp_3354_:
{
return v___x_3355_;
}
}
}
}
else
{
lean_object* v_a_3358_; lean_object* v___x_3360_; uint8_t v_isShared_3361_; uint8_t v_isSharedCheck_3365_; 
v_a_3358_ = lean_ctor_get(v___x_3328_, 0);
v_isSharedCheck_3365_ = !lean_is_exclusive(v___x_3328_);
if (v_isSharedCheck_3365_ == 0)
{
v___x_3360_ = v___x_3328_;
v_isShared_3361_ = v_isSharedCheck_3365_;
goto v_resetjp_3359_;
}
else
{
lean_inc(v_a_3358_);
lean_dec(v___x_3328_);
v___x_3360_ = lean_box(0);
v_isShared_3361_ = v_isSharedCheck_3365_;
goto v_resetjp_3359_;
}
v_resetjp_3359_:
{
lean_object* v___x_3363_; 
if (v_isShared_3361_ == 0)
{
v___x_3363_ = v___x_3360_;
goto v_reusejp_3362_;
}
else
{
lean_object* v_reuseFailAlloc_3364_; 
v_reuseFailAlloc_3364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3364_, 0, v_a_3358_);
v___x_3363_ = v_reuseFailAlloc_3364_;
goto v_reusejp_3362_;
}
v_reusejp_3362_:
{
return v___x_3363_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__0___boxed(lean_object* v_zetaHave_3366_, lean_object* v___x_3367_, lean_object* v_zetaDelta_3368_, lean_object* v_fvarId_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_){
_start:
{
uint8_t v_zetaHave_boxed_3375_; uint8_t v_zetaDelta_boxed_3376_; lean_object* v_res_3377_; 
v_zetaHave_boxed_3375_ = lean_unbox(v_zetaHave_3366_);
v_zetaDelta_boxed_3376_ = lean_unbox(v_zetaDelta_3368_);
v_res_3377_ = l_Lean_Meta_zetaReduce___lam__0(v_zetaHave_boxed_3375_, v___x_3367_, v_zetaDelta_boxed_3376_, v_fvarId_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_);
lean_dec(v___y_3373_);
lean_dec_ref(v___y_3372_);
lean_dec(v___y_3371_);
lean_dec_ref(v___y_3370_);
lean_dec(v_fvarId_3369_);
lean_dec(v___x_3367_);
return v_res_3377_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__1(lean_object* v_e_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_){
_start:
{
lean_object* v___x_3384_; lean_object* v___x_3385_; 
v___x_3384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3384_, 0, v_e_3378_);
v___x_3385_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3385_, 0, v___x_3384_);
return v___x_3385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__1___boxed(lean_object* v_e_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_){
_start:
{
lean_object* v_res_3392_; 
v_res_3392_ = l_Lean_Meta_zetaReduce___lam__1(v_e_3386_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_);
lean_dec(v___y_3390_);
lean_dec_ref(v___y_3389_);
lean_dec(v___y_3388_);
lean_dec_ref(v___y_3387_);
return v_res_3392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__2(lean_object* v___f_3393_, lean_object* v_e_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_){
_start:
{
if (lean_ptr_tag(v_e_3394_) == 1)
{
lean_object* v_fvarId_3400_; lean_object* v___x_3401_; 
v_fvarId_3400_ = lean_ctor_get(v_e_3394_, 0);
lean_inc(v___y_3398_);
lean_inc_ref(v___y_3397_);
lean_inc(v___y_3396_);
lean_inc_ref(v___y_3395_);
lean_inc(v_fvarId_3400_);
v___x_3401_ = lean_apply_6(v___f_3393_, v_fvarId_3400_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, lean_box(0));
if (lean_ptr_tag(v___x_3401_) == 0)
{
lean_object* v_a_3402_; lean_object* v___x_3404_; uint8_t v_isShared_3405_; uint8_t v_isSharedCheck_3427_; 
v_a_3402_ = lean_ctor_get(v___x_3401_, 0);
v_isSharedCheck_3427_ = !lean_is_exclusive(v___x_3401_);
if (v_isSharedCheck_3427_ == 0)
{
v___x_3404_ = v___x_3401_;
v_isShared_3405_ = v_isSharedCheck_3427_;
goto v_resetjp_3403_;
}
else
{
lean_inc(v_a_3402_);
lean_dec(v___x_3401_);
v___x_3404_ = lean_box(0);
v_isShared_3405_ = v_isSharedCheck_3427_;
goto v_resetjp_3403_;
}
v_resetjp_3403_:
{
if (lean_obj_tag(v_a_3402_) == 1)
{
lean_object* v_val_3406_; lean_object* v___x_3408_; uint8_t v_isShared_3409_; uint8_t v_isSharedCheck_3422_; 
lean_del_object(v___x_3404_);
lean_dec_ref_known(v_e_3394_, 1);
v_val_3406_ = lean_ctor_get(v_a_3402_, 0);
v_isSharedCheck_3422_ = !lean_is_exclusive(v_a_3402_);
if (v_isSharedCheck_3422_ == 0)
{
v___x_3408_ = v_a_3402_;
v_isShared_3409_ = v_isSharedCheck_3422_;
goto v_resetjp_3407_;
}
else
{
lean_inc(v_val_3406_);
lean_dec(v_a_3402_);
v___x_3408_ = lean_box(0);
v_isShared_3409_ = v_isSharedCheck_3422_;
goto v_resetjp_3407_;
}
v_resetjp_3407_:
{
lean_object* v___x_3410_; lean_object* v_a_3411_; lean_object* v___x_3413_; uint8_t v_isShared_3414_; uint8_t v_isSharedCheck_3421_; 
v___x_3410_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_val_3406_, v___y_3396_);
v_a_3411_ = lean_ctor_get(v___x_3410_, 0);
v_isSharedCheck_3421_ = !lean_is_exclusive(v___x_3410_);
if (v_isSharedCheck_3421_ == 0)
{
v___x_3413_ = v___x_3410_;
v_isShared_3414_ = v_isSharedCheck_3421_;
goto v_resetjp_3412_;
}
else
{
lean_inc(v_a_3411_);
lean_dec(v___x_3410_);
v___x_3413_ = lean_box(0);
v_isShared_3414_ = v_isSharedCheck_3421_;
goto v_resetjp_3412_;
}
v_resetjp_3412_:
{
lean_object* v___x_3416_; 
if (v_isShared_3409_ == 0)
{
lean_ctor_set(v___x_3408_, 0, v_a_3411_);
v___x_3416_ = v___x_3408_;
goto v_reusejp_3415_;
}
else
{
lean_object* v_reuseFailAlloc_3420_; 
v_reuseFailAlloc_3420_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3420_, 0, v_a_3411_);
v___x_3416_ = v_reuseFailAlloc_3420_;
goto v_reusejp_3415_;
}
v_reusejp_3415_:
{
lean_object* v___x_3418_; 
if (v_isShared_3414_ == 0)
{
lean_ctor_set(v___x_3413_, 0, v___x_3416_);
v___x_3418_ = v___x_3413_;
goto v_reusejp_3417_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v___x_3416_);
v___x_3418_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3417_;
}
v_reusejp_3417_:
{
return v___x_3418_;
}
}
}
}
}
else
{
lean_object* v___x_3423_; lean_object* v___x_3425_; 
lean_dec(v_a_3402_);
v___x_3423_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3423_, 0, v_e_3394_);
if (v_isShared_3405_ == 0)
{
lean_ctor_set(v___x_3404_, 0, v___x_3423_);
v___x_3425_ = v___x_3404_;
goto v_reusejp_3424_;
}
else
{
lean_object* v_reuseFailAlloc_3426_; 
v_reuseFailAlloc_3426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3426_, 0, v___x_3423_);
v___x_3425_ = v_reuseFailAlloc_3426_;
goto v_reusejp_3424_;
}
v_reusejp_3424_:
{
return v___x_3425_;
}
}
}
}
else
{
lean_object* v_a_3428_; lean_object* v___x_3430_; uint8_t v_isShared_3431_; uint8_t v_isSharedCheck_3435_; 
lean_dec_ref_known(v_e_3394_, 1);
v_a_3428_ = lean_ctor_get(v___x_3401_, 0);
v_isSharedCheck_3435_ = !lean_is_exclusive(v___x_3401_);
if (v_isSharedCheck_3435_ == 0)
{
v___x_3430_ = v___x_3401_;
v_isShared_3431_ = v_isSharedCheck_3435_;
goto v_resetjp_3429_;
}
else
{
lean_inc(v_a_3428_);
lean_dec(v___x_3401_);
v___x_3430_ = lean_box(0);
v_isShared_3431_ = v_isSharedCheck_3435_;
goto v_resetjp_3429_;
}
v_resetjp_3429_:
{
lean_object* v___x_3433_; 
if (v_isShared_3431_ == 0)
{
v___x_3433_ = v___x_3430_;
goto v_reusejp_3432_;
}
else
{
lean_object* v_reuseFailAlloc_3434_; 
v_reuseFailAlloc_3434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3434_, 0, v_a_3428_);
v___x_3433_ = v_reuseFailAlloc_3434_;
goto v_reusejp_3432_;
}
v_reusejp_3432_:
{
return v___x_3433_;
}
}
}
}
else
{
lean_object* v___x_3436_; lean_object* v___x_3437_; 
lean_dec_ref(v_e_3394_);
lean_dec_ref(v___f_3393_);
v___x_3436_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_3437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3437_, 0, v___x_3436_);
return v___x_3437_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__2___boxed(lean_object* v___f_3438_, lean_object* v_e_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_){
_start:
{
lean_object* v_res_3445_; 
v_res_3445_ = l_Lean_Meta_zetaReduce___lam__2(v___f_3438_, v_e_3439_, v___y_3440_, v___y_3441_, v___y_3442_, v___y_3443_);
lean_dec(v___y_3443_);
lean_dec_ref(v___y_3442_);
lean_dec(v___y_3441_);
lean_dec_ref(v___y_3440_);
return v_res_3445_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__4(lean_object* v___f_3446_, lean_object* v_e_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_){
_start:
{
lean_object* v___x_3453_; 
v___x_3453_ = l_Lean_Expr_getAppFn(v_e_3447_);
if (lean_ptr_tag(v___x_3453_) == 1)
{
lean_object* v_fvarId_3454_; lean_object* v___x_3455_; 
v_fvarId_3454_ = lean_ctor_get(v___x_3453_, 0);
lean_inc(v_fvarId_3454_);
lean_dec_ref_known(v___x_3453_, 1);
lean_inc(v___y_3451_);
lean_inc_ref(v___y_3450_);
lean_inc(v___y_3449_);
lean_inc_ref(v___y_3448_);
v___x_3455_ = lean_apply_6(v___f_3446_, v_fvarId_3454_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_, lean_box(0));
if (lean_ptr_tag(v___x_3455_) == 0)
{
lean_object* v_a_3456_; lean_object* v___x_3458_; uint8_t v_isShared_3459_; uint8_t v_isSharedCheck_3488_; 
v_a_3456_ = lean_ctor_get(v___x_3455_, 0);
v_isSharedCheck_3488_ = !lean_is_exclusive(v___x_3455_);
if (v_isSharedCheck_3488_ == 0)
{
v___x_3458_ = v___x_3455_;
v_isShared_3459_ = v_isSharedCheck_3488_;
goto v_resetjp_3457_;
}
else
{
lean_inc(v_a_3456_);
lean_dec(v___x_3455_);
v___x_3458_ = lean_box(0);
v_isShared_3459_ = v_isSharedCheck_3488_;
goto v_resetjp_3457_;
}
v_resetjp_3457_:
{
if (lean_obj_tag(v_a_3456_) == 1)
{
lean_object* v_val_3460_; lean_object* v___x_3462_; uint8_t v_isShared_3463_; uint8_t v_isSharedCheck_3483_; 
lean_del_object(v___x_3458_);
v_val_3460_ = lean_ctor_get(v_a_3456_, 0);
v_isSharedCheck_3483_ = !lean_is_exclusive(v_a_3456_);
if (v_isSharedCheck_3483_ == 0)
{
v___x_3462_ = v_a_3456_;
v_isShared_3463_ = v_isSharedCheck_3483_;
goto v_resetjp_3461_;
}
else
{
lean_inc(v_val_3460_);
lean_dec(v_a_3456_);
v___x_3462_ = lean_box(0);
v_isShared_3463_ = v_isSharedCheck_3483_;
goto v_resetjp_3461_;
}
v_resetjp_3461_:
{
lean_object* v___x_3464_; lean_object* v_a_3465_; lean_object* v___x_3467_; uint8_t v_isShared_3468_; uint8_t v_isSharedCheck_3482_; 
v___x_3464_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_val_3460_, v___y_3449_);
v_a_3465_ = lean_ctor_get(v___x_3464_, 0);
v_isSharedCheck_3482_ = !lean_is_exclusive(v___x_3464_);
if (v_isSharedCheck_3482_ == 0)
{
v___x_3467_ = v___x_3464_;
v_isShared_3468_ = v_isSharedCheck_3482_;
goto v_resetjp_3466_;
}
else
{
lean_inc(v_a_3465_);
lean_dec(v___x_3464_);
v___x_3467_ = lean_box(0);
v_isShared_3468_ = v_isSharedCheck_3482_;
goto v_resetjp_3466_;
}
v_resetjp_3466_:
{
lean_object* v___y_3470_; uint8_t v___x_3478_; 
v___x_3478_ = l_Lean_Expr_isApp(v_e_3447_);
if (v___x_3478_ == 0)
{
lean_object* v___x_3479_; 
v___x_3479_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_3470_ = v___x_3479_;
goto v___jp_3469_;
}
else
{
lean_object* v___x_3480_; lean_object* v___x_3481_; 
v___x_3480_ = l_Lean_Expr_getAppNumArgs(v_e_3447_);
v___x_3481_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3480_, v_e_3447_);
lean_dec(v___x_3480_);
v___y_3470_ = v___x_3481_;
goto v___jp_3469_;
}
v___jp_3469_:
{
lean_object* v___x_3471_; lean_object* v___x_3473_; 
v___x_3471_ = l_Lean_Expr_beta(v_a_3465_, v___y_3470_);
if (v_isShared_3463_ == 0)
{
lean_ctor_set(v___x_3462_, 0, v___x_3471_);
v___x_3473_ = v___x_3462_;
goto v_reusejp_3472_;
}
else
{
lean_object* v_reuseFailAlloc_3477_; 
v_reuseFailAlloc_3477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3477_, 0, v___x_3471_);
v___x_3473_ = v_reuseFailAlloc_3477_;
goto v_reusejp_3472_;
}
v_reusejp_3472_:
{
lean_object* v___x_3475_; 
if (v_isShared_3468_ == 0)
{
lean_ctor_set(v___x_3467_, 0, v___x_3473_);
v___x_3475_ = v___x_3467_;
goto v_reusejp_3474_;
}
else
{
lean_object* v_reuseFailAlloc_3476_; 
v_reuseFailAlloc_3476_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3476_, 0, v___x_3473_);
v___x_3475_ = v_reuseFailAlloc_3476_;
goto v_reusejp_3474_;
}
v_reusejp_3474_:
{
return v___x_3475_;
}
}
}
}
}
}
else
{
lean_object* v___x_3484_; lean_object* v___x_3486_; 
lean_dec(v_a_3456_);
v___x_3484_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
if (v_isShared_3459_ == 0)
{
lean_ctor_set(v___x_3458_, 0, v___x_3484_);
v___x_3486_ = v___x_3458_;
goto v_reusejp_3485_;
}
else
{
lean_object* v_reuseFailAlloc_3487_; 
v_reuseFailAlloc_3487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3487_, 0, v___x_3484_);
v___x_3486_ = v_reuseFailAlloc_3487_;
goto v_reusejp_3485_;
}
v_reusejp_3485_:
{
return v___x_3486_;
}
}
}
}
else
{
lean_object* v_a_3489_; lean_object* v___x_3491_; uint8_t v_isShared_3492_; uint8_t v_isSharedCheck_3496_; 
v_a_3489_ = lean_ctor_get(v___x_3455_, 0);
v_isSharedCheck_3496_ = !lean_is_exclusive(v___x_3455_);
if (v_isSharedCheck_3496_ == 0)
{
v___x_3491_ = v___x_3455_;
v_isShared_3492_ = v_isSharedCheck_3496_;
goto v_resetjp_3490_;
}
else
{
lean_inc(v_a_3489_);
lean_dec(v___x_3455_);
v___x_3491_ = lean_box(0);
v_isShared_3492_ = v_isSharedCheck_3496_;
goto v_resetjp_3490_;
}
v_resetjp_3490_:
{
lean_object* v___x_3494_; 
if (v_isShared_3492_ == 0)
{
v___x_3494_ = v___x_3491_;
goto v_reusejp_3493_;
}
else
{
lean_object* v_reuseFailAlloc_3495_; 
v_reuseFailAlloc_3495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3495_, 0, v_a_3489_);
v___x_3494_ = v_reuseFailAlloc_3495_;
goto v_reusejp_3493_;
}
v_reusejp_3493_:
{
return v___x_3494_;
}
}
}
}
else
{
lean_object* v___x_3497_; lean_object* v___x_3498_; 
lean_dec_ref(v___x_3453_);
lean_dec_ref(v___f_3446_);
v___x_3497_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_3498_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3498_, 0, v___x_3497_);
return v___x_3498_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__4___boxed(lean_object* v___f_3499_, lean_object* v_e_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_){
_start:
{
lean_object* v_res_3506_; 
v_res_3506_ = l_Lean_Meta_zetaReduce___lam__4(v___f_3499_, v_e_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_);
lean_dec(v___y_3504_);
lean_dec_ref(v___y_3503_);
lean_dec(v___y_3502_);
lean_dec_ref(v___y_3501_);
lean_dec_ref(v_e_3500_);
return v_res_3506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_object* v_00_u03b1_3507_, lean_object* v_x_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_){
_start:
{
lean_object* v___x_3514_; lean_object* v___x_3515_; 
v___x_3514_ = lean_apply_1(v_x_3508_, lean_box(0));
v___x_3515_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3515_, 0, v___x_3514_);
return v___x_3515_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0___boxed(lean_object* v_00_u03b1_3516_, lean_object* v_x_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_){
_start:
{
lean_object* v_res_3523_; 
v_res_3523_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(v_00_u03b1_3516_, v_x_3517_, v___y_3518_, v___y_3519_, v___y_3520_, v___y_3521_);
lean_dec(v___y_3521_);
lean_dec_ref(v___y_3520_);
lean_dec(v___y_3519_);
lean_dec_ref(v___y_3518_);
return v_res_3523_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2(lean_object* v___x_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_){
_start:
{
lean_object* v___x_3530_; 
v___x_3530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3530_, 0, v___x_3524_);
return v___x_3530_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed(lean_object* v___x_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_, lean_object* v___y_3536_){
_start:
{
lean_object* v_res_3537_; 
v_res_3537_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2(v___x_3531_, v___y_3532_, v___y_3533_, v___y_3534_, v___y_3535_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3534_);
lean_dec(v___y_3533_);
lean_dec_ref(v___y_3532_);
return v_res_3537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0(lean_object* v_k_3538_, lean_object* v___y_3539_, lean_object* v_b_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_){
_start:
{
lean_object* v___x_3546_; 
lean_inc(v___y_3544_);
lean_inc_ref(v___y_3543_);
lean_inc(v___y_3542_);
lean_inc_ref(v___y_3541_);
lean_inc(v___y_3539_);
v___x_3546_ = lean_apply_7(v_k_3538_, v_b_3540_, v___y_3539_, v___y_3541_, v___y_3542_, v___y_3543_, v___y_3544_, lean_box(0));
return v___x_3546_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed(lean_object* v_k_3547_, lean_object* v___y_3548_, lean_object* v_b_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_, lean_object* v___y_3554_){
_start:
{
lean_object* v_res_3555_; 
v_res_3555_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0(v_k_3547_, v___y_3548_, v_b_3549_, v___y_3550_, v___y_3551_, v___y_3552_, v___y_3553_);
lean_dec(v___y_3553_);
lean_dec_ref(v___y_3552_);
lean_dec(v___y_3551_);
lean_dec_ref(v___y_3550_);
lean_dec(v___y_3548_);
return v_res_3555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(lean_object* v_name_3556_, uint8_t v_bi_3557_, lean_object* v_type_3558_, lean_object* v_k_3559_, uint8_t v_kind_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_){
_start:
{
lean_object* v___f_3567_; lean_object* v___x_3568_; 
lean_inc(v___y_3561_);
v___f_3567_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3567_, 0, v_k_3559_);
lean_closure_set(v___f_3567_, 1, v___y_3561_);
v___x_3568_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3556_, v_bi_3557_, v_type_3558_, v___f_3567_, v_kind_3560_, v___y_3562_, v___y_3563_, v___y_3564_, v___y_3565_);
if (lean_ptr_tag(v___x_3568_) == 0)
{
return v___x_3568_;
}
else
{
lean_object* v_a_3569_; lean_object* v___x_3571_; uint8_t v_isShared_3572_; uint8_t v_isSharedCheck_3576_; 
v_a_3569_ = lean_ctor_get(v___x_3568_, 0);
v_isSharedCheck_3576_ = !lean_is_exclusive(v___x_3568_);
if (v_isSharedCheck_3576_ == 0)
{
v___x_3571_ = v___x_3568_;
v_isShared_3572_ = v_isSharedCheck_3576_;
goto v_resetjp_3570_;
}
else
{
lean_inc(v_a_3569_);
lean_dec(v___x_3568_);
v___x_3571_ = lean_box(0);
v_isShared_3572_ = v_isSharedCheck_3576_;
goto v_resetjp_3570_;
}
v_resetjp_3570_:
{
lean_object* v___x_3574_; 
if (v_isShared_3572_ == 0)
{
v___x_3574_ = v___x_3571_;
goto v_reusejp_3573_;
}
else
{
lean_object* v_reuseFailAlloc_3575_; 
v_reuseFailAlloc_3575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3575_, 0, v_a_3569_);
v___x_3574_ = v_reuseFailAlloc_3575_;
goto v_reusejp_3573_;
}
v_reusejp_3573_:
{
return v___x_3574_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___boxed(lean_object* v_name_3577_, lean_object* v_bi_3578_, lean_object* v_type_3579_, lean_object* v_k_3580_, lean_object* v_kind_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_){
_start:
{
uint8_t v_bi_boxed_3588_; uint8_t v_kind_boxed_3589_; lean_object* v_res_3590_; 
v_bi_boxed_3588_ = lean_unbox(v_bi_3578_);
v_kind_boxed_3589_ = lean_unbox(v_kind_3581_);
v_res_3590_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_name_3577_, v_bi_boxed_3588_, v_type_3579_, v_k_3580_, v_kind_boxed_3589_, v___y_3582_, v___y_3583_, v___y_3584_, v___y_3585_, v___y_3586_);
lean_dec(v___y_3586_);
lean_dec_ref(v___y_3585_);
lean_dec(v___y_3584_);
lean_dec_ref(v___y_3583_);
lean_dec(v___y_3582_);
return v_res_3590_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(lean_object* v_name_3591_, lean_object* v_type_3592_, lean_object* v_val_3593_, lean_object* v_k_3594_, uint8_t v_nondep_3595_, uint8_t v_kind_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_, lean_object* v___y_3601_){
_start:
{
lean_object* v___f_3603_; lean_object* v___x_3604_; 
lean_inc(v___y_3597_);
v___f_3603_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3603_, 0, v_k_3594_);
lean_closure_set(v___f_3603_, 1, v___y_3597_);
v___x_3604_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_3591_, v_type_3592_, v_val_3593_, v___f_3603_, v_nondep_3595_, v_kind_3596_, v___y_3598_, v___y_3599_, v___y_3600_, v___y_3601_);
if (lean_ptr_tag(v___x_3604_) == 0)
{
return v___x_3604_;
}
else
{
lean_object* v_a_3605_; lean_object* v___x_3607_; uint8_t v_isShared_3608_; uint8_t v_isSharedCheck_3612_; 
v_a_3605_ = lean_ctor_get(v___x_3604_, 0);
v_isSharedCheck_3612_ = !lean_is_exclusive(v___x_3604_);
if (v_isSharedCheck_3612_ == 0)
{
v___x_3607_ = v___x_3604_;
v_isShared_3608_ = v_isSharedCheck_3612_;
goto v_resetjp_3606_;
}
else
{
lean_inc(v_a_3605_);
lean_dec(v___x_3604_);
v___x_3607_ = lean_box(0);
v_isShared_3608_ = v_isSharedCheck_3612_;
goto v_resetjp_3606_;
}
v_resetjp_3606_:
{
lean_object* v___x_3610_; 
if (v_isShared_3608_ == 0)
{
v___x_3610_ = v___x_3607_;
goto v_reusejp_3609_;
}
else
{
lean_object* v_reuseFailAlloc_3611_; 
v_reuseFailAlloc_3611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3611_, 0, v_a_3605_);
v___x_3610_ = v_reuseFailAlloc_3611_;
goto v_reusejp_3609_;
}
v_reusejp_3609_:
{
return v___x_3610_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg___boxed(lean_object* v_name_3613_, lean_object* v_type_3614_, lean_object* v_val_3615_, lean_object* v_k_3616_, lean_object* v_nondep_3617_, lean_object* v_kind_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_){
_start:
{
uint8_t v_nondep_boxed_3625_; uint8_t v_kind_boxed_3626_; lean_object* v_res_3627_; 
v_nondep_boxed_3625_ = lean_unbox(v_nondep_3617_);
v_kind_boxed_3626_ = lean_unbox(v_kind_3618_);
v_res_3627_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(v_name_3613_, v_type_3614_, v_val_3615_, v_k_3616_, v_nondep_boxed_3625_, v_kind_boxed_3626_, v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_, v___y_3623_);
lean_dec(v___y_3623_);
lean_dec_ref(v___y_3622_);
lean_dec(v___y_3621_);
lean_dec_ref(v___y_3620_);
lean_dec(v___y_3619_);
return v_res_3627_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(lean_object* v_ref_3628_){
_start:
{
lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; 
v___x_3630_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_3631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3631_, 0, v_ref_3628_);
lean_ctor_set(v___x_3631_, 1, v___x_3630_);
v___x_3632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3632_, 0, v___x_3631_);
return v___x_3632_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg___boxed(lean_object* v_ref_3633_, lean_object* v___y_3634_){
_start:
{
lean_object* v_res_3635_; 
v_res_3635_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_ref_3633_);
return v_res_3635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(lean_object* v_x_3636_, lean_object* v___y_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_){
_start:
{
lean_object* v___y_3644_; lean_object* v_toCold_3653_; lean_object* v_currRecDepth_3654_; lean_object* v_ref_3655_; uint16_t v_optionFlags_3656_; uint8_t v_suppressElabErrors_3657_; uint8_t v_checkDeprecated_3658_; uint8_t v_isRecordingDeps_3659_; lean_object* v_maxRecDepth_3665_; lean_object* v___x_3666_; uint8_t v___x_3667_; 
v_toCold_3653_ = lean_ctor_get(v___y_3640_, 0);
v_currRecDepth_3654_ = lean_ctor_get(v___y_3640_, 1);
v_ref_3655_ = lean_ctor_get(v___y_3640_, 2);
v_optionFlags_3656_ = lean_ctor_get_uint16(v___y_3640_, sizeof(void*)*3);
v_suppressElabErrors_3657_ = lean_ctor_get_uint8(v___y_3640_, sizeof(void*)*3 + 2);
v_checkDeprecated_3658_ = lean_ctor_get_uint8(v___y_3640_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3659_ = lean_ctor_get_uint8(v___y_3640_, sizeof(void*)*3 + 4);
v_maxRecDepth_3665_ = lean_ctor_get(v_toCold_3653_, 3);
v___x_3666_ = lean_unsigned_to_nat(0u);
v___x_3667_ = lean_nat_dec_eq(v_maxRecDepth_3665_, v___x_3666_);
if (v___x_3667_ == 0)
{
uint8_t v___x_3668_; 
v___x_3668_ = lean_nat_dec_eq(v_currRecDepth_3654_, v_maxRecDepth_3665_);
if (v___x_3668_ == 0)
{
goto v___jp_3660_;
}
else
{
lean_object* v___x_3669_; 
lean_dec_ref(v_x_3636_);
lean_inc(v_ref_3655_);
v___x_3669_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_ref_3655_);
v___y_3644_ = v___x_3669_;
goto v___jp_3643_;
}
}
else
{
goto v___jp_3660_;
}
v___jp_3643_:
{
if (lean_ptr_tag(v___y_3644_) == 0)
{
return v___y_3644_;
}
else
{
lean_object* v_a_3645_; lean_object* v___x_3647_; uint8_t v_isShared_3648_; uint8_t v_isSharedCheck_3652_; 
v_a_3645_ = lean_ctor_get(v___y_3644_, 0);
v_isSharedCheck_3652_ = !lean_is_exclusive(v___y_3644_);
if (v_isSharedCheck_3652_ == 0)
{
v___x_3647_ = v___y_3644_;
v_isShared_3648_ = v_isSharedCheck_3652_;
goto v_resetjp_3646_;
}
else
{
lean_inc(v_a_3645_);
lean_dec(v___y_3644_);
v___x_3647_ = lean_box(0);
v_isShared_3648_ = v_isSharedCheck_3652_;
goto v_resetjp_3646_;
}
v_resetjp_3646_:
{
lean_object* v___x_3650_; 
if (v_isShared_3648_ == 0)
{
v___x_3650_ = v___x_3647_;
goto v_reusejp_3649_;
}
else
{
lean_object* v_reuseFailAlloc_3651_; 
v_reuseFailAlloc_3651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3651_, 0, v_a_3645_);
v___x_3650_ = v_reuseFailAlloc_3651_;
goto v_reusejp_3649_;
}
v_reusejp_3649_:
{
return v___x_3650_;
}
}
}
}
v___jp_3660_:
{
lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; lean_object* v___x_3664_; 
v___x_3661_ = lean_unsigned_to_nat(1u);
v___x_3662_ = lean_nat_add(v_currRecDepth_3654_, v___x_3661_);
lean_inc(v_ref_3655_);
lean_inc_ref(v_toCold_3653_);
v___x_3663_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3663_, 0, v_toCold_3653_);
lean_ctor_set(v___x_3663_, 1, v___x_3662_);
lean_ctor_set(v___x_3663_, 2, v_ref_3655_);
lean_ctor_set_uint16(v___x_3663_, sizeof(void*)*3, v_optionFlags_3656_);
lean_ctor_set_uint8(v___x_3663_, sizeof(void*)*3 + 2, v_suppressElabErrors_3657_);
lean_ctor_set_uint8(v___x_3663_, sizeof(void*)*3 + 3, v_checkDeprecated_3658_);
lean_ctor_set_uint8(v___x_3663_, sizeof(void*)*3 + 4, v_isRecordingDeps_3659_);
lean_inc(v___y_3641_);
lean_inc(v___y_3639_);
lean_inc_ref(v___y_3638_);
lean_inc(v___y_3637_);
v___x_3664_ = lean_apply_6(v_x_3636_, v___y_3637_, v___y_3638_, v___y_3639_, v___x_3663_, v___y_3641_, lean_box(0));
v___y_3644_ = v___x_3664_;
goto v___jp_3643_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg___boxed(lean_object* v_x_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_){
_start:
{
lean_object* v_res_3677_; 
v_res_3677_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(v_x_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_);
lean_dec(v___y_3675_);
lean_dec_ref(v___y_3674_);
lean_dec(v___y_3673_);
lean_dec_ref(v___y_3672_);
lean_dec(v___y_3671_);
return v_res_3677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_object* v_00_u03b1_3678_, lean_object* v_x_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_, lean_object* v___y_3682_, lean_object* v___y_3683_){
_start:
{
lean_object* v___x_3685_; lean_object* v___x_3686_; 
v___x_3685_ = lean_apply_1(v_x_3679_, lean_box(0));
v___x_3686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3686_, 0, v___x_3685_);
return v___x_3686_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0___boxed(lean_object* v_00_u03b1_3687_, lean_object* v_x_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_){
_start:
{
lean_object* v_res_3694_; 
v_res_3694_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(v_00_u03b1_3687_, v_x_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_);
lean_dec(v___y_3692_);
lean_dec_ref(v___y_3691_);
lean_dec(v___y_3690_);
lean_dec_ref(v___y_3689_);
return v_res_3694_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0___boxed(lean_object* v_fvars_3695_, lean_object* v_pre_3696_, lean_object* v_post_3697_, lean_object* v_usedLetOnly_3698_, lean_object* v_skipConstInApp_3699_, lean_object* v_skipInstances_3700_, lean_object* v_body_3701_, lean_object* v_x_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_, lean_object* v___y_3708_){
_start:
{
uint8_t v_usedLetOnly_boxed_3709_; uint8_t v_skipConstInApp_boxed_3710_; uint8_t v_skipInstances_boxed_3711_; lean_object* v_res_3712_; 
v_usedLetOnly_boxed_3709_ = lean_unbox(v_usedLetOnly_3698_);
v_skipConstInApp_boxed_3710_ = lean_unbox(v_skipConstInApp_3699_);
v_skipInstances_boxed_3711_ = lean_unbox(v_skipInstances_3700_);
v_res_3712_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0(v_fvars_3695_, v_pre_3696_, v_post_3697_, v_usedLetOnly_boxed_3709_, v_skipConstInApp_boxed_3710_, v_skipInstances_boxed_3711_, v_body_3701_, v_x_3702_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_, v___y_3707_);
lean_dec(v___y_3707_);
lean_dec_ref(v___y_3706_);
lean_dec(v___y_3705_);
lean_dec_ref(v___y_3704_);
lean_dec(v___y_3703_);
return v_res_3712_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(lean_object* v_pre_3713_, lean_object* v_post_3714_, uint8_t v_usedLetOnly_3715_, uint8_t v_skipConstInApp_3716_, uint8_t v_skipInstances_3717_, size_t v_sz_3718_, size_t v_i_3719_, lean_object* v_bs_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_){
_start:
{
uint8_t v___x_3727_; 
v___x_3727_ = lean_usize_dec_lt(v_i_3719_, v_sz_3718_);
if (v___x_3727_ == 0)
{
lean_object* v___x_3728_; 
lean_dec_ref(v_post_3714_);
lean_dec_ref(v_pre_3713_);
v___x_3728_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3728_, 0, v_bs_3720_);
return v___x_3728_;
}
else
{
lean_object* v_v_3729_; lean_object* v___x_3730_; lean_object* v_bs_x27_3731_; lean_object* v___x_3732_; 
v_v_3729_ = lean_array_uget(v_bs_3720_, v_i_3719_);
v___x_3730_ = lean_unsigned_to_nat(0u);
v_bs_x27_3731_ = lean_array_uset(v_bs_3720_, v_i_3719_, v___x_3730_);
lean_inc_ref(v_post_3714_);
lean_inc_ref(v_pre_3713_);
v___x_3732_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3713_, v_post_3714_, v_usedLetOnly_3715_, v_skipConstInApp_3716_, v_skipInstances_3717_, v_v_3729_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_);
if (lean_ptr_tag(v___x_3732_) == 0)
{
lean_object* v_a_3733_; size_t v___x_3734_; size_t v___x_3735_; lean_object* v___x_3736_; 
v_a_3733_ = lean_ctor_get(v___x_3732_, 0);
lean_inc(v_a_3733_);
lean_dec_ref_known(v___x_3732_, 1);
v___x_3734_ = ((size_t)1ULL);
v___x_3735_ = lean_usize_add(v_i_3719_, v___x_3734_);
v___x_3736_ = lean_array_uset(v_bs_x27_3731_, v_i_3719_, v_a_3733_);
v_i_3719_ = v___x_3735_;
v_bs_3720_ = v___x_3736_;
goto _start;
}
else
{
lean_object* v_a_3738_; lean_object* v___x_3740_; uint8_t v_isShared_3741_; uint8_t v_isSharedCheck_3745_; 
lean_dec_ref(v_bs_x27_3731_);
lean_dec_ref(v_post_3714_);
lean_dec_ref(v_pre_3713_);
v_a_3738_ = lean_ctor_get(v___x_3732_, 0);
v_isSharedCheck_3745_ = !lean_is_exclusive(v___x_3732_);
if (v_isSharedCheck_3745_ == 0)
{
v___x_3740_ = v___x_3732_;
v_isShared_3741_ = v_isSharedCheck_3745_;
goto v_resetjp_3739_;
}
else
{
lean_inc(v_a_3738_);
lean_dec(v___x_3732_);
v___x_3740_ = lean_box(0);
v_isShared_3741_ = v_isSharedCheck_3745_;
goto v_resetjp_3739_;
}
v_resetjp_3739_:
{
lean_object* v___x_3743_; 
if (v_isShared_3741_ == 0)
{
v___x_3743_ = v___x_3740_;
goto v_reusejp_3742_;
}
else
{
lean_object* v_reuseFailAlloc_3744_; 
v_reuseFailAlloc_3744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3744_, 0, v_a_3738_);
v___x_3743_ = v_reuseFailAlloc_3744_;
goto v_reusejp_3742_;
}
v_reusejp_3742_:
{
return v___x_3743_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(lean_object* v_pre_3746_, lean_object* v_post_3747_, uint8_t v_usedLetOnly_3748_, uint8_t v_skipConstInApp_3749_, uint8_t v_skipInstances_3750_, lean_object* v_e_3751_, lean_object* v_a_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_, lean_object* v___y_3756_){
_start:
{
lean_object* v___x_3758_; 
lean_inc_ref(v_post_3747_);
lean_inc(v___y_3756_);
lean_inc_ref(v___y_3755_);
lean_inc(v___y_3754_);
lean_inc_ref(v___y_3753_);
lean_inc_ref(v_e_3751_);
v___x_3758_ = lean_apply_6(v_post_3747_, v_e_3751_, v___y_3753_, v___y_3754_, v___y_3755_, v___y_3756_, lean_box(0));
if (lean_ptr_tag(v___x_3758_) == 0)
{
lean_object* v_a_3759_; lean_object* v___x_3761_; uint8_t v_isShared_3762_; uint8_t v_isSharedCheck_3777_; 
v_a_3759_ = lean_ctor_get(v___x_3758_, 0);
v_isSharedCheck_3777_ = !lean_is_exclusive(v___x_3758_);
if (v_isSharedCheck_3777_ == 0)
{
v___x_3761_ = v___x_3758_;
v_isShared_3762_ = v_isSharedCheck_3777_;
goto v_resetjp_3760_;
}
else
{
lean_inc(v_a_3759_);
lean_dec(v___x_3758_);
v___x_3761_ = lean_box(0);
v_isShared_3762_ = v_isSharedCheck_3777_;
goto v_resetjp_3760_;
}
v_resetjp_3760_:
{
switch(lean_obj_tag(v_a_3759_))
{
case 0:
{
lean_object* v_e_3763_; lean_object* v___x_3765_; 
lean_dec_ref(v_e_3751_);
lean_dec_ref(v_post_3747_);
lean_dec_ref(v_pre_3746_);
v_e_3763_ = lean_ctor_get(v_a_3759_, 0);
lean_inc_ref(v_e_3763_);
lean_dec_ref_known(v_a_3759_, 1);
if (v_isShared_3762_ == 0)
{
lean_ctor_set(v___x_3761_, 0, v_e_3763_);
v___x_3765_ = v___x_3761_;
goto v_reusejp_3764_;
}
else
{
lean_object* v_reuseFailAlloc_3766_; 
v_reuseFailAlloc_3766_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3766_, 0, v_e_3763_);
v___x_3765_ = v_reuseFailAlloc_3766_;
goto v_reusejp_3764_;
}
v_reusejp_3764_:
{
return v___x_3765_;
}
}
case 1:
{
lean_object* v_e_3767_; lean_object* v___x_3768_; 
lean_del_object(v___x_3761_);
lean_dec_ref(v_e_3751_);
v_e_3767_ = lean_ctor_get(v_a_3759_, 0);
lean_inc_ref(v_e_3767_);
lean_dec_ref_known(v_a_3759_, 1);
v___x_3768_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3746_, v_post_3747_, v_usedLetOnly_3748_, v_skipConstInApp_3749_, v_skipInstances_3750_, v_e_3767_, v_a_3752_, v___y_3753_, v___y_3754_, v___y_3755_, v___y_3756_);
return v___x_3768_;
}
default: 
{
lean_object* v_e_x3f_3769_; 
lean_dec_ref(v_post_3747_);
lean_dec_ref(v_pre_3746_);
v_e_x3f_3769_ = lean_ctor_get(v_a_3759_, 0);
lean_inc(v_e_x3f_3769_);
lean_dec_ref_known(v_a_3759_, 1);
if (!lean_is_scalar(v_e_x3f_3769_))
{
lean_object* v_val_3773_; lean_object* v___x_3775_; 
lean_dec_ref(v_e_3751_);
v_val_3773_ = lean_ctor_get(v_e_x3f_3769_, 0);
lean_inc(v_val_3773_);
lean_dec_ref_known(v_e_x3f_3769_, 1);
if (v_isShared_3762_ == 0)
{
lean_ctor_set(v___x_3761_, 0, v_val_3773_);
v___x_3775_ = v___x_3761_;
goto v_reusejp_3774_;
}
else
{
lean_object* v_reuseFailAlloc_3776_; 
v_reuseFailAlloc_3776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3776_, 0, v_val_3773_);
v___x_3775_ = v_reuseFailAlloc_3776_;
goto v_reusejp_3774_;
}
v_reusejp_3774_:
{
return v___x_3775_;
}
}
else
{
lean_object* v___x_3771_; 
if (v_isShared_3762_ == 0)
{
lean_ctor_set(v___x_3761_, 0, v_e_3751_);
v___x_3771_ = v___x_3761_;
goto v_reusejp_3770_;
}
else
{
lean_object* v_reuseFailAlloc_3772_; 
v_reuseFailAlloc_3772_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3772_, 0, v_e_3751_);
v___x_3771_ = v_reuseFailAlloc_3772_;
goto v_reusejp_3770_;
}
v_reusejp_3770_:
{
return v___x_3771_;
}
}
}
}
}
}
else
{
lean_object* v_a_3778_; lean_object* v___x_3780_; uint8_t v_isShared_3781_; uint8_t v_isSharedCheck_3785_; 
lean_dec_ref(v_e_3751_);
lean_dec_ref(v_post_3747_);
lean_dec_ref(v_pre_3746_);
v_a_3778_ = lean_ctor_get(v___x_3758_, 0);
v_isSharedCheck_3785_ = !lean_is_exclusive(v___x_3758_);
if (v_isSharedCheck_3785_ == 0)
{
v___x_3780_ = v___x_3758_;
v_isShared_3781_ = v_isSharedCheck_3785_;
goto v_resetjp_3779_;
}
else
{
lean_inc(v_a_3778_);
lean_dec(v___x_3758_);
v___x_3780_ = lean_box(0);
v_isShared_3781_ = v_isSharedCheck_3785_;
goto v_resetjp_3779_;
}
v_resetjp_3779_:
{
lean_object* v___x_3783_; 
if (v_isShared_3781_ == 0)
{
v___x_3783_ = v___x_3780_;
goto v_reusejp_3782_;
}
else
{
lean_object* v_reuseFailAlloc_3784_; 
v_reuseFailAlloc_3784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3784_, 0, v_a_3778_);
v___x_3783_ = v_reuseFailAlloc_3784_;
goto v_reusejp_3782_;
}
v_reusejp_3782_:
{
return v___x_3783_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0(lean_object* v_pre_3786_, lean_object* v_post_3787_, uint8_t v_usedLetOnly_3788_, uint8_t v_skipConstInApp_3789_, uint8_t v_skipInstances_3790_, lean_object* v___x_3791_, lean_object* v___y_3792_, lean_object* v_b_3793_, lean_object* v_a_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_){
_start:
{
lean_object* v___x_3800_; 
v___x_3800_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3786_, v_post_3787_, v_usedLetOnly_3788_, v_skipConstInApp_3789_, v_skipInstances_3790_, v___x_3791_, v___y_3792_, v___y_3795_, v___y_3796_, v___y_3797_, v___y_3798_);
if (lean_ptr_tag(v___x_3800_) == 0)
{
lean_object* v_a_3801_; lean_object* v___x_3803_; uint8_t v_isShared_3804_; uint8_t v_isSharedCheck_3810_; 
v_a_3801_ = lean_ctor_get(v___x_3800_, 0);
v_isSharedCheck_3810_ = !lean_is_exclusive(v___x_3800_);
if (v_isSharedCheck_3810_ == 0)
{
v___x_3803_ = v___x_3800_;
v_isShared_3804_ = v_isSharedCheck_3810_;
goto v_resetjp_3802_;
}
else
{
lean_inc(v_a_3801_);
lean_dec(v___x_3800_);
v___x_3803_ = lean_box(0);
v_isShared_3804_ = v_isSharedCheck_3810_;
goto v_resetjp_3802_;
}
v_resetjp_3802_:
{
lean_object* v___x_3805_; lean_object* v___x_3806_; lean_object* v___x_3808_; 
v___x_3805_ = lean_array_fset(v_b_3793_, v_a_3794_, v_a_3801_);
v___x_3806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3806_, 0, v___x_3805_);
if (v_isShared_3804_ == 0)
{
lean_ctor_set(v___x_3803_, 0, v___x_3806_);
v___x_3808_ = v___x_3803_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3809_; 
v_reuseFailAlloc_3809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3809_, 0, v___x_3806_);
v___x_3808_ = v_reuseFailAlloc_3809_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
return v___x_3808_;
}
}
}
else
{
lean_object* v_a_3811_; lean_object* v___x_3813_; uint8_t v_isShared_3814_; uint8_t v_isSharedCheck_3818_; 
lean_dec_ref(v_b_3793_);
v_a_3811_ = lean_ctor_get(v___x_3800_, 0);
v_isSharedCheck_3818_ = !lean_is_exclusive(v___x_3800_);
if (v_isSharedCheck_3818_ == 0)
{
v___x_3813_ = v___x_3800_;
v_isShared_3814_ = v_isSharedCheck_3818_;
goto v_resetjp_3812_;
}
else
{
lean_inc(v_a_3811_);
lean_dec(v___x_3800_);
v___x_3813_ = lean_box(0);
v_isShared_3814_ = v_isSharedCheck_3818_;
goto v_resetjp_3812_;
}
v_resetjp_3812_:
{
lean_object* v___x_3816_; 
if (v_isShared_3814_ == 0)
{
v___x_3816_ = v___x_3813_;
goto v_reusejp_3815_;
}
else
{
lean_object* v_reuseFailAlloc_3817_; 
v_reuseFailAlloc_3817_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3817_, 0, v_a_3811_);
v___x_3816_ = v_reuseFailAlloc_3817_;
goto v_reusejp_3815_;
}
v_reusejp_3815_:
{
return v___x_3816_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed(lean_object* v_pre_3819_, lean_object* v_post_3820_, lean_object* v_usedLetOnly_3821_, lean_object* v_skipConstInApp_3822_, lean_object* v_skipInstances_3823_, lean_object* v___x_3824_, lean_object* v___y_3825_, lean_object* v_b_3826_, lean_object* v_a_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_){
_start:
{
uint8_t v_usedLetOnly_boxed_3833_; uint8_t v_skipConstInApp_boxed_3834_; uint8_t v_skipInstances_boxed_3835_; lean_object* v_res_3836_; 
v_usedLetOnly_boxed_3833_ = lean_unbox(v_usedLetOnly_3821_);
v_skipConstInApp_boxed_3834_ = lean_unbox(v_skipConstInApp_3822_);
v_skipInstances_boxed_3835_ = lean_unbox(v_skipInstances_3823_);
v_res_3836_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0(v_pre_3819_, v_post_3820_, v_usedLetOnly_boxed_3833_, v_skipConstInApp_boxed_3834_, v_skipInstances_boxed_3835_, v___x_3824_, v___y_3825_, v_b_3826_, v_a_3827_, v___y_3828_, v___y_3829_, v___y_3830_, v___y_3831_);
lean_dec(v___y_3831_);
lean_dec_ref(v___y_3830_);
lean_dec(v___y_3829_);
lean_dec_ref(v___y_3828_);
lean_dec(v_a_3827_);
lean_dec(v___y_3825_);
return v_res_3836_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(lean_object* v_upperBound_3837_, lean_object* v___x_3838_, lean_object* v_pre_3839_, lean_object* v_post_3840_, uint8_t v_usedLetOnly_3841_, uint8_t v_skipConstInApp_3842_, uint8_t v_skipInstances_3843_, lean_object* v_a_3844_, lean_object* v_b_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_){
_start:
{
lean_object* v___y_3853_; uint8_t v___x_3876_; 
v___x_3876_ = lean_nat_dec_lt(v_a_3844_, v_upperBound_3837_);
if (v___x_3876_ == 0)
{
lean_object* v___x_3877_; 
lean_dec(v_a_3844_);
lean_dec_ref(v_post_3840_);
lean_dec_ref(v_pre_3839_);
v___x_3877_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3877_, 0, v_b_3845_);
return v___x_3877_;
}
else
{
lean_object* v___x_3878_; lean_object* v___x_3879_; uint8_t v___x_3880_; 
v___x_3878_ = lean_array_fget_borrowed(v_b_3845_, v_a_3844_);
v___x_3879_ = lean_array_get_size(v___x_3838_);
v___x_3880_ = lean_nat_dec_lt(v_a_3844_, v___x_3879_);
if (v___x_3880_ == 0)
{
lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___f_3884_; 
lean_inc(v___x_3878_);
v___x_3881_ = lean_box(v_usedLetOnly_3841_);
v___x_3882_ = lean_box(v_skipConstInApp_3842_);
v___x_3883_ = lean_box(v_skipInstances_3843_);
lean_inc(v_a_3844_);
lean_inc(v___y_3846_);
lean_inc_ref(v_post_3840_);
lean_inc_ref(v_pre_3839_);
v___f_3884_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_3884_, 0, v_pre_3839_);
lean_closure_set(v___f_3884_, 1, v_post_3840_);
lean_closure_set(v___f_3884_, 2, v___x_3881_);
lean_closure_set(v___f_3884_, 3, v___x_3882_);
lean_closure_set(v___f_3884_, 4, v___x_3883_);
lean_closure_set(v___f_3884_, 5, v___x_3878_);
lean_closure_set(v___f_3884_, 6, v___y_3846_);
lean_closure_set(v___f_3884_, 7, v_b_3845_);
lean_closure_set(v___f_3884_, 8, v_a_3844_);
v___y_3853_ = v___f_3884_;
goto v___jp_3852_;
}
else
{
lean_object* v___x_3885_; uint8_t v_isInstance_3886_; 
v___x_3885_ = lean_array_fget_borrowed(v___x_3838_, v_a_3844_);
v_isInstance_3886_ = lean_ctor_get_uint8(v___x_3885_, sizeof(void*)*1 + 4);
if (v_isInstance_3886_ == 0)
{
lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___f_3890_; 
lean_inc(v___x_3878_);
v___x_3887_ = lean_box(v_usedLetOnly_3841_);
v___x_3888_ = lean_box(v_skipConstInApp_3842_);
v___x_3889_ = lean_box(v_skipInstances_3843_);
lean_inc(v_a_3844_);
lean_inc(v___y_3846_);
lean_inc_ref(v_post_3840_);
lean_inc_ref(v_pre_3839_);
v___f_3890_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_3890_, 0, v_pre_3839_);
lean_closure_set(v___f_3890_, 1, v_post_3840_);
lean_closure_set(v___f_3890_, 2, v___x_3887_);
lean_closure_set(v___f_3890_, 3, v___x_3888_);
lean_closure_set(v___f_3890_, 4, v___x_3889_);
lean_closure_set(v___f_3890_, 5, v___x_3878_);
lean_closure_set(v___f_3890_, 6, v___y_3846_);
lean_closure_set(v___f_3890_, 7, v_b_3845_);
lean_closure_set(v___f_3890_, 8, v_a_3844_);
v___y_3853_ = v___f_3890_;
goto v___jp_3852_;
}
else
{
lean_object* v___x_3891_; lean_object* v___f_3892_; 
v___x_3891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3891_, 0, v_b_3845_);
v___f_3892_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_3892_, 0, v___x_3891_);
v___y_3853_ = v___f_3892_;
goto v___jp_3852_;
}
}
}
v___jp_3852_:
{
lean_object* v___x_3854_; 
lean_inc(v___y_3850_);
lean_inc_ref(v___y_3849_);
lean_inc(v___y_3848_);
lean_inc_ref(v___y_3847_);
v___x_3854_ = lean_apply_5(v___y_3853_, v___y_3847_, v___y_3848_, v___y_3849_, v___y_3850_, lean_box(0));
if (lean_ptr_tag(v___x_3854_) == 0)
{
lean_object* v_a_3855_; lean_object* v___x_3857_; uint8_t v_isShared_3858_; uint8_t v_isSharedCheck_3867_; 
v_a_3855_ = lean_ctor_get(v___x_3854_, 0);
v_isSharedCheck_3867_ = !lean_is_exclusive(v___x_3854_);
if (v_isSharedCheck_3867_ == 0)
{
v___x_3857_ = v___x_3854_;
v_isShared_3858_ = v_isSharedCheck_3867_;
goto v_resetjp_3856_;
}
else
{
lean_inc(v_a_3855_);
lean_dec(v___x_3854_);
v___x_3857_ = lean_box(0);
v_isShared_3858_ = v_isSharedCheck_3867_;
goto v_resetjp_3856_;
}
v_resetjp_3856_:
{
if (lean_obj_tag(v_a_3855_) == 0)
{
lean_object* v_a_3859_; lean_object* v___x_3861_; 
lean_dec(v_a_3844_);
lean_dec_ref(v_post_3840_);
lean_dec_ref(v_pre_3839_);
v_a_3859_ = lean_ctor_get(v_a_3855_, 0);
lean_inc(v_a_3859_);
lean_dec_ref_known(v_a_3855_, 1);
if (v_isShared_3858_ == 0)
{
lean_ctor_set(v___x_3857_, 0, v_a_3859_);
v___x_3861_ = v___x_3857_;
goto v_reusejp_3860_;
}
else
{
lean_object* v_reuseFailAlloc_3862_; 
v_reuseFailAlloc_3862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3862_, 0, v_a_3859_);
v___x_3861_ = v_reuseFailAlloc_3862_;
goto v_reusejp_3860_;
}
v_reusejp_3860_:
{
return v___x_3861_;
}
}
else
{
lean_object* v_a_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; 
lean_del_object(v___x_3857_);
v_a_3863_ = lean_ctor_get(v_a_3855_, 0);
lean_inc(v_a_3863_);
lean_dec_ref_known(v_a_3855_, 1);
v___x_3864_ = lean_unsigned_to_nat(1u);
v___x_3865_ = lean_nat_add(v_a_3844_, v___x_3864_);
lean_dec(v_a_3844_);
v_a_3844_ = v___x_3865_;
v_b_3845_ = v_a_3863_;
goto _start;
}
}
}
else
{
lean_object* v_a_3868_; lean_object* v___x_3870_; uint8_t v_isShared_3871_; uint8_t v_isSharedCheck_3875_; 
lean_dec(v_a_3844_);
lean_dec_ref(v_post_3840_);
lean_dec_ref(v_pre_3839_);
v_a_3868_ = lean_ctor_get(v___x_3854_, 0);
v_isSharedCheck_3875_ = !lean_is_exclusive(v___x_3854_);
if (v_isSharedCheck_3875_ == 0)
{
v___x_3870_ = v___x_3854_;
v_isShared_3871_ = v_isSharedCheck_3875_;
goto v_resetjp_3869_;
}
else
{
lean_inc(v_a_3868_);
lean_dec(v___x_3854_);
v___x_3870_ = lean_box(0);
v_isShared_3871_ = v_isSharedCheck_3875_;
goto v_resetjp_3869_;
}
v_resetjp_3869_:
{
lean_object* v___x_3873_; 
if (v_isShared_3871_ == 0)
{
v___x_3873_ = v___x_3870_;
goto v_reusejp_3872_;
}
else
{
lean_object* v_reuseFailAlloc_3874_; 
v_reuseFailAlloc_3874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3874_, 0, v_a_3868_);
v___x_3873_ = v_reuseFailAlloc_3874_;
goto v_reusejp_3872_;
}
v_reusejp_3872_:
{
return v___x_3873_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0(lean_object* v_fvars_3893_, lean_object* v_pre_3894_, lean_object* v_post_3895_, uint8_t v_usedLetOnly_3896_, uint8_t v_skipConstInApp_3897_, uint8_t v_skipInstances_3898_, lean_object* v_body_3899_, lean_object* v_x_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_, lean_object* v___y_3905_){
_start:
{
lean_object* v___x_3907_; lean_object* v___x_3908_; 
v___x_3907_ = lean_array_push(v_fvars_3893_, v_x_3900_);
v___x_3908_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(v_pre_3894_, v_post_3895_, v_usedLetOnly_3896_, v_skipConstInApp_3897_, v_skipInstances_3898_, v___x_3907_, v_body_3899_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_, v___y_3905_);
return v___x_3908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0___boxed(lean_object* v_fvars_3909_, lean_object* v_pre_3910_, lean_object* v_post_3911_, lean_object* v_usedLetOnly_3912_, lean_object* v_skipConstInApp_3913_, lean_object* v_skipInstances_3914_, lean_object* v_body_3915_, lean_object* v_x_3916_, lean_object* v___y_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_, lean_object* v___y_3922_){
_start:
{
uint8_t v_usedLetOnly_boxed_3923_; uint8_t v_skipConstInApp_boxed_3924_; uint8_t v_skipInstances_boxed_3925_; lean_object* v_res_3926_; 
v_usedLetOnly_boxed_3923_ = lean_unbox(v_usedLetOnly_3912_);
v_skipConstInApp_boxed_3924_ = lean_unbox(v_skipConstInApp_3913_);
v_skipInstances_boxed_3925_ = lean_unbox(v_skipInstances_3914_);
v_res_3926_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0(v_fvars_3909_, v_pre_3910_, v_post_3911_, v_usedLetOnly_boxed_3923_, v_skipConstInApp_boxed_3924_, v_skipInstances_boxed_3925_, v_body_3915_, v_x_3916_, v___y_3917_, v___y_3918_, v___y_3919_, v___y_3920_, v___y_3921_);
lean_dec(v___y_3921_);
lean_dec_ref(v___y_3920_);
lean_dec(v___y_3919_);
lean_dec_ref(v___y_3918_);
lean_dec(v___y_3917_);
return v_res_3926_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(lean_object* v_pre_3927_, lean_object* v_post_3928_, uint8_t v_usedLetOnly_3929_, uint8_t v_skipConstInApp_3930_, uint8_t v_skipInstances_3931_, lean_object* v_fvars_3932_, lean_object* v_e_3933_, lean_object* v_a_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_){
_start:
{
if (lean_ptr_tag(v_e_3933_) == 6)
{
lean_object* v_binderName_3940_; lean_object* v_binderType_3941_; lean_object* v_body_3942_; uint8_t v_binderInfo_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___x_3946_; lean_object* v___f_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; 
v_binderName_3940_ = lean_ctor_get(v_e_3933_, 0);
lean_inc(v_binderName_3940_);
v_binderType_3941_ = lean_ctor_get(v_e_3933_, 1);
lean_inc_ref(v_binderType_3941_);
v_body_3942_ = lean_ctor_get(v_e_3933_, 2);
lean_inc_ref(v_body_3942_);
v_binderInfo_3943_ = lean_ctor_get_uint8(v_e_3933_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_3933_, 3);
v___x_3944_ = lean_box(v_usedLetOnly_3929_);
v___x_3945_ = lean_box(v_skipConstInApp_3930_);
v___x_3946_ = lean_box(v_skipInstances_3931_);
lean_inc_ref(v_post_3928_);
lean_inc_ref(v_pre_3927_);
lean_inc_ref(v_fvars_3932_);
v___f_3947_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0___boxed), 14, 7);
lean_closure_set(v___f_3947_, 0, v_fvars_3932_);
lean_closure_set(v___f_3947_, 1, v_pre_3927_);
lean_closure_set(v___f_3947_, 2, v_post_3928_);
lean_closure_set(v___f_3947_, 3, v___x_3944_);
lean_closure_set(v___f_3947_, 4, v___x_3945_);
lean_closure_set(v___f_3947_, 5, v___x_3946_);
lean_closure_set(v___f_3947_, 6, v_body_3942_);
v___x_3948_ = lean_expr_instantiate_rev(v_binderType_3941_, v_fvars_3932_);
lean_dec_ref(v_fvars_3932_);
lean_dec_ref(v_binderType_3941_);
v___x_3949_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3927_, v_post_3928_, v_usedLetOnly_3929_, v_skipConstInApp_3930_, v_skipInstances_3931_, v___x_3948_, v_a_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_);
if (lean_ptr_tag(v___x_3949_) == 0)
{
lean_object* v_a_3950_; uint8_t v___x_3951_; lean_object* v___x_3952_; 
v_a_3950_ = lean_ctor_get(v___x_3949_, 0);
lean_inc(v_a_3950_);
lean_dec_ref_known(v___x_3949_, 1);
v___x_3951_ = 0;
v___x_3952_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_binderName_3940_, v_binderInfo_3943_, v_a_3950_, v___f_3947_, v___x_3951_, v_a_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_);
return v___x_3952_;
}
else
{
lean_dec_ref(v___f_3947_);
lean_dec(v_binderName_3940_);
return v___x_3949_;
}
}
else
{
lean_object* v___x_3953_; lean_object* v___x_3954_; 
v___x_3953_ = lean_expr_instantiate_rev(v_e_3933_, v_fvars_3932_);
lean_dec_ref(v_e_3933_);
lean_inc_ref(v_post_3928_);
lean_inc_ref(v_pre_3927_);
v___x_3954_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3927_, v_post_3928_, v_usedLetOnly_3929_, v_skipConstInApp_3930_, v_skipInstances_3931_, v___x_3953_, v_a_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_);
if (lean_ptr_tag(v___x_3954_) == 0)
{
lean_object* v_a_3955_; uint8_t v___x_3956_; uint8_t v___x_3957_; uint8_t v___x_3958_; lean_object* v___x_3959_; 
v_a_3955_ = lean_ctor_get(v___x_3954_, 0);
lean_inc(v_a_3955_);
lean_dec_ref_known(v___x_3954_, 1);
v___x_3956_ = 0;
v___x_3957_ = 1;
v___x_3958_ = 1;
v___x_3959_ = l_Lean_Meta_mkLambdaFVars(v_fvars_3932_, v_a_3955_, v___x_3956_, v_usedLetOnly_3929_, v___x_3956_, v___x_3957_, v___x_3958_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_);
lean_dec_ref(v_fvars_3932_);
if (lean_ptr_tag(v___x_3959_) == 0)
{
lean_object* v_a_3960_; lean_object* v___x_3961_; 
v_a_3960_ = lean_ctor_get(v___x_3959_, 0);
lean_inc(v_a_3960_);
lean_dec_ref_known(v___x_3959_, 1);
v___x_3961_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3927_, v_post_3928_, v_usedLetOnly_3929_, v_skipConstInApp_3930_, v_skipInstances_3931_, v_a_3960_, v_a_3934_, v___y_3935_, v___y_3936_, v___y_3937_, v___y_3938_);
return v___x_3961_;
}
else
{
lean_dec_ref(v_post_3928_);
lean_dec_ref(v_pre_3927_);
return v___x_3959_;
}
}
else
{
lean_dec_ref(v_fvars_3932_);
lean_dec_ref(v_post_3928_);
lean_dec_ref(v_pre_3927_);
return v___x_3954_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0(lean_object* v_fvars_3962_, lean_object* v_pre_3963_, lean_object* v_post_3964_, uint8_t v_usedLetOnly_3965_, uint8_t v_skipConstInApp_3966_, uint8_t v_skipInstances_3967_, lean_object* v_body_3968_, lean_object* v_x_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_){
_start:
{
lean_object* v___x_3976_; lean_object* v___x_3977_; 
v___x_3976_ = lean_array_push(v_fvars_3962_, v_x_3969_);
v___x_3977_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(v_pre_3963_, v_post_3964_, v_usedLetOnly_3965_, v_skipConstInApp_3966_, v_skipInstances_3967_, v___x_3976_, v_body_3968_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_, v___y_3974_);
return v___x_3977_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0___boxed(lean_object* v_fvars_3978_, lean_object* v_pre_3979_, lean_object* v_post_3980_, lean_object* v_usedLetOnly_3981_, lean_object* v_skipConstInApp_3982_, lean_object* v_skipInstances_3983_, lean_object* v_body_3984_, lean_object* v_x_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_){
_start:
{
uint8_t v_usedLetOnly_boxed_3992_; uint8_t v_skipConstInApp_boxed_3993_; uint8_t v_skipInstances_boxed_3994_; lean_object* v_res_3995_; 
v_usedLetOnly_boxed_3992_ = lean_unbox(v_usedLetOnly_3981_);
v_skipConstInApp_boxed_3993_ = lean_unbox(v_skipConstInApp_3982_);
v_skipInstances_boxed_3994_ = lean_unbox(v_skipInstances_3983_);
v_res_3995_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0(v_fvars_3978_, v_pre_3979_, v_post_3980_, v_usedLetOnly_boxed_3992_, v_skipConstInApp_boxed_3993_, v_skipInstances_boxed_3994_, v_body_3984_, v_x_3985_, v___y_3986_, v___y_3987_, v___y_3988_, v___y_3989_, v___y_3990_);
lean_dec(v___y_3990_);
lean_dec_ref(v___y_3989_);
lean_dec(v___y_3988_);
lean_dec_ref(v___y_3987_);
lean_dec(v___y_3986_);
return v_res_3995_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(lean_object* v_pre_3996_, lean_object* v_post_3997_, uint8_t v_usedLetOnly_3998_, uint8_t v_skipConstInApp_3999_, uint8_t v_skipInstances_4000_, lean_object* v_fvars_4001_, lean_object* v_e_4002_, lean_object* v_a_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_, lean_object* v___y_4007_){
_start:
{
if (lean_ptr_tag(v_e_4002_) == 8)
{
lean_object* v_declName_4009_; lean_object* v_type_4010_; lean_object* v_value_4011_; lean_object* v_body_4012_; uint8_t v_nondep_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___f_4017_; lean_object* v___x_4018_; lean_object* v___x_4019_; 
v_declName_4009_ = lean_ctor_get(v_e_4002_, 0);
lean_inc(v_declName_4009_);
v_type_4010_ = lean_ctor_get(v_e_4002_, 1);
lean_inc_ref(v_type_4010_);
v_value_4011_ = lean_ctor_get(v_e_4002_, 2);
lean_inc_ref(v_value_4011_);
v_body_4012_ = lean_ctor_get(v_e_4002_, 3);
lean_inc_ref(v_body_4012_);
v_nondep_4013_ = lean_ctor_get_uint8(v_e_4002_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_4002_, 4);
v___x_4014_ = lean_box(v_usedLetOnly_3998_);
v___x_4015_ = lean_box(v_skipConstInApp_3999_);
v___x_4016_ = lean_box(v_skipInstances_4000_);
lean_inc_ref_n(v_post_3997_, 2);
lean_inc_ref_n(v_pre_3996_, 2);
lean_inc_ref(v_fvars_4001_);
v___f_4017_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0___boxed), 14, 7);
lean_closure_set(v___f_4017_, 0, v_fvars_4001_);
lean_closure_set(v___f_4017_, 1, v_pre_3996_);
lean_closure_set(v___f_4017_, 2, v_post_3997_);
lean_closure_set(v___f_4017_, 3, v___x_4014_);
lean_closure_set(v___f_4017_, 4, v___x_4015_);
lean_closure_set(v___f_4017_, 5, v___x_4016_);
lean_closure_set(v___f_4017_, 6, v_body_4012_);
v___x_4018_ = lean_expr_instantiate_rev(v_type_4010_, v_fvars_4001_);
lean_dec_ref(v_type_4010_);
v___x_4019_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3996_, v_post_3997_, v_usedLetOnly_3998_, v_skipConstInApp_3999_, v_skipInstances_4000_, v___x_4018_, v_a_4003_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_);
if (lean_ptr_tag(v___x_4019_) == 0)
{
lean_object* v_a_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; 
v_a_4020_ = lean_ctor_get(v___x_4019_, 0);
lean_inc(v_a_4020_);
lean_dec_ref_known(v___x_4019_, 1);
v___x_4021_ = lean_expr_instantiate_rev(v_value_4011_, v_fvars_4001_);
lean_dec_ref(v_fvars_4001_);
lean_dec_ref(v_value_4011_);
v___x_4022_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3996_, v_post_3997_, v_usedLetOnly_3998_, v_skipConstInApp_3999_, v_skipInstances_4000_, v___x_4021_, v_a_4003_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_);
if (lean_ptr_tag(v___x_4022_) == 0)
{
lean_object* v_a_4023_; uint8_t v___x_4024_; lean_object* v___x_4025_; 
v_a_4023_ = lean_ctor_get(v___x_4022_, 0);
lean_inc(v_a_4023_);
lean_dec_ref_known(v___x_4022_, 1);
v___x_4024_ = 0;
v___x_4025_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(v_declName_4009_, v_a_4020_, v_a_4023_, v___f_4017_, v_nondep_4013_, v___x_4024_, v_a_4003_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_);
return v___x_4025_;
}
else
{
lean_dec(v_a_4020_);
lean_dec_ref(v___f_4017_);
lean_dec(v_declName_4009_);
return v___x_4022_;
}
}
else
{
lean_dec_ref(v___f_4017_);
lean_dec_ref(v_value_4011_);
lean_dec(v_declName_4009_);
lean_dec_ref(v_fvars_4001_);
lean_dec_ref(v_post_3997_);
lean_dec_ref(v_pre_3996_);
return v___x_4019_;
}
}
else
{
lean_object* v___x_4026_; lean_object* v___x_4027_; 
v___x_4026_ = lean_expr_instantiate_rev(v_e_4002_, v_fvars_4001_);
lean_dec_ref(v_e_4002_);
lean_inc_ref(v_post_3997_);
lean_inc_ref(v_pre_3996_);
v___x_4027_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3996_, v_post_3997_, v_usedLetOnly_3998_, v_skipConstInApp_3999_, v_skipInstances_4000_, v___x_4026_, v_a_4003_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_);
if (lean_ptr_tag(v___x_4027_) == 0)
{
lean_object* v_a_4028_; uint8_t v___x_4029_; uint8_t v___x_4030_; lean_object* v___x_4031_; 
v_a_4028_ = lean_ctor_get(v___x_4027_, 0);
lean_inc(v_a_4028_);
lean_dec_ref_known(v___x_4027_, 1);
v___x_4029_ = 0;
v___x_4030_ = 1;
v___x_4031_ = l_Lean_Meta_mkLetFVars(v_fvars_4001_, v_a_4028_, v_usedLetOnly_3998_, v___x_4029_, v___x_4030_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_);
lean_dec_ref(v_fvars_4001_);
if (lean_ptr_tag(v___x_4031_) == 0)
{
lean_object* v_a_4032_; lean_object* v___x_4033_; 
v_a_4032_ = lean_ctor_get(v___x_4031_, 0);
lean_inc(v_a_4032_);
lean_dec_ref_known(v___x_4031_, 1);
v___x_4033_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3996_, v_post_3997_, v_usedLetOnly_3998_, v_skipConstInApp_3999_, v_skipInstances_4000_, v_a_4032_, v_a_4003_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_);
return v___x_4033_;
}
else
{
lean_dec_ref(v_post_3997_);
lean_dec_ref(v_pre_3996_);
return v___x_4031_;
}
}
else
{
lean_dec_ref(v_fvars_4001_);
lean_dec_ref(v_post_3997_);
lean_dec_ref(v_pre_3996_);
return v___x_4027_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1(uint8_t v_skipInstances_4034_, lean_object* v_pre_4035_, lean_object* v_post_4036_, uint8_t v_usedLetOnly_4037_, uint8_t v_skipConstInApp_4038_, lean_object* v___x_4039_, lean_object* v_e_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_, lean_object* v___y_4045_){
_start:
{
lean_object* v___y_4048_; lean_object* v_f_4049_; lean_object* v___y_4050_; lean_object* v___x_4090_; 
v___x_4090_ = l_Lean_Core_checkSystem(v___x_4039_, v___y_4044_, v___y_4045_);
if (lean_ptr_tag(v___x_4090_) == 0)
{
lean_object* v___x_4091_; 
lean_dec_ref_known(v___x_4090_, 1);
lean_inc_ref(v_pre_4035_);
lean_inc(v___y_4045_);
lean_inc_ref(v___y_4044_);
lean_inc(v___y_4043_);
lean_inc_ref(v___y_4042_);
lean_inc_ref(v_e_4040_);
v___x_4091_ = lean_apply_6(v_pre_4035_, v_e_4040_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_, lean_box(0));
if (lean_ptr_tag(v___x_4091_) == 0)
{
lean_object* v_a_4092_; lean_object* v___x_4094_; uint8_t v_isShared_4095_; uint8_t v_isSharedCheck_4150_; 
v_a_4092_ = lean_ctor_get(v___x_4091_, 0);
v_isSharedCheck_4150_ = !lean_is_exclusive(v___x_4091_);
if (v_isSharedCheck_4150_ == 0)
{
v___x_4094_ = v___x_4091_;
v_isShared_4095_ = v_isSharedCheck_4150_;
goto v_resetjp_4093_;
}
else
{
lean_inc(v_a_4092_);
lean_dec(v___x_4091_);
v___x_4094_ = lean_box(0);
v_isShared_4095_ = v_isSharedCheck_4150_;
goto v_resetjp_4093_;
}
v_resetjp_4093_:
{
lean_object* v___y_4097_; lean_object* v___y_4098_; lean_object* v___y_4099_; lean_object* v_f_4103_; lean_object* v_args_4104_; lean_object* v___y_4105_; lean_object* v___y_4108_; 
switch(lean_obj_tag(v_a_4092_))
{
case 0:
{
lean_object* v_e_4142_; lean_object* v___x_4144_; 
lean_dec_ref(v_e_4040_);
lean_dec_ref(v_post_4036_);
lean_dec_ref(v_pre_4035_);
v_e_4142_ = lean_ctor_get(v_a_4092_, 0);
lean_inc_ref(v_e_4142_);
lean_dec_ref_known(v_a_4092_, 1);
if (v_isShared_4095_ == 0)
{
lean_ctor_set(v___x_4094_, 0, v_e_4142_);
v___x_4144_ = v___x_4094_;
goto v_reusejp_4143_;
}
else
{
lean_object* v_reuseFailAlloc_4145_; 
v_reuseFailAlloc_4145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4145_, 0, v_e_4142_);
v___x_4144_ = v_reuseFailAlloc_4145_;
goto v_reusejp_4143_;
}
v_reusejp_4143_:
{
return v___x_4144_;
}
}
case 1:
{
lean_object* v_e_4146_; lean_object* v___x_4147_; 
lean_del_object(v___x_4094_);
lean_dec_ref(v_e_4040_);
v_e_4146_ = lean_ctor_get(v_a_4092_, 0);
lean_inc_ref(v_e_4146_);
lean_dec_ref_known(v_a_4092_, 1);
v___x_4147_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v_e_4146_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4147_;
}
default: 
{
lean_object* v_e_x3f_4148_; 
lean_del_object(v___x_4094_);
v_e_x3f_4148_ = lean_ctor_get(v_a_4092_, 0);
lean_inc(v_e_x3f_4148_);
lean_dec_ref_known(v_a_4092_, 1);
if (!lean_is_scalar(v_e_x3f_4148_))
{
lean_object* v_val_4149_; 
lean_dec_ref(v_e_4040_);
v_val_4149_ = lean_ctor_get(v_e_x3f_4148_, 0);
lean_inc(v_val_4149_);
lean_dec_ref_known(v_e_x3f_4148_, 1);
v___y_4108_ = v_val_4149_;
goto v___jp_4107_;
}
else
{
v___y_4108_ = v_e_4040_;
goto v___jp_4107_;
}
}
}
v___jp_4096_:
{
lean_object* v___x_4100_; 
lean_inc_ref(v_post_4036_);
lean_inc_ref(v_pre_4035_);
v___x_4100_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___y_4099_, v___y_4097_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
if (lean_ptr_tag(v___x_4100_) == 0)
{
lean_object* v_a_4101_; 
v_a_4101_ = lean_ctor_get(v___x_4100_, 0);
lean_inc(v_a_4101_);
lean_dec_ref_known(v___x_4100_, 1);
v___y_4048_ = v___y_4098_;
v_f_4049_ = v_a_4101_;
v___y_4050_ = v___y_4097_;
goto v___jp_4047_;
}
else
{
lean_dec_ref(v___y_4098_);
lean_dec_ref(v_post_4036_);
lean_dec_ref(v_pre_4035_);
return v___x_4100_;
}
}
v___jp_4102_:
{
if (v_skipConstInApp_4038_ == 0)
{
v___y_4097_ = v___y_4105_;
v___y_4098_ = v_args_4104_;
v___y_4099_ = v_f_4103_;
goto v___jp_4096_;
}
else
{
uint8_t v___x_4106_; 
v___x_4106_ = l_Lean_Expr_isConst(v_f_4103_);
if (v___x_4106_ == 0)
{
v___y_4097_ = v___y_4105_;
v___y_4098_ = v_args_4104_;
v___y_4099_ = v_f_4103_;
goto v___jp_4096_;
}
else
{
v___y_4048_ = v_args_4104_;
v_f_4049_ = v_f_4103_;
v___y_4050_ = v___y_4105_;
goto v___jp_4047_;
}
}
}
v___jp_4107_:
{
switch(lean_ptr_tag(v___y_4108_))
{
case 7:
{
lean_object* v___x_4109_; lean_object* v___x_4110_; 
v___x_4109_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_4110_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___x_4109_, v___y_4108_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4110_;
}
case 6:
{
lean_object* v___x_4111_; lean_object* v___x_4112_; 
v___x_4111_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_4112_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___x_4111_, v___y_4108_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4112_;
}
case 8:
{
lean_object* v___x_4113_; lean_object* v___x_4114_; 
v___x_4113_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_4114_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___x_4113_, v___y_4108_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4114_;
}
case 5:
{
lean_object* v___x_4115_; uint8_t v___x_4116_; 
v___x_4115_ = l_Lean_Expr_getAppFn(v___y_4108_);
v___x_4116_ = l_Lean_Expr_isApp(v___y_4108_);
if (v___x_4116_ == 0)
{
lean_object* v___x_4117_; 
lean_dec_ref_known(v___y_4108_, 2);
v___x_4117_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v_f_4103_ = v___x_4115_;
v_args_4104_ = v___x_4117_;
v___y_4105_ = v___y_4041_;
goto v___jp_4102_;
}
else
{
lean_object* v___x_4118_; lean_object* v___x_4119_; 
v___x_4118_ = l_Lean_Expr_getAppNumArgs(v___y_4108_);
v___x_4119_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4118_, v___y_4108_);
lean_dec_ref_known(v___y_4108_, 2);
lean_dec(v___x_4118_);
v_f_4103_ = v___x_4115_;
v_args_4104_ = v___x_4119_;
v___y_4105_ = v___y_4041_;
goto v___jp_4102_;
}
}
case 10:
{
lean_object* v_data_4120_; lean_object* v_expr_4121_; lean_object* v___x_4122_; 
v_data_4120_ = lean_ctor_get(v___y_4108_, 0);
v_expr_4121_ = lean_ctor_get(v___y_4108_, 1);
lean_inc_ref(v_expr_4121_);
lean_inc_ref(v_post_4036_);
lean_inc_ref(v_pre_4035_);
v___x_4122_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v_expr_4121_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
if (lean_ptr_tag(v___x_4122_) == 0)
{
lean_object* v_a_4123_; size_t v___x_4124_; size_t v___x_4125_; uint8_t v___x_4126_; 
v_a_4123_ = lean_ctor_get(v___x_4122_, 0);
lean_inc(v_a_4123_);
lean_dec_ref_known(v___x_4122_, 1);
v___x_4124_ = lean_ptr_addr(v_expr_4121_);
v___x_4125_ = lean_ptr_addr(v_a_4123_);
v___x_4126_ = lean_usize_dec_eq(v___x_4124_, v___x_4125_);
if (v___x_4126_ == 0)
{
lean_object* v___x_4127_; lean_object* v___x_4128_; 
lean_inc(v_data_4120_);
lean_dec_ref_known(v___y_4108_, 2);
v___x_4127_ = l_Lean_Expr_mdata___override(v_data_4120_, v_a_4123_);
v___x_4128_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___x_4127_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4128_;
}
else
{
lean_object* v___x_4129_; 
lean_dec(v_a_4123_);
v___x_4129_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___y_4108_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4129_;
}
}
else
{
lean_dec_ref_known(v___y_4108_, 2);
lean_dec_ref(v_post_4036_);
lean_dec_ref(v_pre_4035_);
return v___x_4122_;
}
}
case 11:
{
lean_object* v_typeName_4130_; lean_object* v_idx_4131_; lean_object* v_struct_4132_; lean_object* v___x_4133_; 
v_typeName_4130_ = lean_ctor_get(v___y_4108_, 0);
v_idx_4131_ = lean_ctor_get(v___y_4108_, 1);
v_struct_4132_ = lean_ctor_get(v___y_4108_, 2);
lean_inc_ref(v_struct_4132_);
lean_inc_ref(v_post_4036_);
lean_inc_ref(v_pre_4035_);
v___x_4133_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v_struct_4132_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
if (lean_ptr_tag(v___x_4133_) == 0)
{
lean_object* v_a_4134_; size_t v___x_4135_; size_t v___x_4136_; uint8_t v___x_4137_; 
v_a_4134_ = lean_ctor_get(v___x_4133_, 0);
lean_inc(v_a_4134_);
lean_dec_ref_known(v___x_4133_, 1);
v___x_4135_ = lean_ptr_addr(v_struct_4132_);
v___x_4136_ = lean_ptr_addr(v_a_4134_);
v___x_4137_ = lean_usize_dec_eq(v___x_4135_, v___x_4136_);
if (v___x_4137_ == 0)
{
lean_object* v___x_4138_; lean_object* v___x_4139_; 
lean_inc(v_idx_4131_);
lean_inc(v_typeName_4130_);
lean_dec_ref_known(v___y_4108_, 3);
v___x_4138_ = l_Lean_Expr_proj___override(v_typeName_4130_, v_idx_4131_, v_a_4134_);
v___x_4139_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___x_4138_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4139_;
}
else
{
lean_object* v___x_4140_; 
lean_dec(v_a_4134_);
v___x_4140_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___y_4108_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4140_;
}
}
else
{
lean_dec_ref_known(v___y_4108_, 3);
lean_dec_ref(v_post_4036_);
lean_dec_ref(v_pre_4035_);
return v___x_4133_;
}
}
default: 
{
lean_object* v___x_4141_; 
v___x_4141_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___y_4108_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4141_;
}
}
}
}
}
else
{
lean_object* v_a_4151_; lean_object* v___x_4153_; uint8_t v_isShared_4154_; uint8_t v_isSharedCheck_4158_; 
lean_dec_ref(v_e_4040_);
lean_dec_ref(v_post_4036_);
lean_dec_ref(v_pre_4035_);
v_a_4151_ = lean_ctor_get(v___x_4091_, 0);
v_isSharedCheck_4158_ = !lean_is_exclusive(v___x_4091_);
if (v_isSharedCheck_4158_ == 0)
{
v___x_4153_ = v___x_4091_;
v_isShared_4154_ = v_isSharedCheck_4158_;
goto v_resetjp_4152_;
}
else
{
lean_inc(v_a_4151_);
lean_dec(v___x_4091_);
v___x_4153_ = lean_box(0);
v_isShared_4154_ = v_isSharedCheck_4158_;
goto v_resetjp_4152_;
}
v_resetjp_4152_:
{
lean_object* v___x_4156_; 
if (v_isShared_4154_ == 0)
{
v___x_4156_ = v___x_4153_;
goto v_reusejp_4155_;
}
else
{
lean_object* v_reuseFailAlloc_4157_; 
v_reuseFailAlloc_4157_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4157_, 0, v_a_4151_);
v___x_4156_ = v_reuseFailAlloc_4157_;
goto v_reusejp_4155_;
}
v_reusejp_4155_:
{
return v___x_4156_;
}
}
}
}
else
{
lean_object* v_a_4159_; lean_object* v___x_4161_; uint8_t v_isShared_4162_; uint8_t v_isSharedCheck_4166_; 
lean_dec_ref(v_e_4040_);
lean_dec_ref(v_post_4036_);
lean_dec_ref(v_pre_4035_);
v_a_4159_ = lean_ctor_get(v___x_4090_, 0);
v_isSharedCheck_4166_ = !lean_is_exclusive(v___x_4090_);
if (v_isSharedCheck_4166_ == 0)
{
v___x_4161_ = v___x_4090_;
v_isShared_4162_ = v_isSharedCheck_4166_;
goto v_resetjp_4160_;
}
else
{
lean_inc(v_a_4159_);
lean_dec(v___x_4090_);
v___x_4161_ = lean_box(0);
v_isShared_4162_ = v_isSharedCheck_4166_;
goto v_resetjp_4160_;
}
v_resetjp_4160_:
{
lean_object* v___x_4164_; 
if (v_isShared_4162_ == 0)
{
v___x_4164_ = v___x_4161_;
goto v_reusejp_4163_;
}
else
{
lean_object* v_reuseFailAlloc_4165_; 
v_reuseFailAlloc_4165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4165_, 0, v_a_4159_);
v___x_4164_ = v_reuseFailAlloc_4165_;
goto v_reusejp_4163_;
}
v_reusejp_4163_:
{
return v___x_4164_;
}
}
}
v___jp_4047_:
{
if (v_skipInstances_4034_ == 0)
{
size_t v_sz_4051_; size_t v___x_4052_; lean_object* v___x_4053_; 
v_sz_4051_ = lean_array_size(v___y_4048_);
v___x_4052_ = ((size_t)0ULL);
lean_inc_ref(v_post_4036_);
lean_inc_ref(v_pre_4035_);
v___x_4053_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v_sz_4051_, v___x_4052_, v___y_4048_, v___y_4050_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
if (lean_ptr_tag(v___x_4053_) == 0)
{
lean_object* v_a_4054_; lean_object* v___x_4055_; lean_object* v___x_4056_; 
v_a_4054_ = lean_ctor_get(v___x_4053_, 0);
lean_inc(v_a_4054_);
lean_dec_ref_known(v___x_4053_, 1);
v___x_4055_ = l_Lean_mkAppN(v_f_4049_, v_a_4054_);
lean_dec(v_a_4054_);
v___x_4056_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___x_4055_, v___y_4050_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4056_;
}
else
{
lean_object* v_a_4057_; lean_object* v___x_4059_; uint8_t v_isShared_4060_; uint8_t v_isSharedCheck_4064_; 
lean_dec_ref(v_f_4049_);
lean_dec_ref(v_post_4036_);
lean_dec_ref(v_pre_4035_);
v_a_4057_ = lean_ctor_get(v___x_4053_, 0);
v_isSharedCheck_4064_ = !lean_is_exclusive(v___x_4053_);
if (v_isSharedCheck_4064_ == 0)
{
v___x_4059_ = v___x_4053_;
v_isShared_4060_ = v_isSharedCheck_4064_;
goto v_resetjp_4058_;
}
else
{
lean_inc(v_a_4057_);
lean_dec(v___x_4053_);
v___x_4059_ = lean_box(0);
v_isShared_4060_ = v_isSharedCheck_4064_;
goto v_resetjp_4058_;
}
v_resetjp_4058_:
{
lean_object* v___x_4062_; 
if (v_isShared_4060_ == 0)
{
v___x_4062_ = v___x_4059_;
goto v_reusejp_4061_;
}
else
{
lean_object* v_reuseFailAlloc_4063_; 
v_reuseFailAlloc_4063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4063_, 0, v_a_4057_);
v___x_4062_ = v_reuseFailAlloc_4063_;
goto v_reusejp_4061_;
}
v_reusejp_4061_:
{
return v___x_4062_;
}
}
}
}
else
{
lean_object* v___x_4065_; lean_object* v___x_4066_; 
v___x_4065_ = lean_array_get_size(v___y_4048_);
lean_inc_ref(v_f_4049_);
v___x_4066_ = l_Lean_Meta_getFunInfoNArgs(v_f_4049_, v___x_4065_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
if (lean_ptr_tag(v___x_4066_) == 0)
{
lean_object* v_a_4067_; lean_object* v_paramInfo_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; 
v_a_4067_ = lean_ctor_get(v___x_4066_, 0);
lean_inc(v_a_4067_);
lean_dec_ref_known(v___x_4066_, 1);
v_paramInfo_4068_ = lean_ctor_get(v_a_4067_, 0);
lean_inc_ref(v_paramInfo_4068_);
lean_dec(v_a_4067_);
v___x_4069_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_4036_);
lean_inc_ref(v_pre_4035_);
v___x_4070_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(v___x_4065_, v_paramInfo_4068_, v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___x_4069_, v___y_4048_, v___y_4050_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
lean_dec_ref(v_paramInfo_4068_);
if (lean_ptr_tag(v___x_4070_) == 0)
{
lean_object* v_a_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; 
v_a_4071_ = lean_ctor_get(v___x_4070_, 0);
lean_inc(v_a_4071_);
lean_dec_ref_known(v___x_4070_, 1);
v___x_4072_ = l_Lean_mkAppN(v_f_4049_, v_a_4071_);
lean_dec(v_a_4071_);
v___x_4073_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4035_, v_post_4036_, v_usedLetOnly_4037_, v_skipConstInApp_4038_, v_skipInstances_4034_, v___x_4072_, v___y_4050_, v___y_4042_, v___y_4043_, v___y_4044_, v___y_4045_);
return v___x_4073_;
}
else
{
lean_object* v_a_4074_; lean_object* v___x_4076_; uint8_t v_isShared_4077_; uint8_t v_isSharedCheck_4081_; 
lean_dec_ref(v_f_4049_);
lean_dec_ref(v_post_4036_);
lean_dec_ref(v_pre_4035_);
v_a_4074_ = lean_ctor_get(v___x_4070_, 0);
v_isSharedCheck_4081_ = !lean_is_exclusive(v___x_4070_);
if (v_isSharedCheck_4081_ == 0)
{
v___x_4076_ = v___x_4070_;
v_isShared_4077_ = v_isSharedCheck_4081_;
goto v_resetjp_4075_;
}
else
{
lean_inc(v_a_4074_);
lean_dec(v___x_4070_);
v___x_4076_ = lean_box(0);
v_isShared_4077_ = v_isSharedCheck_4081_;
goto v_resetjp_4075_;
}
v_resetjp_4075_:
{
lean_object* v___x_4079_; 
if (v_isShared_4077_ == 0)
{
v___x_4079_ = v___x_4076_;
goto v_reusejp_4078_;
}
else
{
lean_object* v_reuseFailAlloc_4080_; 
v_reuseFailAlloc_4080_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4080_, 0, v_a_4074_);
v___x_4079_ = v_reuseFailAlloc_4080_;
goto v_reusejp_4078_;
}
v_reusejp_4078_:
{
return v___x_4079_;
}
}
}
}
else
{
lean_object* v_a_4082_; lean_object* v___x_4084_; uint8_t v_isShared_4085_; uint8_t v_isSharedCheck_4089_; 
lean_dec_ref(v_f_4049_);
lean_dec_ref(v___y_4048_);
lean_dec_ref(v_post_4036_);
lean_dec_ref(v_pre_4035_);
v_a_4082_ = lean_ctor_get(v___x_4066_, 0);
v_isSharedCheck_4089_ = !lean_is_exclusive(v___x_4066_);
if (v_isSharedCheck_4089_ == 0)
{
v___x_4084_ = v___x_4066_;
v_isShared_4085_ = v_isSharedCheck_4089_;
goto v_resetjp_4083_;
}
else
{
lean_inc(v_a_4082_);
lean_dec(v___x_4066_);
v___x_4084_ = lean_box(0);
v_isShared_4085_ = v_isSharedCheck_4089_;
goto v_resetjp_4083_;
}
v_resetjp_4083_:
{
lean_object* v___x_4087_; 
if (v_isShared_4085_ == 0)
{
v___x_4087_ = v___x_4084_;
goto v_reusejp_4086_;
}
else
{
lean_object* v_reuseFailAlloc_4088_; 
v_reuseFailAlloc_4088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4088_, 0, v_a_4082_);
v___x_4087_ = v_reuseFailAlloc_4088_;
goto v_reusejp_4086_;
}
v_reusejp_4086_:
{
return v___x_4087_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1___boxed(lean_object* v_skipInstances_4167_, lean_object* v_pre_4168_, lean_object* v_post_4169_, lean_object* v_usedLetOnly_4170_, lean_object* v_skipConstInApp_4171_, lean_object* v___x_4172_, lean_object* v_e_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_, lean_object* v___y_4179_){
_start:
{
uint8_t v_skipInstances_boxed_4180_; uint8_t v_usedLetOnly_boxed_4181_; uint8_t v_skipConstInApp_boxed_4182_; lean_object* v_res_4183_; 
v_skipInstances_boxed_4180_ = lean_unbox(v_skipInstances_4167_);
v_usedLetOnly_boxed_4181_ = lean_unbox(v_usedLetOnly_4170_);
v_skipConstInApp_boxed_4182_ = lean_unbox(v_skipConstInApp_4171_);
v_res_4183_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1(v_skipInstances_boxed_4180_, v_pre_4168_, v_post_4169_, v_usedLetOnly_boxed_4181_, v_skipConstInApp_boxed_4182_, v___x_4172_, v_e_4173_, v___y_4174_, v___y_4175_, v___y_4176_, v___y_4177_, v___y_4178_);
lean_dec(v___y_4178_);
lean_dec_ref(v___y_4177_);
lean_dec(v___y_4176_);
lean_dec_ref(v___y_4175_);
lean_dec(v___y_4174_);
return v_res_4183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(lean_object* v_pre_4184_, lean_object* v_post_4185_, uint8_t v_usedLetOnly_4186_, uint8_t v_skipConstInApp_4187_, uint8_t v_skipInstances_4188_, lean_object* v_e_4189_, lean_object* v_a_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_){
_start:
{
lean_object* v___x_4196_; lean_object* v___x_4197_; 
lean_inc(v_a_4190_);
v___x_4196_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_4196_, 0, lean_box(0));
lean_closure_set(v___x_4196_, 1, lean_box(0));
lean_closure_set(v___x_4196_, 2, v_a_4190_);
v___x_4197_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_box(0), v___x_4196_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_);
if (lean_ptr_tag(v___x_4197_) == 0)
{
lean_object* v_a_4198_; lean_object* v___x_4200_; uint8_t v_isShared_4201_; uint8_t v_isSharedCheck_4232_; 
v_a_4198_ = lean_ctor_get(v___x_4197_, 0);
v_isSharedCheck_4232_ = !lean_is_exclusive(v___x_4197_);
if (v_isSharedCheck_4232_ == 0)
{
v___x_4200_ = v___x_4197_;
v_isShared_4201_ = v_isSharedCheck_4232_;
goto v_resetjp_4199_;
}
else
{
lean_inc(v_a_4198_);
lean_dec(v___x_4197_);
v___x_4200_ = lean_box(0);
v_isShared_4201_ = v_isSharedCheck_4232_;
goto v_resetjp_4199_;
}
v_resetjp_4199_:
{
lean_object* v___x_4202_; 
v___x_4202_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v_a_4198_, v_e_4189_);
lean_dec(v_a_4198_);
if (!lean_is_scalar(v___x_4202_))
{
lean_object* v_val_4228_; lean_object* v___x_4230_; 
lean_dec_ref(v_e_4189_);
lean_dec_ref(v_post_4185_);
lean_dec_ref(v_pre_4184_);
v_val_4228_ = lean_ctor_get(v___x_4202_, 0);
lean_inc(v_val_4228_);
lean_dec_ref_known(v___x_4202_, 1);
if (v_isShared_4201_ == 0)
{
lean_ctor_set(v___x_4200_, 0, v_val_4228_);
v___x_4230_ = v___x_4200_;
goto v_reusejp_4229_;
}
else
{
lean_object* v_reuseFailAlloc_4231_; 
v_reuseFailAlloc_4231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4231_, 0, v_val_4228_);
v___x_4230_ = v_reuseFailAlloc_4231_;
goto v_reusejp_4229_;
}
v_reusejp_4229_:
{
return v___x_4230_;
}
}
else
{
lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___x_4206_; lean_object* v___f_4207_; lean_object* v___x_4208_; 
lean_del_object(v___x_4200_);
v___x_4203_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0));
v___x_4204_ = lean_box(v_skipInstances_4188_);
v___x_4205_ = lean_box(v_usedLetOnly_4186_);
v___x_4206_ = lean_box(v_skipConstInApp_4187_);
lean_inc_ref(v_e_4189_);
v___f_4207_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1___boxed), 13, 7);
lean_closure_set(v___f_4207_, 0, v___x_4204_);
lean_closure_set(v___f_4207_, 1, v_pre_4184_);
lean_closure_set(v___f_4207_, 2, v_post_4185_);
lean_closure_set(v___f_4207_, 3, v___x_4205_);
lean_closure_set(v___f_4207_, 4, v___x_4206_);
lean_closure_set(v___f_4207_, 5, v___x_4203_);
lean_closure_set(v___f_4207_, 6, v_e_4189_);
v___x_4208_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(v___f_4207_, v_a_4190_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_);
if (lean_ptr_tag(v___x_4208_) == 0)
{
lean_object* v_a_4209_; lean_object* v___f_4210_; lean_object* v___x_4211_; 
v_a_4209_ = lean_ctor_get(v___x_4208_, 0);
lean_inc_n(v_a_4209_, 2);
lean_dec_ref_known(v___x_4208_, 1);
lean_inc(v_a_4190_);
v___f_4210_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_4210_, 0, v_a_4190_);
lean_closure_set(v___f_4210_, 1, v_e_4189_);
lean_closure_set(v___f_4210_, 2, v_a_4209_);
v___x_4211_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_box(0), v___f_4210_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_);
if (lean_ptr_tag(v___x_4211_) == 0)
{
lean_object* v___x_4213_; uint8_t v_isShared_4214_; uint8_t v_isSharedCheck_4218_; 
v_isSharedCheck_4218_ = !lean_is_exclusive(v___x_4211_);
if (v_isSharedCheck_4218_ == 0)
{
lean_object* v_unused_4219_; 
v_unused_4219_ = lean_ctor_get(v___x_4211_, 0);
lean_dec(v_unused_4219_);
v___x_4213_ = v___x_4211_;
v_isShared_4214_ = v_isSharedCheck_4218_;
goto v_resetjp_4212_;
}
else
{
lean_dec(v___x_4211_);
v___x_4213_ = lean_box(0);
v_isShared_4214_ = v_isSharedCheck_4218_;
goto v_resetjp_4212_;
}
v_resetjp_4212_:
{
lean_object* v___x_4216_; 
if (v_isShared_4214_ == 0)
{
lean_ctor_set(v___x_4213_, 0, v_a_4209_);
v___x_4216_ = v___x_4213_;
goto v_reusejp_4215_;
}
else
{
lean_object* v_reuseFailAlloc_4217_; 
v_reuseFailAlloc_4217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4217_, 0, v_a_4209_);
v___x_4216_ = v_reuseFailAlloc_4217_;
goto v_reusejp_4215_;
}
v_reusejp_4215_:
{
return v___x_4216_;
}
}
}
else
{
lean_object* v_a_4220_; lean_object* v___x_4222_; uint8_t v_isShared_4223_; uint8_t v_isSharedCheck_4227_; 
lean_dec(v_a_4209_);
v_a_4220_ = lean_ctor_get(v___x_4211_, 0);
v_isSharedCheck_4227_ = !lean_is_exclusive(v___x_4211_);
if (v_isSharedCheck_4227_ == 0)
{
v___x_4222_ = v___x_4211_;
v_isShared_4223_ = v_isSharedCheck_4227_;
goto v_resetjp_4221_;
}
else
{
lean_inc(v_a_4220_);
lean_dec(v___x_4211_);
v___x_4222_ = lean_box(0);
v_isShared_4223_ = v_isSharedCheck_4227_;
goto v_resetjp_4221_;
}
v_resetjp_4221_:
{
lean_object* v___x_4225_; 
if (v_isShared_4223_ == 0)
{
v___x_4225_ = v___x_4222_;
goto v_reusejp_4224_;
}
else
{
lean_object* v_reuseFailAlloc_4226_; 
v_reuseFailAlloc_4226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4226_, 0, v_a_4220_);
v___x_4225_ = v_reuseFailAlloc_4226_;
goto v_reusejp_4224_;
}
v_reusejp_4224_:
{
return v___x_4225_;
}
}
}
}
else
{
lean_dec_ref(v_e_4189_);
return v___x_4208_;
}
}
}
}
else
{
lean_object* v_a_4233_; lean_object* v___x_4235_; uint8_t v_isShared_4236_; uint8_t v_isSharedCheck_4240_; 
lean_dec_ref(v_e_4189_);
lean_dec_ref(v_post_4185_);
lean_dec_ref(v_pre_4184_);
v_a_4233_ = lean_ctor_get(v___x_4197_, 0);
v_isSharedCheck_4240_ = !lean_is_exclusive(v___x_4197_);
if (v_isSharedCheck_4240_ == 0)
{
v___x_4235_ = v___x_4197_;
v_isShared_4236_ = v_isSharedCheck_4240_;
goto v_resetjp_4234_;
}
else
{
lean_inc(v_a_4233_);
lean_dec(v___x_4197_);
v___x_4235_ = lean_box(0);
v_isShared_4236_ = v_isSharedCheck_4240_;
goto v_resetjp_4234_;
}
v_resetjp_4234_:
{
lean_object* v___x_4238_; 
if (v_isShared_4236_ == 0)
{
v___x_4238_ = v___x_4235_;
goto v_reusejp_4237_;
}
else
{
lean_object* v_reuseFailAlloc_4239_; 
v_reuseFailAlloc_4239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4239_, 0, v_a_4233_);
v___x_4238_ = v_reuseFailAlloc_4239_;
goto v_reusejp_4237_;
}
v_reusejp_4237_:
{
return v___x_4238_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(lean_object* v_pre_4241_, lean_object* v_post_4242_, uint8_t v_usedLetOnly_4243_, uint8_t v_skipConstInApp_4244_, uint8_t v_skipInstances_4245_, lean_object* v_fvars_4246_, lean_object* v_e_4247_, lean_object* v_a_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_){
_start:
{
if (lean_ptr_tag(v_e_4247_) == 7)
{
lean_object* v_binderName_4254_; lean_object* v_binderType_4255_; lean_object* v_body_4256_; uint8_t v_binderInfo_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; lean_object* v___f_4261_; lean_object* v___x_4262_; lean_object* v___x_4263_; 
v_binderName_4254_ = lean_ctor_get(v_e_4247_, 0);
lean_inc(v_binderName_4254_);
v_binderType_4255_ = lean_ctor_get(v_e_4247_, 1);
lean_inc_ref(v_binderType_4255_);
v_body_4256_ = lean_ctor_get(v_e_4247_, 2);
lean_inc_ref(v_body_4256_);
v_binderInfo_4257_ = lean_ctor_get_uint8(v_e_4247_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4247_, 3);
v___x_4258_ = lean_box(v_usedLetOnly_4243_);
v___x_4259_ = lean_box(v_skipConstInApp_4244_);
v___x_4260_ = lean_box(v_skipInstances_4245_);
lean_inc_ref(v_post_4242_);
lean_inc_ref(v_pre_4241_);
lean_inc_ref(v_fvars_4246_);
v___f_4261_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0___boxed), 14, 7);
lean_closure_set(v___f_4261_, 0, v_fvars_4246_);
lean_closure_set(v___f_4261_, 1, v_pre_4241_);
lean_closure_set(v___f_4261_, 2, v_post_4242_);
lean_closure_set(v___f_4261_, 3, v___x_4258_);
lean_closure_set(v___f_4261_, 4, v___x_4259_);
lean_closure_set(v___f_4261_, 5, v___x_4260_);
lean_closure_set(v___f_4261_, 6, v_body_4256_);
v___x_4262_ = lean_expr_instantiate_rev(v_binderType_4255_, v_fvars_4246_);
lean_dec_ref(v_fvars_4246_);
lean_dec_ref(v_binderType_4255_);
v___x_4263_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4241_, v_post_4242_, v_usedLetOnly_4243_, v_skipConstInApp_4244_, v_skipInstances_4245_, v___x_4262_, v_a_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_);
if (lean_ptr_tag(v___x_4263_) == 0)
{
lean_object* v_a_4264_; uint8_t v___x_4265_; lean_object* v___x_4266_; 
v_a_4264_ = lean_ctor_get(v___x_4263_, 0);
lean_inc(v_a_4264_);
lean_dec_ref_known(v___x_4263_, 1);
v___x_4265_ = 0;
v___x_4266_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_binderName_4254_, v_binderInfo_4257_, v_a_4264_, v___f_4261_, v___x_4265_, v_a_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_);
return v___x_4266_;
}
else
{
lean_dec_ref(v___f_4261_);
lean_dec(v_binderName_4254_);
return v___x_4263_;
}
}
else
{
lean_object* v___x_4267_; lean_object* v___x_4268_; 
v___x_4267_ = lean_expr_instantiate_rev(v_e_4247_, v_fvars_4246_);
lean_dec_ref(v_e_4247_);
lean_inc_ref(v_post_4242_);
lean_inc_ref(v_pre_4241_);
v___x_4268_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4241_, v_post_4242_, v_usedLetOnly_4243_, v_skipConstInApp_4244_, v_skipInstances_4245_, v___x_4267_, v_a_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_);
if (lean_ptr_tag(v___x_4268_) == 0)
{
lean_object* v_a_4269_; uint8_t v___x_4270_; uint8_t v___x_4271_; uint8_t v___x_4272_; lean_object* v___x_4273_; 
v_a_4269_ = lean_ctor_get(v___x_4268_, 0);
lean_inc(v_a_4269_);
lean_dec_ref_known(v___x_4268_, 1);
v___x_4270_ = 0;
v___x_4271_ = 1;
v___x_4272_ = 1;
v___x_4273_ = l_Lean_Meta_mkForallFVars(v_fvars_4246_, v_a_4269_, v___x_4270_, v_usedLetOnly_4243_, v___x_4271_, v___x_4272_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_);
lean_dec_ref(v_fvars_4246_);
if (lean_ptr_tag(v___x_4273_) == 0)
{
lean_object* v_a_4274_; lean_object* v___x_4275_; 
v_a_4274_ = lean_ctor_get(v___x_4273_, 0);
lean_inc(v_a_4274_);
lean_dec_ref_known(v___x_4273_, 1);
v___x_4275_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4241_, v_post_4242_, v_usedLetOnly_4243_, v_skipConstInApp_4244_, v_skipInstances_4245_, v_a_4274_, v_a_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_);
return v___x_4275_;
}
else
{
lean_dec_ref(v_post_4242_);
lean_dec_ref(v_pre_4241_);
return v___x_4273_;
}
}
else
{
lean_dec_ref(v_fvars_4246_);
lean_dec_ref(v_post_4242_);
lean_dec_ref(v_pre_4241_);
return v___x_4268_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0(lean_object* v_fvars_4276_, lean_object* v_pre_4277_, lean_object* v_post_4278_, uint8_t v_usedLetOnly_4279_, uint8_t v_skipConstInApp_4280_, uint8_t v_skipInstances_4281_, lean_object* v_body_4282_, lean_object* v_x_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_, lean_object* v___y_4287_, lean_object* v___y_4288_){
_start:
{
lean_object* v___x_4290_; lean_object* v___x_4291_; 
v___x_4290_ = lean_array_push(v_fvars_4276_, v_x_4283_);
v___x_4291_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(v_pre_4277_, v_post_4278_, v_usedLetOnly_4279_, v_skipConstInApp_4280_, v_skipInstances_4281_, v___x_4290_, v_body_4282_, v___y_4284_, v___y_4285_, v___y_4286_, v___y_4287_, v___y_4288_);
return v___x_4291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3___boxed(lean_object* v_pre_4292_, lean_object* v_post_4293_, lean_object* v_usedLetOnly_4294_, lean_object* v_skipConstInApp_4295_, lean_object* v_skipInstances_4296_, lean_object* v_e_4297_, lean_object* v_a_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_, lean_object* v___y_4303_){
_start:
{
uint8_t v_usedLetOnly_boxed_4304_; uint8_t v_skipConstInApp_boxed_4305_; uint8_t v_skipInstances_boxed_4306_; lean_object* v_res_4307_; 
v_usedLetOnly_boxed_4304_ = lean_unbox(v_usedLetOnly_4294_);
v_skipConstInApp_boxed_4305_ = lean_unbox(v_skipConstInApp_4295_);
v_skipInstances_boxed_4306_ = lean_unbox(v_skipInstances_4296_);
v_res_4307_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4292_, v_post_4293_, v_usedLetOnly_boxed_4304_, v_skipConstInApp_boxed_4305_, v_skipInstances_boxed_4306_, v_e_4297_, v_a_4298_, v___y_4299_, v___y_4300_, v___y_4301_, v___y_4302_);
lean_dec(v___y_4302_);
lean_dec_ref(v___y_4301_);
lean_dec(v___y_4300_);
lean_dec_ref(v___y_4299_);
lean_dec(v_a_4298_);
return v_res_4307_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2___boxed(lean_object* v_pre_4308_, lean_object* v_post_4309_, lean_object* v_usedLetOnly_4310_, lean_object* v_skipConstInApp_4311_, lean_object* v_skipInstances_4312_, lean_object* v_sz_4313_, lean_object* v_i_4314_, lean_object* v_bs_4315_, lean_object* v___y_4316_, lean_object* v___y_4317_, lean_object* v___y_4318_, lean_object* v___y_4319_, lean_object* v___y_4320_, lean_object* v___y_4321_){
_start:
{
uint8_t v_usedLetOnly_boxed_4322_; uint8_t v_skipConstInApp_boxed_4323_; uint8_t v_skipInstances_boxed_4324_; size_t v_sz_boxed_4325_; size_t v_i_boxed_4326_; lean_object* v_res_4327_; 
v_usedLetOnly_boxed_4322_ = lean_unbox(v_usedLetOnly_4310_);
v_skipConstInApp_boxed_4323_ = lean_unbox(v_skipConstInApp_4311_);
v_skipInstances_boxed_4324_ = lean_unbox(v_skipInstances_4312_);
v_sz_boxed_4325_ = lean_unbox_usize(v_sz_4313_);
lean_dec(v_sz_4313_);
v_i_boxed_4326_ = lean_unbox_usize(v_i_4314_);
lean_dec(v_i_4314_);
v_res_4327_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(v_pre_4308_, v_post_4309_, v_usedLetOnly_boxed_4322_, v_skipConstInApp_boxed_4323_, v_skipInstances_boxed_4324_, v_sz_boxed_4325_, v_i_boxed_4326_, v_bs_4315_, v___y_4316_, v___y_4317_, v___y_4318_, v___y_4319_, v___y_4320_);
lean_dec(v___y_4320_);
lean_dec_ref(v___y_4319_);
lean_dec(v___y_4318_);
lean_dec_ref(v___y_4317_);
lean_dec(v___y_4316_);
return v_res_4327_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___boxed(lean_object* v_pre_4328_, lean_object* v_post_4329_, lean_object* v_usedLetOnly_4330_, lean_object* v_skipConstInApp_4331_, lean_object* v_skipInstances_4332_, lean_object* v_e_4333_, lean_object* v_a_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_, lean_object* v___y_4339_){
_start:
{
uint8_t v_usedLetOnly_boxed_4340_; uint8_t v_skipConstInApp_boxed_4341_; uint8_t v_skipInstances_boxed_4342_; lean_object* v_res_4343_; 
v_usedLetOnly_boxed_4340_ = lean_unbox(v_usedLetOnly_4330_);
v_skipConstInApp_boxed_4341_ = lean_unbox(v_skipConstInApp_4331_);
v_skipInstances_boxed_4342_ = lean_unbox(v_skipInstances_4332_);
v_res_4343_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4328_, v_post_4329_, v_usedLetOnly_boxed_4340_, v_skipConstInApp_boxed_4341_, v_skipInstances_boxed_4342_, v_e_4333_, v_a_4334_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_);
lean_dec(v___y_4338_);
lean_dec_ref(v___y_4337_);
lean_dec(v___y_4336_);
lean_dec_ref(v___y_4335_);
lean_dec(v_a_4334_);
return v_res_4343_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___boxed(lean_object* v_pre_4344_, lean_object* v_post_4345_, lean_object* v_usedLetOnly_4346_, lean_object* v_skipConstInApp_4347_, lean_object* v_skipInstances_4348_, lean_object* v_fvars_4349_, lean_object* v_e_4350_, lean_object* v_a_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_){
_start:
{
uint8_t v_usedLetOnly_boxed_4357_; uint8_t v_skipConstInApp_boxed_4358_; uint8_t v_skipInstances_boxed_4359_; lean_object* v_res_4360_; 
v_usedLetOnly_boxed_4357_ = lean_unbox(v_usedLetOnly_4346_);
v_skipConstInApp_boxed_4358_ = lean_unbox(v_skipConstInApp_4347_);
v_skipInstances_boxed_4359_ = lean_unbox(v_skipInstances_4348_);
v_res_4360_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(v_pre_4344_, v_post_4345_, v_usedLetOnly_boxed_4357_, v_skipConstInApp_boxed_4358_, v_skipInstances_boxed_4359_, v_fvars_4349_, v_e_4350_, v_a_4351_, v___y_4352_, v___y_4353_, v___y_4354_, v___y_4355_);
lean_dec(v___y_4355_);
lean_dec_ref(v___y_4354_);
lean_dec(v___y_4353_);
lean_dec_ref(v___y_4352_);
lean_dec(v_a_4351_);
return v_res_4360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___boxed(lean_object* v_pre_4361_, lean_object* v_post_4362_, lean_object* v_usedLetOnly_4363_, lean_object* v_skipConstInApp_4364_, lean_object* v_skipInstances_4365_, lean_object* v_fvars_4366_, lean_object* v_e_4367_, lean_object* v_a_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_){
_start:
{
uint8_t v_usedLetOnly_boxed_4374_; uint8_t v_skipConstInApp_boxed_4375_; uint8_t v_skipInstances_boxed_4376_; lean_object* v_res_4377_; 
v_usedLetOnly_boxed_4374_ = lean_unbox(v_usedLetOnly_4363_);
v_skipConstInApp_boxed_4375_ = lean_unbox(v_skipConstInApp_4364_);
v_skipInstances_boxed_4376_ = lean_unbox(v_skipInstances_4365_);
v_res_4377_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(v_pre_4361_, v_post_4362_, v_usedLetOnly_boxed_4374_, v_skipConstInApp_boxed_4375_, v_skipInstances_boxed_4376_, v_fvars_4366_, v_e_4367_, v_a_4368_, v___y_4369_, v___y_4370_, v___y_4371_, v___y_4372_);
lean_dec(v___y_4372_);
lean_dec_ref(v___y_4371_);
lean_dec(v___y_4370_);
lean_dec_ref(v___y_4369_);
lean_dec(v_a_4368_);
return v_res_4377_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___boxed(lean_object* v_pre_4378_, lean_object* v_post_4379_, lean_object* v_usedLetOnly_4380_, lean_object* v_skipConstInApp_4381_, lean_object* v_skipInstances_4382_, lean_object* v_fvars_4383_, lean_object* v_e_4384_, lean_object* v_a_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_, lean_object* v___y_4390_){
_start:
{
uint8_t v_usedLetOnly_boxed_4391_; uint8_t v_skipConstInApp_boxed_4392_; uint8_t v_skipInstances_boxed_4393_; lean_object* v_res_4394_; 
v_usedLetOnly_boxed_4391_ = lean_unbox(v_usedLetOnly_4380_);
v_skipConstInApp_boxed_4392_ = lean_unbox(v_skipConstInApp_4381_);
v_skipInstances_boxed_4393_ = lean_unbox(v_skipInstances_4382_);
v_res_4394_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(v_pre_4378_, v_post_4379_, v_usedLetOnly_boxed_4391_, v_skipConstInApp_boxed_4392_, v_skipInstances_boxed_4393_, v_fvars_4383_, v_e_4384_, v_a_4385_, v___y_4386_, v___y_4387_, v___y_4388_, v___y_4389_);
lean_dec(v___y_4389_);
lean_dec_ref(v___y_4388_);
lean_dec(v___y_4387_);
lean_dec_ref(v___y_4386_);
lean_dec(v_a_4385_);
return v_res_4394_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_upperBound_4395_, lean_object* v___x_4396_, lean_object* v_pre_4397_, lean_object* v_post_4398_, lean_object* v_usedLetOnly_4399_, lean_object* v_skipConstInApp_4400_, lean_object* v_skipInstances_4401_, lean_object* v_a_4402_, lean_object* v_b_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_, lean_object* v___y_4409_){
_start:
{
uint8_t v_usedLetOnly_boxed_4410_; uint8_t v_skipConstInApp_boxed_4411_; uint8_t v_skipInstances_boxed_4412_; lean_object* v_res_4413_; 
v_usedLetOnly_boxed_4410_ = lean_unbox(v_usedLetOnly_4399_);
v_skipConstInApp_boxed_4411_ = lean_unbox(v_skipConstInApp_4400_);
v_skipInstances_boxed_4412_ = lean_unbox(v_skipInstances_4401_);
v_res_4413_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(v_upperBound_4395_, v___x_4396_, v_pre_4397_, v_post_4398_, v_usedLetOnly_boxed_4410_, v_skipConstInApp_boxed_4411_, v_skipInstances_boxed_4412_, v_a_4402_, v_b_4403_, v___y_4404_, v___y_4405_, v___y_4406_, v___y_4407_, v___y_4408_);
lean_dec(v___y_4408_);
lean_dec_ref(v___y_4407_);
lean_dec(v___y_4406_);
lean_dec_ref(v___y_4405_);
lean_dec(v___y_4404_);
lean_dec_ref(v___x_4396_);
lean_dec(v_upperBound_4395_);
return v_res_4413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(lean_object* v_input_4414_, lean_object* v_pre_4415_, lean_object* v_post_4416_, uint8_t v_usedLetOnly_4417_, uint8_t v_skipConstInApp_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_, lean_object* v___y_4422_){
_start:
{
uint8_t v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v_a_4427_; lean_object* v___x_4428_; 
v___x_4424_ = 0;
v___x_4425_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__2, &l_Lean_Core_transform___redArg___closed__2_once, _init_l_Lean_Core_transform___redArg___closed__2);
v___x_4426_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_box(0), v___x_4425_, v___y_4419_, v___y_4420_, v___y_4421_, v___y_4422_);
v_a_4427_ = lean_ctor_get(v___x_4426_, 0);
lean_inc(v_a_4427_);
lean_dec_ref(v___x_4426_);
v___x_4428_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4415_, v_post_4416_, v_usedLetOnly_4417_, v_skipConstInApp_4418_, v___x_4424_, v_input_4414_, v_a_4427_, v___y_4419_, v___y_4420_, v___y_4421_, v___y_4422_);
if (lean_ptr_tag(v___x_4428_) == 0)
{
lean_object* v_a_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4433_; uint8_t v_isShared_4434_; uint8_t v_isSharedCheck_4438_; 
v_a_4429_ = lean_ctor_get(v___x_4428_, 0);
lean_inc(v_a_4429_);
lean_dec_ref_known(v___x_4428_, 1);
v___x_4430_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_4430_, 0, lean_box(0));
lean_closure_set(v___x_4430_, 1, lean_box(0));
lean_closure_set(v___x_4430_, 2, v_a_4427_);
v___x_4431_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_box(0), v___x_4430_, v___y_4419_, v___y_4420_, v___y_4421_, v___y_4422_);
v_isSharedCheck_4438_ = !lean_is_exclusive(v___x_4431_);
if (v_isSharedCheck_4438_ == 0)
{
lean_object* v_unused_4439_; 
v_unused_4439_ = lean_ctor_get(v___x_4431_, 0);
lean_dec(v_unused_4439_);
v___x_4433_ = v___x_4431_;
v_isShared_4434_ = v_isSharedCheck_4438_;
goto v_resetjp_4432_;
}
else
{
lean_dec(v___x_4431_);
v___x_4433_ = lean_box(0);
v_isShared_4434_ = v_isSharedCheck_4438_;
goto v_resetjp_4432_;
}
v_resetjp_4432_:
{
lean_object* v___x_4436_; 
if (v_isShared_4434_ == 0)
{
lean_ctor_set(v___x_4433_, 0, v_a_4429_);
v___x_4436_ = v___x_4433_;
goto v_reusejp_4435_;
}
else
{
lean_object* v_reuseFailAlloc_4437_; 
v_reuseFailAlloc_4437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4437_, 0, v_a_4429_);
v___x_4436_ = v_reuseFailAlloc_4437_;
goto v_reusejp_4435_;
}
v_reusejp_4435_:
{
return v___x_4436_;
}
}
}
else
{
lean_dec(v_a_4427_);
return v___x_4428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___boxed(lean_object* v_input_4440_, lean_object* v_pre_4441_, lean_object* v_post_4442_, lean_object* v_usedLetOnly_4443_, lean_object* v_skipConstInApp_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_, lean_object* v___y_4448_, lean_object* v___y_4449_){
_start:
{
uint8_t v_usedLetOnly_boxed_4450_; uint8_t v_skipConstInApp_boxed_4451_; lean_object* v_res_4452_; 
v_usedLetOnly_boxed_4450_ = lean_unbox(v_usedLetOnly_4443_);
v_skipConstInApp_boxed_4451_ = lean_unbox(v_skipConstInApp_4444_);
v_res_4452_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_input_4440_, v_pre_4441_, v_post_4442_, v_usedLetOnly_boxed_4450_, v_skipConstInApp_boxed_4451_, v___y_4445_, v___y_4446_, v___y_4447_, v___y_4448_);
lean_dec(v___y_4448_);
lean_dec_ref(v___y_4447_);
lean_dec(v___y_4446_);
lean_dec_ref(v___y_4445_);
return v_res_4452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce(lean_object* v_e_4454_, uint8_t v_zetaDelta_4455_, uint8_t v_zetaHave_4456_, uint8_t v_beta_4457_, lean_object* v_a_4458_, lean_object* v_a_4459_, lean_object* v_a_4460_, lean_object* v_a_4461_){
_start:
{
lean_object* v_lctx_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___x_4466_; lean_object* v___f_4467_; uint8_t v___x_4468_; 
v_lctx_4463_ = lean_ctor_get(v_a_4458_, 2);
v___x_4464_ = lean_local_ctx_num_indices(v_lctx_4463_);
v___x_4465_ = lean_box(v_zetaHave_4456_);
v___x_4466_ = lean_box(v_zetaDelta_4455_);
v___f_4467_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaReduce___lam__0___boxed), 9, 3);
lean_closure_set(v___f_4467_, 0, v___x_4465_);
lean_closure_set(v___f_4467_, 1, v___x_4464_);
lean_closure_set(v___f_4467_, 2, v___x_4466_);
v___x_4468_ = 1;
if (v_beta_4457_ == 0)
{
lean_object* v___f_4469_; lean_object* v___f_4470_; lean_object* v___x_4471_; 
v___f_4469_ = ((lean_object*)(l_Lean_Meta_zetaReduce___closed__0));
v___f_4470_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaReduce___lam__2___boxed), 7, 1);
lean_closure_set(v___f_4470_, 0, v___f_4467_);
v___x_4471_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_e_4454_, v___f_4470_, v___f_4469_, v___x_4468_, v_beta_4457_, v_a_4458_, v_a_4459_, v_a_4460_, v_a_4461_);
return v___x_4471_;
}
else
{
lean_object* v___f_4472_; lean_object* v___f_4473_; uint8_t v___x_4474_; lean_object* v___x_4475_; 
v___f_4472_ = ((lean_object*)(l_Lean_Meta_zetaReduce___closed__0));
v___f_4473_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaReduce___lam__4___boxed), 7, 1);
lean_closure_set(v___f_4473_, 0, v___f_4467_);
v___x_4474_ = 0;
v___x_4475_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_e_4454_, v___f_4473_, v___f_4472_, v___x_4468_, v___x_4474_, v_a_4458_, v_a_4459_, v_a_4460_, v_a_4461_);
return v___x_4475_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___boxed(lean_object* v_e_4476_, lean_object* v_zetaDelta_4477_, lean_object* v_zetaHave_4478_, lean_object* v_beta_4479_, lean_object* v_a_4480_, lean_object* v_a_4481_, lean_object* v_a_4482_, lean_object* v_a_4483_, lean_object* v_a_4484_){
_start:
{
uint8_t v_zetaDelta_boxed_4485_; uint8_t v_zetaHave_boxed_4486_; uint8_t v_beta_boxed_4487_; lean_object* v_res_4488_; 
v_zetaDelta_boxed_4485_ = lean_unbox(v_zetaDelta_4477_);
v_zetaHave_boxed_4486_ = lean_unbox(v_zetaHave_4478_);
v_beta_boxed_4487_ = lean_unbox(v_beta_4479_);
v_res_4488_ = l_Lean_Meta_zetaReduce(v_e_4476_, v_zetaDelta_boxed_4485_, v_zetaHave_boxed_4486_, v_beta_boxed_4487_, v_a_4480_, v_a_4481_, v_a_4482_, v_a_4483_);
lean_dec(v_a_4483_);
lean_dec_ref(v_a_4482_);
lean_dec(v_a_4481_);
lean_dec_ref(v_a_4480_);
return v_res_4488_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4(lean_object* v_upperBound_4489_, lean_object* v___x_4490_, lean_object* v_pre_4491_, lean_object* v_post_4492_, uint8_t v_usedLetOnly_4493_, uint8_t v_skipConstInApp_4494_, uint8_t v_skipInstances_4495_, lean_object* v___x_4496_, lean_object* v_inst_4497_, lean_object* v_R_4498_, lean_object* v_a_4499_, lean_object* v_b_4500_, lean_object* v_c_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_, lean_object* v___y_4505_, lean_object* v___y_4506_){
_start:
{
lean_object* v___x_4508_; 
v___x_4508_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(v_upperBound_4489_, v___x_4490_, v_pre_4491_, v_post_4492_, v_usedLetOnly_4493_, v_skipConstInApp_4494_, v_skipInstances_4495_, v_a_4499_, v_b_4500_, v___y_4502_, v___y_4503_, v___y_4504_, v___y_4505_, v___y_4506_);
return v___x_4508_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___boxed(lean_object** _args){
lean_object* v_upperBound_4509_ = _args[0];
lean_object* v___x_4510_ = _args[1];
lean_object* v_pre_4511_ = _args[2];
lean_object* v_post_4512_ = _args[3];
lean_object* v_usedLetOnly_4513_ = _args[4];
lean_object* v_skipConstInApp_4514_ = _args[5];
lean_object* v_skipInstances_4515_ = _args[6];
lean_object* v___x_4516_ = _args[7];
lean_object* v_inst_4517_ = _args[8];
lean_object* v_R_4518_ = _args[9];
lean_object* v_a_4519_ = _args[10];
lean_object* v_b_4520_ = _args[11];
lean_object* v_c_4521_ = _args[12];
lean_object* v___y_4522_ = _args[13];
lean_object* v___y_4523_ = _args[14];
lean_object* v___y_4524_ = _args[15];
lean_object* v___y_4525_ = _args[16];
lean_object* v___y_4526_ = _args[17];
lean_object* v___y_4527_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_4528_; uint8_t v_skipConstInApp_boxed_4529_; uint8_t v_skipInstances_boxed_4530_; lean_object* v_res_4531_; 
v_usedLetOnly_boxed_4528_ = lean_unbox(v_usedLetOnly_4513_);
v_skipConstInApp_boxed_4529_ = lean_unbox(v_skipConstInApp_4514_);
v_skipInstances_boxed_4530_ = lean_unbox(v_skipInstances_4515_);
v_res_4531_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4(v_upperBound_4509_, v___x_4510_, v_pre_4511_, v_post_4512_, v_usedLetOnly_boxed_4528_, v_skipConstInApp_boxed_4529_, v_skipInstances_boxed_4530_, v___x_4516_, v_inst_4517_, v_R_4518_, v_a_4519_, v_b_4520_, v_c_4521_, v___y_4522_, v___y_4523_, v___y_4524_, v___y_4525_, v___y_4526_);
lean_dec(v___y_4526_);
lean_dec_ref(v___y_4525_);
lean_dec(v___y_4524_);
lean_dec_ref(v___y_4523_);
lean_dec(v___y_4522_);
lean_dec(v___x_4516_);
lean_dec_ref(v___x_4510_);
lean_dec(v_upperBound_4509_);
return v_res_4531_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6(lean_object* v_00_u03b1_4532_, lean_object* v_name_4533_, uint8_t v_bi_4534_, lean_object* v_type_4535_, lean_object* v_k_4536_, uint8_t v_kind_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_, lean_object* v___y_4542_){
_start:
{
lean_object* v___x_4544_; 
v___x_4544_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_name_4533_, v_bi_4534_, v_type_4535_, v_k_4536_, v_kind_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_, v___y_4542_);
return v___x_4544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___boxed(lean_object* v_00_u03b1_4545_, lean_object* v_name_4546_, lean_object* v_bi_4547_, lean_object* v_type_4548_, lean_object* v_k_4549_, lean_object* v_kind_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_, lean_object* v___y_4556_){
_start:
{
uint8_t v_bi_boxed_4557_; uint8_t v_kind_boxed_4558_; lean_object* v_res_4559_; 
v_bi_boxed_4557_ = lean_unbox(v_bi_4547_);
v_kind_boxed_4558_ = lean_unbox(v_kind_4550_);
v_res_4559_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6(v_00_u03b1_4545_, v_name_4546_, v_bi_boxed_4557_, v_type_4548_, v_k_4549_, v_kind_boxed_4558_, v___y_4551_, v___y_4552_, v___y_4553_, v___y_4554_, v___y_4555_);
lean_dec(v___y_4555_);
lean_dec_ref(v___y_4554_);
lean_dec(v___y_4553_);
lean_dec_ref(v___y_4552_);
lean_dec(v___y_4551_);
return v_res_4559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9(lean_object* v_00_u03b1_4560_, lean_object* v_name_4561_, lean_object* v_type_4562_, lean_object* v_val_4563_, lean_object* v_k_4564_, uint8_t v_nondep_4565_, uint8_t v_kind_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_, lean_object* v___y_4571_){
_start:
{
lean_object* v___x_4573_; 
v___x_4573_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(v_name_4561_, v_type_4562_, v_val_4563_, v_k_4564_, v_nondep_4565_, v_kind_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_, v___y_4571_);
return v___x_4573_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___boxed(lean_object* v_00_u03b1_4574_, lean_object* v_name_4575_, lean_object* v_type_4576_, lean_object* v_val_4577_, lean_object* v_k_4578_, lean_object* v_nondep_4579_, lean_object* v_kind_4580_, lean_object* v___y_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_, lean_object* v___y_4586_){
_start:
{
uint8_t v_nondep_boxed_4587_; uint8_t v_kind_boxed_4588_; lean_object* v_res_4589_; 
v_nondep_boxed_4587_ = lean_unbox(v_nondep_4579_);
v_kind_boxed_4588_ = lean_unbox(v_kind_4580_);
v_res_4589_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9(v_00_u03b1_4574_, v_name_4575_, v_type_4576_, v_val_4577_, v_k_4578_, v_nondep_boxed_4587_, v_kind_boxed_4588_, v___y_4581_, v___y_4582_, v___y_4583_, v___y_4584_, v___y_4585_);
lean_dec(v___y_4585_);
lean_dec_ref(v___y_4584_);
lean_dec(v___y_4583_);
lean_dec_ref(v___y_4582_);
lean_dec(v___y_4581_);
return v_res_4589_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11(lean_object* v_00_u03b1_4590_, lean_object* v_ref_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_, lean_object* v___y_4595_){
_start:
{
lean_object* v___x_4597_; 
v___x_4597_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_ref_4591_);
return v___x_4597_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___boxed(lean_object* v_00_u03b1_4598_, lean_object* v_ref_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_, lean_object* v___y_4602_, lean_object* v___y_4603_, lean_object* v___y_4604_){
_start:
{
lean_object* v_res_4605_; 
v_res_4605_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11(v_00_u03b1_4598_, v_ref_4599_, v___y_4600_, v___y_4601_, v___y_4602_, v___y_4603_);
lean_dec(v___y_4603_);
lean_dec_ref(v___y_4602_);
lean_dec(v___y_4601_);
lean_dec_ref(v___y_4600_);
return v_res_4605_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8(lean_object* v_00_u03b1_4606_, lean_object* v_x_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_, lean_object* v___y_4612_){
_start:
{
lean_object* v___x_4614_; 
v___x_4614_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(v_x_4607_, v___y_4608_, v___y_4609_, v___y_4610_, v___y_4611_, v___y_4612_);
return v___x_4614_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___boxed(lean_object* v_00_u03b1_4615_, lean_object* v_x_4616_, lean_object* v___y_4617_, lean_object* v___y_4618_, lean_object* v___y_4619_, lean_object* v___y_4620_, lean_object* v___y_4621_, lean_object* v___y_4622_){
_start:
{
lean_object* v_res_4623_; 
v_res_4623_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8(v_00_u03b1_4615_, v_x_4616_, v___y_4617_, v___y_4618_, v___y_4619_, v___y_4620_, v___y_4621_);
lean_dec(v___y_4621_);
lean_dec_ref(v___y_4620_);
lean_dec(v___y_4619_);
lean_dec_ref(v___y_4618_);
lean_dec(v___y_4617_);
return v_res_4623_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(lean_object* v_a_4624_, lean_object* v_as_4625_, size_t v_i_4626_, size_t v_stop_4627_){
_start:
{
uint8_t v___x_4628_; 
v___x_4628_ = lean_usize_dec_eq(v_i_4626_, v_stop_4627_);
if (v___x_4628_ == 0)
{
lean_object* v___x_4629_; uint8_t v___x_4630_; 
v___x_4629_ = lean_array_uget_borrowed(v_as_4625_, v_i_4626_);
v___x_4630_ = l_Lean_instBEqFVarId_beq(v_a_4624_, v___x_4629_);
if (v___x_4630_ == 0)
{
size_t v___x_4631_; size_t v___x_4632_; 
v___x_4631_ = ((size_t)1ULL);
v___x_4632_ = lean_usize_add(v_i_4626_, v___x_4631_);
v_i_4626_ = v___x_4632_;
goto _start;
}
else
{
return v___x_4630_;
}
}
else
{
uint8_t v___x_4634_; 
v___x_4634_ = 0;
return v___x_4634_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0___boxed(lean_object* v_a_4635_, lean_object* v_as_4636_, lean_object* v_i_4637_, lean_object* v_stop_4638_){
_start:
{
size_t v_i_boxed_4639_; size_t v_stop_boxed_4640_; uint8_t v_res_4641_; lean_object* v_r_4642_; 
v_i_boxed_4639_ = lean_unbox_usize(v_i_4637_);
lean_dec(v_i_4637_);
v_stop_boxed_4640_ = lean_unbox_usize(v_stop_4638_);
lean_dec(v_stop_4638_);
v_res_4641_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(v_a_4635_, v_as_4636_, v_i_boxed_4639_, v_stop_boxed_4640_);
lean_dec_ref(v_as_4636_);
lean_dec(v_a_4635_);
v_r_4642_ = lean_box(v_res_4641_);
return v_r_4642_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(lean_object* v_as_4643_, lean_object* v_a_4644_){
_start:
{
lean_object* v___x_4645_; lean_object* v___x_4646_; uint8_t v___x_4647_; 
v___x_4645_ = lean_unsigned_to_nat(0u);
v___x_4646_ = lean_array_get_size(v_as_4643_);
v___x_4647_ = lean_nat_dec_lt(v___x_4645_, v___x_4646_);
if (v___x_4647_ == 0)
{
return v___x_4647_;
}
else
{
size_t v___x_4648_; size_t v___x_4649_; uint8_t v___x_4650_; 
v___x_4648_ = ((size_t)0ULL);
v___x_4649_ = lean_usize_of_nat(v___x_4646_);
v___x_4650_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(v_a_4644_, v_as_4643_, v___x_4648_, v___x_4649_);
return v___x_4650_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0___boxed(lean_object* v_as_4651_, lean_object* v_a_4652_){
_start:
{
uint8_t v_res_4653_; lean_object* v_r_4654_; 
v_res_4653_ = l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(v_as_4651_, v_a_4652_);
lean_dec(v_a_4652_);
lean_dec_ref(v_as_4651_);
v_r_4654_ = lean_box(v_res_4653_);
return v_r_4654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___lam__1(lean_object* v_fvars_4655_, lean_object* v_e_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_){
_start:
{
lean_object* v___x_4665_; 
v___x_4665_ = l_Lean_Expr_getAppFn(v_e_4656_);
if (lean_ptr_tag(v___x_4665_) == 1)
{
lean_object* v_fvarId_4666_; uint8_t v___x_4667_; 
v_fvarId_4666_ = lean_ctor_get(v___x_4665_, 0);
lean_inc(v_fvarId_4666_);
lean_dec_ref_known(v___x_4665_, 1);
v___x_4667_ = l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(v_fvars_4655_, v_fvarId_4666_);
if (v___x_4667_ == 0)
{
lean_dec(v_fvarId_4666_);
goto v___jp_4662_;
}
else
{
uint8_t v___x_4668_; lean_object* v___x_4669_; 
v___x_4668_ = 0;
v___x_4669_ = l_Lean_FVarId_getValue_x3f___redArg(v_fvarId_4666_, v___x_4668_, v___y_4657_, v___y_4659_, v___y_4660_);
if (lean_ptr_tag(v___x_4669_) == 0)
{
lean_object* v_a_4670_; 
v_a_4670_ = lean_ctor_get(v___x_4669_, 0);
lean_inc(v_a_4670_);
lean_dec_ref_known(v___x_4669_, 1);
if (lean_obj_tag(v_a_4670_) == 1)
{
lean_object* v_val_4671_; lean_object* v___x_4673_; uint8_t v_isShared_4674_; uint8_t v_isSharedCheck_4694_; 
v_val_4671_ = lean_ctor_get(v_a_4670_, 0);
v_isSharedCheck_4694_ = !lean_is_exclusive(v_a_4670_);
if (v_isSharedCheck_4694_ == 0)
{
v___x_4673_ = v_a_4670_;
v_isShared_4674_ = v_isSharedCheck_4694_;
goto v_resetjp_4672_;
}
else
{
lean_inc(v_val_4671_);
lean_dec(v_a_4670_);
v___x_4673_ = lean_box(0);
v_isShared_4674_ = v_isSharedCheck_4694_;
goto v_resetjp_4672_;
}
v_resetjp_4672_:
{
lean_object* v___x_4675_; lean_object* v_a_4676_; lean_object* v___x_4678_; uint8_t v_isShared_4679_; uint8_t v_isSharedCheck_4693_; 
v___x_4675_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_val_4671_, v___y_4658_);
v_a_4676_ = lean_ctor_get(v___x_4675_, 0);
v_isSharedCheck_4693_ = !lean_is_exclusive(v___x_4675_);
if (v_isSharedCheck_4693_ == 0)
{
v___x_4678_ = v___x_4675_;
v_isShared_4679_ = v_isSharedCheck_4693_;
goto v_resetjp_4677_;
}
else
{
lean_inc(v_a_4676_);
lean_dec(v___x_4675_);
v___x_4678_ = lean_box(0);
v_isShared_4679_ = v_isSharedCheck_4693_;
goto v_resetjp_4677_;
}
v_resetjp_4677_:
{
lean_object* v___y_4681_; uint8_t v___x_4689_; 
v___x_4689_ = l_Lean_Expr_isApp(v_e_4656_);
if (v___x_4689_ == 0)
{
lean_object* v___x_4690_; 
v___x_4690_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_4681_ = v___x_4690_;
goto v___jp_4680_;
}
else
{
lean_object* v___x_4691_; lean_object* v___x_4692_; 
v___x_4691_ = l_Lean_Expr_getAppNumArgs(v_e_4656_);
v___x_4692_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4691_, v_e_4656_);
lean_dec(v___x_4691_);
v___y_4681_ = v___x_4692_;
goto v___jp_4680_;
}
v___jp_4680_:
{
lean_object* v___x_4682_; lean_object* v___x_4684_; 
v___x_4682_ = l_Lean_Expr_beta(v_a_4676_, v___y_4681_);
if (v_isShared_4674_ == 0)
{
lean_ctor_set(v___x_4673_, 0, v___x_4682_);
v___x_4684_ = v___x_4673_;
goto v_reusejp_4683_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v___x_4682_);
v___x_4684_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4683_;
}
v_reusejp_4683_:
{
lean_object* v___x_4686_; 
if (v_isShared_4679_ == 0)
{
lean_ctor_set(v___x_4678_, 0, v___x_4684_);
v___x_4686_ = v___x_4678_;
goto v_reusejp_4685_;
}
else
{
lean_object* v_reuseFailAlloc_4687_; 
v_reuseFailAlloc_4687_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4687_, 0, v___x_4684_);
v___x_4686_ = v_reuseFailAlloc_4687_;
goto v_reusejp_4685_;
}
v_reusejp_4685_:
{
return v___x_4686_;
}
}
}
}
}
}
else
{
lean_dec(v_a_4670_);
goto v___jp_4662_;
}
}
else
{
lean_object* v_a_4695_; lean_object* v___x_4697_; uint8_t v_isShared_4698_; uint8_t v_isSharedCheck_4702_; 
v_a_4695_ = lean_ctor_get(v___x_4669_, 0);
v_isSharedCheck_4702_ = !lean_is_exclusive(v___x_4669_);
if (v_isSharedCheck_4702_ == 0)
{
v___x_4697_ = v___x_4669_;
v_isShared_4698_ = v_isSharedCheck_4702_;
goto v_resetjp_4696_;
}
else
{
lean_inc(v_a_4695_);
lean_dec(v___x_4669_);
v___x_4697_ = lean_box(0);
v_isShared_4698_ = v_isSharedCheck_4702_;
goto v_resetjp_4696_;
}
v_resetjp_4696_:
{
lean_object* v___x_4700_; 
if (v_isShared_4698_ == 0)
{
v___x_4700_ = v___x_4697_;
goto v_reusejp_4699_;
}
else
{
lean_object* v_reuseFailAlloc_4701_; 
v_reuseFailAlloc_4701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4701_, 0, v_a_4695_);
v___x_4700_ = v_reuseFailAlloc_4701_;
goto v_reusejp_4699_;
}
v_reusejp_4699_:
{
return v___x_4700_;
}
}
}
}
}
else
{
lean_object* v___x_4703_; lean_object* v___x_4704_; 
lean_dec_ref(v___x_4665_);
v___x_4703_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_4704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4704_, 0, v___x_4703_);
return v___x_4704_;
}
v___jp_4662_:
{
lean_object* v___x_4663_; lean_object* v___x_4664_; 
v___x_4663_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_4664_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4664_, 0, v___x_4663_);
return v___x_4664_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___lam__1___boxed(lean_object* v_fvars_4705_, lean_object* v_e_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_, lean_object* v___y_4709_, lean_object* v___y_4710_, lean_object* v___y_4711_){
_start:
{
lean_object* v_res_4712_; 
v_res_4712_ = l_Lean_Meta_zetaDeltaFVars___lam__1(v_fvars_4705_, v_e_4706_, v___y_4707_, v___y_4708_, v___y_4709_, v___y_4710_);
lean_dec(v___y_4710_);
lean_dec_ref(v___y_4709_);
lean_dec(v___y_4708_);
lean_dec_ref(v___y_4707_);
lean_dec_ref(v_e_4706_);
lean_dec_ref(v_fvars_4705_);
return v_res_4712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars(lean_object* v_e_4713_, lean_object* v_fvars_4714_, lean_object* v_a_4715_, lean_object* v_a_4716_, lean_object* v_a_4717_, lean_object* v_a_4718_){
_start:
{
lean_object* v___f_4720_; lean_object* v_pre_4721_; uint8_t v___x_4722_; lean_object* v___x_4723_; 
v___f_4720_ = ((lean_object*)(l_Lean_Meta_zetaReduce___closed__0));
v_pre_4721_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaDeltaFVars___lam__1___boxed), 7, 1);
lean_closure_set(v_pre_4721_, 0, v_fvars_4714_);
v___x_4722_ = 0;
v___x_4723_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_e_4713_, v_pre_4721_, v___f_4720_, v___x_4722_, v___x_4722_, v_a_4715_, v_a_4716_, v_a_4717_, v_a_4718_);
return v___x_4723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___boxed(lean_object* v_e_4724_, lean_object* v_fvars_4725_, lean_object* v_a_4726_, lean_object* v_a_4727_, lean_object* v_a_4728_, lean_object* v_a_4729_, lean_object* v_a_4730_){
_start:
{
lean_object* v_res_4731_; 
v_res_4731_ = l_Lean_Meta_zetaDeltaFVars(v_e_4724_, v_fvars_4725_, v_a_4726_, v_a_4727_, v_a_4728_, v_a_4729_);
lean_dec(v_a_4729_);
lean_dec_ref(v_a_4728_);
lean_dec(v_a_4727_);
lean_dec_ref(v_a_4726_);
return v_res_4731_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4732_; 
v___x_4732_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4732_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_4733_; lean_object* v___x_4734_; 
v___x_4733_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0);
v___x_4734_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4734_, 0, v___x_4733_);
return v___x_4734_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_4735_; lean_object* v___x_4736_; 
v___x_4735_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1);
v___x_4736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4736_, 0, v___x_4735_);
lean_ctor_set(v___x_4736_, 1, v___x_4735_);
return v___x_4736_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(lean_object* v_env_4737_, lean_object* v___y_4738_){
_start:
{
lean_object* v___x_4740_; lean_object* v_nextMacroScope_4741_; lean_object* v_ngen_4742_; lean_object* v_auxDeclNGen_4743_; lean_object* v_traceState_4744_; lean_object* v_recordedDeps_4745_; lean_object* v_messages_4746_; lean_object* v_infoState_4747_; lean_object* v_snapshotTasks_4748_; lean_object* v___x_4750_; uint8_t v_isShared_4751_; uint8_t v_isSharedCheck_4759_; 
v___x_4740_ = lean_st_ref_take(v___y_4738_);
v_nextMacroScope_4741_ = lean_ctor_get(v___x_4740_, 1);
v_ngen_4742_ = lean_ctor_get(v___x_4740_, 2);
v_auxDeclNGen_4743_ = lean_ctor_get(v___x_4740_, 3);
v_traceState_4744_ = lean_ctor_get(v___x_4740_, 4);
v_recordedDeps_4745_ = lean_ctor_get(v___x_4740_, 6);
v_messages_4746_ = lean_ctor_get(v___x_4740_, 7);
v_infoState_4747_ = lean_ctor_get(v___x_4740_, 8);
v_snapshotTasks_4748_ = lean_ctor_get(v___x_4740_, 9);
v_isSharedCheck_4759_ = !lean_is_exclusive(v___x_4740_);
if (v_isSharedCheck_4759_ == 0)
{
lean_object* v_unused_4760_; lean_object* v_unused_4761_; 
v_unused_4760_ = lean_ctor_get(v___x_4740_, 5);
lean_dec(v_unused_4760_);
v_unused_4761_ = lean_ctor_get(v___x_4740_, 0);
lean_dec(v_unused_4761_);
v___x_4750_ = v___x_4740_;
v_isShared_4751_ = v_isSharedCheck_4759_;
goto v_resetjp_4749_;
}
else
{
lean_inc(v_snapshotTasks_4748_);
lean_inc(v_infoState_4747_);
lean_inc(v_messages_4746_);
lean_inc(v_recordedDeps_4745_);
lean_inc(v_traceState_4744_);
lean_inc(v_auxDeclNGen_4743_);
lean_inc(v_ngen_4742_);
lean_inc(v_nextMacroScope_4741_);
lean_dec(v___x_4740_);
v___x_4750_ = lean_box(0);
v_isShared_4751_ = v_isSharedCheck_4759_;
goto v_resetjp_4749_;
}
v_resetjp_4749_:
{
lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4755_; 
v___x_4752_ = lean_box(0);
v___x_4753_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2);
if (v_isShared_4751_ == 0)
{
lean_ctor_set(v___x_4750_, 5, v___x_4753_);
lean_ctor_set(v___x_4750_, 0, v_env_4737_);
v___x_4755_ = v___x_4750_;
goto v_reusejp_4754_;
}
else
{
lean_object* v_reuseFailAlloc_4758_; 
v_reuseFailAlloc_4758_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4758_, 0, v_env_4737_);
lean_ctor_set(v_reuseFailAlloc_4758_, 1, v_nextMacroScope_4741_);
lean_ctor_set(v_reuseFailAlloc_4758_, 2, v_ngen_4742_);
lean_ctor_set(v_reuseFailAlloc_4758_, 3, v_auxDeclNGen_4743_);
lean_ctor_set(v_reuseFailAlloc_4758_, 4, v_traceState_4744_);
lean_ctor_set(v_reuseFailAlloc_4758_, 5, v___x_4753_);
lean_ctor_set(v_reuseFailAlloc_4758_, 6, v_recordedDeps_4745_);
lean_ctor_set(v_reuseFailAlloc_4758_, 7, v_messages_4746_);
lean_ctor_set(v_reuseFailAlloc_4758_, 8, v_infoState_4747_);
lean_ctor_set(v_reuseFailAlloc_4758_, 9, v_snapshotTasks_4748_);
v___x_4755_ = v_reuseFailAlloc_4758_;
goto v_reusejp_4754_;
}
v_reusejp_4754_:
{
lean_object* v___x_4756_; lean_object* v___x_4757_; 
v___x_4756_ = lean_st_ref_put(v___y_4738_, v___x_4755_);
v___x_4757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4757_, 0, v___x_4752_);
return v___x_4757_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___boxed(lean_object* v_env_4762_, lean_object* v___y_4763_, lean_object* v___y_4764_){
_start:
{
lean_object* v_res_4765_; 
v_res_4765_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4762_, v___y_4763_);
lean_dec(v___y_4763_);
return v_res_4765_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0(lean_object* v_env_4766_, lean_object* v___y_4767_, lean_object* v___y_4768_){
_start:
{
lean_object* v___x_4770_; 
v___x_4770_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4766_, v___y_4768_);
return v___x_4770_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___boxed(lean_object* v_env_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_, lean_object* v___y_4774_){
_start:
{
lean_object* v_res_4775_; 
v_res_4775_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0(v_env_4771_, v___y_4772_, v___y_4773_);
lean_dec(v___y_4773_);
lean_dec_ref(v___y_4772_);
return v_res_4775_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__1(lean_object* v_env_4776_, lean_object* v___x_4777_, uint8_t v___x_4778_, lean_object* v_e_4779_, lean_object* v___y_4780_, lean_object* v___y_4781_){
_start:
{
lean_object* v___x_4783_; 
v___x_4783_ = l_Lean_Expr_getAppFn(v_e_4779_);
if (lean_ptr_tag(v___x_4783_) == 4)
{
lean_object* v_declName_4784_; lean_object* v_us_4785_; uint8_t v___x_4786_; uint8_t v___x_4787_; 
v_declName_4784_ = lean_ctor_get(v___x_4783_, 0);
lean_inc(v_declName_4784_);
v_us_4785_ = lean_ctor_get(v___x_4783_, 1);
lean_inc(v_us_4785_);
lean_dec_ref_known(v___x_4783_, 2);
v___x_4786_ = 1;
v___x_4787_ = l_Lean_Environment_contains(v_env_4776_, v_declName_4784_, v___x_4786_);
if (v___x_4787_ == 0)
{
lean_object* v___x_4788_; 
v___x_4788_ = l_Lean_Environment_find_x3f(v___x_4777_, v_declName_4784_, v___x_4778_);
lean_dec(v_declName_4784_);
if (lean_obj_tag(v___x_4788_) == 1)
{
lean_object* v_val_4789_; lean_object* v___x_4791_; uint8_t v_isShared_4792_; uint8_t v_isSharedCheck_4825_; 
v_val_4789_ = lean_ctor_get(v___x_4788_, 0);
v_isSharedCheck_4825_ = !lean_is_exclusive(v___x_4788_);
if (v_isSharedCheck_4825_ == 0)
{
v___x_4791_ = v___x_4788_;
v_isShared_4792_ = v_isSharedCheck_4825_;
goto v_resetjp_4790_;
}
else
{
lean_inc(v_val_4789_);
lean_dec(v___x_4788_);
v___x_4791_ = lean_box(0);
v_isShared_4792_ = v_isSharedCheck_4825_;
goto v_resetjp_4790_;
}
v_resetjp_4790_:
{
uint8_t v___x_4793_; 
v___x_4793_ = l_Lean_ConstantInfo_hasValue(v_val_4789_, v___x_4786_);
if (v___x_4793_ == 0)
{
lean_object* v___x_4794_; lean_object* v___x_4796_; 
lean_dec(v_val_4789_);
lean_dec(v_us_4785_);
v___x_4794_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
if (v_isShared_4792_ == 0)
{
lean_ctor_set_tag(v___x_4791_, 0);
lean_ctor_set(v___x_4791_, 0, v___x_4794_);
v___x_4796_ = v___x_4791_;
goto v_reusejp_4795_;
}
else
{
lean_object* v_reuseFailAlloc_4797_; 
v_reuseFailAlloc_4797_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4797_, 0, v___x_4794_);
v___x_4796_ = v_reuseFailAlloc_4797_;
goto v_reusejp_4795_;
}
v_reusejp_4795_:
{
return v___x_4796_;
}
}
else
{
lean_object* v___x_4798_; 
v___x_4798_ = l_Lean_Core_instantiateValueLevelParams(v_val_4789_, v_us_4785_, v___x_4786_, v___y_4780_, v___y_4781_);
lean_dec(v_val_4789_);
if (lean_ptr_tag(v___x_4798_) == 0)
{
lean_object* v_a_4799_; lean_object* v___x_4801_; uint8_t v_isShared_4802_; uint8_t v_isSharedCheck_4816_; 
v_a_4799_ = lean_ctor_get(v___x_4798_, 0);
v_isSharedCheck_4816_ = !lean_is_exclusive(v___x_4798_);
if (v_isSharedCheck_4816_ == 0)
{
v___x_4801_ = v___x_4798_;
v_isShared_4802_ = v_isSharedCheck_4816_;
goto v_resetjp_4800_;
}
else
{
lean_inc(v_a_4799_);
lean_dec(v___x_4798_);
v___x_4801_ = lean_box(0);
v_isShared_4802_ = v_isSharedCheck_4816_;
goto v_resetjp_4800_;
}
v_resetjp_4800_:
{
lean_object* v___y_4804_; uint8_t v___x_4812_; 
v___x_4812_ = l_Lean_Expr_isApp(v_e_4779_);
if (v___x_4812_ == 0)
{
lean_object* v___x_4813_; 
v___x_4813_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_4804_ = v___x_4813_;
goto v___jp_4803_;
}
else
{
lean_object* v___x_4814_; lean_object* v___x_4815_; 
v___x_4814_ = l_Lean_Expr_getAppNumArgs(v_e_4779_);
v___x_4815_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4814_, v_e_4779_);
lean_dec(v___x_4814_);
v___y_4804_ = v___x_4815_;
goto v___jp_4803_;
}
v___jp_4803_:
{
lean_object* v___x_4805_; lean_object* v___x_4807_; 
v___x_4805_ = l_Lean_Expr_beta(v_a_4799_, v___y_4804_);
if (v_isShared_4792_ == 0)
{
lean_ctor_set(v___x_4791_, 0, v___x_4805_);
v___x_4807_ = v___x_4791_;
goto v_reusejp_4806_;
}
else
{
lean_object* v_reuseFailAlloc_4811_; 
v_reuseFailAlloc_4811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4811_, 0, v___x_4805_);
v___x_4807_ = v_reuseFailAlloc_4811_;
goto v_reusejp_4806_;
}
v_reusejp_4806_:
{
lean_object* v___x_4809_; 
if (v_isShared_4802_ == 0)
{
lean_ctor_set(v___x_4801_, 0, v___x_4807_);
v___x_4809_ = v___x_4801_;
goto v_reusejp_4808_;
}
else
{
lean_object* v_reuseFailAlloc_4810_; 
v_reuseFailAlloc_4810_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4810_, 0, v___x_4807_);
v___x_4809_ = v_reuseFailAlloc_4810_;
goto v_reusejp_4808_;
}
v_reusejp_4808_:
{
return v___x_4809_;
}
}
}
}
}
else
{
lean_object* v_a_4817_; lean_object* v___x_4819_; uint8_t v_isShared_4820_; uint8_t v_isSharedCheck_4824_; 
lean_del_object(v___x_4791_);
v_a_4817_ = lean_ctor_get(v___x_4798_, 0);
v_isSharedCheck_4824_ = !lean_is_exclusive(v___x_4798_);
if (v_isSharedCheck_4824_ == 0)
{
v___x_4819_ = v___x_4798_;
v_isShared_4820_ = v_isSharedCheck_4824_;
goto v_resetjp_4818_;
}
else
{
lean_inc(v_a_4817_);
lean_dec(v___x_4798_);
v___x_4819_ = lean_box(0);
v_isShared_4820_ = v_isSharedCheck_4824_;
goto v_resetjp_4818_;
}
v_resetjp_4818_:
{
lean_object* v___x_4822_; 
if (v_isShared_4820_ == 0)
{
v___x_4822_ = v___x_4819_;
goto v_reusejp_4821_;
}
else
{
lean_object* v_reuseFailAlloc_4823_; 
v_reuseFailAlloc_4823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4823_, 0, v_a_4817_);
v___x_4822_ = v_reuseFailAlloc_4823_;
goto v_reusejp_4821_;
}
v_reusejp_4821_:
{
return v___x_4822_;
}
}
}
}
}
}
else
{
lean_object* v___x_4826_; lean_object* v___x_4827_; 
lean_dec(v___x_4788_);
lean_dec(v_us_4785_);
v___x_4826_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_4827_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4827_, 0, v___x_4826_);
return v___x_4827_;
}
}
else
{
lean_object* v___x_4828_; lean_object* v___x_4829_; 
lean_dec(v_us_4785_);
lean_dec(v_declName_4784_);
v___x_4828_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_4829_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4829_, 0, v___x_4828_);
return v___x_4829_;
}
}
else
{
lean_object* v___x_4830_; lean_object* v___x_4831_; 
lean_dec_ref(v___x_4783_);
v___x_4830_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_4831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4831_, 0, v___x_4830_);
return v___x_4831_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__1___boxed(lean_object* v_env_4832_, lean_object* v___x_4833_, lean_object* v___x_4834_, lean_object* v_e_4835_, lean_object* v___y_4836_, lean_object* v___y_4837_, lean_object* v___y_4838_){
_start:
{
uint8_t v___x_1581__boxed_4839_; lean_object* v_res_4840_; 
v___x_1581__boxed_4839_ = lean_unbox(v___x_4834_);
v_res_4840_ = l_Lean_Meta_unfoldDeclsFrom___lam__1(v_env_4832_, v___x_4833_, v___x_1581__boxed_4839_, v_e_4835_, v___y_4836_, v___y_4837_);
lean_dec(v___y_4837_);
lean_dec_ref(v___y_4836_);
lean_dec_ref(v_e_4835_);
lean_dec_ref(v___x_4833_);
lean_dec_ref(v_env_4832_);
return v_res_4840_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__0(lean_object* v_biggerEnv_4841_, lean_object* v_e_4842_, lean_object* v___f_4843_, lean_object* v___y_4844_, lean_object* v___y_4845_){
_start:
{
lean_object* v___x_4847_; lean_object* v_env_4848_; uint8_t v___x_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___f_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; 
v___x_4847_ = lean_st_ref_get(v___y_4845_);
v_env_4848_ = lean_ctor_get(v___x_4847_, 0);
lean_inc_ref(v_env_4848_);
lean_dec(v___x_4847_);
v___x_4849_ = 0;
v___x_4850_ = l_Lean_Environment_setExporting(v_biggerEnv_4841_, v___x_4849_);
v___x_4851_ = lean_box(v___x_4849_);
lean_inc_ref(v___x_4850_);
v___f_4852_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldDeclsFrom___lam__1___boxed), 7, 3);
lean_closure_set(v___f_4852_, 0, v_env_4848_);
lean_closure_set(v___f_4852_, 1, v___x_4850_);
lean_closure_set(v___f_4852_, 2, v___x_4851_);
v___x_4853_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v___x_4850_, v___y_4845_);
lean_dec_ref(v___x_4853_);
v___x_4854_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_4842_, v___f_4852_, v___f_4843_, v___y_4844_, v___y_4845_);
return v___x_4854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__0___boxed(lean_object* v_biggerEnv_4855_, lean_object* v_e_4856_, lean_object* v___f_4857_, lean_object* v___y_4858_, lean_object* v___y_4859_, lean_object* v___y_4860_){
_start:
{
lean_object* v_res_4861_; 
v_res_4861_ = l_Lean_Meta_unfoldDeclsFrom___lam__0(v_biggerEnv_4855_, v_e_4856_, v___f_4857_, v___y_4858_, v___y_4859_);
lean_dec(v___y_4859_);
lean_dec_ref(v___y_4858_);
return v_res_4861_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(lean_object* v_env_4862_, lean_object* v_x_4863_, lean_object* v___y_4864_, lean_object* v___y_4865_){
_start:
{
lean_object* v___x_4867_; lean_object* v_env_4868_; lean_object* v_a_4870_; lean_object* v___x_4880_; lean_object* v___x_4881_; 
v___x_4867_ = lean_st_ref_get(v___y_4865_);
v_env_4868_ = lean_ctor_get(v___x_4867_, 0);
lean_inc_ref(v_env_4868_);
lean_dec(v___x_4867_);
v___x_4880_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4862_, v___y_4865_);
lean_dec_ref(v___x_4880_);
lean_inc(v___y_4865_);
lean_inc_ref(v___y_4864_);
v___x_4881_ = lean_apply_3(v_x_4863_, v___y_4864_, v___y_4865_, lean_box(0));
if (lean_ptr_tag(v___x_4881_) == 0)
{
lean_object* v_a_4882_; lean_object* v___x_4883_; lean_object* v___x_4885_; uint8_t v_isShared_4886_; uint8_t v_isSharedCheck_4890_; 
v_a_4882_ = lean_ctor_get(v___x_4881_, 0);
lean_inc(v_a_4882_);
lean_dec_ref_known(v___x_4881_, 1);
v___x_4883_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4868_, v___y_4865_);
v_isSharedCheck_4890_ = !lean_is_exclusive(v___x_4883_);
if (v_isSharedCheck_4890_ == 0)
{
lean_object* v_unused_4891_; 
v_unused_4891_ = lean_ctor_get(v___x_4883_, 0);
lean_dec(v_unused_4891_);
v___x_4885_ = v___x_4883_;
v_isShared_4886_ = v_isSharedCheck_4890_;
goto v_resetjp_4884_;
}
else
{
lean_dec(v___x_4883_);
v___x_4885_ = lean_box(0);
v_isShared_4886_ = v_isSharedCheck_4890_;
goto v_resetjp_4884_;
}
v_resetjp_4884_:
{
lean_object* v___x_4888_; 
if (v_isShared_4886_ == 0)
{
lean_ctor_set(v___x_4885_, 0, v_a_4882_);
v___x_4888_ = v___x_4885_;
goto v_reusejp_4887_;
}
else
{
lean_object* v_reuseFailAlloc_4889_; 
v_reuseFailAlloc_4889_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4889_, 0, v_a_4882_);
v___x_4888_ = v_reuseFailAlloc_4889_;
goto v_reusejp_4887_;
}
v_reusejp_4887_:
{
return v___x_4888_;
}
}
}
else
{
lean_object* v_a_4892_; 
v_a_4892_ = lean_ctor_get(v___x_4881_, 0);
lean_inc(v_a_4892_);
lean_dec_ref_known(v___x_4881_, 1);
v_a_4870_ = v_a_4892_;
goto v___jp_4869_;
}
v___jp_4869_:
{
lean_object* v___x_4871_; lean_object* v___x_4873_; uint8_t v_isShared_4874_; uint8_t v_isSharedCheck_4878_; 
v___x_4871_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4868_, v___y_4865_);
v_isSharedCheck_4878_ = !lean_is_exclusive(v___x_4871_);
if (v_isSharedCheck_4878_ == 0)
{
lean_object* v_unused_4879_; 
v_unused_4879_ = lean_ctor_get(v___x_4871_, 0);
lean_dec(v_unused_4879_);
v___x_4873_ = v___x_4871_;
v_isShared_4874_ = v_isSharedCheck_4878_;
goto v_resetjp_4872_;
}
else
{
lean_dec(v___x_4871_);
v___x_4873_ = lean_box(0);
v_isShared_4874_ = v_isSharedCheck_4878_;
goto v_resetjp_4872_;
}
v_resetjp_4872_:
{
lean_object* v___x_4876_; 
if (v_isShared_4874_ == 0)
{
lean_ctor_set_tag(v___x_4873_, 1);
lean_ctor_set(v___x_4873_, 0, v_a_4870_);
v___x_4876_ = v___x_4873_;
goto v_reusejp_4875_;
}
else
{
lean_object* v_reuseFailAlloc_4877_; 
v_reuseFailAlloc_4877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4877_, 0, v_a_4870_);
v___x_4876_ = v_reuseFailAlloc_4877_;
goto v_reusejp_4875_;
}
v_reusejp_4875_:
{
return v___x_4876_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg___boxed(lean_object* v_env_4893_, lean_object* v_x_4894_, lean_object* v___y_4895_, lean_object* v___y_4896_, lean_object* v___y_4897_){
_start:
{
lean_object* v_res_4898_; 
v_res_4898_ = l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(v_env_4893_, v_x_4894_, v___y_4895_, v___y_4896_);
lean_dec(v___y_4896_);
lean_dec_ref(v___y_4895_);
return v_res_4898_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom(lean_object* v_biggerEnv_4899_, lean_object* v_e_4900_, lean_object* v_a_4901_, lean_object* v_a_4902_){
_start:
{
lean_object* v___f_4904_; lean_object* v___f_4905_; lean_object* v___x_4906_; lean_object* v_env_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; 
v___f_4904_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__1));
v___f_4905_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldDeclsFrom___lam__0___boxed), 6, 3);
lean_closure_set(v___f_4905_, 0, v_biggerEnv_4899_);
lean_closure_set(v___f_4905_, 1, v_e_4900_);
lean_closure_set(v___f_4905_, 2, v___f_4904_);
v___x_4906_ = lean_st_ref_get(v_a_4902_);
v_env_4907_ = lean_ctor_get(v___x_4906_, 0);
lean_inc_ref(v_env_4907_);
lean_dec(v___x_4906_);
v___x_4908_ = l_Lean_Environment_unlockAsync(v_env_4907_);
v___x_4909_ = l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(v___x_4908_, v___f_4905_, v_a_4901_, v_a_4902_);
return v___x_4909_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___boxed(lean_object* v_biggerEnv_4910_, lean_object* v_e_4911_, lean_object* v_a_4912_, lean_object* v_a_4913_, lean_object* v_a_4914_){
_start:
{
lean_object* v_res_4915_; 
v_res_4915_ = l_Lean_Meta_unfoldDeclsFrom(v_biggerEnv_4910_, v_e_4911_, v_a_4912_, v_a_4913_);
lean_dec(v_a_4913_);
lean_dec_ref(v_a_4912_);
return v_res_4915_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1(lean_object* v_00_u03b1_4916_, lean_object* v_env_4917_, lean_object* v_x_4918_, lean_object* v___y_4919_, lean_object* v___y_4920_){
_start:
{
lean_object* v___x_4922_; 
v___x_4922_ = l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(v_env_4917_, v_x_4918_, v___y_4919_, v___y_4920_);
return v___x_4922_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___boxed(lean_object* v_00_u03b1_4923_, lean_object* v_env_4924_, lean_object* v_x_4925_, lean_object* v___y_4926_, lean_object* v___y_4927_, lean_object* v___y_4928_){
_start:
{
lean_object* v_res_4929_; 
v_res_4929_ = l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1(v_00_u03b1_4923_, v_env_4924_, v_x_4925_, v___y_4926_, v___y_4927_);
lean_dec(v___y_4927_);
lean_dec_ref(v___y_4926_);
return v_res_4929_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(lean_object* v_af_4930_, lean_object* v_axs_4931_, lean_object* v_as_4932_, size_t v_i_4933_, size_t v_stop_4934_){
_start:
{
uint8_t v___x_4939_; 
v___x_4939_ = lean_usize_dec_eq(v_i_4933_, v_stop_4934_);
if (v___x_4939_ == 0)
{
lean_object* v___x_4940_; lean_object* v_fst_4941_; lean_object* v_snd_4942_; lean_object* v___x_4943_; uint8_t v___x_4944_; 
v___x_4940_ = lean_array_uget_borrowed(v_as_4932_, v_i_4933_);
v_fst_4941_ = lean_ctor_get(v___x_4940_, 0);
v_snd_4942_ = lean_ctor_get(v___x_4940_, 1);
v___x_4943_ = l_Lean_Expr_constName_x21(v_af_4930_);
v___x_4944_ = lean_name_eq(v___x_4943_, v_fst_4941_);
lean_dec(v___x_4943_);
if (v___x_4944_ == 0)
{
goto v___jp_4935_;
}
else
{
lean_object* v___x_4945_; uint8_t v___x_4946_; 
v___x_4945_ = lean_array_get_size(v_axs_4931_);
v___x_4946_ = lean_nat_dec_le(v___x_4945_, v_snd_4942_);
if (v___x_4946_ == 0)
{
goto v___jp_4935_;
}
else
{
return v___x_4946_;
}
}
}
else
{
uint8_t v___x_4947_; 
v___x_4947_ = 0;
return v___x_4947_;
}
v___jp_4935_:
{
size_t v___x_4936_; size_t v___x_4937_; 
v___x_4936_ = ((size_t)1ULL);
v___x_4937_ = lean_usize_add(v_i_4933_, v___x_4936_);
v_i_4933_ = v___x_4937_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0___boxed(lean_object* v_af_4948_, lean_object* v_axs_4949_, lean_object* v_as_4950_, lean_object* v_i_4951_, lean_object* v_stop_4952_){
_start:
{
size_t v_i_boxed_4953_; size_t v_stop_boxed_4954_; uint8_t v_res_4955_; lean_object* v_r_4956_; 
v_i_boxed_4953_ = lean_unbox_usize(v_i_4951_);
lean_dec(v_i_4951_);
v_stop_boxed_4954_ = lean_unbox_usize(v_stop_4952_);
lean_dec(v_stop_4952_);
v_res_4955_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(v_af_4948_, v_axs_4949_, v_as_4950_, v_i_boxed_4953_, v_stop_boxed_4954_);
lean_dec_ref(v_as_4950_);
lean_dec_ref(v_axs_4949_);
lean_dec_ref(v_af_4948_);
v_r_4956_ = lean_box(v_res_4955_);
return v_r_4956_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(lean_object* v_fns_4957_, lean_object* v_a_4958_){
_start:
{
lean_object* v_af_4960_; lean_object* v_axs_4961_; lean_object* v___x_4969_; uint8_t v___x_4970_; 
v___x_4969_ = l_Lean_Expr_getAppFn(v_a_4958_);
v___x_4970_ = l_Lean_Expr_isApp(v_a_4958_);
if (v___x_4970_ == 0)
{
lean_object* v___x_4971_; 
v___x_4971_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v_af_4960_ = v___x_4969_;
v_axs_4961_ = v___x_4971_;
goto v___jp_4959_;
}
else
{
lean_object* v___x_4972_; lean_object* v___x_4973_; 
v___x_4972_ = l_Lean_Expr_getAppNumArgs(v_a_4958_);
v___x_4973_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4972_, v_a_4958_);
lean_dec(v___x_4972_);
v_af_4960_ = v___x_4969_;
v_axs_4961_ = v___x_4973_;
goto v___jp_4959_;
}
v___jp_4959_:
{
uint8_t v___x_4962_; 
v___x_4962_ = l_Lean_Expr_isConst(v_af_4960_);
if (v___x_4962_ == 0)
{
lean_dec_ref(v_axs_4961_);
lean_dec_ref(v_af_4960_);
return v___x_4962_;
}
else
{
lean_object* v___x_4963_; lean_object* v___x_4964_; uint8_t v___x_4965_; 
v___x_4963_ = lean_unsigned_to_nat(0u);
v___x_4964_ = lean_array_get_size(v_fns_4957_);
v___x_4965_ = lean_nat_dec_lt(v___x_4963_, v___x_4964_);
if (v___x_4965_ == 0)
{
lean_dec_ref(v_axs_4961_);
lean_dec_ref(v_af_4960_);
return v___x_4965_;
}
else
{
if (v___x_4965_ == 0)
{
lean_dec_ref(v_axs_4961_);
lean_dec_ref(v_af_4960_);
return v___x_4965_;
}
else
{
size_t v___x_4966_; size_t v___x_4967_; uint8_t v___x_4968_; 
v___x_4966_ = ((size_t)0ULL);
v___x_4967_ = lean_usize_of_nat(v___x_4964_);
v___x_4968_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(v_af_4960_, v_axs_4961_, v_fns_4957_, v___x_4966_, v___x_4967_);
lean_dec_ref(v_axs_4961_);
lean_dec_ref(v_af_4960_);
return v___x_4968_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg___boxed(lean_object* v_fns_4974_, lean_object* v_a_4975_){
_start:
{
uint8_t v_res_4976_; lean_object* v_r_4977_; 
v_res_4976_ = l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(v_fns_4974_, v_a_4975_);
lean_dec_ref(v_a_4975_);
lean_dec_ref(v_fns_4974_);
v_r_4977_ = lean_box(v_res_4976_);
return v_r_4977_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(lean_object* v_fns_4978_, lean_object* v_as_4979_, size_t v_i_4980_, size_t v_stop_4981_){
_start:
{
uint8_t v___x_4982_; 
v___x_4982_ = lean_usize_dec_eq(v_i_4980_, v_stop_4981_);
if (v___x_4982_ == 0)
{
lean_object* v___x_4983_; uint8_t v___x_4984_; 
v___x_4983_ = lean_array_uget_borrowed(v_as_4979_, v_i_4980_);
v___x_4984_ = l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(v_fns_4978_, v___x_4983_);
if (v___x_4984_ == 0)
{
size_t v___x_4985_; size_t v___x_4986_; 
v___x_4985_ = ((size_t)1ULL);
v___x_4986_ = lean_usize_add(v_i_4980_, v___x_4985_);
v_i_4980_ = v___x_4986_;
goto _start;
}
else
{
return v___x_4984_;
}
}
else
{
uint8_t v___x_4988_; 
v___x_4988_ = 0;
return v___x_4988_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0___boxed(lean_object* v_fns_4989_, lean_object* v_as_4990_, lean_object* v_i_4991_, lean_object* v_stop_4992_){
_start:
{
size_t v_i_boxed_4993_; size_t v_stop_boxed_4994_; uint8_t v_res_4995_; lean_object* v_r_4996_; 
v_i_boxed_4993_ = lean_unbox_usize(v_i_4991_);
lean_dec(v_i_4991_);
v_stop_boxed_4994_ = lean_unbox_usize(v_stop_4992_);
lean_dec(v_stop_4992_);
v_res_4995_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(v_fns_4989_, v_as_4990_, v_i_boxed_4993_, v_stop_boxed_4994_);
lean_dec_ref(v_as_4990_);
lean_dec_ref(v_fns_4989_);
v_r_4996_ = lean_box(v_res_4995_);
return v_r_4996_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(lean_object* v_fns_4997_, lean_object* v___x_4998_, lean_object* v_x_4999_, lean_object* v_x_5000_, lean_object* v___y_5001_, lean_object* v___y_5002_){
_start:
{
if (lean_ptr_tag(v_x_4999_) == 5)
{
lean_object* v_fn_5007_; lean_object* v_arg_5008_; lean_object* v___x_5009_; 
v_fn_5007_ = lean_ctor_get(v_x_4999_, 0);
v_arg_5008_ = lean_ctor_get(v_x_4999_, 1);
lean_inc_ref(v_arg_5008_);
v___x_5009_ = lean_array_push(v_x_5000_, v_arg_5008_);
v_x_4999_ = v_fn_5007_;
v_x_5000_ = v___x_5009_;
goto _start;
}
else
{
uint8_t v___x_5011_; 
v___x_5011_ = l_Lean_Expr_isConst(v_x_4999_);
if (v___x_5011_ == 0)
{
lean_dec_ref(v_x_5000_);
goto v___jp_5004_;
}
else
{
lean_object* v___x_5012_; lean_object* v___x_5013_; uint8_t v___x_5014_; 
v___x_5012_ = lean_unsigned_to_nat(0u);
v___x_5013_ = lean_array_get_size(v_x_5000_);
v___x_5014_ = lean_nat_dec_lt(v___x_5012_, v___x_5013_);
if (v___x_5014_ == 0)
{
lean_dec_ref(v_x_5000_);
goto v___jp_5004_;
}
else
{
if (v___x_5014_ == 0)
{
lean_dec_ref(v_x_5000_);
goto v___jp_5004_;
}
else
{
size_t v___x_5015_; size_t v___x_5016_; uint8_t v___x_5017_; 
v___x_5015_ = ((size_t)0ULL);
v___x_5016_ = lean_usize_of_nat(v___x_5013_);
v___x_5017_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(v_fns_4997_, v_x_5000_, v___x_5015_, v___x_5016_);
if (v___x_5017_ == 0)
{
lean_dec_ref(v_x_5000_);
goto v___jp_5004_;
}
else
{
lean_object* v___x_5018_; uint8_t v___x_5019_; lean_object* v___x_5020_; 
v___x_5018_ = l_Lean_Expr_constName_x21(v_x_4999_);
v___x_5019_ = 0;
v___x_5020_ = l_Lean_Environment_find_x3f(v___x_4998_, v___x_5018_, v___x_5019_);
lean_dec(v___x_5018_);
if (lean_obj_tag(v___x_5020_) == 1)
{
lean_object* v_val_5021_; 
v_val_5021_ = lean_ctor_get(v___x_5020_, 0);
lean_inc(v_val_5021_);
lean_dec_ref_known(v___x_5020_, 1);
if (lean_obj_tag(v_val_5021_) == 2)
{
lean_object* v___x_5022_; lean_object* v___x_5023_; lean_object* v___x_5025_; uint8_t v_isShared_5026_; uint8_t v_isSharedCheck_5047_; 
v___x_5022_ = l_Lean_Expr_constLevels_x21(v_x_4999_);
v___x_5023_ = l_Lean_Core_instantiateValueLevelParams(v_val_5021_, v___x_5022_, v___x_5014_, v___y_5001_, v___y_5002_);
v_isSharedCheck_5047_ = !lean_is_exclusive(v_val_5021_);
if (v_isSharedCheck_5047_ == 0)
{
lean_object* v_unused_5048_; 
v_unused_5048_ = lean_ctor_get(v_val_5021_, 0);
lean_dec(v_unused_5048_);
v___x_5025_ = v_val_5021_;
v_isShared_5026_ = v_isSharedCheck_5047_;
goto v_resetjp_5024_;
}
else
{
lean_dec(v_val_5021_);
v___x_5025_ = lean_box(0);
v_isShared_5026_ = v_isSharedCheck_5047_;
goto v_resetjp_5024_;
}
v_resetjp_5024_:
{
if (lean_ptr_tag(v___x_5023_) == 0)
{
lean_object* v_a_5027_; lean_object* v___x_5029_; uint8_t v_isShared_5030_; uint8_t v_isSharedCheck_5038_; 
v_a_5027_ = lean_ctor_get(v___x_5023_, 0);
v_isSharedCheck_5038_ = !lean_is_exclusive(v___x_5023_);
if (v_isSharedCheck_5038_ == 0)
{
v___x_5029_ = v___x_5023_;
v_isShared_5030_ = v_isSharedCheck_5038_;
goto v_resetjp_5028_;
}
else
{
lean_inc(v_a_5027_);
lean_dec(v___x_5023_);
v___x_5029_ = lean_box(0);
v_isShared_5030_ = v_isSharedCheck_5038_;
goto v_resetjp_5028_;
}
v_resetjp_5028_:
{
lean_object* v___x_5031_; lean_object* v___x_5033_; 
v___x_5031_ = l_Lean_Expr_betaRev(v_a_5027_, v_x_5000_, v___x_5019_, v___x_5019_);
lean_dec_ref(v_x_5000_);
if (v_isShared_5026_ == 0)
{
lean_ctor_set_tag(v___x_5025_, 1);
lean_ctor_set(v___x_5025_, 0, v___x_5031_);
v___x_5033_ = v___x_5025_;
goto v_reusejp_5032_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v___x_5031_);
v___x_5033_ = v_reuseFailAlloc_5037_;
goto v_reusejp_5032_;
}
v_reusejp_5032_:
{
lean_object* v___x_5035_; 
if (v_isShared_5030_ == 0)
{
lean_ctor_set(v___x_5029_, 0, v___x_5033_);
v___x_5035_ = v___x_5029_;
goto v_reusejp_5034_;
}
else
{
lean_object* v_reuseFailAlloc_5036_; 
v_reuseFailAlloc_5036_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5036_, 0, v___x_5033_);
v___x_5035_ = v_reuseFailAlloc_5036_;
goto v_reusejp_5034_;
}
v_reusejp_5034_:
{
return v___x_5035_;
}
}
}
}
else
{
lean_object* v_a_5039_; lean_object* v___x_5041_; uint8_t v_isShared_5042_; uint8_t v_isSharedCheck_5046_; 
lean_del_object(v___x_5025_);
lean_dec_ref(v_x_5000_);
v_a_5039_ = lean_ctor_get(v___x_5023_, 0);
v_isSharedCheck_5046_ = !lean_is_exclusive(v___x_5023_);
if (v_isSharedCheck_5046_ == 0)
{
v___x_5041_ = v___x_5023_;
v_isShared_5042_ = v_isSharedCheck_5046_;
goto v_resetjp_5040_;
}
else
{
lean_inc(v_a_5039_);
lean_dec(v___x_5023_);
v___x_5041_ = lean_box(0);
v_isShared_5042_ = v_isSharedCheck_5046_;
goto v_resetjp_5040_;
}
v_resetjp_5040_:
{
lean_object* v___x_5044_; 
if (v_isShared_5042_ == 0)
{
v___x_5044_ = v___x_5041_;
goto v_reusejp_5043_;
}
else
{
lean_object* v_reuseFailAlloc_5045_; 
v_reuseFailAlloc_5045_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5045_, 0, v_a_5039_);
v___x_5044_ = v_reuseFailAlloc_5045_;
goto v_reusejp_5043_;
}
v_reusejp_5043_:
{
return v___x_5044_;
}
}
}
}
}
else
{
lean_dec(v_val_5021_);
lean_dec_ref(v_x_5000_);
goto v___jp_5004_;
}
}
else
{
lean_dec(v___x_5020_);
lean_dec_ref(v_x_5000_);
goto v___jp_5004_;
}
}
}
}
}
}
v___jp_5004_:
{
lean_object* v___x_5005_; lean_object* v___x_5006_; 
v___x_5005_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_5006_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5006_, 0, v___x_5005_);
return v___x_5006_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1___boxed(lean_object* v_fns_5049_, lean_object* v___x_5050_, lean_object* v_x_5051_, lean_object* v_x_5052_, lean_object* v___y_5053_, lean_object* v___y_5054_, lean_object* v___y_5055_){
_start:
{
lean_object* v_res_5056_; 
v_res_5056_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(v_fns_5049_, v___x_5050_, v_x_5051_, v_x_5052_, v___y_5053_, v___y_5054_);
lean_dec(v___y_5054_);
lean_dec_ref(v___y_5053_);
lean_dec_ref(v_x_5051_);
lean_dec_ref(v___x_5050_);
lean_dec_ref(v_fns_5049_);
return v_res_5056_;
}
}
static lean_object* _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0(void){
_start:
{
lean_object* v___x_5057_; lean_object* v___x_5058_; 
v___x_5057_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_5058_ = lean_array_get_size(v___x_5057_);
return v___x_5058_;
}
}
static uint8_t _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1(void){
_start:
{
lean_object* v___x_5059_; lean_object* v___x_5060_; uint8_t v___x_5061_; 
v___x_5059_ = lean_obj_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0);
v___x_5060_ = lean_unsigned_to_nat(0u);
v___x_5061_ = lean_nat_dec_lt(v___x_5060_, v___x_5059_);
return v___x_5061_;
}
}
static size_t _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2(void){
_start:
{
lean_object* v___x_5062_; size_t v___x_5063_; 
v___x_5062_ = lean_obj_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0);
v___x_5063_ = lean_usize_of_nat(v___x_5062_);
return v___x_5063_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__1(lean_object* v_fns_5064_, lean_object* v_env_5065_, lean_object* v_e_5066_, lean_object* v___y_5067_, lean_object* v___y_5068_){
_start:
{
uint8_t v___x_5073_; 
v___x_5073_ = l_Lean_Expr_isApp(v_e_5066_);
if (v___x_5073_ == 0)
{
uint8_t v___x_5074_; 
v___x_5074_ = l_Lean_Expr_isConst(v_e_5066_);
if (v___x_5074_ == 0)
{
goto v___jp_5070_;
}
else
{
lean_object* v___x_5075_; uint8_t v___x_5076_; 
v___x_5075_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_5076_ = lean_uint8_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1);
if (v___x_5076_ == 0)
{
goto v___jp_5070_;
}
else
{
if (v___x_5076_ == 0)
{
goto v___jp_5070_;
}
else
{
size_t v___x_5077_; size_t v___x_5078_; uint8_t v___x_5079_; 
v___x_5077_ = ((size_t)0ULL);
v___x_5078_ = lean_usize_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2);
v___x_5079_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(v_fns_5064_, v___x_5075_, v___x_5077_, v___x_5078_);
if (v___x_5079_ == 0)
{
goto v___jp_5070_;
}
else
{
lean_object* v___x_5080_; lean_object* v___x_5081_; 
v___x_5080_ = l_Lean_Expr_constName_x21(v_e_5066_);
v___x_5081_ = l_Lean_Environment_find_x3f(v_env_5065_, v___x_5080_, v___x_5073_);
lean_dec(v___x_5080_);
if (lean_obj_tag(v___x_5081_) == 1)
{
lean_object* v_val_5082_; 
v_val_5082_ = lean_ctor_get(v___x_5081_, 0);
lean_inc(v_val_5082_);
lean_dec_ref_known(v___x_5081_, 1);
if (lean_obj_tag(v_val_5082_) == 2)
{
lean_object* v___x_5083_; lean_object* v___x_5084_; lean_object* v___x_5086_; uint8_t v_isShared_5087_; uint8_t v_isSharedCheck_5108_; 
v___x_5083_ = l_Lean_Expr_constLevels_x21(v_e_5066_);
v___x_5084_ = l_Lean_Core_instantiateValueLevelParams(v_val_5082_, v___x_5083_, v___x_5076_, v___y_5067_, v___y_5068_);
v_isSharedCheck_5108_ = !lean_is_exclusive(v_val_5082_);
if (v_isSharedCheck_5108_ == 0)
{
lean_object* v_unused_5109_; 
v_unused_5109_ = lean_ctor_get(v_val_5082_, 0);
lean_dec(v_unused_5109_);
v___x_5086_ = v_val_5082_;
v_isShared_5087_ = v_isSharedCheck_5108_;
goto v_resetjp_5085_;
}
else
{
lean_dec(v_val_5082_);
v___x_5086_ = lean_box(0);
v_isShared_5087_ = v_isSharedCheck_5108_;
goto v_resetjp_5085_;
}
v_resetjp_5085_:
{
if (lean_ptr_tag(v___x_5084_) == 0)
{
lean_object* v_a_5088_; lean_object* v___x_5090_; uint8_t v_isShared_5091_; uint8_t v_isSharedCheck_5099_; 
v_a_5088_ = lean_ctor_get(v___x_5084_, 0);
v_isSharedCheck_5099_ = !lean_is_exclusive(v___x_5084_);
if (v_isSharedCheck_5099_ == 0)
{
v___x_5090_ = v___x_5084_;
v_isShared_5091_ = v_isSharedCheck_5099_;
goto v_resetjp_5089_;
}
else
{
lean_inc(v_a_5088_);
lean_dec(v___x_5084_);
v___x_5090_ = lean_box(0);
v_isShared_5091_ = v_isSharedCheck_5099_;
goto v_resetjp_5089_;
}
v_resetjp_5089_:
{
lean_object* v___x_5092_; lean_object* v___x_5094_; 
v___x_5092_ = l_Lean_Expr_betaRev(v_a_5088_, v___x_5075_, v___x_5073_, v___x_5073_);
if (v_isShared_5087_ == 0)
{
lean_ctor_set_tag(v___x_5086_, 1);
lean_ctor_set(v___x_5086_, 0, v___x_5092_);
v___x_5094_ = v___x_5086_;
goto v_reusejp_5093_;
}
else
{
lean_object* v_reuseFailAlloc_5098_; 
v_reuseFailAlloc_5098_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5098_, 0, v___x_5092_);
v___x_5094_ = v_reuseFailAlloc_5098_;
goto v_reusejp_5093_;
}
v_reusejp_5093_:
{
lean_object* v___x_5096_; 
if (v_isShared_5091_ == 0)
{
lean_ctor_set(v___x_5090_, 0, v___x_5094_);
v___x_5096_ = v___x_5090_;
goto v_reusejp_5095_;
}
else
{
lean_object* v_reuseFailAlloc_5097_; 
v_reuseFailAlloc_5097_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5097_, 0, v___x_5094_);
v___x_5096_ = v_reuseFailAlloc_5097_;
goto v_reusejp_5095_;
}
v_reusejp_5095_:
{
return v___x_5096_;
}
}
}
}
else
{
lean_object* v_a_5100_; lean_object* v___x_5102_; uint8_t v_isShared_5103_; uint8_t v_isSharedCheck_5107_; 
lean_del_object(v___x_5086_);
v_a_5100_ = lean_ctor_get(v___x_5084_, 0);
v_isSharedCheck_5107_ = !lean_is_exclusive(v___x_5084_);
if (v_isSharedCheck_5107_ == 0)
{
v___x_5102_ = v___x_5084_;
v_isShared_5103_ = v_isSharedCheck_5107_;
goto v_resetjp_5101_;
}
else
{
lean_inc(v_a_5100_);
lean_dec(v___x_5084_);
v___x_5102_ = lean_box(0);
v_isShared_5103_ = v_isSharedCheck_5107_;
goto v_resetjp_5101_;
}
v_resetjp_5101_:
{
lean_object* v___x_5105_; 
if (v_isShared_5103_ == 0)
{
v___x_5105_ = v___x_5102_;
goto v_reusejp_5104_;
}
else
{
lean_object* v_reuseFailAlloc_5106_; 
v_reuseFailAlloc_5106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5106_, 0, v_a_5100_);
v___x_5105_ = v_reuseFailAlloc_5106_;
goto v_reusejp_5104_;
}
v_reusejp_5104_:
{
return v___x_5105_;
}
}
}
}
}
else
{
lean_dec(v_val_5082_);
goto v___jp_5070_;
}
}
else
{
lean_dec(v___x_5081_);
goto v___jp_5070_;
}
}
}
}
}
}
else
{
lean_object* v___x_5110_; lean_object* v___x_5111_; lean_object* v___x_5112_; 
v___x_5110_ = l_Lean_Expr_getAppNumArgs(v_e_5066_);
v___x_5111_ = lean_mk_empty_array_with_capacity(v___x_5110_);
lean_dec(v___x_5110_);
v___x_5112_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(v_fns_5064_, v_env_5065_, v_e_5066_, v___x_5111_, v___y_5067_, v___y_5068_);
return v___x_5112_;
}
v___jp_5070_:
{
lean_object* v___x_5071_; lean_object* v___x_5072_; 
v___x_5071_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_5072_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5072_, 0, v___x_5071_);
return v___x_5072_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___boxed(lean_object* v_fns_5113_, lean_object* v_env_5114_, lean_object* v_e_5115_, lean_object* v___y_5116_, lean_object* v___y_5117_, lean_object* v___y_5118_){
_start:
{
lean_object* v_res_5119_; 
v_res_5119_ = l_Lean_Meta_unfoldIfArgIsAppOf___lam__1(v_fns_5113_, v_env_5114_, v_e_5115_, v___y_5116_, v___y_5117_);
lean_dec(v___y_5117_);
lean_dec_ref(v___y_5116_);
lean_dec_ref(v_e_5115_);
lean_dec_ref(v_env_5114_);
lean_dec_ref(v_fns_5113_);
return v_res_5119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__0(lean_object* v_fns_5120_, lean_object* v_e_5121_, lean_object* v___f_5122_, lean_object* v___y_5123_, lean_object* v___y_5124_){
_start:
{
lean_object* v___x_5126_; lean_object* v_env_5127_; lean_object* v___f_5128_; lean_object* v___x_5129_; 
v___x_5126_ = lean_st_ref_get(v___y_5124_);
v_env_5127_ = lean_ctor_get(v___x_5126_, 0);
lean_inc_ref(v_env_5127_);
lean_dec(v___x_5126_);
v___f_5128_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___boxed), 6, 2);
lean_closure_set(v___f_5128_, 0, v_fns_5120_);
lean_closure_set(v___f_5128_, 1, v_env_5127_);
v___x_5129_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_5121_, v___f_5128_, v___f_5122_, v___y_5123_, v___y_5124_);
return v___x_5129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__0___boxed(lean_object* v_fns_5130_, lean_object* v_e_5131_, lean_object* v___f_5132_, lean_object* v___y_5133_, lean_object* v___y_5134_, lean_object* v___y_5135_){
_start:
{
lean_object* v_res_5136_; 
v_res_5136_ = l_Lean_Meta_unfoldIfArgIsAppOf___lam__0(v_fns_5130_, v_e_5131_, v___f_5132_, v___y_5133_, v___y_5134_);
lean_dec(v___y_5134_);
lean_dec_ref(v___y_5133_);
return v_res_5136_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(lean_object* v___y_5137_, uint8_t v_isExporting_5138_, lean_object* v___x_5139_, lean_object* v_a_x3f_5140_){
_start:
{
lean_object* v___x_5142_; lean_object* v_env_5143_; lean_object* v_nextMacroScope_5144_; lean_object* v_ngen_5145_; lean_object* v_auxDeclNGen_5146_; lean_object* v_traceState_5147_; lean_object* v_recordedDeps_5148_; lean_object* v_messages_5149_; lean_object* v_infoState_5150_; lean_object* v_snapshotTasks_5151_; lean_object* v___x_5153_; uint8_t v_isShared_5154_; uint8_t v_isSharedCheck_5162_; 
v___x_5142_ = lean_st_ref_take(v___y_5137_);
v_env_5143_ = lean_ctor_get(v___x_5142_, 0);
v_nextMacroScope_5144_ = lean_ctor_get(v___x_5142_, 1);
v_ngen_5145_ = lean_ctor_get(v___x_5142_, 2);
v_auxDeclNGen_5146_ = lean_ctor_get(v___x_5142_, 3);
v_traceState_5147_ = lean_ctor_get(v___x_5142_, 4);
v_recordedDeps_5148_ = lean_ctor_get(v___x_5142_, 6);
v_messages_5149_ = lean_ctor_get(v___x_5142_, 7);
v_infoState_5150_ = lean_ctor_get(v___x_5142_, 8);
v_snapshotTasks_5151_ = lean_ctor_get(v___x_5142_, 9);
v_isSharedCheck_5162_ = !lean_is_exclusive(v___x_5142_);
if (v_isSharedCheck_5162_ == 0)
{
lean_object* v_unused_5163_; 
v_unused_5163_ = lean_ctor_get(v___x_5142_, 5);
lean_dec(v_unused_5163_);
v___x_5153_ = v___x_5142_;
v_isShared_5154_ = v_isSharedCheck_5162_;
goto v_resetjp_5152_;
}
else
{
lean_inc(v_snapshotTasks_5151_);
lean_inc(v_infoState_5150_);
lean_inc(v_messages_5149_);
lean_inc(v_recordedDeps_5148_);
lean_inc(v_traceState_5147_);
lean_inc(v_auxDeclNGen_5146_);
lean_inc(v_ngen_5145_);
lean_inc(v_nextMacroScope_5144_);
lean_inc(v_env_5143_);
lean_dec(v___x_5142_);
v___x_5153_ = lean_box(0);
v_isShared_5154_ = v_isSharedCheck_5162_;
goto v_resetjp_5152_;
}
v_resetjp_5152_:
{
lean_object* v___x_5155_; lean_object* v___x_5156_; lean_object* v___x_5158_; 
v___x_5155_ = lean_box(0);
v___x_5156_ = l_Lean_Environment_setExporting(v_env_5143_, v_isExporting_5138_);
if (v_isShared_5154_ == 0)
{
lean_ctor_set(v___x_5153_, 5, v___x_5139_);
lean_ctor_set(v___x_5153_, 0, v___x_5156_);
v___x_5158_ = v___x_5153_;
goto v_reusejp_5157_;
}
else
{
lean_object* v_reuseFailAlloc_5161_; 
v_reuseFailAlloc_5161_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5161_, 0, v___x_5156_);
lean_ctor_set(v_reuseFailAlloc_5161_, 1, v_nextMacroScope_5144_);
lean_ctor_set(v_reuseFailAlloc_5161_, 2, v_ngen_5145_);
lean_ctor_set(v_reuseFailAlloc_5161_, 3, v_auxDeclNGen_5146_);
lean_ctor_set(v_reuseFailAlloc_5161_, 4, v_traceState_5147_);
lean_ctor_set(v_reuseFailAlloc_5161_, 5, v___x_5139_);
lean_ctor_set(v_reuseFailAlloc_5161_, 6, v_recordedDeps_5148_);
lean_ctor_set(v_reuseFailAlloc_5161_, 7, v_messages_5149_);
lean_ctor_set(v_reuseFailAlloc_5161_, 8, v_infoState_5150_);
lean_ctor_set(v_reuseFailAlloc_5161_, 9, v_snapshotTasks_5151_);
v___x_5158_ = v_reuseFailAlloc_5161_;
goto v_reusejp_5157_;
}
v_reusejp_5157_:
{
lean_object* v___x_5159_; lean_object* v___x_5160_; 
v___x_5159_ = lean_st_ref_put(v___y_5137_, v___x_5158_);
v___x_5160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5160_, 0, v___x_5155_);
return v___x_5160_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v___y_5164_, lean_object* v_isExporting_5165_, lean_object* v___x_5166_, lean_object* v_a_x3f_5167_, lean_object* v___y_5168_){
_start:
{
uint8_t v_isExporting_boxed_5169_; lean_object* v_res_5170_; 
v_isExporting_boxed_5169_ = lean_unbox(v_isExporting_5165_);
v_res_5170_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(v___y_5164_, v_isExporting_boxed_5169_, v___x_5166_, v_a_x3f_5167_);
lean_dec(v_a_x3f_5167_);
lean_dec(v___y_5164_);
return v_res_5170_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(lean_object* v_x_5171_, uint8_t v_isExporting_5172_, lean_object* v___y_5173_, lean_object* v___y_5174_){
_start:
{
lean_object* v___x_5176_; lean_object* v_env_5177_; lean_object* v___x_5178_; uint8_t v_isModule_5179_; 
v___x_5176_ = lean_st_ref_get(v___y_5174_);
v_env_5177_ = lean_ctor_get(v___x_5176_, 0);
lean_inc_ref(v_env_5177_);
lean_dec(v___x_5176_);
v___x_5178_ = l_Lean_Environment_header(v_env_5177_);
v_isModule_5179_ = lean_ctor_get_uint8(v___x_5178_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5178_);
if (v_isModule_5179_ == 0)
{
lean_object* v___x_5180_; 
lean_dec_ref(v_env_5177_);
lean_inc(v___y_5174_);
lean_inc_ref(v___y_5173_);
v___x_5180_ = lean_apply_3(v_x_5171_, v___y_5173_, v___y_5174_, lean_box(0));
return v___x_5180_;
}
else
{
uint8_t v_isExporting_5181_; 
v_isExporting_5181_ = lean_ctor_get_uint8(v_env_5177_, sizeof(void*)*13);
lean_dec_ref(v_env_5177_);
if (v_isExporting_5172_ == 0)
{
if (v_isExporting_5181_ == 0)
{
lean_object* v___x_5233_; 
lean_inc(v___y_5174_);
lean_inc_ref(v___y_5173_);
v___x_5233_ = lean_apply_3(v_x_5171_, v___y_5173_, v___y_5174_, lean_box(0));
return v___x_5233_;
}
else
{
goto v___jp_5182_;
}
}
else
{
if (v_isExporting_5181_ == 0)
{
goto v___jp_5182_;
}
else
{
lean_object* v___x_5234_; 
lean_inc(v___y_5174_);
lean_inc_ref(v___y_5173_);
v___x_5234_ = lean_apply_3(v_x_5171_, v___y_5173_, v___y_5174_, lean_box(0));
return v___x_5234_;
}
}
v___jp_5182_:
{
lean_object* v___x_5183_; lean_object* v_env_5184_; lean_object* v_nextMacroScope_5185_; lean_object* v_ngen_5186_; lean_object* v_auxDeclNGen_5187_; lean_object* v_traceState_5188_; lean_object* v_recordedDeps_5189_; lean_object* v_messages_5190_; lean_object* v_infoState_5191_; lean_object* v_snapshotTasks_5192_; lean_object* v___x_5194_; uint8_t v_isShared_5195_; uint8_t v_isSharedCheck_5231_; 
v___x_5183_ = lean_st_ref_take(v___y_5174_);
v_env_5184_ = lean_ctor_get(v___x_5183_, 0);
v_nextMacroScope_5185_ = lean_ctor_get(v___x_5183_, 1);
v_ngen_5186_ = lean_ctor_get(v___x_5183_, 2);
v_auxDeclNGen_5187_ = lean_ctor_get(v___x_5183_, 3);
v_traceState_5188_ = lean_ctor_get(v___x_5183_, 4);
v_recordedDeps_5189_ = lean_ctor_get(v___x_5183_, 6);
v_messages_5190_ = lean_ctor_get(v___x_5183_, 7);
v_infoState_5191_ = lean_ctor_get(v___x_5183_, 8);
v_snapshotTasks_5192_ = lean_ctor_get(v___x_5183_, 9);
v_isSharedCheck_5231_ = !lean_is_exclusive(v___x_5183_);
if (v_isSharedCheck_5231_ == 0)
{
lean_object* v_unused_5232_; 
v_unused_5232_ = lean_ctor_get(v___x_5183_, 5);
lean_dec(v_unused_5232_);
v___x_5194_ = v___x_5183_;
v_isShared_5195_ = v_isSharedCheck_5231_;
goto v_resetjp_5193_;
}
else
{
lean_inc(v_snapshotTasks_5192_);
lean_inc(v_infoState_5191_);
lean_inc(v_messages_5190_);
lean_inc(v_recordedDeps_5189_);
lean_inc(v_traceState_5188_);
lean_inc(v_auxDeclNGen_5187_);
lean_inc(v_ngen_5186_);
lean_inc(v_nextMacroScope_5185_);
lean_inc(v_env_5184_);
lean_dec(v___x_5183_);
v___x_5194_ = lean_box(0);
v_isShared_5195_ = v_isSharedCheck_5231_;
goto v_resetjp_5193_;
}
v_resetjp_5193_:
{
lean_object* v___x_5196_; lean_object* v___x_5197_; lean_object* v___x_5199_; 
v___x_5196_ = l_Lean_Environment_setExporting(v_env_5184_, v_isExporting_5172_);
v___x_5197_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2);
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 5, v___x_5197_);
lean_ctor_set(v___x_5194_, 0, v___x_5196_);
v___x_5199_ = v___x_5194_;
goto v_reusejp_5198_;
}
else
{
lean_object* v_reuseFailAlloc_5230_; 
v_reuseFailAlloc_5230_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5230_, 0, v___x_5196_);
lean_ctor_set(v_reuseFailAlloc_5230_, 1, v_nextMacroScope_5185_);
lean_ctor_set(v_reuseFailAlloc_5230_, 2, v_ngen_5186_);
lean_ctor_set(v_reuseFailAlloc_5230_, 3, v_auxDeclNGen_5187_);
lean_ctor_set(v_reuseFailAlloc_5230_, 4, v_traceState_5188_);
lean_ctor_set(v_reuseFailAlloc_5230_, 5, v___x_5197_);
lean_ctor_set(v_reuseFailAlloc_5230_, 6, v_recordedDeps_5189_);
lean_ctor_set(v_reuseFailAlloc_5230_, 7, v_messages_5190_);
lean_ctor_set(v_reuseFailAlloc_5230_, 8, v_infoState_5191_);
lean_ctor_set(v_reuseFailAlloc_5230_, 9, v_snapshotTasks_5192_);
v___x_5199_ = v_reuseFailAlloc_5230_;
goto v_reusejp_5198_;
}
v_reusejp_5198_:
{
lean_object* v___x_5200_; lean_object* v_r_5201_; 
v___x_5200_ = lean_st_ref_put(v___y_5174_, v___x_5199_);
lean_inc(v___y_5174_);
lean_inc_ref(v___y_5173_);
v_r_5201_ = lean_apply_3(v_x_5171_, v___y_5173_, v___y_5174_, lean_box(0));
if (lean_ptr_tag(v_r_5201_) == 0)
{
lean_object* v_a_5202_; lean_object* v___x_5204_; uint8_t v_isShared_5205_; uint8_t v_isSharedCheck_5218_; 
v_a_5202_ = lean_ctor_get(v_r_5201_, 0);
v_isSharedCheck_5218_ = !lean_is_exclusive(v_r_5201_);
if (v_isSharedCheck_5218_ == 0)
{
v___x_5204_ = v_r_5201_;
v_isShared_5205_ = v_isSharedCheck_5218_;
goto v_resetjp_5203_;
}
else
{
lean_inc(v_a_5202_);
lean_dec(v_r_5201_);
v___x_5204_ = lean_box(0);
v_isShared_5205_ = v_isSharedCheck_5218_;
goto v_resetjp_5203_;
}
v_resetjp_5203_:
{
lean_object* v___x_5207_; 
lean_inc(v_a_5202_);
if (v_isShared_5205_ == 0)
{
lean_ctor_set_tag(v___x_5204_, 1);
v___x_5207_ = v___x_5204_;
goto v_reusejp_5206_;
}
else
{
lean_object* v_reuseFailAlloc_5217_; 
v_reuseFailAlloc_5217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5217_, 0, v_a_5202_);
v___x_5207_ = v_reuseFailAlloc_5217_;
goto v_reusejp_5206_;
}
v_reusejp_5206_:
{
lean_object* v___x_5208_; lean_object* v___x_5210_; uint8_t v_isShared_5211_; uint8_t v_isSharedCheck_5215_; 
v___x_5208_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(v___y_5174_, v_isExporting_5181_, v___x_5197_, v___x_5207_);
lean_dec_ref(v___x_5207_);
v_isSharedCheck_5215_ = !lean_is_exclusive(v___x_5208_);
if (v_isSharedCheck_5215_ == 0)
{
lean_object* v_unused_5216_; 
v_unused_5216_ = lean_ctor_get(v___x_5208_, 0);
lean_dec(v_unused_5216_);
v___x_5210_ = v___x_5208_;
v_isShared_5211_ = v_isSharedCheck_5215_;
goto v_resetjp_5209_;
}
else
{
lean_dec(v___x_5208_);
v___x_5210_ = lean_box(0);
v_isShared_5211_ = v_isSharedCheck_5215_;
goto v_resetjp_5209_;
}
v_resetjp_5209_:
{
lean_object* v___x_5213_; 
if (v_isShared_5211_ == 0)
{
lean_ctor_set(v___x_5210_, 0, v_a_5202_);
v___x_5213_ = v___x_5210_;
goto v_reusejp_5212_;
}
else
{
lean_object* v_reuseFailAlloc_5214_; 
v_reuseFailAlloc_5214_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5214_, 0, v_a_5202_);
v___x_5213_ = v_reuseFailAlloc_5214_;
goto v_reusejp_5212_;
}
v_reusejp_5212_:
{
return v___x_5213_;
}
}
}
}
}
else
{
lean_object* v_a_5219_; lean_object* v___x_5220_; lean_object* v___x_5221_; lean_object* v___x_5223_; uint8_t v_isShared_5224_; uint8_t v_isSharedCheck_5228_; 
v_a_5219_ = lean_ctor_get(v_r_5201_, 0);
lean_inc(v_a_5219_);
lean_dec_ref_known(v_r_5201_, 1);
v___x_5220_ = lean_box(0);
v___x_5221_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(v___y_5174_, v_isExporting_5181_, v___x_5197_, v___x_5220_);
v_isSharedCheck_5228_ = !lean_is_exclusive(v___x_5221_);
if (v_isSharedCheck_5228_ == 0)
{
lean_object* v_unused_5229_; 
v_unused_5229_ = lean_ctor_get(v___x_5221_, 0);
lean_dec(v_unused_5229_);
v___x_5223_ = v___x_5221_;
v_isShared_5224_ = v_isSharedCheck_5228_;
goto v_resetjp_5222_;
}
else
{
lean_dec(v___x_5221_);
v___x_5223_ = lean_box(0);
v_isShared_5224_ = v_isSharedCheck_5228_;
goto v_resetjp_5222_;
}
v_resetjp_5222_:
{
lean_object* v___x_5226_; 
if (v_isShared_5224_ == 0)
{
lean_ctor_set_tag(v___x_5223_, 1);
lean_ctor_set(v___x_5223_, 0, v_a_5219_);
v___x_5226_ = v___x_5223_;
goto v_reusejp_5225_;
}
else
{
lean_object* v_reuseFailAlloc_5227_; 
v_reuseFailAlloc_5227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5227_, 0, v_a_5219_);
v___x_5226_ = v_reuseFailAlloc_5227_;
goto v_reusejp_5225_;
}
v_reusejp_5225_:
{
return v___x_5226_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___boxed(lean_object* v_x_5235_, lean_object* v_isExporting_5236_, lean_object* v___y_5237_, lean_object* v___y_5238_, lean_object* v___y_5239_){
_start:
{
uint8_t v_isExporting_boxed_5240_; lean_object* v_res_5241_; 
v_isExporting_boxed_5240_ = lean_unbox(v_isExporting_5236_);
v_res_5241_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(v_x_5235_, v_isExporting_boxed_5240_, v___y_5237_, v___y_5238_);
lean_dec(v___y_5238_);
lean_dec_ref(v___y_5237_);
return v_res_5241_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(lean_object* v_x_5242_, uint8_t v_when_5243_, lean_object* v___y_5244_, lean_object* v___y_5245_){
_start:
{
if (v_when_5243_ == 0)
{
lean_object* v___x_5247_; 
lean_inc(v___y_5245_);
lean_inc_ref(v___y_5244_);
v___x_5247_ = lean_apply_3(v_x_5242_, v___y_5244_, v___y_5245_, lean_box(0));
return v___x_5247_;
}
else
{
uint8_t v___x_5248_; lean_object* v___x_5249_; 
v___x_5248_ = 0;
v___x_5249_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(v_x_5242_, v___x_5248_, v___y_5244_, v___y_5245_);
return v___x_5249_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg___boxed(lean_object* v_x_5250_, lean_object* v_when_5251_, lean_object* v___y_5252_, lean_object* v___y_5253_, lean_object* v___y_5254_){
_start:
{
uint8_t v_when_boxed_5255_; lean_object* v_res_5256_; 
v_when_boxed_5255_ = lean_unbox(v_when_5251_);
v_res_5256_ = l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(v_x_5250_, v_when_boxed_5255_, v___y_5252_, v___y_5253_);
lean_dec(v___y_5253_);
lean_dec_ref(v___y_5252_);
return v_res_5256_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf(lean_object* v_fns_5257_, lean_object* v_e_5258_, lean_object* v_a_5259_, lean_object* v_a_5260_){
_start:
{
lean_object* v___f_5262_; lean_object* v___f_5263_; uint8_t v___x_5264_; lean_object* v___x_5265_; 
v___f_5262_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__1));
v___f_5263_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldIfArgIsAppOf___lam__0___boxed), 6, 3);
lean_closure_set(v___f_5263_, 0, v_fns_5257_);
lean_closure_set(v___f_5263_, 1, v_e_5258_);
lean_closure_set(v___f_5263_, 2, v___f_5262_);
v___x_5264_ = 1;
v___x_5265_ = l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(v___f_5263_, v___x_5264_, v_a_5259_, v_a_5260_);
return v___x_5265_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___boxed(lean_object* v_fns_5266_, lean_object* v_e_5267_, lean_object* v_a_5268_, lean_object* v_a_5269_, lean_object* v_a_5270_){
_start:
{
lean_object* v_res_5271_; 
v_res_5271_ = l_Lean_Meta_unfoldIfArgIsAppOf(v_fns_5266_, v_e_5267_, v_a_5268_, v_a_5269_);
lean_dec(v_a_5269_);
lean_dec_ref(v_a_5268_);
return v_res_5271_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2(lean_object* v_00_u03b1_5272_, lean_object* v_x_5273_, uint8_t v_isExporting_5274_, lean_object* v___y_5275_, lean_object* v___y_5276_){
_start:
{
lean_object* v___x_5278_; 
v___x_5278_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(v_x_5273_, v_isExporting_5274_, v___y_5275_, v___y_5276_);
return v___x_5278_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___boxed(lean_object* v_00_u03b1_5279_, lean_object* v_x_5280_, lean_object* v_isExporting_5281_, lean_object* v___y_5282_, lean_object* v___y_5283_, lean_object* v___y_5284_){
_start:
{
uint8_t v_isExporting_boxed_5285_; lean_object* v_res_5286_; 
v_isExporting_boxed_5285_ = lean_unbox(v_isExporting_5281_);
v_res_5286_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2(v_00_u03b1_5279_, v_x_5280_, v_isExporting_boxed_5285_, v___y_5282_, v___y_5283_);
lean_dec(v___y_5283_);
lean_dec_ref(v___y_5282_);
return v_res_5286_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2(lean_object* v_00_u03b1_5287_, lean_object* v_x_5288_, uint8_t v_when_5289_, lean_object* v___y_5290_, lean_object* v___y_5291_){
_start:
{
lean_object* v___x_5293_; 
v___x_5293_ = l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(v_x_5288_, v_when_5289_, v___y_5290_, v___y_5291_);
return v___x_5293_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___boxed(lean_object* v_00_u03b1_5294_, lean_object* v_x_5295_, lean_object* v_when_5296_, lean_object* v___y_5297_, lean_object* v___y_5298_, lean_object* v___y_5299_){
_start:
{
uint8_t v_when_boxed_5300_; lean_object* v_res_5301_; 
v_when_boxed_5300_ = lean_unbox(v_when_5296_);
v_res_5301_ = l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2(v_00_u03b1_5294_, v_x_5295_, v_when_boxed_5300_, v___y_5297_, v___y_5298_);
lean_dec(v___y_5298_);
lean_dec_ref(v___y_5297_);
return v_res_5301_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__0(lean_object* v_x_5302_, lean_object* v___y_5303_, lean_object* v___y_5304_){
_start:
{
lean_object* v___x_5306_; lean_object* v___x_5307_; 
v___x_5306_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_5307_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5307_, 0, v___x_5306_);
return v___x_5307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__0___boxed(lean_object* v_x_5308_, lean_object* v___y_5309_, lean_object* v___y_5310_, lean_object* v___y_5311_){
_start:
{
lean_object* v_res_5312_; 
v_res_5312_ = l_Lean_Meta_eraseInaccessibleAnnotations___lam__0(v_x_5308_, v___y_5309_, v___y_5310_);
lean_dec(v___y_5310_);
lean_dec_ref(v___y_5309_);
lean_dec_ref(v_x_5308_);
return v_res_5312_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__1(lean_object* v_e_5313_, lean_object* v___y_5314_, lean_object* v___y_5315_){
_start:
{
lean_object* v___y_5318_; lean_object* v___x_5321_; 
v___x_5321_ = l_Lean_inaccessible_x3f(v_e_5313_);
if (lean_obj_tag(v___x_5321_) == 1)
{
lean_object* v_val_5322_; 
lean_dec_ref(v_e_5313_);
v_val_5322_ = lean_ctor_get(v___x_5321_, 0);
lean_inc(v_val_5322_);
lean_dec_ref_known(v___x_5321_, 1);
v___y_5318_ = v_val_5322_;
goto v___jp_5317_;
}
else
{
lean_dec(v___x_5321_);
v___y_5318_ = v_e_5313_;
goto v___jp_5317_;
}
v___jp_5317_:
{
lean_object* v___x_5319_; lean_object* v___x_5320_; 
v___x_5319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5319_, 0, v___y_5318_);
v___x_5320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5320_, 0, v___x_5319_);
return v___x_5320_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__1___boxed(lean_object* v_e_5323_, lean_object* v___y_5324_, lean_object* v___y_5325_, lean_object* v___y_5326_){
_start:
{
lean_object* v_res_5327_; 
v_res_5327_ = l_Lean_Meta_eraseInaccessibleAnnotations___lam__1(v_e_5323_, v___y_5324_, v___y_5325_);
lean_dec(v___y_5325_);
lean_dec_ref(v___y_5324_);
return v_res_5327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations(lean_object* v_e_5330_, lean_object* v_a_5331_, lean_object* v_a_5332_){
_start:
{
lean_object* v___f_5334_; lean_object* v___f_5335_; lean_object* v___x_5336_; 
v___f_5334_ = ((lean_object*)(l_Lean_Meta_eraseInaccessibleAnnotations___closed__0));
v___f_5335_ = ((lean_object*)(l_Lean_Meta_eraseInaccessibleAnnotations___closed__1));
v___x_5336_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_5330_, v___f_5334_, v___f_5335_, v_a_5331_, v_a_5332_);
return v___x_5336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___boxed(lean_object* v_e_5337_, lean_object* v_a_5338_, lean_object* v_a_5339_, lean_object* v_a_5340_){
_start:
{
lean_object* v_res_5341_; 
v_res_5341_ = l_Lean_Meta_eraseInaccessibleAnnotations(v_e_5337_, v_a_5338_, v_a_5339_);
lean_dec(v_a_5339_);
lean_dec_ref(v_a_5338_);
return v_res_5341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___lam__1(lean_object* v_e_5342_, lean_object* v___y_5343_, lean_object* v___y_5344_){
_start:
{
lean_object* v___y_5347_; lean_object* v___x_5350_; 
v___x_5350_ = l_Lean_patternWithRef_x3f(v_e_5342_);
if (lean_obj_tag(v___x_5350_) == 1)
{
lean_object* v_val_5351_; lean_object* v_snd_5352_; 
lean_dec_ref(v_e_5342_);
v_val_5351_ = lean_ctor_get(v___x_5350_, 0);
lean_inc(v_val_5351_);
lean_dec_ref_known(v___x_5350_, 1);
v_snd_5352_ = lean_ctor_get(v_val_5351_, 1);
lean_inc(v_snd_5352_);
lean_dec(v_val_5351_);
v___y_5347_ = v_snd_5352_;
goto v___jp_5346_;
}
else
{
lean_dec(v___x_5350_);
v___y_5347_ = v_e_5342_;
goto v___jp_5346_;
}
v___jp_5346_:
{
lean_object* v___x_5348_; lean_object* v___x_5349_; 
v___x_5348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5348_, 0, v___y_5347_);
v___x_5349_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5349_, 0, v___x_5348_);
return v___x_5349_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___lam__1___boxed(lean_object* v_e_5353_, lean_object* v___y_5354_, lean_object* v___y_5355_, lean_object* v___y_5356_){
_start:
{
lean_object* v_res_5357_; 
v_res_5357_ = l_Lean_Meta_erasePatternRefAnnotations___lam__1(v_e_5353_, v___y_5354_, v___y_5355_);
lean_dec(v___y_5355_);
lean_dec_ref(v___y_5354_);
return v_res_5357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations(lean_object* v_e_5359_, lean_object* v_a_5360_, lean_object* v_a_5361_){
_start:
{
lean_object* v___f_5363_; lean_object* v___f_5364_; lean_object* v___x_5365_; 
v___f_5363_ = ((lean_object*)(l_Lean_Meta_eraseInaccessibleAnnotations___closed__0));
v___f_5364_ = ((lean_object*)(l_Lean_Meta_erasePatternRefAnnotations___closed__0));
v___x_5365_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_5359_, v___f_5363_, v___f_5364_, v_a_5360_, v_a_5361_);
return v___x_5365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___boxed(lean_object* v_e_5366_, lean_object* v_a_5367_, lean_object* v_a_5368_, lean_object* v_a_5369_){
_start:
{
lean_object* v_res_5370_; 
v_res_5370_ = l_Lean_Meta_erasePatternRefAnnotations(v_e_5366_, v_a_5367_, v_a_5368_);
lean_dec(v_a_5368_);
lean_dec_ref(v_a_5367_);
return v_res_5370_;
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
