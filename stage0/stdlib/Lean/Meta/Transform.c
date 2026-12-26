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
lean_object* lean_array_fget(lean_object*, lean_object*);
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
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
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
if (lean_obj_tag(v_t_5_) == 2)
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
if (lean_obj_tag(v_x_63_) == 0)
{
lean_object* v___x_65_; 
v___x_65_ = ((lean_object*)(l_Option_repr___at___00Lean_instReprTransformStep_repr_spec__0___closed__1));
return v___x_65_;
}
else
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
switch(lean_obj_tag(v_x_97_))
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
if (lean_obj_tag(v_a_231_) == 0)
{
lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_2785__overap_236_; lean_object* v___x_237_; lean_object* v___x_238_; 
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
v___x_2785__overap_236_ = l_Lean_Core_withIncRecDepth___redArg(v___x_225_, v___x_226_, v___x_235_);
lean_inc(v_a_227_);
v___x_237_ = lean_apply_1(v___x_2785__overap_236_, v_a_227_);
v___x_238_ = lean_apply_4(v_toBind_228_, lean_box(0), lean_box(0), v___x_237_, v___f_229_);
return v___x_238_;
}
else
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
lean_object* v___f_291_; lean_object* v___x_292_; size_t v_sz_293_; size_t v___x_294_; lean_object* v___x_2658__overap_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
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
v___x_2658__overap_295_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_287_, v___x_292_, v_sz_293_, v___x_294_, v_args_286_);
lean_inc(v___y_288_);
v___x_296_ = lean_apply_1(v___x_2658__overap_295_, v___y_288_);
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
uint8_t v_binderInfo_3082__boxed_356_; lean_object* v_res_357_; 
v_binderInfo_3082__boxed_356_ = lean_unbox(v_binderInfo_344_);
v_res_357_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__6(v_binderType_341_, v_a_342_, v_binderName_343_, v_binderInfo_3082__boxed_356_, v_inst_345_, v_inst_346_, v_inst_347_, v_pre_348_, v_post_349_, v_x_350_, v_x_351_, v___y_352_, v_body_353_, v___y_354_, v_a_355_);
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
uint8_t v_binderInfo_2955__boxed_392_; lean_object* v_res_393_; 
v_binderInfo_2955__boxed_392_ = lean_unbox(v_binderInfo_379_);
v_res_393_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__5(v_binderType_377_, v_binderName_378_, v_binderInfo_2955__boxed_392_, v_inst_380_, v_inst_381_, v_inst_382_, v_pre_383_, v_post_384_, v_x_385_, v_x_386_, v___y_387_, v_body_388_, v___y_389_, v_toBind_390_, v_a_391_);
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
uint8_t v_binderInfo_3107__boxed_438_; lean_object* v_res_439_; 
v_binderInfo_3107__boxed_438_ = lean_unbox(v_binderInfo_426_);
v_res_439_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__7(v_binderType_423_, v_a_424_, v_binderName_425_, v_binderInfo_3107__boxed_438_, v_inst_427_, v_inst_428_, v_inst_429_, v_pre_430_, v_post_431_, v_x_432_, v_x_433_, v___y_434_, v_body_435_, v___y_436_, v_a_437_);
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
uint8_t v_binderInfo_2969__boxed_474_; lean_object* v_res_475_; 
v_binderInfo_2969__boxed_474_ = lean_unbox(v_binderInfo_461_);
v_res_475_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__8(v_binderType_459_, v_binderName_460_, v_binderInfo_2969__boxed_474_, v_inst_462_, v_inst_463_, v_inst_464_, v_pre_465_, v_post_466_, v_x_467_, v_x_468_, v___y_469_, v_body_470_, v___y_471_, v_toBind_472_, v_a_473_);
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
uint8_t v_nondep_3132__boxed_526_; lean_object* v_res_527_; 
v_nondep_3132__boxed_526_ = lean_unbox(v_nondep_513_);
v_res_527_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__9(v_type_509_, v_a_510_, v_declName_511_, v_a_512_, v_nondep_3132__boxed_526_, v_inst_514_, v_inst_515_, v_inst_516_, v_pre_517_, v_post_518_, v_x_519_, v_x_520_, v___y_521_, v_value_522_, v_body_523_, v___y_524_, v_a_525_);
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
uint8_t v_nondep_2925__boxed_566_; lean_object* v_res_567_; 
v_nondep_2925__boxed_566_ = lean_unbox(v_nondep_552_);
v_res_567_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__10(v_type_549_, v_a_550_, v_declName_551_, v_nondep_2925__boxed_566_, v_inst_553_, v_inst_554_, v_inst_555_, v_pre_556_, v_post_557_, v_x_558_, v_x_559_, v___y_560_, v_value_561_, v_body_562_, v___y_563_, v_toBind_564_, v_a_565_);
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
uint8_t v_nondep_2940__boxed_604_; lean_object* v_res_605_; 
v_nondep_2940__boxed_604_ = lean_unbox(v_nondep_590_);
v_res_605_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__11(v_type_588_, v_declName_589_, v_nondep_2940__boxed_604_, v_inst_591_, v_inst_592_, v_inst_593_, v_pre_594_, v_post_595_, v_x_596_, v_x_597_, v___y_598_, v_value_599_, v_body_600_, v___y_601_, v_toBind_602_, v_a_603_);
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
switch(lean_obj_tag(v_a_686_))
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
if (lean_obj_tag(v_e_x3f_747_) == 0)
{
v___y_697_ = v_e_685_;
goto v___jp_696_;
}
else
{
lean_object* v_val_748_; 
lean_dec_ref(v_e_685_);
v_val_748_ = lean_ctor_get(v_e_x3f_747_, 0);
lean_inc(v_val_748_);
lean_dec_ref_known(v_e_x3f_747_, 1);
v___y_697_ = v_val_748_;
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
switch(lean_obj_tag(v___y_697_))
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
switch(lean_obj_tag(v_a_832_))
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
if (lean_obj_tag(v_e_x3f_842_) == 0)
{
v___y_834_ = v_e_831_;
goto v___jp_833_;
}
else
{
lean_object* v_val_843_; 
lean_dec_ref(v_e_831_);
v_val_843_ = lean_ctor_get(v_e_x3f_842_, 0);
lean_inc(v_val_843_);
lean_dec_ref_known(v_e_x3f_842_, 1);
v___y_834_ = v_val_843_;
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
lean_object* v___y_1075_; uint16_t v___y_1085_; uint8_t v___y_1086_; lean_object* v___y_1087_; uint8_t v___y_1088_; uint8_t v___y_1089_; lean_object* v___y_1090_; lean_object* v___y_1091_; lean_object* v_toCold_1096_; lean_object* v_currRecDepth_1097_; lean_object* v_ref_1098_; uint16_t v_optionFlags_1099_; uint8_t v_suppressElabErrors_1100_; uint8_t v_checkDeprecated_1101_; uint8_t v_isRecordingDeps_1102_; lean_object* v_maxRecDepth_1103_; lean_object* v_cancelTk_x3f_1104_; 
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
if (lean_obj_tag(v___y_1075_) == 0)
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
v___x_1093_ = lean_nat_add(v___y_1091_, v___x_1092_);
lean_inc_ref(v___y_1090_);
v___x_1094_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1094_, 0, v___y_1090_);
lean_ctor_set(v___x_1094_, 1, v___x_1093_);
lean_ctor_set(v___x_1094_, 2, v___y_1087_);
lean_ctor_set_uint16(v___x_1094_, sizeof(void*)*3, v___y_1085_);
lean_ctor_set_uint8(v___x_1094_, sizeof(void*)*3 + 2, v___y_1088_);
lean_ctor_set_uint8(v___x_1094_, sizeof(void*)*3 + 3, v___y_1089_);
lean_ctor_set_uint8(v___x_1094_, sizeof(void*)*3 + 4, v___y_1086_);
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
v___y_1085_ = v_optionFlags_1099_;
v___y_1086_ = v_isRecordingDeps_1102_;
v___y_1087_ = v_ref_1098_;
v___y_1088_ = v_suppressElabErrors_1100_;
v___y_1089_ = v_checkDeprecated_1101_;
v___y_1090_ = v_toCold_1096_;
v___y_1091_ = v_currRecDepth_1097_;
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
v___y_1085_ = v_optionFlags_1099_;
v___y_1086_ = v_isRecordingDeps_1102_;
v___y_1087_ = v_ref_1098_;
v___y_1088_ = v_suppressElabErrors_1100_;
v___y_1089_ = v_checkDeprecated_1101_;
v___y_1090_ = v_toCold_1096_;
v___y_1091_ = v_currRecDepth_1097_;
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
if (lean_obj_tag(v_x_1141_) == 0)
{
uint8_t v___x_1142_; 
v___x_1142_ = 0;
return v___x_1142_;
}
else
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
if (lean_obj_tag(v_x_1153_) == 0)
{
lean_dec(v_b_1152_);
lean_dec_ref(v_a_1151_);
return v_x_1153_;
}
else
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
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(lean_object* v_x_1169_, lean_object* v_x_1170_){
_start:
{
if (lean_obj_tag(v_x_1170_) == 0)
{
return v_x_1169_;
}
else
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
lean_object* v_es_1202_; lean_object* v___x_1203_; lean_object* v_source_1204_; lean_object* v_target_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; 
v_es_1202_ = lean_array_fget(v_source_1198_, v_i_1197_);
v___x_1203_ = lean_box(0);
v_source_1204_ = lean_array_fset(v_source_1198_, v_i_1197_, v___x_1203_);
v_target_1205_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_target_1199_, v_es_1202_);
v___x_1206_ = lean_unsigned_to_nat(1u);
v___x_1207_ = lean_nat_add(v_i_1197_, v___x_1206_);
lean_dec(v_i_1197_);
v_i_1197_ = v___x_1207_;
v_source_1198_ = v_source_1204_;
v_target_1199_ = v_target_1205_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10___redArg(lean_object* v_data_1209_){
_start:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v_nbuckets_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; lean_object* v___x_1216_; lean_object* v___x_1217_; 
v___x_1210_ = lean_array_get_size(v_data_1209_);
v___x_1211_ = lean_unsigned_to_nat(2u);
v_nbuckets_1212_ = lean_nat_mul(v___x_1210_, v___x_1211_);
v___x_1213_ = lean_unsigned_to_nat(0u);
v___x_1214_ = lean_box(0);
v___x_1215_ = lean_mk_array(v_nbuckets_1212_, v___x_1214_);
v___x_1216_ = lean_array_propagate_mark(v_data_1209_, v___x_1215_);
v___x_1217_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v___x_1213_, v_data_1209_, v___x_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5___redArg(lean_object* v_m_1218_, lean_object* v_a_1219_, lean_object* v_b_1220_){
_start:
{
lean_object* v_size_1221_; lean_object* v_buckets_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1265_; 
v_size_1221_ = lean_ctor_get(v_m_1218_, 0);
v_buckets_1222_ = lean_ctor_get(v_m_1218_, 1);
v_isSharedCheck_1265_ = !lean_is_exclusive(v_m_1218_);
if (v_isSharedCheck_1265_ == 0)
{
v___x_1224_ = v_m_1218_;
v_isShared_1225_ = v_isSharedCheck_1265_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_buckets_1222_);
lean_inc(v_size_1221_);
lean_dec(v_m_1218_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1265_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1226_; uint64_t v___x_1227_; uint64_t v___x_1228_; uint64_t v___x_1229_; uint64_t v_fold_1230_; uint64_t v___x_1231_; uint64_t v___x_1232_; uint64_t v___x_1233_; size_t v___x_1234_; size_t v___x_1235_; size_t v___x_1236_; size_t v___x_1237_; size_t v___x_1238_; lean_object* v_bkt_1239_; uint8_t v___x_1240_; 
v___x_1226_ = lean_array_get_size(v_buckets_1222_);
v___x_1227_ = l_Lean_ExprStructEq_hash(v_a_1219_);
v___x_1228_ = 32ULL;
v___x_1229_ = lean_uint64_shift_right(v___x_1227_, v___x_1228_);
v_fold_1230_ = lean_uint64_xor(v___x_1227_, v___x_1229_);
v___x_1231_ = 16ULL;
v___x_1232_ = lean_uint64_shift_right(v_fold_1230_, v___x_1231_);
v___x_1233_ = lean_uint64_xor(v_fold_1230_, v___x_1232_);
v___x_1234_ = lean_uint64_to_usize(v___x_1233_);
v___x_1235_ = lean_usize_of_nat(v___x_1226_);
v___x_1236_ = ((size_t)1ULL);
v___x_1237_ = lean_usize_sub(v___x_1235_, v___x_1236_);
v___x_1238_ = lean_usize_land(v___x_1234_, v___x_1237_);
v_bkt_1239_ = lean_array_uget_borrowed(v_buckets_1222_, v___x_1238_);
v___x_1240_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1219_, v_bkt_1239_);
if (v___x_1240_ == 0)
{
lean_object* v___x_1241_; lean_object* v_size_x27_1242_; lean_object* v___x_1243_; lean_object* v_buckets_x27_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; uint8_t v___x_1250_; 
v___x_1241_ = lean_unsigned_to_nat(1u);
v_size_x27_1242_ = lean_nat_add(v_size_1221_, v___x_1241_);
lean_dec(v_size_1221_);
lean_inc(v_bkt_1239_);
v___x_1243_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1243_, 0, v_a_1219_);
lean_ctor_set(v___x_1243_, 1, v_b_1220_);
lean_ctor_set(v___x_1243_, 2, v_bkt_1239_);
v_buckets_x27_1244_ = lean_array_uset(v_buckets_1222_, v___x_1238_, v___x_1243_);
v___x_1245_ = lean_unsigned_to_nat(4u);
v___x_1246_ = lean_nat_mul(v_size_x27_1242_, v___x_1245_);
v___x_1247_ = lean_unsigned_to_nat(3u);
v___x_1248_ = lean_nat_div(v___x_1246_, v___x_1247_);
lean_dec(v___x_1246_);
v___x_1249_ = lean_array_get_size(v_buckets_x27_1244_);
v___x_1250_ = lean_nat_dec_le(v___x_1248_, v___x_1249_);
lean_dec(v___x_1248_);
if (v___x_1250_ == 0)
{
lean_object* v_val_1251_; lean_object* v___x_1253_; 
v_val_1251_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10___redArg(v_buckets_x27_1244_);
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 1, v_val_1251_);
lean_ctor_set(v___x_1224_, 0, v_size_x27_1242_);
v___x_1253_ = v___x_1224_;
goto v_reusejp_1252_;
}
else
{
lean_object* v_reuseFailAlloc_1254_; 
v_reuseFailAlloc_1254_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1254_, 0, v_size_x27_1242_);
lean_ctor_set(v_reuseFailAlloc_1254_, 1, v_val_1251_);
v___x_1253_ = v_reuseFailAlloc_1254_;
goto v_reusejp_1252_;
}
v_reusejp_1252_:
{
return v___x_1253_;
}
}
else
{
lean_object* v___x_1256_; 
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 1, v_buckets_x27_1244_);
lean_ctor_set(v___x_1224_, 0, v_size_x27_1242_);
v___x_1256_ = v___x_1224_;
goto v_reusejp_1255_;
}
else
{
lean_object* v_reuseFailAlloc_1257_; 
v_reuseFailAlloc_1257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1257_, 0, v_size_x27_1242_);
lean_ctor_set(v_reuseFailAlloc_1257_, 1, v_buckets_x27_1244_);
v___x_1256_ = v_reuseFailAlloc_1257_;
goto v_reusejp_1255_;
}
v_reusejp_1255_:
{
return v___x_1256_;
}
}
}
else
{
lean_object* v___x_1258_; lean_object* v_buckets_x27_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1263_; 
lean_inc(v_bkt_1239_);
v___x_1258_ = lean_box(0);
v_buckets_x27_1259_ = lean_array_uset(v_buckets_1222_, v___x_1238_, v___x_1258_);
v___x_1260_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1219_, v_b_1220_, v_bkt_1239_);
v___x_1261_ = lean_array_uset(v_buckets_x27_1259_, v___x_1238_, v___x_1260_);
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 1, v___x_1261_);
v___x_1263_ = v___x_1224_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v_size_1221_);
lean_ctor_set(v_reuseFailAlloc_1264_, 1, v___x_1261_);
v___x_1263_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
return v___x_1263_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2(lean_object* v_a_1266_, lean_object* v_e_1267_, lean_object* v_a_1268_){
_start:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; 
v___x_1270_ = lean_st_ref_take(v_a_1266_);
v___x_1271_ = lean_box(0);
v___x_1272_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5___redArg(v___x_1270_, v_e_1267_, v_a_1268_);
v___x_1273_ = lean_st_ref_put(v_a_1266_, v___x_1272_);
return v___x_1271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2___boxed(lean_object* v_a_1274_, lean_object* v_e_1275_, lean_object* v_a_1276_, lean_object* v___y_1277_){
_start:
{
lean_object* v_res_1278_; 
v_res_1278_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2(v_a_1274_, v_e_1275_, v_a_1276_);
lean_dec(v_a_1274_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_a_1279_, lean_object* v_x_1280_){
_start:
{
if (lean_obj_tag(v_x_1280_) == 0)
{
lean_object* v___x_1281_; 
v___x_1281_ = lean_box(0);
return v___x_1281_;
}
else
{
lean_object* v_key_1282_; lean_object* v_value_1283_; lean_object* v_tail_1284_; uint8_t v___x_1285_; 
v_key_1282_ = lean_ctor_get(v_x_1280_, 0);
v_value_1283_ = lean_ctor_get(v_x_1280_, 1);
v_tail_1284_ = lean_ctor_get(v_x_1280_, 2);
v___x_1285_ = l_Lean_ExprStructEq_beq(v_key_1282_, v_a_1279_);
if (v___x_1285_ == 0)
{
v_x_1280_ = v_tail_1284_;
goto _start;
}
else
{
lean_object* v___x_1287_; 
lean_inc(v_value_1283_);
v___x_1287_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1287_, 0, v_value_1283_);
return v___x_1287_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_a_1288_, lean_object* v_x_1289_){
_start:
{
lean_object* v_res_1290_; 
v_res_1290_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1288_, v_x_1289_);
lean_dec(v_x_1289_);
lean_dec_ref(v_a_1288_);
return v_res_1290_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(lean_object* v_m_1291_, lean_object* v_a_1292_){
_start:
{
lean_object* v_buckets_1293_; lean_object* v___x_1294_; uint64_t v___x_1295_; uint64_t v___x_1296_; uint64_t v___x_1297_; uint64_t v_fold_1298_; uint64_t v___x_1299_; uint64_t v___x_1300_; uint64_t v___x_1301_; size_t v___x_1302_; size_t v___x_1303_; size_t v___x_1304_; size_t v___x_1305_; size_t v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; 
v_buckets_1293_ = lean_ctor_get(v_m_1291_, 1);
v___x_1294_ = lean_array_get_size(v_buckets_1293_);
v___x_1295_ = l_Lean_ExprStructEq_hash(v_a_1292_);
v___x_1296_ = 32ULL;
v___x_1297_ = lean_uint64_shift_right(v___x_1295_, v___x_1296_);
v_fold_1298_ = lean_uint64_xor(v___x_1295_, v___x_1297_);
v___x_1299_ = 16ULL;
v___x_1300_ = lean_uint64_shift_right(v_fold_1298_, v___x_1299_);
v___x_1301_ = lean_uint64_xor(v_fold_1298_, v___x_1300_);
v___x_1302_ = lean_uint64_to_usize(v___x_1301_);
v___x_1303_ = lean_usize_of_nat(v___x_1294_);
v___x_1304_ = ((size_t)1ULL);
v___x_1305_ = lean_usize_sub(v___x_1303_, v___x_1304_);
v___x_1306_ = lean_usize_land(v___x_1302_, v___x_1305_);
v___x_1307_ = lean_array_uget_borrowed(v_buckets_1293_, v___x_1306_);
v___x_1308_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1292_, v___x_1307_);
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_m_1309_, lean_object* v_a_1310_){
_start:
{
lean_object* v_res_1311_; 
v_res_1311_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v_m_1309_, v_a_1310_);
lean_dec_ref(v_a_1310_);
lean_dec_ref(v_m_1309_);
return v_res_1311_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(lean_object* v_pre_1312_, lean_object* v_post_1313_, size_t v_sz_1314_, size_t v_i_1315_, lean_object* v_bs_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
uint8_t v___x_1321_; 
v___x_1321_ = lean_usize_dec_lt(v_i_1315_, v_sz_1314_);
if (v___x_1321_ == 0)
{
lean_object* v___x_1322_; 
lean_dec_ref(v_post_1313_);
lean_dec_ref(v_pre_1312_);
v___x_1322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1322_, 0, v_bs_1316_);
return v___x_1322_;
}
else
{
lean_object* v_v_1323_; lean_object* v___x_1324_; lean_object* v_bs_x27_1325_; lean_object* v___x_1326_; 
v_v_1323_ = lean_array_uget(v_bs_1316_, v_i_1315_);
v___x_1324_ = lean_unsigned_to_nat(0u);
v_bs_x27_1325_ = lean_array_uset(v_bs_1316_, v_i_1315_, v___x_1324_);
lean_inc_ref(v_post_1313_);
lean_inc_ref(v_pre_1312_);
v___x_1326_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1312_, v_post_1313_, v_v_1323_, v___y_1317_, v___y_1318_, v___y_1319_);
if (lean_obj_tag(v___x_1326_) == 0)
{
lean_object* v_a_1327_; size_t v___x_1328_; size_t v___x_1329_; lean_object* v___x_1330_; 
v_a_1327_ = lean_ctor_get(v___x_1326_, 0);
lean_inc(v_a_1327_);
lean_dec_ref_known(v___x_1326_, 1);
v___x_1328_ = ((size_t)1ULL);
v___x_1329_ = lean_usize_add(v_i_1315_, v___x_1328_);
v___x_1330_ = lean_array_uset(v_bs_x27_1325_, v_i_1315_, v_a_1327_);
v_i_1315_ = v___x_1329_;
v_bs_1316_ = v___x_1330_;
goto _start;
}
else
{
lean_object* v_a_1332_; lean_object* v___x_1334_; uint8_t v_isShared_1335_; uint8_t v_isSharedCheck_1339_; 
lean_dec_ref(v_bs_x27_1325_);
lean_dec_ref(v_post_1313_);
lean_dec_ref(v_pre_1312_);
v_a_1332_ = lean_ctor_get(v___x_1326_, 0);
v_isSharedCheck_1339_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1339_ == 0)
{
v___x_1334_ = v___x_1326_;
v_isShared_1335_ = v_isSharedCheck_1339_;
goto v_resetjp_1333_;
}
else
{
lean_inc(v_a_1332_);
lean_dec(v___x_1326_);
v___x_1334_ = lean_box(0);
v_isShared_1335_ = v_isSharedCheck_1339_;
goto v_resetjp_1333_;
}
v_resetjp_1333_:
{
lean_object* v___x_1337_; 
if (v_isShared_1335_ == 0)
{
v___x_1337_ = v___x_1334_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v_a_1332_);
v___x_1337_ = v_reuseFailAlloc_1338_;
goto v_reusejp_1336_;
}
v_reusejp_1336_:
{
return v___x_1337_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1(lean_object* v___x_1340_, lean_object* v_pre_1341_, lean_object* v_e_1342_, lean_object* v_post_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_){
_start:
{
lean_object* v___x_1348_; 
v___x_1348_ = l_Lean_Core_checkSystem(v___x_1340_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1348_) == 0)
{
lean_object* v___x_1349_; 
lean_dec_ref_known(v___x_1348_, 1);
lean_inc_ref(v_pre_1341_);
lean_inc(v___y_1346_);
lean_inc_ref(v___y_1345_);
lean_inc_ref(v_e_1342_);
v___x_1349_ = lean_apply_4(v_pre_1341_, v_e_1342_, v___y_1345_, v___y_1346_, lean_box(0));
if (lean_obj_tag(v___x_1349_) == 0)
{
lean_object* v_a_1350_; lean_object* v___x_1352_; uint8_t v_isShared_1353_; uint8_t v_isSharedCheck_1484_; 
v_a_1350_ = lean_ctor_get(v___x_1349_, 0);
v_isSharedCheck_1484_ = !lean_is_exclusive(v___x_1349_);
if (v_isSharedCheck_1484_ == 0)
{
v___x_1352_ = v___x_1349_;
v_isShared_1353_ = v_isSharedCheck_1484_;
goto v_resetjp_1351_;
}
else
{
lean_inc(v_a_1350_);
lean_dec(v___x_1349_);
v___x_1352_ = lean_box(0);
v_isShared_1353_ = v_isSharedCheck_1484_;
goto v_resetjp_1351_;
}
v_resetjp_1351_:
{
lean_object* v___y_1355_; lean_object* v_f_1356_; lean_object* v_args_1357_; lean_object* v___y_1375_; 
switch(lean_obj_tag(v_a_1350_))
{
case 0:
{
lean_object* v_e_1474_; lean_object* v___x_1476_; 
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_e_1342_);
lean_dec_ref(v_pre_1341_);
v_e_1474_ = lean_ctor_get(v_a_1350_, 0);
lean_inc_ref(v_e_1474_);
lean_dec_ref_known(v_a_1350_, 1);
if (v_isShared_1353_ == 0)
{
lean_ctor_set(v___x_1352_, 0, v_e_1474_);
v___x_1476_ = v___x_1352_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v_e_1474_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
case 1:
{
lean_object* v_e_1478_; lean_object* v___x_1479_; 
lean_del_object(v___x_1352_);
lean_dec_ref(v_e_1342_);
v_e_1478_ = lean_ctor_get(v_a_1350_, 0);
lean_inc_ref(v_e_1478_);
lean_dec_ref_known(v_a_1350_, 1);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1479_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_e_1478_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1479_) == 0)
{
lean_object* v_a_1480_; lean_object* v___x_1481_; 
v_a_1480_ = lean_ctor_get(v___x_1479_, 0);
lean_inc(v_a_1480_);
lean_dec_ref_known(v___x_1479_, 1);
v___x_1481_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v_a_1480_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1481_;
}
else
{
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1479_;
}
}
default: 
{
lean_object* v_e_x3f_1482_; 
lean_del_object(v___x_1352_);
v_e_x3f_1482_ = lean_ctor_get(v_a_1350_, 0);
lean_inc(v_e_x3f_1482_);
lean_dec_ref_known(v_a_1350_, 1);
if (lean_obj_tag(v_e_x3f_1482_) == 0)
{
v___y_1375_ = v_e_1342_;
goto v___jp_1374_;
}
else
{
lean_object* v_val_1483_; 
lean_dec_ref(v_e_1342_);
v_val_1483_ = lean_ctor_get(v_e_x3f_1482_, 0);
lean_inc(v_val_1483_);
lean_dec_ref_known(v_e_x3f_1482_, 1);
v___y_1375_ = v_val_1483_;
goto v___jp_1374_;
}
}
}
v___jp_1354_:
{
lean_object* v___x_1358_; 
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1358_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_f_1356_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1358_) == 0)
{
lean_object* v_a_1359_; size_t v_sz_1360_; size_t v___x_1361_; lean_object* v___x_1362_; 
v_a_1359_ = lean_ctor_get(v___x_1358_, 0);
lean_inc(v_a_1359_);
lean_dec_ref_known(v___x_1358_, 1);
v_sz_1360_ = lean_array_size(v_args_1357_);
v___x_1361_ = ((size_t)0ULL);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1362_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(v_pre_1341_, v_post_1343_, v_sz_1360_, v___x_1361_, v_args_1357_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1362_) == 0)
{
lean_object* v_a_1363_; lean_object* v___x_1364_; lean_object* v___x_1365_; 
v_a_1363_ = lean_ctor_get(v___x_1362_, 0);
lean_inc(v_a_1363_);
lean_dec_ref_known(v___x_1362_, 1);
v___x_1364_ = l_Lean_Expr_updateAppN(v___y_1355_, v_a_1359_, v_a_1363_);
lean_dec(v_a_1363_);
lean_dec_ref(v___y_1355_);
v___x_1365_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1364_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1365_;
}
else
{
lean_object* v_a_1366_; lean_object* v___x_1368_; uint8_t v_isShared_1369_; uint8_t v_isSharedCheck_1373_; 
lean_dec(v_a_1359_);
lean_dec_ref(v___y_1355_);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
v_a_1366_ = lean_ctor_get(v___x_1362_, 0);
v_isSharedCheck_1373_ = !lean_is_exclusive(v___x_1362_);
if (v_isSharedCheck_1373_ == 0)
{
v___x_1368_ = v___x_1362_;
v_isShared_1369_ = v_isSharedCheck_1373_;
goto v_resetjp_1367_;
}
else
{
lean_inc(v_a_1366_);
lean_dec(v___x_1362_);
v___x_1368_ = lean_box(0);
v_isShared_1369_ = v_isSharedCheck_1373_;
goto v_resetjp_1367_;
}
v_resetjp_1367_:
{
lean_object* v___x_1371_; 
if (v_isShared_1369_ == 0)
{
v___x_1371_ = v___x_1368_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_a_1366_);
v___x_1371_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
return v___x_1371_;
}
}
}
}
else
{
lean_dec_ref(v_args_1357_);
lean_dec_ref(v___y_1355_);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1358_;
}
}
v___jp_1374_:
{
switch(lean_obj_tag(v___y_1375_))
{
case 7:
{
lean_object* v_binderName_1376_; lean_object* v_binderType_1377_; lean_object* v_body_1378_; uint8_t v_binderInfo_1379_; lean_object* v___x_1380_; 
v_binderName_1376_ = lean_ctor_get(v___y_1375_, 0);
v_binderType_1377_ = lean_ctor_get(v___y_1375_, 1);
v_body_1378_ = lean_ctor_get(v___y_1375_, 2);
v_binderInfo_1379_ = lean_ctor_get_uint8(v___y_1375_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1377_);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1380_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_binderType_1377_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1380_) == 0)
{
lean_object* v_a_1381_; lean_object* v___x_1382_; 
v_a_1381_ = lean_ctor_get(v___x_1380_, 0);
lean_inc(v_a_1381_);
lean_dec_ref_known(v___x_1380_, 1);
lean_inc_ref(v_body_1378_);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1382_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_body_1378_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1382_) == 0)
{
lean_object* v_a_1383_; size_t v___x_1384_; size_t v___x_1385_; uint8_t v___x_1386_; 
v_a_1383_ = lean_ctor_get(v___x_1382_, 0);
lean_inc(v_a_1383_);
lean_dec_ref_known(v___x_1382_, 1);
v___x_1384_ = lean_ptr_addr(v_binderType_1377_);
v___x_1385_ = lean_ptr_addr(v_a_1381_);
v___x_1386_ = lean_usize_dec_eq(v___x_1384_, v___x_1385_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; lean_object* v___x_1388_; 
lean_inc(v_binderName_1376_);
lean_dec_ref_known(v___y_1375_, 3);
v___x_1387_ = l_Lean_Expr_forallE___override(v_binderName_1376_, v_a_1381_, v_a_1383_, v_binderInfo_1379_);
v___x_1388_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1387_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1388_;
}
else
{
size_t v___x_1389_; size_t v___x_1390_; uint8_t v___x_1391_; 
v___x_1389_ = lean_ptr_addr(v_body_1378_);
v___x_1390_ = lean_ptr_addr(v_a_1383_);
v___x_1391_ = lean_usize_dec_eq(v___x_1389_, v___x_1390_);
if (v___x_1391_ == 0)
{
lean_object* v___x_1392_; lean_object* v___x_1393_; 
lean_inc(v_binderName_1376_);
lean_dec_ref_known(v___y_1375_, 3);
v___x_1392_ = l_Lean_Expr_forallE___override(v_binderName_1376_, v_a_1381_, v_a_1383_, v_binderInfo_1379_);
v___x_1393_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1392_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1393_;
}
else
{
uint8_t v___x_1394_; 
v___x_1394_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1379_, v_binderInfo_1379_);
if (v___x_1394_ == 0)
{
lean_object* v___x_1395_; lean_object* v___x_1396_; 
lean_inc(v_binderName_1376_);
lean_dec_ref_known(v___y_1375_, 3);
v___x_1395_ = l_Lean_Expr_forallE___override(v_binderName_1376_, v_a_1381_, v_a_1383_, v_binderInfo_1379_);
v___x_1396_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1395_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1396_;
}
else
{
lean_object* v___x_1397_; 
lean_dec(v_a_1383_);
lean_dec(v_a_1381_);
v___x_1397_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___y_1375_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1397_;
}
}
}
}
else
{
lean_dec(v_a_1381_);
lean_dec_ref_known(v___y_1375_, 3);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1382_;
}
}
else
{
lean_dec_ref_known(v___y_1375_, 3);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1380_;
}
}
case 6:
{
lean_object* v_binderName_1398_; lean_object* v_binderType_1399_; lean_object* v_body_1400_; uint8_t v_binderInfo_1401_; lean_object* v___x_1402_; 
v_binderName_1398_ = lean_ctor_get(v___y_1375_, 0);
v_binderType_1399_ = lean_ctor_get(v___y_1375_, 1);
v_body_1400_ = lean_ctor_get(v___y_1375_, 2);
v_binderInfo_1401_ = lean_ctor_get_uint8(v___y_1375_, sizeof(void*)*3 + 8);
lean_inc_ref(v_binderType_1399_);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1402_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_binderType_1399_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1402_) == 0)
{
lean_object* v_a_1403_; lean_object* v___x_1404_; 
v_a_1403_ = lean_ctor_get(v___x_1402_, 0);
lean_inc(v_a_1403_);
lean_dec_ref_known(v___x_1402_, 1);
lean_inc_ref(v_body_1400_);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1404_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_body_1400_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1404_) == 0)
{
lean_object* v_a_1405_; size_t v___x_1406_; size_t v___x_1407_; uint8_t v___x_1408_; 
v_a_1405_ = lean_ctor_get(v___x_1404_, 0);
lean_inc(v_a_1405_);
lean_dec_ref_known(v___x_1404_, 1);
v___x_1406_ = lean_ptr_addr(v_binderType_1399_);
v___x_1407_ = lean_ptr_addr(v_a_1403_);
v___x_1408_ = lean_usize_dec_eq(v___x_1406_, v___x_1407_);
if (v___x_1408_ == 0)
{
lean_object* v___x_1409_; lean_object* v___x_1410_; 
lean_inc(v_binderName_1398_);
lean_dec_ref_known(v___y_1375_, 3);
v___x_1409_ = l_Lean_Expr_lam___override(v_binderName_1398_, v_a_1403_, v_a_1405_, v_binderInfo_1401_);
v___x_1410_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1409_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1410_;
}
else
{
size_t v___x_1411_; size_t v___x_1412_; uint8_t v___x_1413_; 
v___x_1411_ = lean_ptr_addr(v_body_1400_);
v___x_1412_ = lean_ptr_addr(v_a_1405_);
v___x_1413_ = lean_usize_dec_eq(v___x_1411_, v___x_1412_);
if (v___x_1413_ == 0)
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
lean_inc(v_binderName_1398_);
lean_dec_ref_known(v___y_1375_, 3);
v___x_1414_ = l_Lean_Expr_lam___override(v_binderName_1398_, v_a_1403_, v_a_1405_, v_binderInfo_1401_);
v___x_1415_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1414_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1415_;
}
else
{
uint8_t v___x_1416_; 
v___x_1416_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_1401_, v_binderInfo_1401_);
if (v___x_1416_ == 0)
{
lean_object* v___x_1417_; lean_object* v___x_1418_; 
lean_inc(v_binderName_1398_);
lean_dec_ref_known(v___y_1375_, 3);
v___x_1417_ = l_Lean_Expr_lam___override(v_binderName_1398_, v_a_1403_, v_a_1405_, v_binderInfo_1401_);
v___x_1418_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1417_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1418_;
}
else
{
lean_object* v___x_1419_; 
lean_dec(v_a_1405_);
lean_dec(v_a_1403_);
v___x_1419_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___y_1375_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1419_;
}
}
}
}
else
{
lean_dec(v_a_1403_);
lean_dec_ref_known(v___y_1375_, 3);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1404_;
}
}
else
{
lean_dec_ref_known(v___y_1375_, 3);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1402_;
}
}
case 8:
{
lean_object* v_declName_1420_; lean_object* v_type_1421_; lean_object* v_value_1422_; lean_object* v_body_1423_; uint8_t v_nondep_1424_; lean_object* v___x_1425_; 
v_declName_1420_ = lean_ctor_get(v___y_1375_, 0);
v_type_1421_ = lean_ctor_get(v___y_1375_, 1);
v_value_1422_ = lean_ctor_get(v___y_1375_, 2);
v_body_1423_ = lean_ctor_get(v___y_1375_, 3);
v_nondep_1424_ = lean_ctor_get_uint8(v___y_1375_, sizeof(void*)*4 + 8);
lean_inc_ref(v_type_1421_);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1425_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_type_1421_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1425_) == 0)
{
lean_object* v_a_1426_; lean_object* v___x_1427_; 
v_a_1426_ = lean_ctor_get(v___x_1425_, 0);
lean_inc(v_a_1426_);
lean_dec_ref_known(v___x_1425_, 1);
lean_inc_ref(v_value_1422_);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1427_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_value_1422_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1427_) == 0)
{
lean_object* v_a_1428_; lean_object* v___x_1429_; 
v_a_1428_ = lean_ctor_get(v___x_1427_, 0);
lean_inc(v_a_1428_);
lean_dec_ref_known(v___x_1427_, 1);
lean_inc_ref(v_body_1423_);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1429_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_body_1423_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1429_) == 0)
{
lean_object* v_a_1430_; size_t v___x_1431_; size_t v___x_1432_; uint8_t v___x_1433_; 
v_a_1430_ = lean_ctor_get(v___x_1429_, 0);
lean_inc(v_a_1430_);
lean_dec_ref_known(v___x_1429_, 1);
v___x_1431_ = lean_ptr_addr(v_type_1421_);
v___x_1432_ = lean_ptr_addr(v_a_1426_);
v___x_1433_ = lean_usize_dec_eq(v___x_1431_, v___x_1432_);
if (v___x_1433_ == 0)
{
lean_object* v___x_1434_; lean_object* v___x_1435_; 
lean_inc(v_declName_1420_);
lean_dec_ref_known(v___y_1375_, 4);
v___x_1434_ = l_Lean_Expr_letE___override(v_declName_1420_, v_a_1426_, v_a_1428_, v_a_1430_, v_nondep_1424_);
v___x_1435_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1434_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1435_;
}
else
{
size_t v___x_1436_; size_t v___x_1437_; uint8_t v___x_1438_; 
v___x_1436_ = lean_ptr_addr(v_value_1422_);
v___x_1437_ = lean_ptr_addr(v_a_1428_);
v___x_1438_ = lean_usize_dec_eq(v___x_1436_, v___x_1437_);
if (v___x_1438_ == 0)
{
lean_object* v___x_1439_; lean_object* v___x_1440_; 
lean_inc(v_declName_1420_);
lean_dec_ref_known(v___y_1375_, 4);
v___x_1439_ = l_Lean_Expr_letE___override(v_declName_1420_, v_a_1426_, v_a_1428_, v_a_1430_, v_nondep_1424_);
v___x_1440_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1439_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1440_;
}
else
{
size_t v___x_1441_; size_t v___x_1442_; uint8_t v___x_1443_; 
v___x_1441_ = lean_ptr_addr(v_body_1423_);
v___x_1442_ = lean_ptr_addr(v_a_1430_);
v___x_1443_ = lean_usize_dec_eq(v___x_1441_, v___x_1442_);
if (v___x_1443_ == 0)
{
lean_object* v___x_1444_; lean_object* v___x_1445_; 
lean_inc(v_declName_1420_);
lean_dec_ref_known(v___y_1375_, 4);
v___x_1444_ = l_Lean_Expr_letE___override(v_declName_1420_, v_a_1426_, v_a_1428_, v_a_1430_, v_nondep_1424_);
v___x_1445_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1444_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1445_;
}
else
{
lean_object* v___x_1446_; 
lean_dec(v_a_1430_);
lean_dec(v_a_1428_);
lean_dec(v_a_1426_);
v___x_1446_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___y_1375_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1446_;
}
}
}
}
else
{
lean_dec(v_a_1428_);
lean_dec(v_a_1426_);
lean_dec_ref_known(v___y_1375_, 4);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1429_;
}
}
else
{
lean_dec(v_a_1426_);
lean_dec_ref_known(v___y_1375_, 4);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1427_;
}
}
else
{
lean_dec_ref_known(v___y_1375_, 4);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1425_;
}
}
case 5:
{
lean_object* v___x_1447_; uint8_t v___x_1448_; 
v___x_1447_ = l_Lean_Expr_getAppFn(v___y_1375_);
v___x_1448_ = l_Lean_Expr_isApp(v___y_1375_);
if (v___x_1448_ == 0)
{
lean_object* v___x_1449_; 
v___x_1449_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_1355_ = v___y_1375_;
v_f_1356_ = v___x_1447_;
v_args_1357_ = v___x_1449_;
goto v___jp_1354_;
}
else
{
lean_object* v___x_1450_; lean_object* v___x_1451_; 
v___x_1450_ = l_Lean_Expr_getAppNumArgs(v___y_1375_);
v___x_1451_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1450_, v___y_1375_);
lean_dec(v___x_1450_);
v___y_1355_ = v___y_1375_;
v_f_1356_ = v___x_1447_;
v_args_1357_ = v___x_1451_;
goto v___jp_1354_;
}
}
case 10:
{
lean_object* v_data_1452_; lean_object* v_expr_1453_; lean_object* v___x_1454_; 
v_data_1452_ = lean_ctor_get(v___y_1375_, 0);
v_expr_1453_ = lean_ctor_get(v___y_1375_, 1);
lean_inc_ref(v_expr_1453_);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1454_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_expr_1453_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1454_) == 0)
{
lean_object* v_a_1455_; size_t v___x_1456_; size_t v___x_1457_; uint8_t v___x_1458_; 
v_a_1455_ = lean_ctor_get(v___x_1454_, 0);
lean_inc(v_a_1455_);
lean_dec_ref_known(v___x_1454_, 1);
v___x_1456_ = lean_ptr_addr(v_expr_1453_);
v___x_1457_ = lean_ptr_addr(v_a_1455_);
v___x_1458_ = lean_usize_dec_eq(v___x_1456_, v___x_1457_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; lean_object* v___x_1460_; 
lean_inc(v_data_1452_);
lean_dec_ref_known(v___y_1375_, 2);
v___x_1459_ = l_Lean_Expr_mdata___override(v_data_1452_, v_a_1455_);
v___x_1460_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1459_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1460_;
}
else
{
lean_object* v___x_1461_; 
lean_dec(v_a_1455_);
v___x_1461_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___y_1375_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1461_;
}
}
else
{
lean_dec_ref_known(v___y_1375_, 2);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1454_;
}
}
case 11:
{
lean_object* v_typeName_1462_; lean_object* v_idx_1463_; lean_object* v_struct_1464_; lean_object* v___x_1465_; 
v_typeName_1462_ = lean_ctor_get(v___y_1375_, 0);
v_idx_1463_ = lean_ctor_get(v___y_1375_, 1);
v_struct_1464_ = lean_ctor_get(v___y_1375_, 2);
lean_inc_ref(v_struct_1464_);
lean_inc_ref(v_post_1343_);
lean_inc_ref(v_pre_1341_);
v___x_1465_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1341_, v_post_1343_, v_struct_1464_, v___y_1344_, v___y_1345_, v___y_1346_);
if (lean_obj_tag(v___x_1465_) == 0)
{
lean_object* v_a_1466_; size_t v___x_1467_; size_t v___x_1468_; uint8_t v___x_1469_; 
v_a_1466_ = lean_ctor_get(v___x_1465_, 0);
lean_inc(v_a_1466_);
lean_dec_ref_known(v___x_1465_, 1);
v___x_1467_ = lean_ptr_addr(v_struct_1464_);
v___x_1468_ = lean_ptr_addr(v_a_1466_);
v___x_1469_ = lean_usize_dec_eq(v___x_1467_, v___x_1468_);
if (v___x_1469_ == 0)
{
lean_object* v___x_1470_; lean_object* v___x_1471_; 
lean_inc(v_idx_1463_);
lean_inc(v_typeName_1462_);
lean_dec_ref_known(v___y_1375_, 3);
v___x_1470_ = l_Lean_Expr_proj___override(v_typeName_1462_, v_idx_1463_, v_a_1466_);
v___x_1471_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___x_1470_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1471_;
}
else
{
lean_object* v___x_1472_; 
lean_dec(v_a_1466_);
v___x_1472_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___y_1375_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1472_;
}
}
else
{
lean_dec_ref_known(v___y_1375_, 3);
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_pre_1341_);
return v___x_1465_;
}
}
default: 
{
lean_object* v___x_1473_; 
v___x_1473_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1341_, v_post_1343_, v___y_1375_, v___y_1344_, v___y_1345_, v___y_1346_);
return v___x_1473_;
}
}
}
}
}
else
{
lean_object* v_a_1485_; lean_object* v___x_1487_; uint8_t v_isShared_1488_; uint8_t v_isSharedCheck_1492_; 
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_e_1342_);
lean_dec_ref(v_pre_1341_);
v_a_1485_ = lean_ctor_get(v___x_1349_, 0);
v_isSharedCheck_1492_ = !lean_is_exclusive(v___x_1349_);
if (v_isSharedCheck_1492_ == 0)
{
v___x_1487_ = v___x_1349_;
v_isShared_1488_ = v_isSharedCheck_1492_;
goto v_resetjp_1486_;
}
else
{
lean_inc(v_a_1485_);
lean_dec(v___x_1349_);
v___x_1487_ = lean_box(0);
v_isShared_1488_ = v_isSharedCheck_1492_;
goto v_resetjp_1486_;
}
v_resetjp_1486_:
{
lean_object* v___x_1490_; 
if (v_isShared_1488_ == 0)
{
v___x_1490_ = v___x_1487_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v_a_1485_);
v___x_1490_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
return v___x_1490_;
}
}
}
}
else
{
lean_object* v_a_1493_; lean_object* v___x_1495_; uint8_t v_isShared_1496_; uint8_t v_isSharedCheck_1500_; 
lean_dec_ref(v_post_1343_);
lean_dec_ref(v_e_1342_);
lean_dec_ref(v_pre_1341_);
v_a_1493_ = lean_ctor_get(v___x_1348_, 0);
v_isSharedCheck_1500_ = !lean_is_exclusive(v___x_1348_);
if (v_isSharedCheck_1500_ == 0)
{
v___x_1495_ = v___x_1348_;
v_isShared_1496_ = v_isSharedCheck_1500_;
goto v_resetjp_1494_;
}
else
{
lean_inc(v_a_1493_);
lean_dec(v___x_1348_);
v___x_1495_ = lean_box(0);
v_isShared_1496_ = v_isSharedCheck_1500_;
goto v_resetjp_1494_;
}
v_resetjp_1494_:
{
lean_object* v___x_1498_; 
if (v_isShared_1496_ == 0)
{
v___x_1498_ = v___x_1495_;
goto v_reusejp_1497_;
}
else
{
lean_object* v_reuseFailAlloc_1499_; 
v_reuseFailAlloc_1499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1499_, 0, v_a_1493_);
v___x_1498_ = v_reuseFailAlloc_1499_;
goto v_reusejp_1497_;
}
v_reusejp_1497_:
{
return v___x_1498_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1___boxed(lean_object* v___x_1501_, lean_object* v_pre_1502_, lean_object* v_e_1503_, lean_object* v_post_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_){
_start:
{
lean_object* v_res_1509_; 
v_res_1509_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1(v___x_1501_, v_pre_1502_, v_e_1503_, v_post_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
lean_dec(v___y_1507_);
lean_dec_ref(v___y_1506_);
lean_dec(v___y_1505_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(lean_object* v_pre_1510_, lean_object* v_post_1511_, lean_object* v_e_1512_, lean_object* v_a_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
lean_object* v___x_1517_; lean_object* v___x_1518_; 
lean_inc(v_a_1513_);
v___x_1517_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1517_, 0, lean_box(0));
lean_closure_set(v___x_1517_, 1, lean_box(0));
lean_closure_set(v___x_1517_, 2, v_a_1513_);
v___x_1518_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(lean_box(0), v___x_1517_, v___y_1514_, v___y_1515_);
if (lean_obj_tag(v___x_1518_) == 0)
{
lean_object* v_a_1519_; lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1550_; 
v_a_1519_ = lean_ctor_get(v___x_1518_, 0);
v_isSharedCheck_1550_ = !lean_is_exclusive(v___x_1518_);
if (v_isSharedCheck_1550_ == 0)
{
v___x_1521_ = v___x_1518_;
v_isShared_1522_ = v_isSharedCheck_1550_;
goto v_resetjp_1520_;
}
else
{
lean_inc(v_a_1519_);
lean_dec(v___x_1518_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1550_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
lean_object* v___x_1523_; 
v___x_1523_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v_a_1519_, v_e_1512_);
lean_dec(v_a_1519_);
if (lean_obj_tag(v___x_1523_) == 0)
{
lean_object* v___x_1524_; lean_object* v___f_1525_; lean_object* v___x_1526_; 
lean_del_object(v___x_1521_);
v___x_1524_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0));
lean_inc_ref(v_e_1512_);
v___f_1525_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__1___boxed), 8, 4);
lean_closure_set(v___f_1525_, 0, v___x_1524_);
lean_closure_set(v___f_1525_, 1, v_pre_1510_);
lean_closure_set(v___f_1525_, 2, v_e_1512_);
lean_closure_set(v___f_1525_, 3, v_post_1511_);
v___x_1526_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(v___f_1525_, v_a_1513_, v___y_1514_, v___y_1515_);
if (lean_obj_tag(v___x_1526_) == 0)
{
lean_object* v_a_1527_; lean_object* v___f_1528_; lean_object* v___x_1529_; 
v_a_1527_ = lean_ctor_get(v___x_1526_, 0);
lean_inc_n(v_a_1527_, 2);
lean_dec_ref_known(v___x_1526_, 1);
lean_inc(v_a_1513_);
v___f_1528_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_1528_, 0, v_a_1513_);
lean_closure_set(v___f_1528_, 1, v_e_1512_);
lean_closure_set(v___f_1528_, 2, v_a_1527_);
v___x_1529_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__0(lean_box(0), v___f_1528_, v___y_1514_, v___y_1515_);
if (lean_obj_tag(v___x_1529_) == 0)
{
lean_object* v___x_1531_; uint8_t v_isShared_1532_; uint8_t v_isSharedCheck_1536_; 
v_isSharedCheck_1536_ = !lean_is_exclusive(v___x_1529_);
if (v_isSharedCheck_1536_ == 0)
{
lean_object* v_unused_1537_; 
v_unused_1537_ = lean_ctor_get(v___x_1529_, 0);
lean_dec(v_unused_1537_);
v___x_1531_ = v___x_1529_;
v_isShared_1532_ = v_isSharedCheck_1536_;
goto v_resetjp_1530_;
}
else
{
lean_dec(v___x_1529_);
v___x_1531_ = lean_box(0);
v_isShared_1532_ = v_isSharedCheck_1536_;
goto v_resetjp_1530_;
}
v_resetjp_1530_:
{
lean_object* v___x_1534_; 
if (v_isShared_1532_ == 0)
{
lean_ctor_set(v___x_1531_, 0, v_a_1527_);
v___x_1534_ = v___x_1531_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v_a_1527_);
v___x_1534_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
return v___x_1534_;
}
}
}
else
{
lean_object* v_a_1538_; lean_object* v___x_1540_; uint8_t v_isShared_1541_; uint8_t v_isSharedCheck_1545_; 
lean_dec(v_a_1527_);
v_a_1538_ = lean_ctor_get(v___x_1529_, 0);
v_isSharedCheck_1545_ = !lean_is_exclusive(v___x_1529_);
if (v_isSharedCheck_1545_ == 0)
{
v___x_1540_ = v___x_1529_;
v_isShared_1541_ = v_isSharedCheck_1545_;
goto v_resetjp_1539_;
}
else
{
lean_inc(v_a_1538_);
lean_dec(v___x_1529_);
v___x_1540_ = lean_box(0);
v_isShared_1541_ = v_isSharedCheck_1545_;
goto v_resetjp_1539_;
}
v_resetjp_1539_:
{
lean_object* v___x_1543_; 
if (v_isShared_1541_ == 0)
{
v___x_1543_ = v___x_1540_;
goto v_reusejp_1542_;
}
else
{
lean_object* v_reuseFailAlloc_1544_; 
v_reuseFailAlloc_1544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1544_, 0, v_a_1538_);
v___x_1543_ = v_reuseFailAlloc_1544_;
goto v_reusejp_1542_;
}
v_reusejp_1542_:
{
return v___x_1543_;
}
}
}
}
else
{
lean_dec_ref(v_e_1512_);
return v___x_1526_;
}
}
else
{
lean_object* v_val_1546_; lean_object* v___x_1548_; 
lean_dec_ref(v_e_1512_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_val_1546_ = lean_ctor_get(v___x_1523_, 0);
lean_inc(v_val_1546_);
lean_dec_ref_known(v___x_1523_, 1);
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 0, v_val_1546_);
v___x_1548_ = v___x_1521_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v_val_1546_);
v___x_1548_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
return v___x_1548_;
}
}
}
}
else
{
lean_object* v_a_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1558_; 
lean_dec_ref(v_e_1512_);
lean_dec_ref(v_post_1511_);
lean_dec_ref(v_pre_1510_);
v_a_1551_ = lean_ctor_get(v___x_1518_, 0);
v_isSharedCheck_1558_ = !lean_is_exclusive(v___x_1518_);
if (v_isSharedCheck_1558_ == 0)
{
v___x_1553_ = v___x_1518_;
v_isShared_1554_ = v_isSharedCheck_1558_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_a_1551_);
lean_dec(v___x_1518_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1558_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v___x_1556_; 
if (v_isShared_1554_ == 0)
{
v___x_1556_ = v___x_1553_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v_a_1551_);
v___x_1556_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
return v___x_1556_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(lean_object* v_pre_1559_, lean_object* v_post_1560_, lean_object* v_e_1561_, lean_object* v_a_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_){
_start:
{
lean_object* v___x_1566_; 
lean_inc_ref(v_post_1560_);
lean_inc(v___y_1564_);
lean_inc_ref(v___y_1563_);
lean_inc_ref(v_e_1561_);
v___x_1566_ = lean_apply_4(v_post_1560_, v_e_1561_, v___y_1563_, v___y_1564_, lean_box(0));
if (lean_obj_tag(v___x_1566_) == 0)
{
lean_object* v_a_1567_; lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1585_; 
v_a_1567_ = lean_ctor_get(v___x_1566_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___x_1566_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1569_ = v___x_1566_;
v_isShared_1570_ = v_isSharedCheck_1585_;
goto v_resetjp_1568_;
}
else
{
lean_inc(v_a_1567_);
lean_dec(v___x_1566_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1585_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
switch(lean_obj_tag(v_a_1567_))
{
case 0:
{
lean_object* v_e_1571_; lean_object* v___x_1573_; 
lean_dec_ref(v_e_1561_);
lean_dec_ref(v_post_1560_);
lean_dec_ref(v_pre_1559_);
v_e_1571_ = lean_ctor_get(v_a_1567_, 0);
lean_inc_ref(v_e_1571_);
lean_dec_ref_known(v_a_1567_, 1);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 0, v_e_1571_);
v___x_1573_ = v___x_1569_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v_e_1571_);
v___x_1573_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
return v___x_1573_;
}
}
case 1:
{
lean_object* v_e_1575_; lean_object* v___x_1576_; 
lean_del_object(v___x_1569_);
lean_dec_ref(v_e_1561_);
v_e_1575_ = lean_ctor_get(v_a_1567_, 0);
lean_inc_ref(v_e_1575_);
lean_dec_ref_known(v_a_1567_, 1);
v___x_1576_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1559_, v_post_1560_, v_e_1575_, v_a_1562_, v___y_1563_, v___y_1564_);
return v___x_1576_;
}
default: 
{
lean_object* v_e_x3f_1577_; 
lean_dec_ref(v_post_1560_);
lean_dec_ref(v_pre_1559_);
v_e_x3f_1577_ = lean_ctor_get(v_a_1567_, 0);
lean_inc(v_e_x3f_1577_);
lean_dec_ref_known(v_a_1567_, 1);
if (lean_obj_tag(v_e_x3f_1577_) == 0)
{
lean_object* v___x_1579_; 
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 0, v_e_1561_);
v___x_1579_ = v___x_1569_;
goto v_reusejp_1578_;
}
else
{
lean_object* v_reuseFailAlloc_1580_; 
v_reuseFailAlloc_1580_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1580_, 0, v_e_1561_);
v___x_1579_ = v_reuseFailAlloc_1580_;
goto v_reusejp_1578_;
}
v_reusejp_1578_:
{
return v___x_1579_;
}
}
else
{
lean_object* v_val_1581_; lean_object* v___x_1583_; 
lean_dec_ref(v_e_1561_);
v_val_1581_ = lean_ctor_get(v_e_x3f_1577_, 0);
lean_inc(v_val_1581_);
lean_dec_ref_known(v_e_x3f_1577_, 1);
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 0, v_val_1581_);
v___x_1583_ = v___x_1569_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_val_1581_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
return v___x_1583_;
}
}
}
}
}
}
else
{
lean_object* v_a_1586_; lean_object* v___x_1588_; uint8_t v_isShared_1589_; uint8_t v_isSharedCheck_1593_; 
lean_dec_ref(v_e_1561_);
lean_dec_ref(v_post_1560_);
lean_dec_ref(v_pre_1559_);
v_a_1586_ = lean_ctor_get(v___x_1566_, 0);
v_isSharedCheck_1593_ = !lean_is_exclusive(v___x_1566_);
if (v_isSharedCheck_1593_ == 0)
{
v___x_1588_ = v___x_1566_;
v_isShared_1589_ = v_isSharedCheck_1593_;
goto v_resetjp_1587_;
}
else
{
lean_inc(v_a_1586_);
lean_dec(v___x_1566_);
v___x_1588_ = lean_box(0);
v_isShared_1589_ = v_isSharedCheck_1593_;
goto v_resetjp_1587_;
}
v_resetjp_1587_:
{
lean_object* v___x_1591_; 
if (v_isShared_1589_ == 0)
{
v___x_1591_ = v___x_1588_;
goto v_reusejp_1590_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v_a_1586_);
v___x_1591_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1590_;
}
v_reusejp_1590_:
{
return v___x_1591_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2___boxed(lean_object* v_pre_1594_, lean_object* v_post_1595_, lean_object* v_e_1596_, lean_object* v_a_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_){
_start:
{
lean_object* v_res_1601_; 
v_res_1601_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__2(v_pre_1594_, v_post_1595_, v_e_1596_, v_a_1597_, v___y_1598_, v___y_1599_);
lean_dec(v___y_1599_);
lean_dec_ref(v___y_1598_);
lean_dec(v_a_1597_);
return v_res_1601_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3___boxed(lean_object* v_pre_1602_, lean_object* v_post_1603_, lean_object* v_sz_1604_, lean_object* v_i_1605_, lean_object* v_bs_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_){
_start:
{
size_t v_sz_boxed_1611_; size_t v_i_boxed_1612_; lean_object* v_res_1613_; 
v_sz_boxed_1611_ = lean_unbox_usize(v_sz_1604_);
lean_dec(v_sz_1604_);
v_i_boxed_1612_ = lean_unbox_usize(v_i_1605_);
lean_dec(v_i_1605_);
v_res_1613_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__3(v_pre_1602_, v_post_1603_, v_sz_boxed_1611_, v_i_boxed_1612_, v_bs_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
return v_res_1613_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___boxed(lean_object* v_pre_1614_, lean_object* v_post_1615_, lean_object* v_e_1616_, lean_object* v_a_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_){
_start:
{
lean_object* v_res_1621_; 
v_res_1621_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1614_, v_post_1615_, v_e_1616_, v_a_1617_, v___y_1618_, v___y_1619_);
lean_dec(v___y_1619_);
lean_dec_ref(v___y_1618_);
lean_dec(v_a_1617_);
return v_res_1621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_object* v_00_u03b1_1622_, lean_object* v_x_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_){
_start:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1627_ = lean_apply_1(v_x_1623_, lean_box(0));
v___x_1628_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1628_, 0, v___x_1627_);
return v___x_1628_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0___boxed(lean_object* v_00_u03b1_1629_, lean_object* v_x_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_){
_start:
{
lean_object* v_res_1634_; 
v_res_1634_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(v_00_u03b1_1629_, v_x_1630_, v___y_1631_, v___y_1632_);
lean_dec(v___y_1632_);
lean_dec_ref(v___y_1631_);
return v_res_1634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(lean_object* v_input_1635_, lean_object* v_pre_1636_, lean_object* v_post_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v_a_1643_; lean_object* v___x_1644_; 
v___x_1641_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__2, &l_Lean_Core_transform___redArg___closed__2_once, _init_l_Lean_Core_transform___redArg___closed__2);
v___x_1642_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_box(0), v___x_1641_, v___y_1638_, v___y_1639_);
v_a_1643_ = lean_ctor_get(v___x_1642_, 0);
lean_inc(v_a_1643_);
lean_dec_ref(v___x_1642_);
v___x_1644_ = l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0(v_pre_1636_, v_post_1637_, v_input_1635_, v_a_1643_, v___y_1638_, v___y_1639_);
if (lean_obj_tag(v___x_1644_) == 0)
{
lean_object* v_a_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1654_; 
v_a_1645_ = lean_ctor_get(v___x_1644_, 0);
lean_inc(v_a_1645_);
lean_dec_ref_known(v___x_1644_, 1);
v___x_1646_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_1646_, 0, lean_box(0));
lean_closure_set(v___x_1646_, 1, lean_box(0));
lean_closure_set(v___x_1646_, 2, v_a_1643_);
v___x_1647_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___lam__0(lean_box(0), v___x_1646_, v___y_1638_, v___y_1639_);
v_isSharedCheck_1654_ = !lean_is_exclusive(v___x_1647_);
if (v_isSharedCheck_1654_ == 0)
{
lean_object* v_unused_1655_; 
v_unused_1655_ = lean_ctor_get(v___x_1647_, 0);
lean_dec(v_unused_1655_);
v___x_1649_ = v___x_1647_;
v_isShared_1650_ = v_isSharedCheck_1654_;
goto v_resetjp_1648_;
}
else
{
lean_dec(v___x_1647_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1654_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v___x_1652_; 
if (v_isShared_1650_ == 0)
{
lean_ctor_set(v___x_1649_, 0, v_a_1645_);
v___x_1652_ = v___x_1649_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v_a_1645_);
v___x_1652_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
return v___x_1652_;
}
}
}
else
{
lean_dec(v_a_1643_);
return v___x_1644_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0___boxed(lean_object* v_input_1656_, lean_object* v_pre_1657_, lean_object* v_post_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_){
_start:
{
lean_object* v_res_1662_; 
v_res_1662_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_input_1656_, v_pre_1657_, v_post_1658_, v___y_1659_, v___y_1660_);
lean_dec(v___y_1660_);
lean_dec_ref(v___y_1659_);
return v_res_1662_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce(lean_object* v_e_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_){
_start:
{
lean_object* v___f_1669_; lean_object* v___f_1670_; lean_object* v___x_1671_; 
v___f_1669_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__0));
v___f_1670_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__1));
v___x_1671_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_1665_, v___f_1669_, v___f_1670_, v_a_1666_, v_a_1667_);
return v___x_1671_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_betaReduce___boxed(lean_object* v_e_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_){
_start:
{
lean_object* v_res_1676_; 
v_res_1676_ = l_Lean_Core_betaReduce(v_e_1672_, v_a_1673_, v_a_1674_);
lean_dec(v_a_1674_);
lean_dec_ref(v_a_1673_);
return v_res_1676_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1677_, lean_object* v_m_1678_, lean_object* v_a_1679_){
_start:
{
lean_object* v___x_1680_; 
v___x_1680_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v_m_1678_, v_a_1679_);
return v___x_1680_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1681_, lean_object* v_m_1682_, lean_object* v_a_1683_){
_start:
{
lean_object* v_res_1684_; 
v_res_1684_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1(v_00_u03b2_1681_, v_m_1682_, v_a_1683_);
lean_dec_ref(v_a_1683_);
lean_dec_ref(v_m_1682_);
return v_res_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6(lean_object* v_00_u03b1_1685_, lean_object* v_ref_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_){
_start:
{
lean_object* v___x_1690_; 
v___x_1690_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg(v_ref_1686_);
return v___x_1690_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1691_, lean_object* v_ref_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_){
_start:
{
lean_object* v_res_1696_; 
v_res_1696_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6(v_00_u03b1_1691_, v_ref_1692_, v___y_1693_, v___y_1694_);
lean_dec(v___y_1694_);
lean_dec_ref(v___y_1693_);
return v_res_1696_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7(lean_object* v_00_u03b1_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_){
_start:
{
lean_object* v___x_1701_; 
v___x_1701_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___redArg();
return v___x_1701_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7___boxed(lean_object* v_00_u03b1_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_){
_start:
{
lean_object* v_res_1706_; 
v_res_1706_ = l_Lean_throwInterruptException___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__7(v_00_u03b1_1702_, v___y_1703_, v___y_1704_);
lean_dec(v___y_1704_);
lean_dec_ref(v___y_1703_);
return v_res_1706_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4(lean_object* v_00_u03b1_1707_, lean_object* v_x_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_){
_start:
{
lean_object* v___x_1713_; 
v___x_1713_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___redArg(v_x_1708_, v___y_1709_, v___y_1710_, v___y_1711_);
return v___x_1713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4___boxed(lean_object* v_00_u03b1_1714_, lean_object* v_x_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_){
_start:
{
lean_object* v_res_1720_; 
v_res_1720_ = l_Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4(v_00_u03b1_1714_, v_x_1715_, v___y_1716_, v___y_1717_, v___y_1718_);
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1717_);
lean_dec(v___y_1716_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5(lean_object* v_00_u03b2_1721_, lean_object* v_m_1722_, lean_object* v_a_1723_, lean_object* v_b_1724_){
_start:
{
lean_object* v___x_1725_; 
v___x_1725_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5___redArg(v_m_1722_, v_a_1723_, v_b_1724_);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1726_, lean_object* v_a_1727_, lean_object* v_x_1728_){
_start:
{
lean_object* v___x_1729_; 
v___x_1729_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___redArg(v_a_1727_, v_x_1728_);
return v___x_1729_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1730_, lean_object* v_a_1731_, lean_object* v_x_1732_){
_start:
{
lean_object* v_res_1733_; 
v_res_1733_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_1730_, v_a_1731_, v_x_1732_);
lean_dec(v_x_1732_);
lean_dec_ref(v_a_1731_);
return v_res_1733_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9(lean_object* v_00_u03b2_1734_, lean_object* v_a_1735_, lean_object* v_x_1736_){
_start:
{
uint8_t v___x_1737_; 
v___x_1737_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___redArg(v_a_1735_, v_x_1736_);
return v___x_1737_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1738_, lean_object* v_a_1739_, lean_object* v_x_1740_){
_start:
{
uint8_t v_res_1741_; lean_object* v_r_1742_; 
v_res_1741_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__9(v_00_u03b2_1738_, v_a_1739_, v_x_1740_);
lean_dec(v_x_1740_);
lean_dec_ref(v_a_1739_);
v_r_1742_ = lean_box(v_res_1741_);
return v_r_1742_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10(lean_object* v_00_u03b2_1743_, lean_object* v_data_1744_){
_start:
{
lean_object* v___x_1745_; 
v___x_1745_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10___redArg(v_data_1744_);
return v___x_1745_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11(lean_object* v_00_u03b2_1746_, lean_object* v_a_1747_, lean_object* v_b_1748_, lean_object* v_x_1749_){
_start:
{
lean_object* v___x_1750_; 
v___x_1750_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__11___redArg(v_a_1747_, v_b_1748_, v_x_1749_);
return v___x_1750_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11(lean_object* v_00_u03b2_1751_, lean_object* v_i_1752_, lean_object* v_source_1753_, lean_object* v_target_1754_){
_start:
{
lean_object* v___x_1755_; 
v___x_1755_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11___redArg(v_i_1752_, v_source_1753_, v_target_1754_);
return v___x_1755_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12(lean_object* v_00_u03b2_1756_, lean_object* v_x_1757_, lean_object* v_x_1758_){
_start:
{
lean_object* v___x_1759_; 
v___x_1759_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__5_spec__10_spec__11_spec__12___redArg(v_x_1757_, v_x_1758_);
return v___x_1759_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__0(lean_object* v_toApplicative_1760_, lean_object* v_a_1761_){
_start:
{
lean_object* v_toPure_1762_; lean_object* v___x_1763_; 
v_toPure_1762_ = lean_ctor_get(v_toApplicative_1760_, 1);
lean_inc(v_toPure_1762_);
lean_dec_ref(v_toApplicative_1760_);
v___x_1763_ = lean_apply_2(v_toPure_1762_, lean_box(0), v_a_1761_);
return v___x_1763_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12(lean_object* v___x_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_){
_start:
{
lean_object* v___x_1770_; 
v___x_1770_ = l_Lean_Core_checkSystem(v___x_1764_, v___y_1767_, v___y_1768_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12___boxed(lean_object* v___x_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_){
_start:
{
lean_object* v_res_1777_; 
v_res_1777_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__12(v___x_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_);
lean_dec(v___y_1775_);
lean_dec_ref(v___y_1774_);
lean_dec(v___y_1773_);
lean_dec_ref(v___y_1772_);
return v_res_1777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13(lean_object* v_inst_1780_, lean_object* v_x_1781_, lean_object* v___x_1782_, lean_object* v___x_1783_, lean_object* v_inst_1784_, lean_object* v___f_1785_, lean_object* v___x_1786_, lean_object* v___x_1787_, lean_object* v_a_1788_, lean_object* v_toBind_1789_, lean_object* v___f_1790_, lean_object* v_toApplicative_1791_, lean_object* v_a_1792_){
_start:
{
if (lean_obj_tag(v_a_1792_) == 0)
{
lean_object* v___f_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_3350__overap_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; 
lean_dec_ref(v_toApplicative_1791_);
v___f_1793_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___closed__0));
v___x_1794_ = lean_apply_2(v_inst_1780_, lean_box(0), v___f_1793_);
lean_inc_ref(v___x_1783_);
lean_inc_ref(v___x_1782_);
v___x_1795_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonadLift___aux__1___boxed), 10, 9);
lean_closure_set(v___x_1795_, 0, lean_box(0));
lean_closure_set(v___x_1795_, 1, lean_box(0));
lean_closure_set(v___x_1795_, 2, lean_box(0));
lean_closure_set(v___x_1795_, 3, lean_box(0));
lean_closure_set(v___x_1795_, 4, v_x_1781_);
lean_closure_set(v___x_1795_, 5, v___x_1782_);
lean_closure_set(v___x_1795_, 6, v___x_1783_);
lean_closure_set(v___x_1795_, 7, lean_box(0));
lean_closure_set(v___x_1795_, 8, v___x_1794_);
v___x_1796_ = lean_alloc_closure((void*)(l_Lean_MonadCacheT_instMonad___aux__13___boxed), 13, 12);
lean_closure_set(v___x_1796_, 0, lean_box(0));
lean_closure_set(v___x_1796_, 1, lean_box(0));
lean_closure_set(v___x_1796_, 2, lean_box(0));
lean_closure_set(v___x_1796_, 3, lean_box(0));
lean_closure_set(v___x_1796_, 4, v_x_1781_);
lean_closure_set(v___x_1796_, 5, v___x_1782_);
lean_closure_set(v___x_1796_, 6, v___x_1783_);
lean_closure_set(v___x_1796_, 7, v_inst_1784_);
lean_closure_set(v___x_1796_, 8, lean_box(0));
lean_closure_set(v___x_1796_, 9, lean_box(0));
lean_closure_set(v___x_1796_, 10, v___x_1795_);
lean_closure_set(v___x_1796_, 11, v___f_1785_);
v___x_3350__overap_1797_ = l_Lean_Meta_withIncRecDepth___redArg(v___x_1786_, v___x_1787_, v___x_1796_);
lean_inc(v_a_1788_);
v___x_1798_ = lean_apply_1(v___x_3350__overap_1797_, v_a_1788_);
v___x_1799_ = lean_apply_4(v_toBind_1789_, lean_box(0), lean_box(0), v___x_1798_, v___f_1790_);
return v___x_1799_;
}
else
{
lean_object* v_val_1800_; lean_object* v_toPure_1801_; lean_object* v___x_1802_; 
lean_dec(v___f_1790_);
lean_dec(v_toBind_1789_);
lean_dec_ref(v___x_1787_);
lean_dec_ref(v___x_1786_);
lean_dec(v___f_1785_);
lean_dec_ref(v_inst_1784_);
lean_dec_ref(v___x_1783_);
lean_dec_ref(v___x_1782_);
lean_dec(v_inst_1780_);
v_val_1800_ = lean_ctor_get(v_a_1792_, 0);
lean_inc(v_val_1800_);
lean_dec_ref_known(v_a_1792_, 1);
v_toPure_1801_ = lean_ctor_get(v_toApplicative_1791_, 1);
lean_inc(v_toPure_1801_);
lean_dec_ref(v_toApplicative_1791_);
v___x_1802_ = lean_apply_2(v_toPure_1801_, lean_box(0), v_val_1800_);
return v___x_1802_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___boxed(lean_object* v_inst_1803_, lean_object* v_x_1804_, lean_object* v___x_1805_, lean_object* v___x_1806_, lean_object* v_inst_1807_, lean_object* v___f_1808_, lean_object* v___x_1809_, lean_object* v___x_1810_, lean_object* v_a_1811_, lean_object* v_toBind_1812_, lean_object* v___f_1813_, lean_object* v_toApplicative_1814_, lean_object* v_a_1815_){
_start:
{
lean_object* v_res_1816_; 
v_res_1816_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13(v_inst_1803_, v_x_1804_, v___x_1805_, v___x_1806_, v_inst_1807_, v___f_1808_, v___x_1809_, v___x_1810_, v_a_1811_, v_toBind_1812_, v___f_1813_, v_toApplicative_1814_, v_a_1815_);
lean_dec(v_a_1811_);
return v_res_1816_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1(lean_object* v___x_1817_, lean_object* v___x_1818_, lean_object* v_declName_1819_, lean_object* v_a_1820_, lean_object* v___f_1821_, uint8_t v_nondep_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_){
_start:
{
uint8_t v___x_1825_; lean_object* v___x_3369__overap_1826_; lean_object* v___x_1827_; 
v___x_1825_ = 0;
v___x_3369__overap_1826_ = l_Lean_Meta_withLetDecl___redArg(v___x_1817_, v___x_1818_, v_declName_1819_, v_a_1820_, v_a_1824_, v___f_1821_, v_nondep_1822_, v___x_1825_);
lean_inc(v_a_1823_);
v___x_1827_ = lean_apply_1(v___x_3369__overap_1826_, v_a_1823_);
return v___x_1827_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1___boxed(lean_object* v___x_1828_, lean_object* v___x_1829_, lean_object* v_declName_1830_, lean_object* v_a_1831_, lean_object* v___f_1832_, lean_object* v_nondep_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_){
_start:
{
uint8_t v_nondep_3548__boxed_1836_; lean_object* v_res_1837_; 
v_nondep_3548__boxed_1836_ = lean_unbox(v_nondep_1833_);
v_res_1837_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1(v___x_1828_, v___x_1829_, v_declName_1830_, v_a_1831_, v___f_1832_, v_nondep_3548__boxed_1836_, v_a_1834_, v_a_1835_);
lean_dec(v_a_1834_);
return v_res_1837_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4(lean_object* v_fvars_1838_, uint8_t v_usedLetOnly_1839_, lean_object* v_inst_1840_, lean_object* v_toBind_1841_, lean_object* v___f_1842_, lean_object* v_a_1843_){
_start:
{
uint8_t v___x_1844_; uint8_t v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; 
v___x_1844_ = 0;
v___x_1845_ = 1;
v___x_1846_ = lean_box(v_usedLetOnly_1839_);
v___x_1847_ = lean_box(v___x_1844_);
v___x_1848_ = lean_box(v___x_1845_);
v___x_1849_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLetFVars___boxed), 10, 5);
lean_closure_set(v___x_1849_, 0, v_fvars_1838_);
lean_closure_set(v___x_1849_, 1, v_a_1843_);
lean_closure_set(v___x_1849_, 2, v___x_1846_);
lean_closure_set(v___x_1849_, 3, v___x_1847_);
lean_closure_set(v___x_1849_, 4, v___x_1848_);
v___x_1850_ = lean_apply_2(v_inst_1840_, lean_box(0), v___x_1849_);
v___x_1851_ = lean_apply_4(v_toBind_1841_, lean_box(0), lean_box(0), v___x_1850_, v___f_1842_);
return v___x_1851_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4___boxed(lean_object* v_fvars_1852_, lean_object* v_usedLetOnly_1853_, lean_object* v_inst_1854_, lean_object* v_toBind_1855_, lean_object* v___f_1856_, lean_object* v_a_1857_){
_start:
{
uint8_t v_usedLetOnly_boxed_1858_; lean_object* v_res_1859_; 
v_usedLetOnly_boxed_1858_ = lean_unbox(v_usedLetOnly_1853_);
v_res_1859_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4(v_fvars_1852_, v_usedLetOnly_boxed_1858_, v_inst_1854_, v_toBind_1855_, v___f_1856_, v_a_1857_);
return v_res_1859_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7(lean_object* v___f_1860_, lean_object* v___y_1861_, lean_object* v_a_1862_){
_start:
{
lean_object* v___x_1863_; 
lean_inc(v___y_1861_);
v___x_1863_ = lean_apply_2(v___f_1860_, v_a_1862_, v___y_1861_);
return v___x_1863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7___boxed(lean_object* v___f_1864_, lean_object* v___y_1865_, lean_object* v_a_1866_){
_start:
{
lean_object* v_res_1867_; 
v_res_1867_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7(v___f_1864_, v___y_1865_, v_a_1866_);
lean_dec(v___y_1865_);
return v_res_1867_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1(lean_object* v_toApplicative_1868_, lean_object* v_acc_1869_, lean_object* v_next_1870_, lean_object* v_a_1871_){
_start:
{
lean_object* v_toPure_1872_; lean_object* v___x_1873_; lean_object* v___x_1874_; lean_object* v___x_1875_; 
v_toPure_1872_ = lean_ctor_get(v_toApplicative_1868_, 1);
lean_inc(v_toPure_1872_);
lean_dec_ref(v_toApplicative_1868_);
v___x_1873_ = lean_array_fset(v_acc_1869_, v_next_1870_, v_a_1871_);
v___x_1874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1874_, 0, v___x_1873_);
v___x_1875_ = lean_apply_2(v_toPure_1872_, lean_box(0), v___x_1874_);
return v___x_1875_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1___boxed(lean_object* v_toApplicative_1876_, lean_object* v_acc_1877_, lean_object* v_next_1878_, lean_object* v_a_1879_){
_start:
{
lean_object* v_res_1880_; 
v_res_1880_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1(v_toApplicative_1876_, v_acc_1877_, v_next_1878_, v_a_1879_);
lean_dec(v_next_1878_);
return v_res_1880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2(lean_object* v_toApplicative_1881_, lean_object* v_next_1882_, lean_object* v_G_1883_, lean_object* v___y_1884_, lean_object* v_a_1885_){
_start:
{
if (lean_obj_tag(v_a_1885_) == 0)
{
lean_object* v_a_1886_; lean_object* v_toPure_1887_; lean_object* v___x_1888_; 
lean_dec(v_G_1883_);
v_a_1886_ = lean_ctor_get(v_a_1885_, 0);
lean_inc(v_a_1886_);
lean_dec_ref_known(v_a_1885_, 1);
v_toPure_1887_ = lean_ctor_get(v_toApplicative_1881_, 1);
lean_inc(v_toPure_1887_);
lean_dec_ref(v_toApplicative_1881_);
v___x_1888_ = lean_apply_2(v_toPure_1887_, lean_box(0), v_a_1886_);
return v___x_1888_;
}
else
{
lean_object* v_a_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; 
lean_dec_ref(v_toApplicative_1881_);
v_a_1889_ = lean_ctor_get(v_a_1885_, 0);
lean_inc(v_a_1889_);
lean_dec_ref_known(v_a_1885_, 1);
v___x_1890_ = lean_unsigned_to_nat(1u);
v___x_1891_ = lean_nat_add(v_next_1882_, v___x_1890_);
lean_inc(v___y_1884_);
v___x_1892_ = lean_apply_5(v_G_1883_, v___x_1891_, v_a_1889_, lean_box(0), lean_box(0), v___y_1884_);
return v___x_1892_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2___boxed(lean_object* v_toApplicative_1893_, lean_object* v_next_1894_, lean_object* v_G_1895_, lean_object* v___y_1896_, lean_object* v_a_1897_){
_start:
{
lean_object* v_res_1898_; 
v_res_1898_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2(v_toApplicative_1893_, v_next_1894_, v_G_1895_, v___y_1896_, v_a_1897_);
lean_dec(v___y_1896_);
lean_dec(v_next_1894_);
return v_res_1898_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3(lean_object* v_fvars_1899_, uint8_t v_usedLetOnly_1900_, lean_object* v_inst_1901_, lean_object* v_toBind_1902_, lean_object* v___f_1903_, lean_object* v_a_1904_){
_start:
{
uint8_t v___x_1905_; uint8_t v___x_1906_; uint8_t v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
v___x_1905_ = 0;
v___x_1906_ = 1;
v___x_1907_ = 1;
v___x_1908_ = lean_box(v___x_1905_);
v___x_1909_ = lean_box(v_usedLetOnly_1900_);
v___x_1910_ = lean_box(v___x_1905_);
v___x_1911_ = lean_box(v___x_1906_);
v___x_1912_ = lean_box(v___x_1907_);
v___x_1913_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_1913_, 0, v_fvars_1899_);
lean_closure_set(v___x_1913_, 1, v_a_1904_);
lean_closure_set(v___x_1913_, 2, v___x_1908_);
lean_closure_set(v___x_1913_, 3, v___x_1909_);
lean_closure_set(v___x_1913_, 4, v___x_1910_);
lean_closure_set(v___x_1913_, 5, v___x_1911_);
lean_closure_set(v___x_1913_, 6, v___x_1912_);
v___x_1914_ = lean_apply_2(v_inst_1901_, lean_box(0), v___x_1913_);
v___x_1915_ = lean_apply_4(v_toBind_1902_, lean_box(0), lean_box(0), v___x_1914_, v___f_1903_);
return v___x_1915_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3___boxed(lean_object* v_fvars_1916_, lean_object* v_usedLetOnly_1917_, lean_object* v_inst_1918_, lean_object* v_toBind_1919_, lean_object* v___f_1920_, lean_object* v_a_1921_){
_start:
{
uint8_t v_usedLetOnly_boxed_1922_; lean_object* v_res_1923_; 
v_usedLetOnly_boxed_1922_ = lean_unbox(v_usedLetOnly_1917_);
v_res_1923_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3(v_fvars_1916_, v_usedLetOnly_boxed_1922_, v_inst_1918_, v_toBind_1919_, v___f_1920_, v_a_1921_);
return v_res_1923_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1(lean_object* v___x_1924_, lean_object* v___x_1925_, lean_object* v_binderName_1926_, uint8_t v_binderInfo_1927_, lean_object* v___f_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_){
_start:
{
uint8_t v___x_1931_; lean_object* v___x_3427__overap_1932_; lean_object* v___x_1933_; 
v___x_1931_ = 0;
v___x_3427__overap_1932_ = l_Lean_Meta_withLocalDecl___redArg(v___x_1924_, v___x_1925_, v_binderName_1926_, v_binderInfo_1927_, v_a_1930_, v___f_1928_, v___x_1931_);
lean_inc(v_a_1929_);
v___x_1933_ = lean_apply_1(v___x_3427__overap_1932_, v_a_1929_);
return v___x_1933_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1___boxed(lean_object* v___x_1934_, lean_object* v___x_1935_, lean_object* v_binderName_1936_, lean_object* v_binderInfo_1937_, lean_object* v___f_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_){
_start:
{
uint8_t v_binderInfo_3645__boxed_1941_; lean_object* v_res_1942_; 
v_binderInfo_3645__boxed_1941_ = lean_unbox(v_binderInfo_1937_);
v_res_1942_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1(v___x_1934_, v___x_1935_, v_binderName_1936_, v_binderInfo_3645__boxed_1941_, v___f_1938_, v_a_1939_, v_a_1940_);
lean_dec(v_a_1939_);
return v_res_1942_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3(lean_object* v_fvars_1943_, uint8_t v_usedLetOnly_1944_, lean_object* v_inst_1945_, lean_object* v_toBind_1946_, lean_object* v___f_1947_, lean_object* v_a_1948_){
_start:
{
uint8_t v___x_1949_; uint8_t v___x_1950_; uint8_t v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; 
v___x_1949_ = 0;
v___x_1950_ = 1;
v___x_1951_ = 1;
v___x_1952_ = lean_box(v___x_1949_);
v___x_1953_ = lean_box(v_usedLetOnly_1944_);
v___x_1954_ = lean_box(v___x_1950_);
v___x_1955_ = lean_box(v___x_1951_);
v___x_1956_ = lean_alloc_closure((void*)(l_Lean_Meta_mkForallFVars___boxed), 11, 6);
lean_closure_set(v___x_1956_, 0, v_fvars_1943_);
lean_closure_set(v___x_1956_, 1, v_a_1948_);
lean_closure_set(v___x_1956_, 2, v___x_1952_);
lean_closure_set(v___x_1956_, 3, v___x_1953_);
lean_closure_set(v___x_1956_, 4, v___x_1954_);
lean_closure_set(v___x_1956_, 5, v___x_1955_);
v___x_1957_ = lean_apply_2(v_inst_1945_, lean_box(0), v___x_1956_);
v___x_1958_ = lean_apply_4(v_toBind_1946_, lean_box(0), lean_box(0), v___x_1957_, v___f_1947_);
return v___x_1958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3___boxed(lean_object* v_fvars_1959_, lean_object* v_usedLetOnly_1960_, lean_object* v_inst_1961_, lean_object* v_toBind_1962_, lean_object* v___f_1963_, lean_object* v_a_1964_){
_start:
{
uint8_t v_usedLetOnly_boxed_1965_; lean_object* v_res_1966_; 
v_usedLetOnly_boxed_1965_ = lean_unbox(v_usedLetOnly_1960_);
v_res_1966_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3(v_fvars_1959_, v_usedLetOnly_boxed_1965_, v_inst_1961_, v_toBind_1962_, v___f_1963_, v_a_1964_);
return v_res_1966_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5(lean_object* v_f_1967_, lean_object* v_inst_1968_, lean_object* v_inst_1969_, lean_object* v_inst_1970_, lean_object* v_pre_1971_, lean_object* v_post_1972_, uint8_t v_usedLetOnly_1973_, uint8_t v_skipConstInApp_1974_, uint8_t v_skipInstances_1975_, lean_object* v_x_1976_, lean_object* v_x_1977_, lean_object* v___y_1978_, lean_object* v_a_1979_){
_start:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; 
v___x_1980_ = l_Lean_mkAppN(v_f_1967_, v_a_1979_);
v___x_1981_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_1968_, v_inst_1969_, v_inst_1970_, v_pre_1971_, v_post_1972_, v_usedLetOnly_1973_, v_skipConstInApp_1974_, v_skipInstances_1975_, v_x_1976_, v_x_1977_, v___x_1980_, v___y_1978_);
return v___x_1981_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5___boxed(lean_object* v_f_1982_, lean_object* v_inst_1983_, lean_object* v_inst_1984_, lean_object* v_inst_1985_, lean_object* v_pre_1986_, lean_object* v_post_1987_, lean_object* v_usedLetOnly_1988_, lean_object* v_skipConstInApp_1989_, lean_object* v_skipInstances_1990_, lean_object* v_x_1991_, lean_object* v_x_1992_, lean_object* v___y_1993_, lean_object* v_a_1994_){
_start:
{
uint8_t v_usedLetOnly_boxed_1995_; uint8_t v_skipConstInApp_boxed_1996_; uint8_t v_skipInstances_boxed_1997_; lean_object* v_res_1998_; 
v_usedLetOnly_boxed_1995_ = lean_unbox(v_usedLetOnly_1988_);
v_skipConstInApp_boxed_1996_ = lean_unbox(v_skipConstInApp_1989_);
v_skipInstances_boxed_1997_ = lean_unbox(v_skipInstances_1990_);
v_res_1998_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5(v_f_1982_, v_inst_1983_, v_inst_1984_, v_inst_1985_, v_pre_1986_, v_post_1987_, v_usedLetOnly_boxed_1995_, v_skipConstInApp_boxed_1996_, v_skipInstances_boxed_1997_, v_x_1991_, v_x_1992_, v___y_1993_, v_a_1994_);
lean_dec_ref(v_a_1994_);
lean_dec(v___y_1993_);
return v_res_1998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___boxed(lean_object* v_inst_1999_, lean_object* v_inst_2000_, lean_object* v_inst_2001_, lean_object* v_pre_2002_, lean_object* v_post_2003_, lean_object* v_usedLetOnly_2004_, lean_object* v_skipConstInApp_2005_, lean_object* v_skipInstances_2006_, lean_object* v_x_2007_, lean_object* v_x_2008_, lean_object* v_e_2009_, lean_object* v_a_2010_){
_start:
{
uint8_t v_usedLetOnly_boxed_2011_; uint8_t v_skipConstInApp_boxed_2012_; uint8_t v_skipInstances_boxed_2013_; lean_object* v_res_2014_; 
v_usedLetOnly_boxed_2011_ = lean_unbox(v_usedLetOnly_2004_);
v_skipConstInApp_boxed_2012_ = lean_unbox(v_skipConstInApp_2005_);
v_skipInstances_boxed_2013_ = lean_unbox(v_skipInstances_2006_);
v_res_2014_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_1999_, v_inst_2000_, v_inst_2001_, v_pre_2002_, v_post_2003_, v_usedLetOnly_boxed_2011_, v_skipConstInApp_boxed_2012_, v_skipInstances_boxed_2013_, v_x_2007_, v_x_2008_, v_e_2009_, v_a_2010_);
lean_dec(v_a_2010_);
return v_res_2014_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4(lean_object* v___x_2015_, lean_object* v_toApplicative_2016_, lean_object* v_toBind_2017_, lean_object* v___f_2018_, lean_object* v_paramInfo_2019_, lean_object* v_inst_2020_, lean_object* v_inst_2021_, lean_object* v_inst_2022_, lean_object* v_pre_2023_, lean_object* v_post_2024_, uint8_t v_usedLetOnly_2025_, uint8_t v_skipConstInApp_2026_, uint8_t v_skipInstances_2027_, lean_object* v_x_2028_, lean_object* v_x_2029_, lean_object* v_next_2030_, lean_object* v_acc_2031_, lean_object* v_h_2032_, lean_object* v_G_2033_, lean_object* v___y_2034_){
_start:
{
uint8_t v___x_2035_; 
v___x_2035_ = lean_nat_dec_lt(v_next_2030_, v___x_2015_);
if (v___x_2035_ == 0)
{
lean_object* v_toPure_2036_; lean_object* v___x_2037_; 
lean_dec(v_G_2033_);
lean_dec(v_next_2030_);
lean_dec(v_x_2029_);
lean_dec(v_post_2024_);
lean_dec(v_pre_2023_);
lean_dec_ref(v_inst_2022_);
lean_dec(v_inst_2021_);
lean_dec_ref(v_inst_2020_);
lean_dec(v___f_2018_);
lean_dec(v_toBind_2017_);
v_toPure_2036_ = lean_ctor_get(v_toApplicative_2016_, 1);
lean_inc(v_toPure_2036_);
lean_dec_ref(v_toApplicative_2016_);
v___x_2037_ = lean_apply_2(v_toPure_2036_, lean_box(0), v_acc_2031_);
return v___x_2037_;
}
else
{
lean_object* v___f_2038_; lean_object* v___y_2040_; lean_object* v___x_2043_; lean_object* v___x_2044_; uint8_t v___x_2045_; 
lean_inc(v___y_2034_);
lean_inc(v_next_2030_);
lean_inc_ref(v_toApplicative_2016_);
v___f_2038_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__2___boxed), 5, 4);
lean_closure_set(v___f_2038_, 0, v_toApplicative_2016_);
lean_closure_set(v___f_2038_, 1, v_next_2030_);
lean_closure_set(v___f_2038_, 2, v_G_2033_);
lean_closure_set(v___f_2038_, 3, v___y_2034_);
v___x_2043_ = lean_array_fget_borrowed(v_acc_2031_, v_next_2030_);
v___x_2044_ = lean_array_get_size(v_paramInfo_2019_);
v___x_2045_ = lean_nat_dec_lt(v_next_2030_, v___x_2044_);
if (v___x_2045_ == 0)
{
lean_object* v___f_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; 
lean_inc(v___x_2043_);
v___f_2046_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2046_, 0, v_toApplicative_2016_);
lean_closure_set(v___f_2046_, 1, v_acc_2031_);
lean_closure_set(v___f_2046_, 2, v_next_2030_);
v___x_2047_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2020_, v_inst_2021_, v_inst_2022_, v_pre_2023_, v_post_2024_, v_usedLetOnly_2025_, v_skipConstInApp_2026_, v_skipInstances_2027_, v_x_2028_, v_x_2029_, v___x_2043_, v___y_2034_);
lean_inc(v_toBind_2017_);
v___x_2048_ = lean_apply_4(v_toBind_2017_, lean_box(0), lean_box(0), v___x_2047_, v___f_2046_);
v___y_2040_ = v___x_2048_;
goto v___jp_2039_;
}
else
{
lean_object* v___x_2049_; uint8_t v_isInstance_2050_; 
v___x_2049_ = lean_array_fget_borrowed(v_paramInfo_2019_, v_next_2030_);
v_isInstance_2050_ = lean_ctor_get_uint8(v___x_2049_, sizeof(void*)*1 + 4);
if (v_isInstance_2050_ == 0)
{
lean_object* v___f_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; 
lean_inc(v___x_2043_);
v___f_2051_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__1___boxed), 4, 3);
lean_closure_set(v___f_2051_, 0, v_toApplicative_2016_);
lean_closure_set(v___f_2051_, 1, v_acc_2031_);
lean_closure_set(v___f_2051_, 2, v_next_2030_);
v___x_2052_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2020_, v_inst_2021_, v_inst_2022_, v_pre_2023_, v_post_2024_, v_usedLetOnly_2025_, v_skipConstInApp_2026_, v_skipInstances_2027_, v_x_2028_, v_x_2029_, v___x_2043_, v___y_2034_);
lean_inc(v_toBind_2017_);
v___x_2053_ = lean_apply_4(v_toBind_2017_, lean_box(0), lean_box(0), v___x_2052_, v___f_2051_);
v___y_2040_ = v___x_2053_;
goto v___jp_2039_;
}
else
{
lean_object* v_toPure_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; 
lean_dec(v_next_2030_);
lean_dec(v_x_2029_);
lean_dec(v_post_2024_);
lean_dec(v_pre_2023_);
lean_dec_ref(v_inst_2022_);
lean_dec(v_inst_2021_);
lean_dec_ref(v_inst_2020_);
v_toPure_2054_ = lean_ctor_get(v_toApplicative_2016_, 1);
lean_inc(v_toPure_2054_);
lean_dec_ref(v_toApplicative_2016_);
v___x_2055_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2055_, 0, v_acc_2031_);
v___x_2056_ = lean_apply_2(v_toPure_2054_, lean_box(0), v___x_2055_);
v___y_2040_ = v___x_2056_;
goto v___jp_2039_;
}
}
v___jp_2039_:
{
lean_object* v___x_2041_; lean_object* v___x_2042_; 
lean_inc(v_toBind_2017_);
v___x_2041_ = lean_apply_4(v_toBind_2017_, lean_box(0), lean_box(0), v___y_2040_, v___f_2018_);
v___x_2042_ = lean_apply_4(v_toBind_2017_, lean_box(0), lean_box(0), v___x_2041_, v___f_2038_);
return v___x_2042_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4___boxed(lean_object** _args){
lean_object* v___x_2057_ = _args[0];
lean_object* v_toApplicative_2058_ = _args[1];
lean_object* v_toBind_2059_ = _args[2];
lean_object* v___f_2060_ = _args[3];
lean_object* v_paramInfo_2061_ = _args[4];
lean_object* v_inst_2062_ = _args[5];
lean_object* v_inst_2063_ = _args[6];
lean_object* v_inst_2064_ = _args[7];
lean_object* v_pre_2065_ = _args[8];
lean_object* v_post_2066_ = _args[9];
lean_object* v_usedLetOnly_2067_ = _args[10];
lean_object* v_skipConstInApp_2068_ = _args[11];
lean_object* v_skipInstances_2069_ = _args[12];
lean_object* v_x_2070_ = _args[13];
lean_object* v_x_2071_ = _args[14];
lean_object* v_next_2072_ = _args[15];
lean_object* v_acc_2073_ = _args[16];
lean_object* v_h_2074_ = _args[17];
lean_object* v_G_2075_ = _args[18];
lean_object* v___y_2076_ = _args[19];
_start:
{
uint8_t v_usedLetOnly_boxed_2077_; uint8_t v_skipConstInApp_boxed_2078_; uint8_t v_skipInstances_boxed_2079_; lean_object* v_res_2080_; 
v_usedLetOnly_boxed_2077_ = lean_unbox(v_usedLetOnly_2067_);
v_skipConstInApp_boxed_2078_ = lean_unbox(v_skipConstInApp_2068_);
v_skipInstances_boxed_2079_ = lean_unbox(v_skipInstances_2069_);
v_res_2080_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4(v___x_2057_, v_toApplicative_2058_, v_toBind_2059_, v___f_2060_, v_paramInfo_2061_, v_inst_2062_, v_inst_2063_, v_inst_2064_, v_pre_2065_, v_post_2066_, v_usedLetOnly_boxed_2077_, v_skipConstInApp_boxed_2078_, v_skipInstances_boxed_2079_, v_x_2070_, v_x_2071_, v_next_2072_, v_acc_2073_, v_h_2074_, v_G_2075_, v___y_2076_);
lean_dec(v___y_2076_);
lean_dec_ref(v_paramInfo_2061_);
lean_dec(v___x_2057_);
return v_res_2080_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3(lean_object* v___x_2081_, lean_object* v_toApplicative_2082_, lean_object* v_toBind_2083_, lean_object* v___f_2084_, lean_object* v_inst_2085_, lean_object* v_inst_2086_, lean_object* v_inst_2087_, lean_object* v_pre_2088_, lean_object* v_post_2089_, uint8_t v_usedLetOnly_2090_, uint8_t v_skipConstInApp_2091_, uint8_t v_skipInstances_2092_, lean_object* v_x_2093_, lean_object* v_x_2094_, lean_object* v_args_2095_, lean_object* v___y_2096_, lean_object* v___f_2097_, lean_object* v_a_2098_){
_start:
{
lean_object* v_paramInfo_2099_; lean_object* v___x_2100_; lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___f_2104_; lean_object* v___x_3187__overap_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; 
v_paramInfo_2099_ = lean_ctor_get(v_a_2098_, 0);
lean_inc_ref(v_paramInfo_2099_);
lean_dec_ref(v_a_2098_);
v___x_2100_ = lean_unsigned_to_nat(0u);
v___x_2101_ = lean_box(v_usedLetOnly_2090_);
v___x_2102_ = lean_box(v_skipConstInApp_2091_);
v___x_2103_ = lean_box(v_skipInstances_2092_);
lean_inc(v_toBind_2083_);
v___f_2104_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__4___boxed), 20, 15);
lean_closure_set(v___f_2104_, 0, v___x_2081_);
lean_closure_set(v___f_2104_, 1, v_toApplicative_2082_);
lean_closure_set(v___f_2104_, 2, v_toBind_2083_);
lean_closure_set(v___f_2104_, 3, v___f_2084_);
lean_closure_set(v___f_2104_, 4, v_paramInfo_2099_);
lean_closure_set(v___f_2104_, 5, v_inst_2085_);
lean_closure_set(v___f_2104_, 6, v_inst_2086_);
lean_closure_set(v___f_2104_, 7, v_inst_2087_);
lean_closure_set(v___f_2104_, 8, v_pre_2088_);
lean_closure_set(v___f_2104_, 9, v_post_2089_);
lean_closure_set(v___f_2104_, 10, v___x_2101_);
lean_closure_set(v___f_2104_, 11, v___x_2102_);
lean_closure_set(v___f_2104_, 12, v___x_2103_);
lean_closure_set(v___f_2104_, 13, v_x_2093_);
lean_closure_set(v___f_2104_, 14, v_x_2094_);
v___x_3187__overap_2105_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_2104_, v___x_2100_, v_args_2095_, lean_box(0));
lean_inc(v___y_2096_);
v___x_2106_ = lean_apply_1(v___x_3187__overap_2105_, v___y_2096_);
v___x_2107_ = lean_apply_4(v_toBind_2083_, lean_box(0), lean_box(0), v___x_2106_, v___f_2097_);
return v___x_2107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_2108_ = _args[0];
lean_object* v_toApplicative_2109_ = _args[1];
lean_object* v_toBind_2110_ = _args[2];
lean_object* v___f_2111_ = _args[3];
lean_object* v_inst_2112_ = _args[4];
lean_object* v_inst_2113_ = _args[5];
lean_object* v_inst_2114_ = _args[6];
lean_object* v_pre_2115_ = _args[7];
lean_object* v_post_2116_ = _args[8];
lean_object* v_usedLetOnly_2117_ = _args[9];
lean_object* v_skipConstInApp_2118_ = _args[10];
lean_object* v_skipInstances_2119_ = _args[11];
lean_object* v_x_2120_ = _args[12];
lean_object* v_x_2121_ = _args[13];
lean_object* v_args_2122_ = _args[14];
lean_object* v___y_2123_ = _args[15];
lean_object* v___f_2124_ = _args[16];
lean_object* v_a_2125_ = _args[17];
_start:
{
uint8_t v_usedLetOnly_boxed_2126_; uint8_t v_skipConstInApp_boxed_2127_; uint8_t v_skipInstances_boxed_2128_; lean_object* v_res_2129_; 
v_usedLetOnly_boxed_2126_ = lean_unbox(v_usedLetOnly_2117_);
v_skipConstInApp_boxed_2127_ = lean_unbox(v_skipConstInApp_2118_);
v_skipInstances_boxed_2128_ = lean_unbox(v_skipInstances_2119_);
v_res_2129_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3(v___x_2108_, v_toApplicative_2109_, v_toBind_2110_, v___f_2111_, v_inst_2112_, v_inst_2113_, v_inst_2114_, v_pre_2115_, v_post_2116_, v_usedLetOnly_boxed_2126_, v_skipConstInApp_boxed_2127_, v_skipInstances_boxed_2128_, v_x_2120_, v_x_2121_, v_args_2122_, v___y_2123_, v___f_2124_, v_a_2125_);
lean_dec(v___y_2123_);
return v_res_2129_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6(uint8_t v_skipInstances_2130_, lean_object* v_inst_2131_, lean_object* v_inst_2132_, lean_object* v_inst_2133_, lean_object* v_pre_2134_, lean_object* v_post_2135_, uint8_t v_usedLetOnly_2136_, uint8_t v_skipConstInApp_2137_, lean_object* v_x_2138_, lean_object* v_x_2139_, lean_object* v_args_2140_, lean_object* v___x_2141_, lean_object* v_toBind_2142_, lean_object* v_toApplicative_2143_, lean_object* v___f_2144_, lean_object* v_f_2145_, lean_object* v___y_2146_){
_start:
{
if (v_skipInstances_2130_ == 0)
{
lean_object* v___x_2147_; lean_object* v___x_2148_; lean_object* v___x_2149_; lean_object* v___f_2150_; lean_object* v___x_2151_; lean_object* v___x_2152_; lean_object* v___x_2153_; lean_object* v___x_2154_; size_t v_sz_2155_; size_t v___x_2156_; lean_object* v___x_3200__overap_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; 
lean_dec(v___f_2144_);
lean_dec_ref(v_toApplicative_2143_);
v___x_2147_ = lean_box(v_usedLetOnly_2136_);
v___x_2148_ = lean_box(v_skipConstInApp_2137_);
v___x_2149_ = lean_box(v_skipInstances_2130_);
lean_inc_n(v___y_2146_, 2);
lean_inc(v_x_2139_);
lean_inc(v_post_2135_);
lean_inc(v_pre_2134_);
lean_inc_ref(v_inst_2133_);
lean_inc(v_inst_2132_);
lean_inc_ref(v_inst_2131_);
v___f_2150_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5___boxed), 13, 12);
lean_closure_set(v___f_2150_, 0, v_f_2145_);
lean_closure_set(v___f_2150_, 1, v_inst_2131_);
lean_closure_set(v___f_2150_, 2, v_inst_2132_);
lean_closure_set(v___f_2150_, 3, v_inst_2133_);
lean_closure_set(v___f_2150_, 4, v_pre_2134_);
lean_closure_set(v___f_2150_, 5, v_post_2135_);
lean_closure_set(v___f_2150_, 6, v___x_2147_);
lean_closure_set(v___f_2150_, 7, v___x_2148_);
lean_closure_set(v___f_2150_, 8, v___x_2149_);
lean_closure_set(v___f_2150_, 9, v_x_2138_);
lean_closure_set(v___f_2150_, 10, v_x_2139_);
lean_closure_set(v___f_2150_, 11, v___y_2146_);
v___x_2151_ = lean_box(v_usedLetOnly_2136_);
v___x_2152_ = lean_box(v_skipConstInApp_2137_);
v___x_2153_ = lean_box(v_skipInstances_2130_);
v___x_2154_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___boxed), 12, 10);
lean_closure_set(v___x_2154_, 0, v_inst_2131_);
lean_closure_set(v___x_2154_, 1, v_inst_2132_);
lean_closure_set(v___x_2154_, 2, v_inst_2133_);
lean_closure_set(v___x_2154_, 3, v_pre_2134_);
lean_closure_set(v___x_2154_, 4, v_post_2135_);
lean_closure_set(v___x_2154_, 5, v___x_2151_);
lean_closure_set(v___x_2154_, 6, v___x_2152_);
lean_closure_set(v___x_2154_, 7, v___x_2153_);
lean_closure_set(v___x_2154_, 8, v_x_2138_);
lean_closure_set(v___x_2154_, 9, v_x_2139_);
v_sz_2155_ = lean_array_size(v_args_2140_);
v___x_2156_ = ((size_t)0ULL);
v___x_3200__overap_2157_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2141_, v___x_2154_, v_sz_2155_, v___x_2156_, v_args_2140_);
v___x_2158_ = lean_apply_1(v___x_3200__overap_2157_, v___y_2146_);
v___x_2159_ = lean_apply_4(v_toBind_2142_, lean_box(0), lean_box(0), v___x_2158_, v___f_2150_);
return v___x_2159_;
}
else
{
lean_object* v___x_2160_; lean_object* v___x_2161_; lean_object* v___x_2162_; lean_object* v___f_2163_; lean_object* v___x_2164_; lean_object* v___x_2165_; lean_object* v___x_2166_; lean_object* v___x_2167_; lean_object* v___f_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; 
lean_dec_ref(v___x_2141_);
v___x_2160_ = lean_box(v_usedLetOnly_2136_);
v___x_2161_ = lean_box(v_skipConstInApp_2137_);
v___x_2162_ = lean_box(v_skipInstances_2130_);
lean_inc_n(v___y_2146_, 2);
lean_inc(v_x_2139_);
lean_inc(v_post_2135_);
lean_inc(v_pre_2134_);
lean_inc_ref(v_inst_2133_);
lean_inc_n(v_inst_2132_, 2);
lean_inc_ref(v_inst_2131_);
lean_inc_ref(v_f_2145_);
v___f_2163_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__5___boxed), 13, 12);
lean_closure_set(v___f_2163_, 0, v_f_2145_);
lean_closure_set(v___f_2163_, 1, v_inst_2131_);
lean_closure_set(v___f_2163_, 2, v_inst_2132_);
lean_closure_set(v___f_2163_, 3, v_inst_2133_);
lean_closure_set(v___f_2163_, 4, v_pre_2134_);
lean_closure_set(v___f_2163_, 5, v_post_2135_);
lean_closure_set(v___f_2163_, 6, v___x_2160_);
lean_closure_set(v___f_2163_, 7, v___x_2161_);
lean_closure_set(v___f_2163_, 8, v___x_2162_);
lean_closure_set(v___f_2163_, 9, v_x_2138_);
lean_closure_set(v___f_2163_, 10, v_x_2139_);
lean_closure_set(v___f_2163_, 11, v___y_2146_);
v___x_2164_ = lean_array_get_size(v_args_2140_);
v___x_2165_ = lean_box(v_usedLetOnly_2136_);
v___x_2166_ = lean_box(v_skipConstInApp_2137_);
v___x_2167_ = lean_box(v_skipInstances_2130_);
lean_inc(v_toBind_2142_);
v___f_2168_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_2168_, 0, v___x_2164_);
lean_closure_set(v___f_2168_, 1, v_toApplicative_2143_);
lean_closure_set(v___f_2168_, 2, v_toBind_2142_);
lean_closure_set(v___f_2168_, 3, v___f_2144_);
lean_closure_set(v___f_2168_, 4, v_inst_2131_);
lean_closure_set(v___f_2168_, 5, v_inst_2132_);
lean_closure_set(v___f_2168_, 6, v_inst_2133_);
lean_closure_set(v___f_2168_, 7, v_pre_2134_);
lean_closure_set(v___f_2168_, 8, v_post_2135_);
lean_closure_set(v___f_2168_, 9, v___x_2165_);
lean_closure_set(v___f_2168_, 10, v___x_2166_);
lean_closure_set(v___f_2168_, 11, v___x_2167_);
lean_closure_set(v___f_2168_, 12, v_x_2138_);
lean_closure_set(v___f_2168_, 13, v_x_2139_);
lean_closure_set(v___f_2168_, 14, v_args_2140_);
lean_closure_set(v___f_2168_, 15, v___y_2146_);
lean_closure_set(v___f_2168_, 16, v___f_2163_);
v___x_2169_ = lean_alloc_closure((void*)(l_Lean_Meta_getFunInfoNArgs___boxed), 7, 2);
lean_closure_set(v___x_2169_, 0, v_f_2145_);
lean_closure_set(v___x_2169_, 1, v___x_2164_);
v___x_2170_ = lean_apply_2(v_inst_2132_, lean_box(0), v___x_2169_);
v___x_2171_ = lean_apply_4(v_toBind_2142_, lean_box(0), lean_box(0), v___x_2170_, v___f_2168_);
return v___x_2171_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6___boxed(lean_object** _args){
lean_object* v_skipInstances_2172_ = _args[0];
lean_object* v_inst_2173_ = _args[1];
lean_object* v_inst_2174_ = _args[2];
lean_object* v_inst_2175_ = _args[3];
lean_object* v_pre_2176_ = _args[4];
lean_object* v_post_2177_ = _args[5];
lean_object* v_usedLetOnly_2178_ = _args[6];
lean_object* v_skipConstInApp_2179_ = _args[7];
lean_object* v_x_2180_ = _args[8];
lean_object* v_x_2181_ = _args[9];
lean_object* v_args_2182_ = _args[10];
lean_object* v___x_2183_ = _args[11];
lean_object* v_toBind_2184_ = _args[12];
lean_object* v_toApplicative_2185_ = _args[13];
lean_object* v___f_2186_ = _args[14];
lean_object* v_f_2187_ = _args[15];
lean_object* v___y_2188_ = _args[16];
_start:
{
uint8_t v_skipInstances_boxed_2189_; uint8_t v_usedLetOnly_boxed_2190_; uint8_t v_skipConstInApp_boxed_2191_; lean_object* v_res_2192_; 
v_skipInstances_boxed_2189_ = lean_unbox(v_skipInstances_2172_);
v_usedLetOnly_boxed_2190_ = lean_unbox(v_usedLetOnly_2178_);
v_skipConstInApp_boxed_2191_ = lean_unbox(v_skipConstInApp_2179_);
v_res_2192_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6(v_skipInstances_boxed_2189_, v_inst_2173_, v_inst_2174_, v_inst_2175_, v_pre_2176_, v_post_2177_, v_usedLetOnly_boxed_2190_, v_skipConstInApp_boxed_2191_, v_x_2180_, v_x_2181_, v_args_2182_, v___x_2183_, v_toBind_2184_, v_toApplicative_2185_, v___f_2186_, v_f_2187_, v___y_2188_);
lean_dec(v___y_2188_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0(lean_object* v_fvars_2193_, lean_object* v_inst_2194_, lean_object* v_inst_2195_, lean_object* v_inst_2196_, lean_object* v_pre_2197_, lean_object* v_post_2198_, uint8_t v_usedLetOnly_2199_, uint8_t v_skipConstInApp_2200_, uint8_t v_skipInstances_2201_, lean_object* v_x_2202_, lean_object* v_x_2203_, lean_object* v_body_2204_, lean_object* v_x_2205_, lean_object* v___y_2206_){
_start:
{
lean_object* v___x_2207_; lean_object* v___x_2208_; 
v___x_2207_ = lean_array_push(v_fvars_2193_, v_x_2205_);
v___x_2208_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_2194_, v_inst_2195_, v_inst_2196_, v_pre_2197_, v_post_2198_, v_usedLetOnly_2199_, v_skipConstInApp_2200_, v_skipInstances_2201_, v_x_2202_, v_x_2203_, v___x_2207_, v_body_2204_, v___y_2206_);
return v___x_2208_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0___boxed(lean_object* v_fvars_2209_, lean_object* v_inst_2210_, lean_object* v_inst_2211_, lean_object* v_inst_2212_, lean_object* v_pre_2213_, lean_object* v_post_2214_, lean_object* v_usedLetOnly_2215_, lean_object* v_skipConstInApp_2216_, lean_object* v_skipInstances_2217_, lean_object* v_x_2218_, lean_object* v_x_2219_, lean_object* v_body_2220_, lean_object* v_x_2221_, lean_object* v___y_2222_){
_start:
{
uint8_t v_usedLetOnly_boxed_2223_; uint8_t v_skipConstInApp_boxed_2224_; uint8_t v_skipInstances_boxed_2225_; lean_object* v_res_2226_; 
v_usedLetOnly_boxed_2223_ = lean_unbox(v_usedLetOnly_2215_);
v_skipConstInApp_boxed_2224_ = lean_unbox(v_skipConstInApp_2216_);
v_skipInstances_boxed_2225_ = lean_unbox(v_skipInstances_2217_);
v_res_2226_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0(v_fvars_2209_, v_inst_2210_, v_inst_2211_, v_inst_2212_, v_pre_2213_, v_post_2214_, v_usedLetOnly_boxed_2223_, v_skipConstInApp_boxed_2224_, v_skipInstances_boxed_2225_, v_x_2218_, v_x_2219_, v_body_2220_, v_x_2221_, v___y_2222_);
lean_dec(v___y_2222_);
return v_res_2226_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed(lean_object* v_inst_2227_, lean_object* v_inst_2228_, lean_object* v_inst_2229_, lean_object* v_pre_2230_, lean_object* v_post_2231_, lean_object* v_usedLetOnly_2232_, lean_object* v_skipConstInApp_2233_, lean_object* v_skipInstances_2234_, lean_object* v_x_2235_, lean_object* v_x_2236_, lean_object* v_a_2237_, lean_object* v_a_2238_){
_start:
{
uint8_t v_usedLetOnly_boxed_2239_; uint8_t v_skipConstInApp_boxed_2240_; uint8_t v_skipInstances_boxed_2241_; lean_object* v_res_2242_; 
v_usedLetOnly_boxed_2239_ = lean_unbox(v_usedLetOnly_2232_);
v_skipConstInApp_boxed_2240_ = lean_unbox(v_skipConstInApp_2233_);
v_skipInstances_boxed_2241_ = lean_unbox(v_skipInstances_2234_);
v_res_2242_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3(v_inst_2227_, v_inst_2228_, v_inst_2229_, v_pre_2230_, v_post_2231_, v_usedLetOnly_boxed_2239_, v_skipConstInApp_boxed_2240_, v_skipInstances_boxed_2241_, v_x_2235_, v_x_2236_, v_a_2237_, v_a_2238_);
lean_dec(v_a_2237_);
return v_res_2242_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(lean_object* v_inst_2243_, lean_object* v_inst_2244_, lean_object* v_inst_2245_, lean_object* v_pre_2246_, lean_object* v_post_2247_, uint8_t v_usedLetOnly_2248_, uint8_t v_skipConstInApp_2249_, uint8_t v_skipInstances_2250_, lean_object* v_x_2251_, lean_object* v_x_2252_, lean_object* v_fvars_2253_, lean_object* v_e_2254_, lean_object* v_a_2255_){
_start:
{
lean_object* v___x_2256_; lean_object* v___x_2257_; lean_object* v___x_2258_; lean_object* v___x_2259_; lean_object* v___f_2260_; lean_object* v___f_2261_; lean_object* v___x_2262_; 
v___x_2256_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2257_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref(v_inst_2243_);
v___x_2258_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2251_, v___x_2256_, v___x_2257_, v_inst_2243_);
v___x_2259_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2251_, v___x_2256_, v___x_2257_);
lean_inc_ref_n(v_inst_2245_, 2);
lean_inc_ref(v___x_2259_);
v___f_2260_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2260_, 0, v___x_2259_);
lean_closure_set(v___f_2260_, 1, v_inst_2245_);
v___f_2261_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2261_, 0, v___x_2259_);
lean_closure_set(v___f_2261_, 1, v_inst_2245_);
v___x_2262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2262_, 0, v___f_2260_);
lean_ctor_set(v___x_2262_, 1, v___f_2261_);
if (lean_obj_tag(v_e_2254_) == 7)
{
lean_object* v_binderName_2263_; lean_object* v_binderType_2264_; lean_object* v_body_2265_; uint8_t v_binderInfo_2266_; lean_object* v_toBind_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; lean_object* v___f_2271_; lean_object* v___x_2272_; lean_object* v___f_2273_; lean_object* v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; 
v_binderName_2263_ = lean_ctor_get(v_e_2254_, 0);
lean_inc(v_binderName_2263_);
v_binderType_2264_ = lean_ctor_get(v_e_2254_, 1);
lean_inc_ref(v_binderType_2264_);
v_body_2265_ = lean_ctor_get(v_e_2254_, 2);
lean_inc_ref(v_body_2265_);
v_binderInfo_2266_ = lean_ctor_get_uint8(v_e_2254_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2254_, 3);
v_toBind_2267_ = lean_ctor_get(v_inst_2243_, 1);
lean_inc(v_toBind_2267_);
v___x_2268_ = lean_box(v_usedLetOnly_2248_);
v___x_2269_ = lean_box(v_skipConstInApp_2249_);
v___x_2270_ = lean_box(v_skipInstances_2250_);
lean_inc(v_x_2252_);
lean_inc(v_post_2247_);
lean_inc(v_pre_2246_);
lean_inc_ref(v_inst_2245_);
lean_inc(v_inst_2244_);
lean_inc_ref(v_inst_2243_);
lean_inc_ref(v_fvars_2253_);
v___f_2271_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__0___boxed), 14, 12);
lean_closure_set(v___f_2271_, 0, v_fvars_2253_);
lean_closure_set(v___f_2271_, 1, v_inst_2243_);
lean_closure_set(v___f_2271_, 2, v_inst_2244_);
lean_closure_set(v___f_2271_, 3, v_inst_2245_);
lean_closure_set(v___f_2271_, 4, v_pre_2246_);
lean_closure_set(v___f_2271_, 5, v_post_2247_);
lean_closure_set(v___f_2271_, 6, v___x_2268_);
lean_closure_set(v___f_2271_, 7, v___x_2269_);
lean_closure_set(v___f_2271_, 8, v___x_2270_);
lean_closure_set(v___f_2271_, 9, v_x_2251_);
lean_closure_set(v___f_2271_, 10, v_x_2252_);
lean_closure_set(v___f_2271_, 11, v_body_2265_);
v___x_2272_ = lean_box(v_binderInfo_2266_);
lean_inc(v_a_2255_);
v___f_2273_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_2273_, 0, v___x_2262_);
lean_closure_set(v___f_2273_, 1, v___x_2258_);
lean_closure_set(v___f_2273_, 2, v_binderName_2263_);
lean_closure_set(v___f_2273_, 3, v___x_2272_);
lean_closure_set(v___f_2273_, 4, v___f_2271_);
lean_closure_set(v___f_2273_, 5, v_a_2255_);
v___x_2274_ = lean_expr_instantiate_rev(v_binderType_2264_, v_fvars_2253_);
lean_dec_ref(v_fvars_2253_);
lean_dec_ref(v_binderType_2264_);
v___x_2275_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2243_, v_inst_2244_, v_inst_2245_, v_pre_2246_, v_post_2247_, v_usedLetOnly_2248_, v_skipConstInApp_2249_, v_skipInstances_2250_, v_x_2251_, v_x_2252_, v___x_2274_, v_a_2255_);
v___x_2276_ = lean_apply_4(v_toBind_2267_, lean_box(0), lean_box(0), v___x_2275_, v___f_2273_);
return v___x_2276_;
}
else
{
lean_object* v_toBind_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___f_2281_; lean_object* v___x_2282_; lean_object* v___f_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; 
lean_dec_ref_known(v___x_2262_, 2);
lean_dec_ref(v___x_2258_);
v_toBind_2277_ = lean_ctor_get(v_inst_2243_, 1);
lean_inc_n(v_toBind_2277_, 2);
v___x_2278_ = lean_box(v_usedLetOnly_2248_);
v___x_2279_ = lean_box(v_skipConstInApp_2249_);
v___x_2280_ = lean_box(v_skipInstances_2250_);
lean_inc(v_a_2255_);
lean_inc(v_x_2252_);
lean_inc(v_post_2247_);
lean_inc(v_pre_2246_);
lean_inc_ref(v_inst_2245_);
lean_inc_n(v_inst_2244_, 2);
lean_inc_ref(v_inst_2243_);
v___f_2281_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed), 12, 11);
lean_closure_set(v___f_2281_, 0, v_inst_2243_);
lean_closure_set(v___f_2281_, 1, v_inst_2244_);
lean_closure_set(v___f_2281_, 2, v_inst_2245_);
lean_closure_set(v___f_2281_, 3, v_pre_2246_);
lean_closure_set(v___f_2281_, 4, v_post_2247_);
lean_closure_set(v___f_2281_, 5, v___x_2278_);
lean_closure_set(v___f_2281_, 6, v___x_2279_);
lean_closure_set(v___f_2281_, 7, v___x_2280_);
lean_closure_set(v___f_2281_, 8, v_x_2251_);
lean_closure_set(v___f_2281_, 9, v_x_2252_);
lean_closure_set(v___f_2281_, 10, v_a_2255_);
v___x_2282_ = lean_box(v_usedLetOnly_2248_);
lean_inc_ref(v_fvars_2253_);
v___f_2283_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_2283_, 0, v_fvars_2253_);
lean_closure_set(v___f_2283_, 1, v___x_2282_);
lean_closure_set(v___f_2283_, 2, v_inst_2244_);
lean_closure_set(v___f_2283_, 3, v_toBind_2277_);
lean_closure_set(v___f_2283_, 4, v___f_2281_);
v___x_2284_ = lean_expr_instantiate_rev(v_e_2254_, v_fvars_2253_);
lean_dec_ref(v_fvars_2253_);
lean_dec_ref(v_e_2254_);
v___x_2285_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2243_, v_inst_2244_, v_inst_2245_, v_pre_2246_, v_post_2247_, v_usedLetOnly_2248_, v_skipConstInApp_2249_, v_skipInstances_2250_, v_x_2251_, v_x_2252_, v___x_2284_, v_a_2255_);
v___x_2286_ = lean_apply_4(v_toBind_2277_, lean_box(0), lean_box(0), v___x_2285_, v___f_2283_);
return v___x_2286_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0(lean_object* v_fvars_2287_, lean_object* v_inst_2288_, lean_object* v_inst_2289_, lean_object* v_inst_2290_, lean_object* v_pre_2291_, lean_object* v_post_2292_, uint8_t v_usedLetOnly_2293_, uint8_t v_skipConstInApp_2294_, uint8_t v_skipInstances_2295_, lean_object* v_x_2296_, lean_object* v_x_2297_, lean_object* v_body_2298_, lean_object* v_x_2299_, lean_object* v___y_2300_){
_start:
{
lean_object* v___x_2301_; lean_object* v___x_2302_; 
v___x_2301_ = lean_array_push(v_fvars_2287_, v_x_2299_);
v___x_2302_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2288_, v_inst_2289_, v_inst_2290_, v_pre_2291_, v_post_2292_, v_usedLetOnly_2293_, v_skipConstInApp_2294_, v_skipInstances_2295_, v_x_2296_, v_x_2297_, v___x_2301_, v_body_2298_, v___y_2300_);
return v___x_2302_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0___boxed(lean_object* v_fvars_2303_, lean_object* v_inst_2304_, lean_object* v_inst_2305_, lean_object* v_inst_2306_, lean_object* v_pre_2307_, lean_object* v_post_2308_, lean_object* v_usedLetOnly_2309_, lean_object* v_skipConstInApp_2310_, lean_object* v_skipInstances_2311_, lean_object* v_x_2312_, lean_object* v_x_2313_, lean_object* v_body_2314_, lean_object* v_x_2315_, lean_object* v___y_2316_){
_start:
{
uint8_t v_usedLetOnly_boxed_2317_; uint8_t v_skipConstInApp_boxed_2318_; uint8_t v_skipInstances_boxed_2319_; lean_object* v_res_2320_; 
v_usedLetOnly_boxed_2317_ = lean_unbox(v_usedLetOnly_2309_);
v_skipConstInApp_boxed_2318_ = lean_unbox(v_skipConstInApp_2310_);
v_skipInstances_boxed_2319_ = lean_unbox(v_skipInstances_2311_);
v_res_2320_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0(v_fvars_2303_, v_inst_2304_, v_inst_2305_, v_inst_2306_, v_pre_2307_, v_post_2308_, v_usedLetOnly_boxed_2317_, v_skipConstInApp_boxed_2318_, v_skipInstances_boxed_2319_, v_x_2312_, v_x_2313_, v_body_2314_, v_x_2315_, v___y_2316_);
lean_dec(v___y_2316_);
return v_res_2320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(lean_object* v_inst_2321_, lean_object* v_inst_2322_, lean_object* v_inst_2323_, lean_object* v_pre_2324_, lean_object* v_post_2325_, uint8_t v_usedLetOnly_2326_, uint8_t v_skipConstInApp_2327_, uint8_t v_skipInstances_2328_, lean_object* v_x_2329_, lean_object* v_x_2330_, lean_object* v_fvars_2331_, lean_object* v_e_2332_, lean_object* v_a_2333_){
_start:
{
lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___f_2338_; lean_object* v___f_2339_; lean_object* v___x_2340_; 
v___x_2334_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2335_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref(v_inst_2321_);
v___x_2336_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2329_, v___x_2334_, v___x_2335_, v_inst_2321_);
v___x_2337_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2329_, v___x_2334_, v___x_2335_);
lean_inc_ref_n(v_inst_2323_, 2);
lean_inc_ref(v___x_2337_);
v___f_2338_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2338_, 0, v___x_2337_);
lean_closure_set(v___f_2338_, 1, v_inst_2323_);
v___f_2339_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2339_, 0, v___x_2337_);
lean_closure_set(v___f_2339_, 1, v_inst_2323_);
v___x_2340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2340_, 0, v___f_2338_);
lean_ctor_set(v___x_2340_, 1, v___f_2339_);
if (lean_obj_tag(v_e_2332_) == 6)
{
lean_object* v_binderName_2341_; lean_object* v_binderType_2342_; lean_object* v_body_2343_; uint8_t v_binderInfo_2344_; lean_object* v_toBind_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2348_; lean_object* v___f_2349_; lean_object* v___x_2350_; lean_object* v___f_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; 
v_binderName_2341_ = lean_ctor_get(v_e_2332_, 0);
lean_inc(v_binderName_2341_);
v_binderType_2342_ = lean_ctor_get(v_e_2332_, 1);
lean_inc_ref(v_binderType_2342_);
v_body_2343_ = lean_ctor_get(v_e_2332_, 2);
lean_inc_ref(v_body_2343_);
v_binderInfo_2344_ = lean_ctor_get_uint8(v_e_2332_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_2332_, 3);
v_toBind_2345_ = lean_ctor_get(v_inst_2321_, 1);
lean_inc(v_toBind_2345_);
v___x_2346_ = lean_box(v_usedLetOnly_2326_);
v___x_2347_ = lean_box(v_skipConstInApp_2327_);
v___x_2348_ = lean_box(v_skipInstances_2328_);
lean_inc(v_x_2330_);
lean_inc(v_post_2325_);
lean_inc(v_pre_2324_);
lean_inc_ref(v_inst_2323_);
lean_inc(v_inst_2322_);
lean_inc_ref(v_inst_2321_);
lean_inc_ref(v_fvars_2331_);
v___f_2349_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__0___boxed), 14, 12);
lean_closure_set(v___f_2349_, 0, v_fvars_2331_);
lean_closure_set(v___f_2349_, 1, v_inst_2321_);
lean_closure_set(v___f_2349_, 2, v_inst_2322_);
lean_closure_set(v___f_2349_, 3, v_inst_2323_);
lean_closure_set(v___f_2349_, 4, v_pre_2324_);
lean_closure_set(v___f_2349_, 5, v_post_2325_);
lean_closure_set(v___f_2349_, 6, v___x_2346_);
lean_closure_set(v___f_2349_, 7, v___x_2347_);
lean_closure_set(v___f_2349_, 8, v___x_2348_);
lean_closure_set(v___f_2349_, 9, v_x_2329_);
lean_closure_set(v___f_2349_, 10, v_x_2330_);
lean_closure_set(v___f_2349_, 11, v_body_2343_);
v___x_2350_ = lean_box(v_binderInfo_2344_);
lean_inc(v_a_2333_);
v___f_2351_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_2351_, 0, v___x_2340_);
lean_closure_set(v___f_2351_, 1, v___x_2336_);
lean_closure_set(v___f_2351_, 2, v_binderName_2341_);
lean_closure_set(v___f_2351_, 3, v___x_2350_);
lean_closure_set(v___f_2351_, 4, v___f_2349_);
lean_closure_set(v___f_2351_, 5, v_a_2333_);
v___x_2352_ = lean_expr_instantiate_rev(v_binderType_2342_, v_fvars_2331_);
lean_dec_ref(v_fvars_2331_);
lean_dec_ref(v_binderType_2342_);
v___x_2353_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2321_, v_inst_2322_, v_inst_2323_, v_pre_2324_, v_post_2325_, v_usedLetOnly_2326_, v_skipConstInApp_2327_, v_skipInstances_2328_, v_x_2329_, v_x_2330_, v___x_2352_, v_a_2333_);
v___x_2354_ = lean_apply_4(v_toBind_2345_, lean_box(0), lean_box(0), v___x_2353_, v___f_2351_);
return v___x_2354_;
}
else
{
lean_object* v_toBind_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___f_2359_; lean_object* v___x_2360_; lean_object* v___f_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; 
lean_dec_ref_known(v___x_2340_, 2);
lean_dec_ref(v___x_2336_);
v_toBind_2355_ = lean_ctor_get(v_inst_2321_, 1);
lean_inc_n(v_toBind_2355_, 2);
v___x_2356_ = lean_box(v_usedLetOnly_2326_);
v___x_2357_ = lean_box(v_skipConstInApp_2327_);
v___x_2358_ = lean_box(v_skipInstances_2328_);
lean_inc(v_a_2333_);
lean_inc(v_x_2330_);
lean_inc(v_post_2325_);
lean_inc(v_pre_2324_);
lean_inc_ref(v_inst_2323_);
lean_inc_n(v_inst_2322_, 2);
lean_inc_ref(v_inst_2321_);
v___f_2359_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed), 12, 11);
lean_closure_set(v___f_2359_, 0, v_inst_2321_);
lean_closure_set(v___f_2359_, 1, v_inst_2322_);
lean_closure_set(v___f_2359_, 2, v_inst_2323_);
lean_closure_set(v___f_2359_, 3, v_pre_2324_);
lean_closure_set(v___f_2359_, 4, v_post_2325_);
lean_closure_set(v___f_2359_, 5, v___x_2356_);
lean_closure_set(v___f_2359_, 6, v___x_2357_);
lean_closure_set(v___f_2359_, 7, v___x_2358_);
lean_closure_set(v___f_2359_, 8, v_x_2329_);
lean_closure_set(v___f_2359_, 9, v_x_2330_);
lean_closure_set(v___f_2359_, 10, v_a_2333_);
v___x_2360_ = lean_box(v_usedLetOnly_2326_);
lean_inc_ref(v_fvars_2331_);
v___f_2361_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_2361_, 0, v_fvars_2331_);
lean_closure_set(v___f_2361_, 1, v___x_2360_);
lean_closure_set(v___f_2361_, 2, v_inst_2322_);
lean_closure_set(v___f_2361_, 3, v_toBind_2355_);
lean_closure_set(v___f_2361_, 4, v___f_2359_);
v___x_2362_ = lean_expr_instantiate_rev(v_e_2332_, v_fvars_2331_);
lean_dec_ref(v_fvars_2331_);
lean_dec_ref(v_e_2332_);
v___x_2363_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2321_, v_inst_2322_, v_inst_2323_, v_pre_2324_, v_post_2325_, v_usedLetOnly_2326_, v_skipConstInApp_2327_, v_skipInstances_2328_, v_x_2329_, v_x_2330_, v___x_2362_, v_a_2333_);
v___x_2364_ = lean_apply_4(v_toBind_2355_, lean_box(0), lean_box(0), v___x_2363_, v___f_2361_);
return v___x_2364_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0(lean_object* v_fvars_2365_, lean_object* v_inst_2366_, lean_object* v_inst_2367_, lean_object* v_inst_2368_, lean_object* v_pre_2369_, lean_object* v_post_2370_, uint8_t v_usedLetOnly_2371_, uint8_t v_skipConstInApp_2372_, uint8_t v_skipInstances_2373_, lean_object* v_x_2374_, lean_object* v_x_2375_, lean_object* v_body_2376_, lean_object* v_x_2377_, lean_object* v___y_2378_){
_start:
{
lean_object* v___x_2379_; lean_object* v___x_2380_; 
v___x_2379_ = lean_array_push(v_fvars_2365_, v_x_2377_);
v___x_2380_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2366_, v_inst_2367_, v_inst_2368_, v_pre_2369_, v_post_2370_, v_usedLetOnly_2371_, v_skipConstInApp_2372_, v_skipInstances_2373_, v_x_2374_, v_x_2375_, v___x_2379_, v_body_2376_, v___y_2378_);
return v___x_2380_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0___boxed(lean_object* v_fvars_2381_, lean_object* v_inst_2382_, lean_object* v_inst_2383_, lean_object* v_inst_2384_, lean_object* v_pre_2385_, lean_object* v_post_2386_, lean_object* v_usedLetOnly_2387_, lean_object* v_skipConstInApp_2388_, lean_object* v_skipInstances_2389_, lean_object* v_x_2390_, lean_object* v_x_2391_, lean_object* v_body_2392_, lean_object* v_x_2393_, lean_object* v___y_2394_){
_start:
{
uint8_t v_usedLetOnly_boxed_2395_; uint8_t v_skipConstInApp_boxed_2396_; uint8_t v_skipInstances_boxed_2397_; lean_object* v_res_2398_; 
v_usedLetOnly_boxed_2395_ = lean_unbox(v_usedLetOnly_2387_);
v_skipConstInApp_boxed_2396_ = lean_unbox(v_skipConstInApp_2388_);
v_skipInstances_boxed_2397_ = lean_unbox(v_skipInstances_2389_);
v_res_2398_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0(v_fvars_2381_, v_inst_2382_, v_inst_2383_, v_inst_2384_, v_pre_2385_, v_post_2386_, v_usedLetOnly_boxed_2395_, v_skipConstInApp_boxed_2396_, v_skipInstances_boxed_2397_, v_x_2390_, v_x_2391_, v_body_2392_, v_x_2393_, v___y_2394_);
lean_dec(v___y_2394_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2(lean_object* v___x_2399_, lean_object* v___x_2400_, lean_object* v_declName_2401_, lean_object* v___f_2402_, uint8_t v_nondep_2403_, lean_object* v_a_2404_, lean_object* v_value_2405_, lean_object* v_fvars_2406_, lean_object* v_inst_2407_, lean_object* v_inst_2408_, lean_object* v_inst_2409_, lean_object* v_pre_2410_, lean_object* v_post_2411_, uint8_t v_usedLetOnly_2412_, uint8_t v_skipConstInApp_2413_, uint8_t v_skipInstances_2414_, lean_object* v_x_2415_, lean_object* v_x_2416_, lean_object* v_toBind_2417_, lean_object* v_a_2418_){
_start:
{
lean_object* v___x_2419_; lean_object* v___f_2420_; lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v___x_2423_; 
v___x_2419_ = lean_box(v_nondep_2403_);
lean_inc(v_a_2404_);
v___f_2420_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__1___boxed), 8, 7);
lean_closure_set(v___f_2420_, 0, v___x_2399_);
lean_closure_set(v___f_2420_, 1, v___x_2400_);
lean_closure_set(v___f_2420_, 2, v_declName_2401_);
lean_closure_set(v___f_2420_, 3, v_a_2418_);
lean_closure_set(v___f_2420_, 4, v___f_2402_);
lean_closure_set(v___f_2420_, 5, v___x_2419_);
lean_closure_set(v___f_2420_, 6, v_a_2404_);
v___x_2421_ = lean_expr_instantiate_rev(v_value_2405_, v_fvars_2406_);
v___x_2422_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2407_, v_inst_2408_, v_inst_2409_, v_pre_2410_, v_post_2411_, v_usedLetOnly_2412_, v_skipConstInApp_2413_, v_skipInstances_2414_, v_x_2415_, v_x_2416_, v___x_2421_, v_a_2404_);
v___x_2423_ = lean_apply_4(v_toBind_2417_, lean_box(0), lean_box(0), v___x_2422_, v___f_2420_);
return v___x_2423_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_2424_ = _args[0];
lean_object* v___x_2425_ = _args[1];
lean_object* v_declName_2426_ = _args[2];
lean_object* v___f_2427_ = _args[3];
lean_object* v_nondep_2428_ = _args[4];
lean_object* v_a_2429_ = _args[5];
lean_object* v_value_2430_ = _args[6];
lean_object* v_fvars_2431_ = _args[7];
lean_object* v_inst_2432_ = _args[8];
lean_object* v_inst_2433_ = _args[9];
lean_object* v_inst_2434_ = _args[10];
lean_object* v_pre_2435_ = _args[11];
lean_object* v_post_2436_ = _args[12];
lean_object* v_usedLetOnly_2437_ = _args[13];
lean_object* v_skipConstInApp_2438_ = _args[14];
lean_object* v_skipInstances_2439_ = _args[15];
lean_object* v_x_2440_ = _args[16];
lean_object* v_x_2441_ = _args[17];
lean_object* v_toBind_2442_ = _args[18];
lean_object* v_a_2443_ = _args[19];
_start:
{
uint8_t v_nondep_3760__boxed_2444_; uint8_t v_usedLetOnly_boxed_2445_; uint8_t v_skipConstInApp_boxed_2446_; uint8_t v_skipInstances_boxed_2447_; lean_object* v_res_2448_; 
v_nondep_3760__boxed_2444_ = lean_unbox(v_nondep_2428_);
v_usedLetOnly_boxed_2445_ = lean_unbox(v_usedLetOnly_2437_);
v_skipConstInApp_boxed_2446_ = lean_unbox(v_skipConstInApp_2438_);
v_skipInstances_boxed_2447_ = lean_unbox(v_skipInstances_2439_);
v_res_2448_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2(v___x_2424_, v___x_2425_, v_declName_2426_, v___f_2427_, v_nondep_3760__boxed_2444_, v_a_2429_, v_value_2430_, v_fvars_2431_, v_inst_2432_, v_inst_2433_, v_inst_2434_, v_pre_2435_, v_post_2436_, v_usedLetOnly_boxed_2445_, v_skipConstInApp_boxed_2446_, v_skipInstances_boxed_2447_, v_x_2440_, v_x_2441_, v_toBind_2442_, v_a_2443_);
lean_dec_ref(v_fvars_2431_);
lean_dec_ref(v_value_2430_);
lean_dec(v_a_2429_);
return v_res_2448_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(lean_object* v_inst_2449_, lean_object* v_inst_2450_, lean_object* v_inst_2451_, lean_object* v_pre_2452_, lean_object* v_post_2453_, uint8_t v_usedLetOnly_2454_, uint8_t v_skipConstInApp_2455_, uint8_t v_skipInstances_2456_, lean_object* v_x_2457_, lean_object* v_x_2458_, lean_object* v_fvars_2459_, lean_object* v_e_2460_, lean_object* v_a_2461_){
_start:
{
lean_object* v___x_2462_; lean_object* v___x_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v___f_2466_; lean_object* v___f_2467_; lean_object* v___x_2468_; 
v___x_2462_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2463_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref(v_inst_2449_);
v___x_2464_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2457_, v___x_2462_, v___x_2463_, v_inst_2449_);
v___x_2465_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2457_, v___x_2462_, v___x_2463_);
lean_inc_ref_n(v_inst_2451_, 2);
lean_inc_ref(v___x_2465_);
v___f_2466_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2466_, 0, v___x_2465_);
lean_closure_set(v___f_2466_, 1, v_inst_2451_);
v___f_2467_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2467_, 0, v___x_2465_);
lean_closure_set(v___f_2467_, 1, v_inst_2451_);
v___x_2468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2468_, 0, v___f_2466_);
lean_ctor_set(v___x_2468_, 1, v___f_2467_);
if (lean_obj_tag(v_e_2460_) == 8)
{
lean_object* v_declName_2469_; lean_object* v_type_2470_; lean_object* v_value_2471_; lean_object* v_body_2472_; uint8_t v_nondep_2473_; lean_object* v_toBind_2474_; lean_object* v___x_2475_; lean_object* v___x_2476_; lean_object* v___x_2477_; lean_object* v___f_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; lean_object* v___x_2482_; lean_object* v___f_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; 
v_declName_2469_ = lean_ctor_get(v_e_2460_, 0);
lean_inc(v_declName_2469_);
v_type_2470_ = lean_ctor_get(v_e_2460_, 1);
lean_inc_ref(v_type_2470_);
v_value_2471_ = lean_ctor_get(v_e_2460_, 2);
lean_inc_ref(v_value_2471_);
v_body_2472_ = lean_ctor_get(v_e_2460_, 3);
lean_inc_ref(v_body_2472_);
v_nondep_2473_ = lean_ctor_get_uint8(v_e_2460_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_2460_, 4);
v_toBind_2474_ = lean_ctor_get(v_inst_2449_, 1);
lean_inc_n(v_toBind_2474_, 2);
v___x_2475_ = lean_box(v_usedLetOnly_2454_);
v___x_2476_ = lean_box(v_skipConstInApp_2455_);
v___x_2477_ = lean_box(v_skipInstances_2456_);
lean_inc_n(v_x_2458_, 2);
lean_inc_n(v_post_2453_, 2);
lean_inc_n(v_pre_2452_, 2);
lean_inc_ref_n(v_inst_2451_, 2);
lean_inc_n(v_inst_2450_, 2);
lean_inc_ref_n(v_inst_2449_, 2);
lean_inc_ref_n(v_fvars_2459_, 2);
v___f_2478_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__0___boxed), 14, 12);
lean_closure_set(v___f_2478_, 0, v_fvars_2459_);
lean_closure_set(v___f_2478_, 1, v_inst_2449_);
lean_closure_set(v___f_2478_, 2, v_inst_2450_);
lean_closure_set(v___f_2478_, 3, v_inst_2451_);
lean_closure_set(v___f_2478_, 4, v_pre_2452_);
lean_closure_set(v___f_2478_, 5, v_post_2453_);
lean_closure_set(v___f_2478_, 6, v___x_2475_);
lean_closure_set(v___f_2478_, 7, v___x_2476_);
lean_closure_set(v___f_2478_, 8, v___x_2477_);
lean_closure_set(v___f_2478_, 9, v_x_2457_);
lean_closure_set(v___f_2478_, 10, v_x_2458_);
lean_closure_set(v___f_2478_, 11, v_body_2472_);
v___x_2479_ = lean_box(v_nondep_2473_);
v___x_2480_ = lean_box(v_usedLetOnly_2454_);
v___x_2481_ = lean_box(v_skipConstInApp_2455_);
v___x_2482_ = lean_box(v_skipInstances_2456_);
lean_inc(v_a_2461_);
v___f_2483_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__2___boxed), 20, 19);
lean_closure_set(v___f_2483_, 0, v___x_2468_);
lean_closure_set(v___f_2483_, 1, v___x_2464_);
lean_closure_set(v___f_2483_, 2, v_declName_2469_);
lean_closure_set(v___f_2483_, 3, v___f_2478_);
lean_closure_set(v___f_2483_, 4, v___x_2479_);
lean_closure_set(v___f_2483_, 5, v_a_2461_);
lean_closure_set(v___f_2483_, 6, v_value_2471_);
lean_closure_set(v___f_2483_, 7, v_fvars_2459_);
lean_closure_set(v___f_2483_, 8, v_inst_2449_);
lean_closure_set(v___f_2483_, 9, v_inst_2450_);
lean_closure_set(v___f_2483_, 10, v_inst_2451_);
lean_closure_set(v___f_2483_, 11, v_pre_2452_);
lean_closure_set(v___f_2483_, 12, v_post_2453_);
lean_closure_set(v___f_2483_, 13, v___x_2480_);
lean_closure_set(v___f_2483_, 14, v___x_2481_);
lean_closure_set(v___f_2483_, 15, v___x_2482_);
lean_closure_set(v___f_2483_, 16, v_x_2457_);
lean_closure_set(v___f_2483_, 17, v_x_2458_);
lean_closure_set(v___f_2483_, 18, v_toBind_2474_);
v___x_2484_ = lean_expr_instantiate_rev(v_type_2470_, v_fvars_2459_);
lean_dec_ref(v_fvars_2459_);
lean_dec_ref(v_type_2470_);
v___x_2485_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2449_, v_inst_2450_, v_inst_2451_, v_pre_2452_, v_post_2453_, v_usedLetOnly_2454_, v_skipConstInApp_2455_, v_skipInstances_2456_, v_x_2457_, v_x_2458_, v___x_2484_, v_a_2461_);
v___x_2486_ = lean_apply_4(v_toBind_2474_, lean_box(0), lean_box(0), v___x_2485_, v___f_2483_);
return v___x_2486_;
}
else
{
lean_object* v_toBind_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___f_2491_; lean_object* v___x_2492_; lean_object* v___f_2493_; lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v___x_2496_; 
lean_dec_ref_known(v___x_2468_, 2);
lean_dec_ref(v___x_2464_);
v_toBind_2487_ = lean_ctor_get(v_inst_2449_, 1);
lean_inc_n(v_toBind_2487_, 2);
v___x_2488_ = lean_box(v_usedLetOnly_2454_);
v___x_2489_ = lean_box(v_skipConstInApp_2455_);
v___x_2490_ = lean_box(v_skipInstances_2456_);
lean_inc(v_a_2461_);
lean_inc(v_x_2458_);
lean_inc(v_post_2453_);
lean_inc(v_pre_2452_);
lean_inc_ref(v_inst_2451_);
lean_inc_n(v_inst_2450_, 2);
lean_inc_ref(v_inst_2449_);
v___f_2491_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3___boxed), 12, 11);
lean_closure_set(v___f_2491_, 0, v_inst_2449_);
lean_closure_set(v___f_2491_, 1, v_inst_2450_);
lean_closure_set(v___f_2491_, 2, v_inst_2451_);
lean_closure_set(v___f_2491_, 3, v_pre_2452_);
lean_closure_set(v___f_2491_, 4, v_post_2453_);
lean_closure_set(v___f_2491_, 5, v___x_2488_);
lean_closure_set(v___f_2491_, 6, v___x_2489_);
lean_closure_set(v___f_2491_, 7, v___x_2490_);
lean_closure_set(v___f_2491_, 8, v_x_2457_);
lean_closure_set(v___f_2491_, 9, v_x_2458_);
lean_closure_set(v___f_2491_, 10, v_a_2461_);
v___x_2492_ = lean_box(v_usedLetOnly_2454_);
lean_inc_ref(v_fvars_2459_);
v___f_2493_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__4___boxed), 6, 5);
lean_closure_set(v___f_2493_, 0, v_fvars_2459_);
lean_closure_set(v___f_2493_, 1, v___x_2492_);
lean_closure_set(v___f_2493_, 2, v_inst_2450_);
lean_closure_set(v___f_2493_, 3, v_toBind_2487_);
lean_closure_set(v___f_2493_, 4, v___f_2491_);
v___x_2494_ = lean_expr_instantiate_rev(v_e_2460_, v_fvars_2459_);
lean_dec_ref(v_fvars_2459_);
lean_dec_ref(v_e_2460_);
v___x_2495_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2449_, v_inst_2450_, v_inst_2451_, v_pre_2452_, v_post_2453_, v_usedLetOnly_2454_, v_skipConstInApp_2455_, v_skipInstances_2456_, v_x_2457_, v_x_2458_, v___x_2494_, v_a_2461_);
v___x_2496_ = lean_apply_4(v_toBind_2487_, lean_box(0), lean_box(0), v___x_2495_, v___f_2493_);
return v___x_2496_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9(lean_object* v_expr_2497_, lean_object* v_data_2498_, lean_object* v_inst_2499_, lean_object* v_inst_2500_, lean_object* v_inst_2501_, lean_object* v_pre_2502_, lean_object* v_post_2503_, uint8_t v_usedLetOnly_2504_, uint8_t v_skipConstInApp_2505_, uint8_t v_skipInstances_2506_, lean_object* v_x_2507_, lean_object* v_x_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v_a_2511_){
_start:
{
size_t v___x_2512_; size_t v___x_2513_; uint8_t v___x_2514_; 
v___x_2512_ = lean_ptr_addr(v_expr_2497_);
v___x_2513_ = lean_ptr_addr(v_a_2511_);
v___x_2514_ = lean_usize_dec_eq(v___x_2512_, v___x_2513_);
if (v___x_2514_ == 0)
{
lean_object* v___x_2515_; lean_object* v___x_2516_; 
lean_dec_ref(v___y_2510_);
v___x_2515_ = l_Lean_Expr_mdata___override(v_data_2498_, v_a_2511_);
v___x_2516_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2499_, v_inst_2500_, v_inst_2501_, v_pre_2502_, v_post_2503_, v_usedLetOnly_2504_, v_skipConstInApp_2505_, v_skipInstances_2506_, v_x_2507_, v_x_2508_, v___x_2515_, v___y_2509_);
return v___x_2516_;
}
else
{
lean_object* v___x_2517_; 
lean_dec_ref(v_a_2511_);
lean_dec(v_data_2498_);
v___x_2517_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2499_, v_inst_2500_, v_inst_2501_, v_pre_2502_, v_post_2503_, v_usedLetOnly_2504_, v_skipConstInApp_2505_, v_skipInstances_2506_, v_x_2507_, v_x_2508_, v___y_2510_, v___y_2509_);
return v___x_2517_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9___boxed(lean_object* v_expr_2518_, lean_object* v_data_2519_, lean_object* v_inst_2520_, lean_object* v_inst_2521_, lean_object* v_inst_2522_, lean_object* v_pre_2523_, lean_object* v_post_2524_, lean_object* v_usedLetOnly_2525_, lean_object* v_skipConstInApp_2526_, lean_object* v_skipInstances_2527_, lean_object* v_x_2528_, lean_object* v_x_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v_a_2532_){
_start:
{
uint8_t v_usedLetOnly_boxed_2533_; uint8_t v_skipConstInApp_boxed_2534_; uint8_t v_skipInstances_boxed_2535_; lean_object* v_res_2536_; 
v_usedLetOnly_boxed_2533_ = lean_unbox(v_usedLetOnly_2525_);
v_skipConstInApp_boxed_2534_ = lean_unbox(v_skipConstInApp_2526_);
v_skipInstances_boxed_2535_ = lean_unbox(v_skipInstances_2527_);
v_res_2536_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9(v_expr_2518_, v_data_2519_, v_inst_2520_, v_inst_2521_, v_inst_2522_, v_pre_2523_, v_post_2524_, v_usedLetOnly_boxed_2533_, v_skipConstInApp_boxed_2534_, v_skipInstances_boxed_2535_, v_x_2528_, v_x_2529_, v___y_2530_, v___y_2531_, v_a_2532_);
lean_dec(v___y_2530_);
lean_dec_ref(v_expr_2518_);
return v_res_2536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8(lean_object* v_struct_2537_, lean_object* v_typeName_2538_, lean_object* v_idx_2539_, lean_object* v_inst_2540_, lean_object* v_inst_2541_, lean_object* v_inst_2542_, lean_object* v_pre_2543_, lean_object* v_post_2544_, uint8_t v_usedLetOnly_2545_, uint8_t v_skipConstInApp_2546_, uint8_t v_skipInstances_2547_, lean_object* v_x_2548_, lean_object* v_x_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v_a_2552_){
_start:
{
size_t v___x_2553_; size_t v___x_2554_; uint8_t v___x_2555_; 
v___x_2553_ = lean_ptr_addr(v_struct_2537_);
v___x_2554_ = lean_ptr_addr(v_a_2552_);
v___x_2555_ = lean_usize_dec_eq(v___x_2553_, v___x_2554_);
if (v___x_2555_ == 0)
{
lean_object* v___x_2556_; lean_object* v___x_2557_; 
lean_dec_ref(v___y_2551_);
v___x_2556_ = l_Lean_Expr_proj___override(v_typeName_2538_, v_idx_2539_, v_a_2552_);
v___x_2557_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2540_, v_inst_2541_, v_inst_2542_, v_pre_2543_, v_post_2544_, v_usedLetOnly_2545_, v_skipConstInApp_2546_, v_skipInstances_2547_, v_x_2548_, v_x_2549_, v___x_2556_, v___y_2550_);
return v___x_2557_;
}
else
{
lean_object* v___x_2558_; 
lean_dec_ref(v_a_2552_);
lean_dec(v_idx_2539_);
lean_dec(v_typeName_2538_);
v___x_2558_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2540_, v_inst_2541_, v_inst_2542_, v_pre_2543_, v_post_2544_, v_usedLetOnly_2545_, v_skipConstInApp_2546_, v_skipInstances_2547_, v_x_2548_, v_x_2549_, v___y_2551_, v___y_2550_);
return v___x_2558_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8___boxed(lean_object* v_struct_2559_, lean_object* v_typeName_2560_, lean_object* v_idx_2561_, lean_object* v_inst_2562_, lean_object* v_inst_2563_, lean_object* v_inst_2564_, lean_object* v_pre_2565_, lean_object* v_post_2566_, lean_object* v_usedLetOnly_2567_, lean_object* v_skipConstInApp_2568_, lean_object* v_skipInstances_2569_, lean_object* v_x_2570_, lean_object* v_x_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v_a_2574_){
_start:
{
uint8_t v_usedLetOnly_boxed_2575_; uint8_t v_skipConstInApp_boxed_2576_; uint8_t v_skipInstances_boxed_2577_; lean_object* v_res_2578_; 
v_usedLetOnly_boxed_2575_ = lean_unbox(v_usedLetOnly_2567_);
v_skipConstInApp_boxed_2576_ = lean_unbox(v_skipConstInApp_2568_);
v_skipInstances_boxed_2577_ = lean_unbox(v_skipInstances_2569_);
v_res_2578_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8(v_struct_2559_, v_typeName_2560_, v_idx_2561_, v_inst_2562_, v_inst_2563_, v_inst_2564_, v_pre_2565_, v_post_2566_, v_usedLetOnly_boxed_2575_, v_skipConstInApp_boxed_2576_, v_skipInstances_boxed_2577_, v_x_2570_, v_x_2571_, v___y_2572_, v___y_2573_, v_a_2574_);
lean_dec(v___y_2572_);
lean_dec_ref(v_struct_2559_);
return v_res_2578_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10(lean_object* v_toApplicative_2579_, lean_object* v_inst_2580_, lean_object* v_inst_2581_, lean_object* v_inst_2582_, lean_object* v_pre_2583_, lean_object* v_post_2584_, uint8_t v_usedLetOnly_2585_, uint8_t v_skipConstInApp_2586_, uint8_t v_skipInstances_2587_, lean_object* v_x_2588_, lean_object* v_x_2589_, lean_object* v___y_2590_, lean_object* v_toBind_2591_, lean_object* v___x_2592_, lean_object* v___f_2593_, lean_object* v_e_2594_, lean_object* v_a_2595_){
_start:
{
lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v_f_2603_; lean_object* v_args_2604_; lean_object* v___y_2605_; lean_object* v___y_2616_; 
switch(lean_obj_tag(v_a_2595_))
{
case 0:
{
lean_object* v_e_2646_; lean_object* v_toPure_2647_; lean_object* v___x_2648_; 
lean_dec_ref(v_e_2594_);
lean_dec(v___f_2593_);
lean_dec_ref(v___x_2592_);
lean_dec(v_toBind_2591_);
lean_dec(v_x_2589_);
lean_dec(v_post_2584_);
lean_dec(v_pre_2583_);
lean_dec_ref(v_inst_2582_);
lean_dec(v_inst_2581_);
lean_dec_ref(v_inst_2580_);
v_e_2646_ = lean_ctor_get(v_a_2595_, 0);
lean_inc_ref(v_e_2646_);
lean_dec_ref_known(v_a_2595_, 1);
v_toPure_2647_ = lean_ctor_get(v_toApplicative_2579_, 1);
lean_inc(v_toPure_2647_);
lean_dec_ref(v_toApplicative_2579_);
v___x_2648_ = lean_apply_2(v_toPure_2647_, lean_box(0), v_e_2646_);
return v___x_2648_;
}
case 1:
{
lean_object* v_e_2649_; lean_object* v___x_2650_; 
lean_dec_ref(v_e_2594_);
lean_dec(v___f_2593_);
lean_dec_ref(v___x_2592_);
lean_dec(v_toBind_2591_);
lean_dec_ref(v_toApplicative_2579_);
v_e_2649_ = lean_ctor_get(v_a_2595_, 0);
lean_inc_ref(v_e_2649_);
lean_dec_ref_known(v_a_2595_, 1);
v___x_2650_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2580_, v_inst_2581_, v_inst_2582_, v_pre_2583_, v_post_2584_, v_usedLetOnly_2585_, v_skipConstInApp_2586_, v_skipInstances_2587_, v_x_2588_, v_x_2589_, v_e_2649_, v___y_2590_);
return v___x_2650_;
}
default: 
{
lean_object* v_e_x3f_2651_; 
v_e_x3f_2651_ = lean_ctor_get(v_a_2595_, 0);
lean_inc(v_e_x3f_2651_);
lean_dec_ref_known(v_a_2595_, 1);
if (lean_obj_tag(v_e_x3f_2651_) == 0)
{
v___y_2616_ = v_e_2594_;
goto v___jp_2615_;
}
else
{
lean_object* v_val_2652_; 
lean_dec_ref(v_e_2594_);
v_val_2652_ = lean_ctor_get(v_e_x3f_2651_, 0);
lean_inc(v_val_2652_);
lean_dec_ref_known(v_e_x3f_2651_, 1);
v___y_2616_ = v_val_2652_;
goto v___jp_2615_;
}
}
}
v___jp_2596_:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; 
v___x_2600_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2580_, v_inst_2581_, v_inst_2582_, v_pre_2583_, v_post_2584_, v_usedLetOnly_2585_, v_skipConstInApp_2586_, v_skipInstances_2587_, v_x_2588_, v_x_2589_, v___y_2599_, v___y_2598_);
v___x_2601_ = lean_apply_4(v_toBind_2591_, lean_box(0), lean_box(0), v___x_2600_, v___y_2597_);
return v___x_2601_;
}
v___jp_2602_:
{
lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v___x_2608_; lean_object* v___f_2609_; lean_object* v___f_2610_; 
v___x_2606_ = lean_box(v_skipInstances_2587_);
v___x_2607_ = lean_box(v_usedLetOnly_2585_);
v___x_2608_ = lean_box(v_skipConstInApp_2586_);
lean_inc_ref(v_toApplicative_2579_);
lean_inc(v_toBind_2591_);
lean_inc(v_x_2589_);
lean_inc(v_post_2584_);
lean_inc(v_pre_2583_);
lean_inc_ref(v_inst_2582_);
lean_inc(v_inst_2581_);
lean_inc_ref(v_inst_2580_);
v___f_2609_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__6___boxed), 17, 15);
lean_closure_set(v___f_2609_, 0, v___x_2606_);
lean_closure_set(v___f_2609_, 1, v_inst_2580_);
lean_closure_set(v___f_2609_, 2, v_inst_2581_);
lean_closure_set(v___f_2609_, 3, v_inst_2582_);
lean_closure_set(v___f_2609_, 4, v_pre_2583_);
lean_closure_set(v___f_2609_, 5, v_post_2584_);
lean_closure_set(v___f_2609_, 6, v___x_2607_);
lean_closure_set(v___f_2609_, 7, v___x_2608_);
lean_closure_set(v___f_2609_, 8, v_x_2588_);
lean_closure_set(v___f_2609_, 9, v_x_2589_);
lean_closure_set(v___f_2609_, 10, v_args_2604_);
lean_closure_set(v___f_2609_, 11, v___x_2592_);
lean_closure_set(v___f_2609_, 12, v_toBind_2591_);
lean_closure_set(v___f_2609_, 13, v_toApplicative_2579_);
lean_closure_set(v___f_2609_, 14, v___f_2593_);
lean_inc(v___y_2605_);
v___f_2610_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__7___boxed), 3, 2);
lean_closure_set(v___f_2610_, 0, v___f_2609_);
lean_closure_set(v___f_2610_, 1, v___y_2605_);
if (v_skipConstInApp_2586_ == 0)
{
lean_dec_ref(v_toApplicative_2579_);
v___y_2597_ = v___f_2610_;
v___y_2598_ = v___y_2605_;
v___y_2599_ = v_f_2603_;
goto v___jp_2596_;
}
else
{
uint8_t v___x_2611_; 
v___x_2611_ = l_Lean_Expr_isConst(v_f_2603_);
if (v___x_2611_ == 0)
{
lean_dec_ref(v_toApplicative_2579_);
v___y_2597_ = v___f_2610_;
v___y_2598_ = v___y_2605_;
v___y_2599_ = v_f_2603_;
goto v___jp_2596_;
}
else
{
lean_object* v_toPure_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; 
lean_dec(v_x_2589_);
lean_dec(v_post_2584_);
lean_dec(v_pre_2583_);
lean_dec_ref(v_inst_2582_);
lean_dec(v_inst_2581_);
lean_dec_ref(v_inst_2580_);
v_toPure_2612_ = lean_ctor_get(v_toApplicative_2579_, 1);
lean_inc(v_toPure_2612_);
lean_dec_ref(v_toApplicative_2579_);
v___x_2613_ = lean_apply_2(v_toPure_2612_, lean_box(0), v_f_2603_);
v___x_2614_ = lean_apply_4(v_toBind_2591_, lean_box(0), lean_box(0), v___x_2613_, v___f_2610_);
return v___x_2614_;
}
}
}
v___jp_2615_:
{
switch(lean_obj_tag(v___y_2616_))
{
case 7:
{
lean_object* v___x_2617_; lean_object* v___x_2618_; 
lean_dec(v___f_2593_);
lean_dec_ref(v___x_2592_);
lean_dec(v_toBind_2591_);
lean_dec_ref(v_toApplicative_2579_);
v___x_2617_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_2618_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_2580_, v_inst_2581_, v_inst_2582_, v_pre_2583_, v_post_2584_, v_usedLetOnly_2585_, v_skipConstInApp_2586_, v_skipInstances_2587_, v_x_2588_, v_x_2589_, v___x_2617_, v___y_2616_, v___y_2590_);
return v___x_2618_;
}
case 6:
{
lean_object* v___x_2619_; lean_object* v___x_2620_; 
lean_dec(v___f_2593_);
lean_dec_ref(v___x_2592_);
lean_dec(v_toBind_2591_);
lean_dec_ref(v_toApplicative_2579_);
v___x_2619_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_2620_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2580_, v_inst_2581_, v_inst_2582_, v_pre_2583_, v_post_2584_, v_usedLetOnly_2585_, v_skipConstInApp_2586_, v_skipInstances_2587_, v_x_2588_, v_x_2589_, v___x_2619_, v___y_2616_, v___y_2590_);
return v___x_2620_;
}
case 8:
{
lean_object* v___x_2621_; lean_object* v___x_2622_; 
lean_dec(v___f_2593_);
lean_dec_ref(v___x_2592_);
lean_dec(v_toBind_2591_);
lean_dec_ref(v_toApplicative_2579_);
v___x_2621_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_2622_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2580_, v_inst_2581_, v_inst_2582_, v_pre_2583_, v_post_2584_, v_usedLetOnly_2585_, v_skipConstInApp_2586_, v_skipInstances_2587_, v_x_2588_, v_x_2589_, v___x_2621_, v___y_2616_, v___y_2590_);
return v___x_2622_;
}
case 5:
{
lean_object* v___x_2623_; uint8_t v___x_2624_; 
v___x_2623_ = l_Lean_Expr_getAppFn(v___y_2616_);
v___x_2624_ = l_Lean_Expr_isApp(v___y_2616_);
if (v___x_2624_ == 0)
{
lean_object* v___x_2625_; 
lean_dec_ref_known(v___y_2616_, 2);
v___x_2625_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v_f_2603_ = v___x_2623_;
v_args_2604_ = v___x_2625_;
v___y_2605_ = v___y_2590_;
goto v___jp_2602_;
}
else
{
lean_object* v___x_2626_; lean_object* v___x_2627_; 
v___x_2626_ = l_Lean_Expr_getAppNumArgs(v___y_2616_);
v___x_2627_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2626_, v___y_2616_);
lean_dec_ref_known(v___y_2616_, 2);
lean_dec(v___x_2626_);
v_f_2603_ = v___x_2623_;
v_args_2604_ = v___x_2627_;
v___y_2605_ = v___y_2590_;
goto v___jp_2602_;
}
}
case 10:
{
lean_object* v_data_2628_; lean_object* v_expr_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___f_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
lean_dec(v___f_2593_);
lean_dec_ref(v___x_2592_);
lean_dec_ref(v_toApplicative_2579_);
v_data_2628_ = lean_ctor_get(v___y_2616_, 0);
lean_inc(v_data_2628_);
v_expr_2629_ = lean_ctor_get(v___y_2616_, 1);
lean_inc_ref_n(v_expr_2629_, 2);
v___x_2630_ = lean_box(v_usedLetOnly_2585_);
v___x_2631_ = lean_box(v_skipConstInApp_2586_);
v___x_2632_ = lean_box(v_skipInstances_2587_);
lean_inc(v___y_2590_);
lean_inc(v_x_2589_);
lean_inc(v_post_2584_);
lean_inc(v_pre_2583_);
lean_inc_ref(v_inst_2582_);
lean_inc(v_inst_2581_);
lean_inc_ref(v_inst_2580_);
v___f_2633_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__9___boxed), 15, 14);
lean_closure_set(v___f_2633_, 0, v_expr_2629_);
lean_closure_set(v___f_2633_, 1, v_data_2628_);
lean_closure_set(v___f_2633_, 2, v_inst_2580_);
lean_closure_set(v___f_2633_, 3, v_inst_2581_);
lean_closure_set(v___f_2633_, 4, v_inst_2582_);
lean_closure_set(v___f_2633_, 5, v_pre_2583_);
lean_closure_set(v___f_2633_, 6, v_post_2584_);
lean_closure_set(v___f_2633_, 7, v___x_2630_);
lean_closure_set(v___f_2633_, 8, v___x_2631_);
lean_closure_set(v___f_2633_, 9, v___x_2632_);
lean_closure_set(v___f_2633_, 10, v_x_2588_);
lean_closure_set(v___f_2633_, 11, v_x_2589_);
lean_closure_set(v___f_2633_, 12, v___y_2590_);
lean_closure_set(v___f_2633_, 13, v___y_2616_);
v___x_2634_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2580_, v_inst_2581_, v_inst_2582_, v_pre_2583_, v_post_2584_, v_usedLetOnly_2585_, v_skipConstInApp_2586_, v_skipInstances_2587_, v_x_2588_, v_x_2589_, v_expr_2629_, v___y_2590_);
v___x_2635_ = lean_apply_4(v_toBind_2591_, lean_box(0), lean_box(0), v___x_2634_, v___f_2633_);
return v___x_2635_;
}
case 11:
{
lean_object* v_typeName_2636_; lean_object* v_idx_2637_; lean_object* v_struct_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___f_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; 
lean_dec(v___f_2593_);
lean_dec_ref(v___x_2592_);
lean_dec_ref(v_toApplicative_2579_);
v_typeName_2636_ = lean_ctor_get(v___y_2616_, 0);
lean_inc(v_typeName_2636_);
v_idx_2637_ = lean_ctor_get(v___y_2616_, 1);
lean_inc(v_idx_2637_);
v_struct_2638_ = lean_ctor_get(v___y_2616_, 2);
lean_inc_ref_n(v_struct_2638_, 2);
v___x_2639_ = lean_box(v_usedLetOnly_2585_);
v___x_2640_ = lean_box(v_skipConstInApp_2586_);
v___x_2641_ = lean_box(v_skipInstances_2587_);
lean_inc(v___y_2590_);
lean_inc(v_x_2589_);
lean_inc(v_post_2584_);
lean_inc(v_pre_2583_);
lean_inc_ref(v_inst_2582_);
lean_inc(v_inst_2581_);
lean_inc_ref(v_inst_2580_);
v___f_2642_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__8___boxed), 16, 15);
lean_closure_set(v___f_2642_, 0, v_struct_2638_);
lean_closure_set(v___f_2642_, 1, v_typeName_2636_);
lean_closure_set(v___f_2642_, 2, v_idx_2637_);
lean_closure_set(v___f_2642_, 3, v_inst_2580_);
lean_closure_set(v___f_2642_, 4, v_inst_2581_);
lean_closure_set(v___f_2642_, 5, v_inst_2582_);
lean_closure_set(v___f_2642_, 6, v_pre_2583_);
lean_closure_set(v___f_2642_, 7, v_post_2584_);
lean_closure_set(v___f_2642_, 8, v___x_2639_);
lean_closure_set(v___f_2642_, 9, v___x_2640_);
lean_closure_set(v___f_2642_, 10, v___x_2641_);
lean_closure_set(v___f_2642_, 11, v_x_2588_);
lean_closure_set(v___f_2642_, 12, v_x_2589_);
lean_closure_set(v___f_2642_, 13, v___y_2590_);
lean_closure_set(v___f_2642_, 14, v___y_2616_);
v___x_2643_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2580_, v_inst_2581_, v_inst_2582_, v_pre_2583_, v_post_2584_, v_usedLetOnly_2585_, v_skipConstInApp_2586_, v_skipInstances_2587_, v_x_2588_, v_x_2589_, v_struct_2638_, v___y_2590_);
v___x_2644_ = lean_apply_4(v_toBind_2591_, lean_box(0), lean_box(0), v___x_2643_, v___f_2642_);
return v___x_2644_;
}
default: 
{
lean_object* v___x_2645_; 
lean_dec(v___f_2593_);
lean_dec_ref(v___x_2592_);
lean_dec(v_toBind_2591_);
lean_dec_ref(v_toApplicative_2579_);
v___x_2645_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2580_, v_inst_2581_, v_inst_2582_, v_pre_2583_, v_post_2584_, v_usedLetOnly_2585_, v_skipConstInApp_2586_, v_skipInstances_2587_, v_x_2588_, v_x_2589_, v___y_2616_, v___y_2590_);
return v___x_2645_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10___boxed(lean_object** _args){
lean_object* v_toApplicative_2653_ = _args[0];
lean_object* v_inst_2654_ = _args[1];
lean_object* v_inst_2655_ = _args[2];
lean_object* v_inst_2656_ = _args[3];
lean_object* v_pre_2657_ = _args[4];
lean_object* v_post_2658_ = _args[5];
lean_object* v_usedLetOnly_2659_ = _args[6];
lean_object* v_skipConstInApp_2660_ = _args[7];
lean_object* v_skipInstances_2661_ = _args[8];
lean_object* v_x_2662_ = _args[9];
lean_object* v_x_2663_ = _args[10];
lean_object* v___y_2664_ = _args[11];
lean_object* v_toBind_2665_ = _args[12];
lean_object* v___x_2666_ = _args[13];
lean_object* v___f_2667_ = _args[14];
lean_object* v_e_2668_ = _args[15];
lean_object* v_a_2669_ = _args[16];
_start:
{
uint8_t v_usedLetOnly_boxed_2670_; uint8_t v_skipConstInApp_boxed_2671_; uint8_t v_skipInstances_boxed_2672_; lean_object* v_res_2673_; 
v_usedLetOnly_boxed_2670_ = lean_unbox(v_usedLetOnly_2659_);
v_skipConstInApp_boxed_2671_ = lean_unbox(v_skipConstInApp_2660_);
v_skipInstances_boxed_2672_ = lean_unbox(v_skipInstances_2661_);
v_res_2673_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10(v_toApplicative_2653_, v_inst_2654_, v_inst_2655_, v_inst_2656_, v_pre_2657_, v_post_2658_, v_usedLetOnly_boxed_2670_, v_skipConstInApp_boxed_2671_, v_skipInstances_boxed_2672_, v_x_2662_, v_x_2663_, v___y_2664_, v_toBind_2665_, v___x_2666_, v___f_2667_, v_e_2668_, v_a_2669_);
lean_dec(v___y_2664_);
return v_res_2673_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11(lean_object* v_toApplicative_2674_, lean_object* v_inst_2675_, lean_object* v_inst_2676_, lean_object* v_inst_2677_, lean_object* v_pre_2678_, lean_object* v_post_2679_, uint8_t v_usedLetOnly_2680_, uint8_t v_skipConstInApp_2681_, uint8_t v_skipInstances_2682_, lean_object* v_x_2683_, lean_object* v_x_2684_, lean_object* v_toBind_2685_, lean_object* v___x_2686_, lean_object* v___f_2687_, lean_object* v_e_2688_, lean_object* v_____r_2689_, lean_object* v___y_2690_){
_start:
{
lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___f_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; 
v___x_2691_ = lean_box(v_usedLetOnly_2680_);
v___x_2692_ = lean_box(v_skipConstInApp_2681_);
v___x_2693_ = lean_box(v_skipInstances_2682_);
lean_inc_ref(v_e_2688_);
lean_inc(v_toBind_2685_);
lean_inc(v___y_2690_);
lean_inc(v_pre_2678_);
v___f_2694_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__10___boxed), 17, 16);
lean_closure_set(v___f_2694_, 0, v_toApplicative_2674_);
lean_closure_set(v___f_2694_, 1, v_inst_2675_);
lean_closure_set(v___f_2694_, 2, v_inst_2676_);
lean_closure_set(v___f_2694_, 3, v_inst_2677_);
lean_closure_set(v___f_2694_, 4, v_pre_2678_);
lean_closure_set(v___f_2694_, 5, v_post_2679_);
lean_closure_set(v___f_2694_, 6, v___x_2691_);
lean_closure_set(v___f_2694_, 7, v___x_2692_);
lean_closure_set(v___f_2694_, 8, v___x_2693_);
lean_closure_set(v___f_2694_, 9, v_x_2683_);
lean_closure_set(v___f_2694_, 10, v_x_2684_);
lean_closure_set(v___f_2694_, 11, v___y_2690_);
lean_closure_set(v___f_2694_, 12, v_toBind_2685_);
lean_closure_set(v___f_2694_, 13, v___x_2686_);
lean_closure_set(v___f_2694_, 14, v___f_2687_);
lean_closure_set(v___f_2694_, 15, v_e_2688_);
v___x_2695_ = lean_apply_1(v_pre_2678_, v_e_2688_);
v___x_2696_ = lean_apply_4(v_toBind_2685_, lean_box(0), lean_box(0), v___x_2695_, v___f_2694_);
return v___x_2696_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_toApplicative_2697_ = _args[0];
lean_object* v_inst_2698_ = _args[1];
lean_object* v_inst_2699_ = _args[2];
lean_object* v_inst_2700_ = _args[3];
lean_object* v_pre_2701_ = _args[4];
lean_object* v_post_2702_ = _args[5];
lean_object* v_usedLetOnly_2703_ = _args[6];
lean_object* v_skipConstInApp_2704_ = _args[7];
lean_object* v_skipInstances_2705_ = _args[8];
lean_object* v_x_2706_ = _args[9];
lean_object* v_x_2707_ = _args[10];
lean_object* v_toBind_2708_ = _args[11];
lean_object* v___x_2709_ = _args[12];
lean_object* v___f_2710_ = _args[13];
lean_object* v_e_2711_ = _args[14];
lean_object* v_____r_2712_ = _args[15];
lean_object* v___y_2713_ = _args[16];
_start:
{
uint8_t v_usedLetOnly_boxed_2714_; uint8_t v_skipConstInApp_boxed_2715_; uint8_t v_skipInstances_boxed_2716_; lean_object* v_res_2717_; 
v_usedLetOnly_boxed_2714_ = lean_unbox(v_usedLetOnly_2703_);
v_skipConstInApp_boxed_2715_ = lean_unbox(v_skipConstInApp_2704_);
v_skipInstances_boxed_2716_ = lean_unbox(v_skipInstances_2705_);
v_res_2717_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11(v_toApplicative_2697_, v_inst_2698_, v_inst_2699_, v_inst_2700_, v_pre_2701_, v_post_2702_, v_usedLetOnly_boxed_2714_, v_skipConstInApp_boxed_2715_, v_skipInstances_boxed_2716_, v_x_2706_, v_x_2707_, v_toBind_2708_, v___x_2709_, v___f_2710_, v_e_2711_, v_____r_2712_, v___y_2713_);
lean_dec(v___y_2713_);
return v_res_2717_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(lean_object* v_inst_2718_, lean_object* v_inst_2719_, lean_object* v_inst_2720_, lean_object* v_pre_2721_, lean_object* v_post_2722_, uint8_t v_usedLetOnly_2723_, uint8_t v_skipConstInApp_2724_, uint8_t v_skipInstances_2725_, lean_object* v_x_2726_, lean_object* v_x_2727_, lean_object* v_e_2728_, lean_object* v_a_2729_){
_start:
{
lean_object* v___x_2730_; lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___f_2734_; lean_object* v___f_2735_; lean_object* v___x_2736_; lean_object* v_toApplicative_2737_; lean_object* v_toBind_2738_; lean_object* v___f_2739_; lean_object* v___f_2740_; lean_object* v___f_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; lean_object* v___f_2745_; lean_object* v___f_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; lean_object* v___x_2750_; 
v___x_2730_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__0));
v___x_2731_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___closed__1));
lean_inc_ref_n(v_inst_2718_, 2);
v___x_2732_ = l_Lean_MonadCacheT_instMonad___redArg(v_x_2726_, v___x_2730_, v___x_2731_, v_inst_2718_);
v___x_2733_ = l_Lean_MonadCacheT_instMonadControl___redArg(v_x_2726_, v___x_2730_, v___x_2731_);
lean_inc_ref_n(v_inst_2720_, 2);
lean_inc_ref(v___x_2733_);
v___f_2734_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2734_, 0, v___x_2733_);
lean_closure_set(v___f_2734_, 1, v_inst_2720_);
v___f_2735_ = lean_alloc_closure((void*)(l_instMonadControlTOfMonadControl___redArg___lam__4), 4, 2);
lean_closure_set(v___f_2735_, 0, v___x_2733_);
lean_closure_set(v___f_2735_, 1, v_inst_2720_);
v___x_2736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2736_, 0, v___f_2734_);
lean_ctor_set(v___x_2736_, 1, v___f_2735_);
v_toApplicative_2737_ = lean_ctor_get(v_inst_2718_, 0);
lean_inc_ref_n(v_toApplicative_2737_, 5);
v_toBind_2738_ = lean_ctor_get(v_inst_2718_, 1);
lean_inc_n(v_toBind_2738_, 5);
v___f_2739_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__0), 2, 1);
lean_closure_set(v___f_2739_, 0, v_toApplicative_2737_);
lean_inc_ref_n(v_e_2728_, 2);
v___f_2740_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2740_, 0, v_toApplicative_2737_);
lean_closure_set(v___f_2740_, 1, v___x_2730_);
lean_closure_set(v___f_2740_, 2, v___x_2731_);
lean_closure_set(v___f_2740_, 3, v_e_2728_);
lean_inc_n(v_x_2727_, 2);
lean_inc_n(v_a_2729_, 3);
v___f_2741_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__3___boxed), 8, 7);
lean_closure_set(v___f_2741_, 0, v_toApplicative_2737_);
lean_closure_set(v___f_2741_, 1, v___x_2730_);
lean_closure_set(v___f_2741_, 2, v___x_2731_);
lean_closure_set(v___f_2741_, 3, v_e_2728_);
lean_closure_set(v___f_2741_, 4, v_a_2729_);
lean_closure_set(v___f_2741_, 5, v_x_2727_);
lean_closure_set(v___f_2741_, 6, v_toBind_2738_);
v___x_2742_ = lean_box(v_usedLetOnly_2723_);
v___x_2743_ = lean_box(v_skipConstInApp_2724_);
v___x_2744_ = lean_box(v_skipInstances_2725_);
lean_inc_ref(v___x_2732_);
lean_inc(v_inst_2719_);
v___f_2745_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__11___boxed), 17, 15);
lean_closure_set(v___f_2745_, 0, v_toApplicative_2737_);
lean_closure_set(v___f_2745_, 1, v_inst_2718_);
lean_closure_set(v___f_2745_, 2, v_inst_2719_);
lean_closure_set(v___f_2745_, 3, v_inst_2720_);
lean_closure_set(v___f_2745_, 4, v_pre_2721_);
lean_closure_set(v___f_2745_, 5, v_post_2722_);
lean_closure_set(v___f_2745_, 6, v___x_2742_);
lean_closure_set(v___f_2745_, 7, v___x_2743_);
lean_closure_set(v___f_2745_, 8, v___x_2744_);
lean_closure_set(v___f_2745_, 9, v_x_2726_);
lean_closure_set(v___f_2745_, 10, v_x_2727_);
lean_closure_set(v___f_2745_, 11, v_toBind_2738_);
lean_closure_set(v___f_2745_, 12, v___x_2732_);
lean_closure_set(v___f_2745_, 13, v___f_2739_);
lean_closure_set(v___f_2745_, 14, v_e_2728_);
v___f_2746_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg___lam__13___boxed), 13, 12);
lean_closure_set(v___f_2746_, 0, v_inst_2719_);
lean_closure_set(v___f_2746_, 1, v_x_2726_);
lean_closure_set(v___f_2746_, 2, v___x_2730_);
lean_closure_set(v___f_2746_, 3, v___x_2731_);
lean_closure_set(v___f_2746_, 4, v_inst_2718_);
lean_closure_set(v___f_2746_, 5, v___f_2745_);
lean_closure_set(v___f_2746_, 6, v___x_2736_);
lean_closure_set(v___f_2746_, 7, v___x_2732_);
lean_closure_set(v___f_2746_, 8, v_a_2729_);
lean_closure_set(v___f_2746_, 9, v_toBind_2738_);
lean_closure_set(v___f_2746_, 10, v___f_2741_);
lean_closure_set(v___f_2746_, 11, v_toApplicative_2737_);
v___x_2747_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_2747_, 0, lean_box(0));
lean_closure_set(v___x_2747_, 1, lean_box(0));
lean_closure_set(v___x_2747_, 2, v_a_2729_);
v___x_2748_ = lean_apply_2(v_x_2727_, lean_box(0), v___x_2747_);
v___x_2749_ = lean_apply_4(v_toBind_2738_, lean_box(0), lean_box(0), v___x_2748_, v___f_2740_);
v___x_2750_ = lean_apply_4(v_toBind_2738_, lean_box(0), lean_box(0), v___x_2749_, v___f_2746_);
return v___x_2750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0(lean_object* v_toApplicative_2751_, lean_object* v_inst_2752_, lean_object* v_inst_2753_, lean_object* v_inst_2754_, lean_object* v_pre_2755_, lean_object* v_post_2756_, uint8_t v_usedLetOnly_2757_, uint8_t v_skipConstInApp_2758_, uint8_t v_skipInstances_2759_, lean_object* v_x_2760_, lean_object* v_x_2761_, lean_object* v_a_2762_, lean_object* v_e_2763_, lean_object* v_a_2764_){
_start:
{
lean_object* v___y_2766_; 
switch(lean_obj_tag(v_a_2764_))
{
case 0:
{
lean_object* v_e_2769_; lean_object* v_toPure_2770_; lean_object* v___x_2771_; 
lean_dec_ref(v_e_2763_);
lean_dec(v_x_2761_);
lean_dec(v_post_2756_);
lean_dec(v_pre_2755_);
lean_dec_ref(v_inst_2754_);
lean_dec(v_inst_2753_);
lean_dec_ref(v_inst_2752_);
v_e_2769_ = lean_ctor_get(v_a_2764_, 0);
lean_inc_ref(v_e_2769_);
lean_dec_ref_known(v_a_2764_, 1);
v_toPure_2770_ = lean_ctor_get(v_toApplicative_2751_, 1);
lean_inc(v_toPure_2770_);
lean_dec_ref(v_toApplicative_2751_);
v___x_2771_ = lean_apply_2(v_toPure_2770_, lean_box(0), v_e_2769_);
return v___x_2771_;
}
case 1:
{
lean_object* v_e_2772_; lean_object* v___x_2773_; 
lean_dec_ref(v_e_2763_);
lean_dec_ref(v_toApplicative_2751_);
v_e_2772_ = lean_ctor_get(v_a_2764_, 0);
lean_inc_ref(v_e_2772_);
lean_dec_ref_known(v_a_2764_, 1);
v___x_2773_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2752_, v_inst_2753_, v_inst_2754_, v_pre_2755_, v_post_2756_, v_usedLetOnly_2757_, v_skipConstInApp_2758_, v_skipInstances_2759_, v_x_2760_, v_x_2761_, v_e_2772_, v_a_2762_);
return v___x_2773_;
}
default: 
{
lean_object* v_e_x3f_2774_; 
lean_dec(v_x_2761_);
lean_dec(v_post_2756_);
lean_dec(v_pre_2755_);
lean_dec_ref(v_inst_2754_);
lean_dec(v_inst_2753_);
lean_dec_ref(v_inst_2752_);
v_e_x3f_2774_ = lean_ctor_get(v_a_2764_, 0);
lean_inc(v_e_x3f_2774_);
lean_dec_ref_known(v_a_2764_, 1);
if (lean_obj_tag(v_e_x3f_2774_) == 0)
{
v___y_2766_ = v_e_2763_;
goto v___jp_2765_;
}
else
{
lean_object* v_val_2775_; 
lean_dec_ref(v_e_2763_);
v_val_2775_ = lean_ctor_get(v_e_x3f_2774_, 0);
lean_inc(v_val_2775_);
lean_dec_ref_known(v_e_x3f_2774_, 1);
v___y_2766_ = v_val_2775_;
goto v___jp_2765_;
}
}
}
v___jp_2765_:
{
lean_object* v_toPure_2767_; lean_object* v___x_2768_; 
v_toPure_2767_ = lean_ctor_get(v_toApplicative_2751_, 1);
lean_inc(v_toPure_2767_);
lean_dec_ref(v_toApplicative_2751_);
v___x_2768_ = lean_apply_2(v_toPure_2767_, lean_box(0), v___y_2766_);
return v___x_2768_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0___boxed(lean_object* v_toApplicative_2776_, lean_object* v_inst_2777_, lean_object* v_inst_2778_, lean_object* v_inst_2779_, lean_object* v_pre_2780_, lean_object* v_post_2781_, lean_object* v_usedLetOnly_2782_, lean_object* v_skipConstInApp_2783_, lean_object* v_skipInstances_2784_, lean_object* v_x_2785_, lean_object* v_x_2786_, lean_object* v_a_2787_, lean_object* v_e_2788_, lean_object* v_a_2789_){
_start:
{
uint8_t v_usedLetOnly_boxed_2790_; uint8_t v_skipConstInApp_boxed_2791_; uint8_t v_skipInstances_boxed_2792_; lean_object* v_res_2793_; 
v_usedLetOnly_boxed_2790_ = lean_unbox(v_usedLetOnly_2782_);
v_skipConstInApp_boxed_2791_ = lean_unbox(v_skipConstInApp_2783_);
v_skipInstances_boxed_2792_ = lean_unbox(v_skipInstances_2784_);
v_res_2793_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0(v_toApplicative_2776_, v_inst_2777_, v_inst_2778_, v_inst_2779_, v_pre_2780_, v_post_2781_, v_usedLetOnly_boxed_2790_, v_skipConstInApp_boxed_2791_, v_skipInstances_boxed_2792_, v_x_2785_, v_x_2786_, v_a_2787_, v_e_2788_, v_a_2789_);
lean_dec(v_a_2787_);
return v_res_2793_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(lean_object* v_inst_2794_, lean_object* v_inst_2795_, lean_object* v_inst_2796_, lean_object* v_pre_2797_, lean_object* v_post_2798_, uint8_t v_usedLetOnly_2799_, uint8_t v_skipConstInApp_2800_, uint8_t v_skipInstances_2801_, lean_object* v_x_2802_, lean_object* v_x_2803_, lean_object* v_e_2804_, lean_object* v_a_2805_){
_start:
{
lean_object* v_toApplicative_2806_; lean_object* v_toBind_2807_; lean_object* v___x_2808_; lean_object* v___x_2809_; lean_object* v___x_2810_; lean_object* v___f_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; 
v_toApplicative_2806_ = lean_ctor_get(v_inst_2794_, 0);
lean_inc_ref(v_toApplicative_2806_);
v_toBind_2807_ = lean_ctor_get(v_inst_2794_, 1);
lean_inc(v_toBind_2807_);
v___x_2808_ = lean_box(v_usedLetOnly_2799_);
v___x_2809_ = lean_box(v_skipConstInApp_2800_);
v___x_2810_ = lean_box(v_skipInstances_2801_);
lean_inc_ref(v_e_2804_);
lean_inc(v_a_2805_);
lean_inc(v_post_2798_);
v___f_2811_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___lam__0___boxed), 14, 13);
lean_closure_set(v___f_2811_, 0, v_toApplicative_2806_);
lean_closure_set(v___f_2811_, 1, v_inst_2794_);
lean_closure_set(v___f_2811_, 2, v_inst_2795_);
lean_closure_set(v___f_2811_, 3, v_inst_2796_);
lean_closure_set(v___f_2811_, 4, v_pre_2797_);
lean_closure_set(v___f_2811_, 5, v_post_2798_);
lean_closure_set(v___f_2811_, 6, v___x_2808_);
lean_closure_set(v___f_2811_, 7, v___x_2809_);
lean_closure_set(v___f_2811_, 8, v___x_2810_);
lean_closure_set(v___f_2811_, 9, v_x_2802_);
lean_closure_set(v___f_2811_, 10, v_x_2803_);
lean_closure_set(v___f_2811_, 11, v_a_2805_);
lean_closure_set(v___f_2811_, 12, v_e_2804_);
v___x_2812_ = lean_apply_1(v_post_2798_, v_e_2804_);
v___x_2813_ = lean_apply_4(v_toBind_2807_, lean_box(0), lean_box(0), v___x_2812_, v___f_2811_);
return v___x_2813_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___lam__3(lean_object* v_inst_2814_, lean_object* v_inst_2815_, lean_object* v_inst_2816_, lean_object* v_pre_2817_, lean_object* v_post_2818_, uint8_t v_usedLetOnly_2819_, uint8_t v_skipConstInApp_2820_, uint8_t v_skipInstances_2821_, lean_object* v_x_2822_, lean_object* v_x_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_){
_start:
{
lean_object* v___x_2826_; 
v___x_2826_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2814_, v_inst_2815_, v_inst_2816_, v_pre_2817_, v_post_2818_, v_usedLetOnly_2819_, v_skipConstInApp_2820_, v_skipInstances_2821_, v_x_2822_, v_x_2823_, v_a_2825_, v_a_2824_);
return v___x_2826_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg___boxed(lean_object* v_inst_2827_, lean_object* v_inst_2828_, lean_object* v_inst_2829_, lean_object* v_pre_2830_, lean_object* v_post_2831_, lean_object* v_usedLetOnly_2832_, lean_object* v_skipConstInApp_2833_, lean_object* v_skipInstances_2834_, lean_object* v_x_2835_, lean_object* v_x_2836_, lean_object* v_e_2837_, lean_object* v_a_2838_){
_start:
{
uint8_t v_usedLetOnly_boxed_2839_; uint8_t v_skipConstInApp_boxed_2840_; uint8_t v_skipInstances_boxed_2841_; lean_object* v_res_2842_; 
v_usedLetOnly_boxed_2839_ = lean_unbox(v_usedLetOnly_2832_);
v_skipConstInApp_boxed_2840_ = lean_unbox(v_skipConstInApp_2833_);
v_skipInstances_boxed_2841_ = lean_unbox(v_skipInstances_2834_);
v_res_2842_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2827_, v_inst_2828_, v_inst_2829_, v_pre_2830_, v_post_2831_, v_usedLetOnly_boxed_2839_, v_skipConstInApp_boxed_2840_, v_skipInstances_boxed_2841_, v_x_2835_, v_x_2836_, v_e_2837_, v_a_2838_);
lean_dec(v_a_2838_);
return v_res_2842_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg___boxed(lean_object* v_inst_2843_, lean_object* v_inst_2844_, lean_object* v_inst_2845_, lean_object* v_pre_2846_, lean_object* v_post_2847_, lean_object* v_usedLetOnly_2848_, lean_object* v_skipConstInApp_2849_, lean_object* v_skipInstances_2850_, lean_object* v_x_2851_, lean_object* v_x_2852_, lean_object* v_fvars_2853_, lean_object* v_e_2854_, lean_object* v_a_2855_){
_start:
{
uint8_t v_usedLetOnly_boxed_2856_; uint8_t v_skipConstInApp_boxed_2857_; uint8_t v_skipInstances_boxed_2858_; lean_object* v_res_2859_; 
v_usedLetOnly_boxed_2856_ = lean_unbox(v_usedLetOnly_2848_);
v_skipConstInApp_boxed_2857_ = lean_unbox(v_skipConstInApp_2849_);
v_skipInstances_boxed_2858_ = lean_unbox(v_skipInstances_2850_);
v_res_2859_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_2843_, v_inst_2844_, v_inst_2845_, v_pre_2846_, v_post_2847_, v_usedLetOnly_boxed_2856_, v_skipConstInApp_boxed_2857_, v_skipInstances_boxed_2858_, v_x_2851_, v_x_2852_, v_fvars_2853_, v_e_2854_, v_a_2855_);
lean_dec(v_a_2855_);
return v_res_2859_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg___boxed(lean_object* v_inst_2860_, lean_object* v_inst_2861_, lean_object* v_inst_2862_, lean_object* v_pre_2863_, lean_object* v_post_2864_, lean_object* v_usedLetOnly_2865_, lean_object* v_skipConstInApp_2866_, lean_object* v_skipInstances_2867_, lean_object* v_x_2868_, lean_object* v_x_2869_, lean_object* v_fvars_2870_, lean_object* v_e_2871_, lean_object* v_a_2872_){
_start:
{
uint8_t v_usedLetOnly_boxed_2873_; uint8_t v_skipConstInApp_boxed_2874_; uint8_t v_skipInstances_boxed_2875_; lean_object* v_res_2876_; 
v_usedLetOnly_boxed_2873_ = lean_unbox(v_usedLetOnly_2865_);
v_skipConstInApp_boxed_2874_ = lean_unbox(v_skipConstInApp_2866_);
v_skipInstances_boxed_2875_ = lean_unbox(v_skipInstances_2867_);
v_res_2876_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2860_, v_inst_2861_, v_inst_2862_, v_pre_2863_, v_post_2864_, v_usedLetOnly_boxed_2873_, v_skipConstInApp_boxed_2874_, v_skipInstances_boxed_2875_, v_x_2868_, v_x_2869_, v_fvars_2870_, v_e_2871_, v_a_2872_);
lean_dec(v_a_2872_);
return v_res_2876_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg___boxed(lean_object* v_inst_2877_, lean_object* v_inst_2878_, lean_object* v_inst_2879_, lean_object* v_pre_2880_, lean_object* v_post_2881_, lean_object* v_usedLetOnly_2882_, lean_object* v_skipConstInApp_2883_, lean_object* v_skipInstances_2884_, lean_object* v_x_2885_, lean_object* v_x_2886_, lean_object* v_fvars_2887_, lean_object* v_e_2888_, lean_object* v_a_2889_){
_start:
{
uint8_t v_usedLetOnly_boxed_2890_; uint8_t v_skipConstInApp_boxed_2891_; uint8_t v_skipInstances_boxed_2892_; lean_object* v_res_2893_; 
v_usedLetOnly_boxed_2890_ = lean_unbox(v_usedLetOnly_2882_);
v_skipConstInApp_boxed_2891_ = lean_unbox(v_skipConstInApp_2883_);
v_skipInstances_boxed_2892_ = lean_unbox(v_skipInstances_2884_);
v_res_2893_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2877_, v_inst_2878_, v_inst_2879_, v_pre_2880_, v_post_2881_, v_usedLetOnly_boxed_2890_, v_skipConstInApp_boxed_2891_, v_skipInstances_boxed_2892_, v_x_2885_, v_x_2886_, v_fvars_2887_, v_e_2888_, v_a_2889_);
lean_dec(v_a_2889_);
return v_res_2893_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit(lean_object* v_m_2894_, lean_object* v_inst_2895_, lean_object* v_inst_2896_, lean_object* v_inst_2897_, lean_object* v_pre_2898_, lean_object* v_post_2899_, uint8_t v_usedLetOnly_2900_, uint8_t v_skipConstInApp_2901_, uint8_t v_skipInstances_2902_, lean_object* v_x_2903_, lean_object* v_x_2904_, lean_object* v_e_2905_, lean_object* v_a_2906_){
_start:
{
lean_object* v___x_2907_; 
v___x_2907_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_2895_, v_inst_2896_, v_inst_2897_, v_pre_2898_, v_post_2899_, v_usedLetOnly_2900_, v_skipConstInApp_2901_, v_skipInstances_2902_, v_x_2903_, v_x_2904_, v_e_2905_, v_a_2906_);
return v___x_2907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___boxed(lean_object* v_m_2908_, lean_object* v_inst_2909_, lean_object* v_inst_2910_, lean_object* v_inst_2911_, lean_object* v_pre_2912_, lean_object* v_post_2913_, lean_object* v_usedLetOnly_2914_, lean_object* v_skipConstInApp_2915_, lean_object* v_skipInstances_2916_, lean_object* v_x_2917_, lean_object* v_x_2918_, lean_object* v_e_2919_, lean_object* v_a_2920_){
_start:
{
uint8_t v_usedLetOnly_boxed_2921_; uint8_t v_skipConstInApp_boxed_2922_; uint8_t v_skipInstances_boxed_2923_; lean_object* v_res_2924_; 
v_usedLetOnly_boxed_2921_ = lean_unbox(v_usedLetOnly_2914_);
v_skipConstInApp_boxed_2922_ = lean_unbox(v_skipConstInApp_2915_);
v_skipInstances_boxed_2923_ = lean_unbox(v_skipInstances_2916_);
v_res_2924_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit(v_m_2908_, v_inst_2909_, v_inst_2910_, v_inst_2911_, v_pre_2912_, v_post_2913_, v_usedLetOnly_boxed_2921_, v_skipConstInApp_boxed_2922_, v_skipInstances_boxed_2923_, v_x_2917_, v_x_2918_, v_e_2919_, v_a_2920_);
lean_dec(v_a_2920_);
return v_res_2924_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet(lean_object* v_m_2925_, lean_object* v_inst_2926_, lean_object* v_inst_2927_, lean_object* v_inst_2928_, lean_object* v_pre_2929_, lean_object* v_post_2930_, uint8_t v_usedLetOnly_2931_, uint8_t v_skipConstInApp_2932_, uint8_t v_skipInstances_2933_, lean_object* v_x_2934_, lean_object* v_x_2935_, lean_object* v_fvars_2936_, lean_object* v_e_2937_, lean_object* v_a_2938_){
_start:
{
lean_object* v___x_2939_; 
v___x_2939_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___redArg(v_inst_2926_, v_inst_2927_, v_inst_2928_, v_pre_2929_, v_post_2930_, v_usedLetOnly_2931_, v_skipConstInApp_2932_, v_skipInstances_2933_, v_x_2934_, v_x_2935_, v_fvars_2936_, v_e_2937_, v_a_2938_);
return v___x_2939_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___boxed(lean_object* v_m_2940_, lean_object* v_inst_2941_, lean_object* v_inst_2942_, lean_object* v_inst_2943_, lean_object* v_pre_2944_, lean_object* v_post_2945_, lean_object* v_usedLetOnly_2946_, lean_object* v_skipConstInApp_2947_, lean_object* v_skipInstances_2948_, lean_object* v_x_2949_, lean_object* v_x_2950_, lean_object* v_fvars_2951_, lean_object* v_e_2952_, lean_object* v_a_2953_){
_start:
{
uint8_t v_usedLetOnly_boxed_2954_; uint8_t v_skipConstInApp_boxed_2955_; uint8_t v_skipInstances_boxed_2956_; lean_object* v_res_2957_; 
v_usedLetOnly_boxed_2954_ = lean_unbox(v_usedLetOnly_2946_);
v_skipConstInApp_boxed_2955_ = lean_unbox(v_skipConstInApp_2947_);
v_skipInstances_boxed_2956_ = lean_unbox(v_skipInstances_2948_);
v_res_2957_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet(v_m_2940_, v_inst_2941_, v_inst_2942_, v_inst_2943_, v_pre_2944_, v_post_2945_, v_usedLetOnly_boxed_2954_, v_skipConstInApp_boxed_2955_, v_skipInstances_boxed_2956_, v_x_2949_, v_x_2950_, v_fvars_2951_, v_e_2952_, v_a_2953_);
lean_dec(v_a_2953_);
return v_res_2957_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost(lean_object* v_m_2958_, lean_object* v_inst_2959_, lean_object* v_inst_2960_, lean_object* v_inst_2961_, lean_object* v_pre_2962_, lean_object* v_post_2963_, uint8_t v_usedLetOnly_2964_, uint8_t v_skipConstInApp_2965_, uint8_t v_skipInstances_2966_, lean_object* v_x_2967_, lean_object* v_x_2968_, lean_object* v_e_2969_, lean_object* v_a_2970_){
_start:
{
lean_object* v___x_2971_; 
v___x_2971_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___redArg(v_inst_2959_, v_inst_2960_, v_inst_2961_, v_pre_2962_, v_post_2963_, v_usedLetOnly_2964_, v_skipConstInApp_2965_, v_skipInstances_2966_, v_x_2967_, v_x_2968_, v_e_2969_, v_a_2970_);
return v___x_2971_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___boxed(lean_object* v_m_2972_, lean_object* v_inst_2973_, lean_object* v_inst_2974_, lean_object* v_inst_2975_, lean_object* v_pre_2976_, lean_object* v_post_2977_, lean_object* v_usedLetOnly_2978_, lean_object* v_skipConstInApp_2979_, lean_object* v_skipInstances_2980_, lean_object* v_x_2981_, lean_object* v_x_2982_, lean_object* v_e_2983_, lean_object* v_a_2984_){
_start:
{
uint8_t v_usedLetOnly_boxed_2985_; uint8_t v_skipConstInApp_boxed_2986_; uint8_t v_skipInstances_boxed_2987_; lean_object* v_res_2988_; 
v_usedLetOnly_boxed_2985_ = lean_unbox(v_usedLetOnly_2978_);
v_skipConstInApp_boxed_2986_ = lean_unbox(v_skipConstInApp_2979_);
v_skipInstances_boxed_2987_ = lean_unbox(v_skipInstances_2980_);
v_res_2988_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost(v_m_2972_, v_inst_2973_, v_inst_2974_, v_inst_2975_, v_pre_2976_, v_post_2977_, v_usedLetOnly_boxed_2985_, v_skipConstInApp_boxed_2986_, v_skipInstances_boxed_2987_, v_x_2981_, v_x_2982_, v_e_2983_, v_a_2984_);
lean_dec(v_a_2984_);
return v_res_2988_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda(lean_object* v_m_2989_, lean_object* v_inst_2990_, lean_object* v_inst_2991_, lean_object* v_inst_2992_, lean_object* v_pre_2993_, lean_object* v_post_2994_, uint8_t v_usedLetOnly_2995_, uint8_t v_skipConstInApp_2996_, uint8_t v_skipInstances_2997_, lean_object* v_x_2998_, lean_object* v_x_2999_, lean_object* v_fvars_3000_, lean_object* v_e_3001_, lean_object* v_a_3002_){
_start:
{
lean_object* v___x_3003_; 
v___x_3003_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___redArg(v_inst_2990_, v_inst_2991_, v_inst_2992_, v_pre_2993_, v_post_2994_, v_usedLetOnly_2995_, v_skipConstInApp_2996_, v_skipInstances_2997_, v_x_2998_, v_x_2999_, v_fvars_3000_, v_e_3001_, v_a_3002_);
return v___x_3003_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___boxed(lean_object* v_m_3004_, lean_object* v_inst_3005_, lean_object* v_inst_3006_, lean_object* v_inst_3007_, lean_object* v_pre_3008_, lean_object* v_post_3009_, lean_object* v_usedLetOnly_3010_, lean_object* v_skipConstInApp_3011_, lean_object* v_skipInstances_3012_, lean_object* v_x_3013_, lean_object* v_x_3014_, lean_object* v_fvars_3015_, lean_object* v_e_3016_, lean_object* v_a_3017_){
_start:
{
uint8_t v_usedLetOnly_boxed_3018_; uint8_t v_skipConstInApp_boxed_3019_; uint8_t v_skipInstances_boxed_3020_; lean_object* v_res_3021_; 
v_usedLetOnly_boxed_3018_ = lean_unbox(v_usedLetOnly_3010_);
v_skipConstInApp_boxed_3019_ = lean_unbox(v_skipConstInApp_3011_);
v_skipInstances_boxed_3020_ = lean_unbox(v_skipInstances_3012_);
v_res_3021_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda(v_m_3004_, v_inst_3005_, v_inst_3006_, v_inst_3007_, v_pre_3008_, v_post_3009_, v_usedLetOnly_boxed_3018_, v_skipConstInApp_boxed_3019_, v_skipInstances_boxed_3020_, v_x_3013_, v_x_3014_, v_fvars_3015_, v_e_3016_, v_a_3017_);
lean_dec(v_a_3017_);
return v_res_3021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall(lean_object* v_m_3022_, lean_object* v_inst_3023_, lean_object* v_inst_3024_, lean_object* v_inst_3025_, lean_object* v_pre_3026_, lean_object* v_post_3027_, uint8_t v_usedLetOnly_3028_, uint8_t v_skipConstInApp_3029_, uint8_t v_skipInstances_3030_, lean_object* v_x_3031_, lean_object* v_x_3032_, lean_object* v_fvars_3033_, lean_object* v_e_3034_, lean_object* v_a_3035_){
_start:
{
lean_object* v___x_3036_; 
v___x_3036_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___redArg(v_inst_3023_, v_inst_3024_, v_inst_3025_, v_pre_3026_, v_post_3027_, v_usedLetOnly_3028_, v_skipConstInApp_3029_, v_skipInstances_3030_, v_x_3031_, v_x_3032_, v_fvars_3033_, v_e_3034_, v_a_3035_);
return v___x_3036_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___boxed(lean_object* v_m_3037_, lean_object* v_inst_3038_, lean_object* v_inst_3039_, lean_object* v_inst_3040_, lean_object* v_pre_3041_, lean_object* v_post_3042_, lean_object* v_usedLetOnly_3043_, lean_object* v_skipConstInApp_3044_, lean_object* v_skipInstances_3045_, lean_object* v_x_3046_, lean_object* v_x_3047_, lean_object* v_fvars_3048_, lean_object* v_e_3049_, lean_object* v_a_3050_){
_start:
{
uint8_t v_usedLetOnly_boxed_3051_; uint8_t v_skipConstInApp_boxed_3052_; uint8_t v_skipInstances_boxed_3053_; lean_object* v_res_3054_; 
v_usedLetOnly_boxed_3051_ = lean_unbox(v_usedLetOnly_3043_);
v_skipConstInApp_boxed_3052_ = lean_unbox(v_skipConstInApp_3044_);
v_skipInstances_boxed_3053_ = lean_unbox(v_skipInstances_3045_);
v_res_3054_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall(v_m_3037_, v_inst_3038_, v_inst_3039_, v_inst_3040_, v_pre_3041_, v_post_3042_, v_usedLetOnly_boxed_3051_, v_skipConstInApp_boxed_3052_, v_skipInstances_boxed_3053_, v_x_3046_, v_x_3047_, v_fvars_3048_, v_e_3049_, v_a_3050_);
lean_dec(v_a_3050_);
return v_res_3054_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__0(lean_object* v_x_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_){
_start:
{
lean_object* v___x_3061_; lean_object* v___x_3062_; 
v___x_3061_ = lean_apply_1(v_x_3055_, lean_box(0));
v___x_3062_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3062_, 0, v___x_3061_);
return v___x_3062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__0___boxed(lean_object* v_x_3063_, lean_object* v___y_3064_, lean_object* v___y_3065_, lean_object* v___y_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_){
_start:
{
lean_object* v_res_3069_; 
v_res_3069_ = l_Lean_Meta_transformWithCache___redArg___lam__0(v_x_3063_, v___y_3064_, v___y_3065_, v___y_3066_, v___y_3067_);
lean_dec(v___y_3067_);
lean_dec_ref(v___y_3066_);
lean_dec(v___y_3065_);
lean_dec_ref(v___y_3064_);
return v_res_3069_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__1(lean_object* v_inst_3070_, lean_object* v_00_u03b1_3071_, lean_object* v_x_3072_){
_start:
{
lean_object* v___f_3073_; lean_object* v___x_3074_; 
v___f_3073_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3073_, 0, v_x_3072_);
v___x_3074_ = lean_apply_2(v_inst_3070_, lean_box(0), v___f_3073_);
return v___x_3074_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__4(lean_object* v_toPure_3075_, lean_object* v_x_3076_, lean_object* v_toBind_3077_, lean_object* v_inst_3078_, lean_object* v_inst_3079_, lean_object* v_inst_3080_, lean_object* v_pre_3081_, lean_object* v_post_3082_, uint8_t v_usedLetOnly_3083_, uint8_t v_skipConstInApp_3084_, uint8_t v_skipInstances_3085_, lean_object* v_x_3086_, lean_object* v_input_3087_, lean_object* v_ref_3088_){
_start:
{
lean_object* v___f_3089_; lean_object* v___x_3090_; lean_object* v___x_3091_; 
lean_inc(v_toBind_3077_);
lean_inc(v_x_3076_);
lean_inc(v_ref_3088_);
v___f_3089_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__4), 5, 4);
lean_closure_set(v___f_3089_, 0, v_toPure_3075_);
lean_closure_set(v___f_3089_, 1, v_ref_3088_);
lean_closure_set(v___f_3089_, 2, v_x_3076_);
lean_closure_set(v___f_3089_, 3, v_toBind_3077_);
v___x_3090_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_3078_, v_inst_3079_, v_inst_3080_, v_pre_3081_, v_post_3082_, v_usedLetOnly_3083_, v_skipConstInApp_3084_, v_skipInstances_3085_, v_x_3086_, v_x_3076_, v_input_3087_, v_ref_3088_);
lean_dec(v_ref_3088_);
v___x_3091_ = lean_apply_4(v_toBind_3077_, lean_box(0), lean_box(0), v___x_3090_, v___f_3089_);
return v___x_3091_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___lam__4___boxed(lean_object* v_toPure_3092_, lean_object* v_x_3093_, lean_object* v_toBind_3094_, lean_object* v_inst_3095_, lean_object* v_inst_3096_, lean_object* v_inst_3097_, lean_object* v_pre_3098_, lean_object* v_post_3099_, lean_object* v_usedLetOnly_3100_, lean_object* v_skipConstInApp_3101_, lean_object* v_skipInstances_3102_, lean_object* v_x_3103_, lean_object* v_input_3104_, lean_object* v_ref_3105_){
_start:
{
uint8_t v_usedLetOnly_boxed_3106_; uint8_t v_skipConstInApp_boxed_3107_; uint8_t v_skipInstances_boxed_3108_; lean_object* v_res_3109_; 
v_usedLetOnly_boxed_3106_ = lean_unbox(v_usedLetOnly_3100_);
v_skipConstInApp_boxed_3107_ = lean_unbox(v_skipConstInApp_3101_);
v_skipInstances_boxed_3108_ = lean_unbox(v_skipInstances_3102_);
v_res_3109_ = l_Lean_Meta_transformWithCache___redArg___lam__4(v_toPure_3092_, v_x_3093_, v_toBind_3094_, v_inst_3095_, v_inst_3096_, v_inst_3097_, v_pre_3098_, v_post_3099_, v_usedLetOnly_boxed_3106_, v_skipConstInApp_boxed_3107_, v_skipInstances_boxed_3108_, v_x_3103_, v_input_3104_, v_ref_3105_);
return v_res_3109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg(lean_object* v_inst_3110_, lean_object* v_inst_3111_, lean_object* v_inst_3112_, lean_object* v_input_3113_, lean_object* v_cache_3114_, lean_object* v_pre_3115_, lean_object* v_post_3116_, uint8_t v_usedLetOnly_3117_, uint8_t v_skipConstInApp_3118_, uint8_t v_skipInstances_3119_){
_start:
{
lean_object* v_x_3120_; lean_object* v_toApplicative_3121_; lean_object* v_toBind_3122_; lean_object* v_toPure_3123_; lean_object* v_x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; lean_object* v___x_3127_; lean_object* v___x_3128_; lean_object* v___x_3129_; lean_object* v___f_3130_; lean_object* v___x_3131_; 
v_x_3120_ = lean_box(0);
v_toApplicative_3121_ = lean_ctor_get(v_inst_3110_, 0);
v_toBind_3122_ = lean_ctor_get(v_inst_3110_, 1);
lean_inc_n(v_toBind_3122_, 2);
v_toPure_3123_ = lean_ctor_get(v_toApplicative_3121_, 1);
lean_inc(v_toPure_3123_);
lean_inc_n(v_inst_3111_, 2);
v_x_3124_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__1), 3, 1);
lean_closure_set(v_x_3124_, 0, v_inst_3111_);
v___x_3125_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_3125_, 0, lean_box(0));
lean_closure_set(v___x_3125_, 1, lean_box(0));
lean_closure_set(v___x_3125_, 2, v_cache_3114_);
v___x_3126_ = l_Lean_Meta_transformWithCache___redArg___lam__1(v_inst_3111_, lean_box(0), v___x_3125_);
v___x_3127_ = lean_box(v_usedLetOnly_3117_);
v___x_3128_ = lean_box(v_skipConstInApp_3118_);
v___x_3129_ = lean_box(v_skipInstances_3119_);
v___f_3130_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__4___boxed), 14, 13);
lean_closure_set(v___f_3130_, 0, v_toPure_3123_);
lean_closure_set(v___f_3130_, 1, v_x_3124_);
lean_closure_set(v___f_3130_, 2, v_toBind_3122_);
lean_closure_set(v___f_3130_, 3, v_inst_3110_);
lean_closure_set(v___f_3130_, 4, v_inst_3111_);
lean_closure_set(v___f_3130_, 5, v_inst_3112_);
lean_closure_set(v___f_3130_, 6, v_pre_3115_);
lean_closure_set(v___f_3130_, 7, v_post_3116_);
lean_closure_set(v___f_3130_, 8, v___x_3127_);
lean_closure_set(v___f_3130_, 9, v___x_3128_);
lean_closure_set(v___f_3130_, 10, v___x_3129_);
lean_closure_set(v___f_3130_, 11, v_x_3120_);
lean_closure_set(v___f_3130_, 12, v_input_3113_);
v___x_3131_ = lean_apply_4(v_toBind_3122_, lean_box(0), lean_box(0), v___x_3126_, v___f_3130_);
return v___x_3131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___redArg___boxed(lean_object* v_inst_3132_, lean_object* v_inst_3133_, lean_object* v_inst_3134_, lean_object* v_input_3135_, lean_object* v_cache_3136_, lean_object* v_pre_3137_, lean_object* v_post_3138_, lean_object* v_usedLetOnly_3139_, lean_object* v_skipConstInApp_3140_, lean_object* v_skipInstances_3141_){
_start:
{
uint8_t v_usedLetOnly_boxed_3142_; uint8_t v_skipConstInApp_boxed_3143_; uint8_t v_skipInstances_boxed_3144_; lean_object* v_res_3145_; 
v_usedLetOnly_boxed_3142_ = lean_unbox(v_usedLetOnly_3139_);
v_skipConstInApp_boxed_3143_ = lean_unbox(v_skipConstInApp_3140_);
v_skipInstances_boxed_3144_ = lean_unbox(v_skipInstances_3141_);
v_res_3145_ = l_Lean_Meta_transformWithCache___redArg(v_inst_3132_, v_inst_3133_, v_inst_3134_, v_input_3135_, v_cache_3136_, v_pre_3137_, v_post_3138_, v_usedLetOnly_boxed_3142_, v_skipConstInApp_boxed_3143_, v_skipInstances_boxed_3144_);
return v_res_3145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache(lean_object* v_m_3146_, lean_object* v_inst_3147_, lean_object* v_inst_3148_, lean_object* v_inst_3149_, lean_object* v_input_3150_, lean_object* v_cache_3151_, lean_object* v_pre_3152_, lean_object* v_post_3153_, uint8_t v_usedLetOnly_3154_, uint8_t v_skipConstInApp_3155_, uint8_t v_skipInstances_3156_){
_start:
{
lean_object* v_x_3157_; lean_object* v_toApplicative_3158_; lean_object* v_toBind_3159_; lean_object* v_toPure_3160_; lean_object* v_x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___f_3167_; lean_object* v___x_3168_; 
v_x_3157_ = lean_box(0);
v_toApplicative_3158_ = lean_ctor_get(v_inst_3147_, 0);
v_toBind_3159_ = lean_ctor_get(v_inst_3147_, 1);
lean_inc_n(v_toBind_3159_, 2);
v_toPure_3160_ = lean_ctor_get(v_toApplicative_3158_, 1);
lean_inc(v_toPure_3160_);
lean_inc_n(v_inst_3148_, 2);
v_x_3161_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__1), 3, 1);
lean_closure_set(v_x_3161_, 0, v_inst_3148_);
v___x_3162_ = lean_alloc_closure((void*)(l_ST_Prim_mkRef___boxed), 4, 3);
lean_closure_set(v___x_3162_, 0, lean_box(0));
lean_closure_set(v___x_3162_, 1, lean_box(0));
lean_closure_set(v___x_3162_, 2, v_cache_3151_);
v___x_3163_ = l_Lean_Meta_transformWithCache___redArg___lam__1(v_inst_3148_, lean_box(0), v___x_3162_);
v___x_3164_ = lean_box(v_usedLetOnly_3154_);
v___x_3165_ = lean_box(v_skipConstInApp_3155_);
v___x_3166_ = lean_box(v_skipInstances_3156_);
v___f_3167_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__4___boxed), 14, 13);
lean_closure_set(v___f_3167_, 0, v_toPure_3160_);
lean_closure_set(v___f_3167_, 1, v_x_3161_);
lean_closure_set(v___f_3167_, 2, v_toBind_3159_);
lean_closure_set(v___f_3167_, 3, v_inst_3147_);
lean_closure_set(v___f_3167_, 4, v_inst_3148_);
lean_closure_set(v___f_3167_, 5, v_inst_3149_);
lean_closure_set(v___f_3167_, 6, v_pre_3152_);
lean_closure_set(v___f_3167_, 7, v_post_3153_);
lean_closure_set(v___f_3167_, 8, v___x_3164_);
lean_closure_set(v___f_3167_, 9, v___x_3165_);
lean_closure_set(v___f_3167_, 10, v___x_3166_);
lean_closure_set(v___f_3167_, 11, v_x_3157_);
lean_closure_set(v___f_3167_, 12, v_input_3150_);
v___x_3168_ = lean_apply_4(v_toBind_3159_, lean_box(0), lean_box(0), v___x_3163_, v___f_3167_);
return v___x_3168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transformWithCache___boxed(lean_object* v_m_3169_, lean_object* v_inst_3170_, lean_object* v_inst_3171_, lean_object* v_inst_3172_, lean_object* v_input_3173_, lean_object* v_cache_3174_, lean_object* v_pre_3175_, lean_object* v_post_3176_, lean_object* v_usedLetOnly_3177_, lean_object* v_skipConstInApp_3178_, lean_object* v_skipInstances_3179_){
_start:
{
uint8_t v_usedLetOnly_boxed_3180_; uint8_t v_skipConstInApp_boxed_3181_; uint8_t v_skipInstances_boxed_3182_; lean_object* v_res_3183_; 
v_usedLetOnly_boxed_3180_ = lean_unbox(v_usedLetOnly_3177_);
v_skipConstInApp_boxed_3181_ = lean_unbox(v_skipConstInApp_3178_);
v_skipInstances_boxed_3182_ = lean_unbox(v_skipInstances_3179_);
v_res_3183_ = l_Lean_Meta_transformWithCache(v_m_3169_, v_inst_3170_, v_inst_3171_, v_inst_3172_, v_input_3173_, v_cache_3174_, v_pre_3175_, v_post_3176_, v_usedLetOnly_boxed_3180_, v_skipConstInApp_boxed_3181_, v_skipInstances_boxed_3182_);
return v_res_3183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___lam__5(lean_object* v_toPure_3184_, lean_object* v_x_3185_, lean_object* v_toBind_3186_, lean_object* v_inst_3187_, lean_object* v_inst_3188_, lean_object* v_inst_3189_, lean_object* v_pre_3190_, lean_object* v_post_3191_, uint8_t v_usedLetOnly_3192_, uint8_t v_skipConstInApp_3193_, uint8_t v___x_3194_, lean_object* v_x_3195_, lean_object* v_input_3196_, lean_object* v_ref_3197_){
_start:
{
lean_object* v___f_3198_; lean_object* v___x_3199_; lean_object* v___x_3200_; 
lean_inc(v_toBind_3186_);
lean_inc(v_x_3185_);
lean_inc(v_ref_3197_);
v___f_3198_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__4), 5, 4);
lean_closure_set(v___f_3198_, 0, v_toPure_3184_);
lean_closure_set(v___f_3198_, 1, v_ref_3197_);
lean_closure_set(v___f_3198_, 2, v_x_3185_);
lean_closure_set(v___f_3198_, 3, v_toBind_3186_);
v___x_3199_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___redArg(v_inst_3187_, v_inst_3188_, v_inst_3189_, v_pre_3190_, v_post_3191_, v_usedLetOnly_3192_, v_skipConstInApp_3193_, v___x_3194_, v_x_3195_, v_x_3185_, v_input_3196_, v_ref_3197_);
lean_dec(v_ref_3197_);
v___x_3200_ = lean_apply_4(v_toBind_3186_, lean_box(0), lean_box(0), v___x_3199_, v___f_3198_);
return v___x_3200_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___lam__5___boxed(lean_object* v_toPure_3201_, lean_object* v_x_3202_, lean_object* v_toBind_3203_, lean_object* v_inst_3204_, lean_object* v_inst_3205_, lean_object* v_inst_3206_, lean_object* v_pre_3207_, lean_object* v_post_3208_, lean_object* v_usedLetOnly_3209_, lean_object* v_skipConstInApp_3210_, lean_object* v___x_3211_, lean_object* v_x_3212_, lean_object* v_input_3213_, lean_object* v_ref_3214_){
_start:
{
uint8_t v_usedLetOnly_boxed_3215_; uint8_t v_skipConstInApp_boxed_3216_; uint8_t v___x_115__boxed_3217_; lean_object* v_res_3218_; 
v_usedLetOnly_boxed_3215_ = lean_unbox(v_usedLetOnly_3209_);
v_skipConstInApp_boxed_3216_ = lean_unbox(v_skipConstInApp_3210_);
v___x_115__boxed_3217_ = lean_unbox(v___x_3211_);
v_res_3218_ = l_Lean_Meta_transform___redArg___lam__5(v_toPure_3201_, v_x_3202_, v_toBind_3203_, v_inst_3204_, v_inst_3205_, v_inst_3206_, v_pre_3207_, v_post_3208_, v_usedLetOnly_boxed_3215_, v_skipConstInApp_boxed_3216_, v___x_115__boxed_3217_, v_x_3212_, v_input_3213_, v_ref_3214_);
return v_res_3218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg(lean_object* v_inst_3219_, lean_object* v_inst_3220_, lean_object* v_inst_3221_, lean_object* v_input_3222_, lean_object* v_pre_3223_, lean_object* v_post_3224_, uint8_t v_usedLetOnly_3225_, uint8_t v_skipConstInApp_3226_){
_start:
{
lean_object* v_toApplicative_3227_; lean_object* v_toBind_3228_; lean_object* v_x_3229_; lean_object* v_toPure_3230_; lean_object* v_x_3231_; uint8_t v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; lean_object* v___f_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___f_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; 
v_toApplicative_3227_ = lean_ctor_get(v_inst_3219_, 0);
v_toBind_3228_ = lean_ctor_get(v_inst_3219_, 1);
lean_inc_n(v_toBind_3228_, 3);
v_x_3229_ = lean_box(0);
v_toPure_3230_ = lean_ctor_get(v_toApplicative_3227_, 1);
lean_inc_n(v_toPure_3230_, 2);
lean_inc_n(v_inst_3220_, 2);
v_x_3231_ = lean_alloc_closure((void*)(l_Lean_Meta_transformWithCache___redArg___lam__1), 3, 1);
lean_closure_set(v_x_3231_, 0, v_inst_3220_);
v___x_3232_ = 0;
v___x_3233_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__2, &l_Lean_Core_transform___redArg___closed__2_once, _init_l_Lean_Core_transform___redArg___closed__2);
v___x_3234_ = l_Lean_Meta_transformWithCache___redArg___lam__1(v_inst_3220_, lean_box(0), v___x_3233_);
v___f_3235_ = lean_alloc_closure((void*)(l_Lean_Core_transform___redArg___lam__2), 2, 1);
lean_closure_set(v___f_3235_, 0, v_toPure_3230_);
v___x_3236_ = lean_box(v_usedLetOnly_3225_);
v___x_3237_ = lean_box(v_skipConstInApp_3226_);
v___x_3238_ = lean_box(v___x_3232_);
v___f_3239_ = lean_alloc_closure((void*)(l_Lean_Meta_transform___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_3239_, 0, v_toPure_3230_);
lean_closure_set(v___f_3239_, 1, v_x_3231_);
lean_closure_set(v___f_3239_, 2, v_toBind_3228_);
lean_closure_set(v___f_3239_, 3, v_inst_3219_);
lean_closure_set(v___f_3239_, 4, v_inst_3220_);
lean_closure_set(v___f_3239_, 5, v_inst_3221_);
lean_closure_set(v___f_3239_, 6, v_pre_3223_);
lean_closure_set(v___f_3239_, 7, v_post_3224_);
lean_closure_set(v___f_3239_, 8, v___x_3236_);
lean_closure_set(v___f_3239_, 9, v___x_3237_);
lean_closure_set(v___f_3239_, 10, v___x_3238_);
lean_closure_set(v___f_3239_, 11, v_x_3229_);
lean_closure_set(v___f_3239_, 12, v_input_3222_);
v___x_3240_ = lean_apply_4(v_toBind_3228_, lean_box(0), lean_box(0), v___x_3234_, v___f_3239_);
v___x_3241_ = lean_apply_4(v_toBind_3228_, lean_box(0), lean_box(0), v___x_3240_, v___f_3235_);
return v___x_3241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___redArg___boxed(lean_object* v_inst_3242_, lean_object* v_inst_3243_, lean_object* v_inst_3244_, lean_object* v_input_3245_, lean_object* v_pre_3246_, lean_object* v_post_3247_, lean_object* v_usedLetOnly_3248_, lean_object* v_skipConstInApp_3249_){
_start:
{
uint8_t v_usedLetOnly_boxed_3250_; uint8_t v_skipConstInApp_boxed_3251_; lean_object* v_res_3252_; 
v_usedLetOnly_boxed_3250_ = lean_unbox(v_usedLetOnly_3248_);
v_skipConstInApp_boxed_3251_ = lean_unbox(v_skipConstInApp_3249_);
v_res_3252_ = l_Lean_Meta_transform___redArg(v_inst_3242_, v_inst_3243_, v_inst_3244_, v_input_3245_, v_pre_3246_, v_post_3247_, v_usedLetOnly_boxed_3250_, v_skipConstInApp_boxed_3251_);
return v_res_3252_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform(lean_object* v_m_3253_, lean_object* v_inst_3254_, lean_object* v_inst_3255_, lean_object* v_inst_3256_, lean_object* v_input_3257_, lean_object* v_pre_3258_, lean_object* v_post_3259_, uint8_t v_usedLetOnly_3260_, uint8_t v_skipConstInApp_3261_){
_start:
{
lean_object* v___x_3262_; 
v___x_3262_ = l_Lean_Meta_transform___redArg(v_inst_3254_, v_inst_3255_, v_inst_3256_, v_input_3257_, v_pre_3258_, v_post_3259_, v_usedLetOnly_3260_, v_skipConstInApp_3261_);
return v___x_3262_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___boxed(lean_object* v_m_3263_, lean_object* v_inst_3264_, lean_object* v_inst_3265_, lean_object* v_inst_3266_, lean_object* v_input_3267_, lean_object* v_pre_3268_, lean_object* v_post_3269_, lean_object* v_usedLetOnly_3270_, lean_object* v_skipConstInApp_3271_){
_start:
{
uint8_t v_usedLetOnly_boxed_3272_; uint8_t v_skipConstInApp_boxed_3273_; lean_object* v_res_3274_; 
v_usedLetOnly_boxed_3272_ = lean_unbox(v_usedLetOnly_3270_);
v_skipConstInApp_boxed_3273_ = lean_unbox(v_skipConstInApp_3271_);
v_res_3274_ = l_Lean_Meta_transform(v_m_3263_, v_inst_3264_, v_inst_3265_, v_inst_3266_, v_input_3267_, v_pre_3268_, v_post_3269_, v_usedLetOnly_boxed_3272_, v_skipConstInApp_boxed_3273_);
return v_res_3274_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(lean_object* v_e_3275_, lean_object* v___y_3276_){
_start:
{
uint8_t v___x_3278_; 
v___x_3278_ = l_Lean_Expr_hasMVar(v_e_3275_);
if (v___x_3278_ == 0)
{
lean_object* v___x_3279_; 
v___x_3279_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3279_, 0, v_e_3275_);
return v___x_3279_;
}
else
{
lean_object* v___x_3280_; lean_object* v_mctx_3281_; lean_object* v___x_3282_; lean_object* v_fst_3283_; lean_object* v_snd_3284_; lean_object* v___x_3285_; lean_object* v_cache_3286_; lean_object* v_zetaDeltaFVarIds_3287_; lean_object* v_postponed_3288_; lean_object* v_diag_3289_; lean_object* v___x_3291_; uint8_t v_isShared_3292_; uint8_t v_isSharedCheck_3298_; 
v___x_3280_ = lean_st_ref_get(v___y_3276_);
v_mctx_3281_ = lean_ctor_get(v___x_3280_, 0);
lean_inc_ref(v_mctx_3281_);
lean_dec(v___x_3280_);
v___x_3282_ = l_Lean_instantiateMVarsCore(v_mctx_3281_, v_e_3275_);
v_fst_3283_ = lean_ctor_get(v___x_3282_, 0);
lean_inc(v_fst_3283_);
v_snd_3284_ = lean_ctor_get(v___x_3282_, 1);
lean_inc(v_snd_3284_);
lean_dec_ref(v___x_3282_);
v___x_3285_ = lean_st_ref_take(v___y_3276_);
v_cache_3286_ = lean_ctor_get(v___x_3285_, 1);
v_zetaDeltaFVarIds_3287_ = lean_ctor_get(v___x_3285_, 2);
v_postponed_3288_ = lean_ctor_get(v___x_3285_, 3);
v_diag_3289_ = lean_ctor_get(v___x_3285_, 4);
v_isSharedCheck_3298_ = !lean_is_exclusive(v___x_3285_);
if (v_isSharedCheck_3298_ == 0)
{
lean_object* v_unused_3299_; 
v_unused_3299_ = lean_ctor_get(v___x_3285_, 0);
lean_dec(v_unused_3299_);
v___x_3291_ = v___x_3285_;
v_isShared_3292_ = v_isSharedCheck_3298_;
goto v_resetjp_3290_;
}
else
{
lean_inc(v_diag_3289_);
lean_inc(v_postponed_3288_);
lean_inc(v_zetaDeltaFVarIds_3287_);
lean_inc(v_cache_3286_);
lean_dec(v___x_3285_);
v___x_3291_ = lean_box(0);
v_isShared_3292_ = v_isSharedCheck_3298_;
goto v_resetjp_3290_;
}
v_resetjp_3290_:
{
lean_object* v___x_3294_; 
if (v_isShared_3292_ == 0)
{
lean_ctor_set(v___x_3291_, 0, v_snd_3284_);
v___x_3294_ = v___x_3291_;
goto v_reusejp_3293_;
}
else
{
lean_object* v_reuseFailAlloc_3297_; 
v_reuseFailAlloc_3297_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3297_, 0, v_snd_3284_);
lean_ctor_set(v_reuseFailAlloc_3297_, 1, v_cache_3286_);
lean_ctor_set(v_reuseFailAlloc_3297_, 2, v_zetaDeltaFVarIds_3287_);
lean_ctor_set(v_reuseFailAlloc_3297_, 3, v_postponed_3288_);
lean_ctor_set(v_reuseFailAlloc_3297_, 4, v_diag_3289_);
v___x_3294_ = v_reuseFailAlloc_3297_;
goto v_reusejp_3293_;
}
v_reusejp_3293_:
{
lean_object* v___x_3295_; lean_object* v___x_3296_; 
v___x_3295_ = lean_st_ref_put(v___y_3276_, v___x_3294_);
v___x_3296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3296_, 0, v_fst_3283_);
return v___x_3296_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg___boxed(lean_object* v_e_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_){
_start:
{
lean_object* v_res_3303_; 
v_res_3303_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_e_3300_, v___y_3301_);
lean_dec(v___y_3301_);
return v_res_3303_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0(lean_object* v_e_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_, lean_object* v___y_3308_){
_start:
{
lean_object* v___x_3310_; 
v___x_3310_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_e_3304_, v___y_3306_);
return v___x_3310_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___boxed(lean_object* v_e_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_){
_start:
{
lean_object* v_res_3317_; 
v_res_3317_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0(v_e_3311_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_);
lean_dec(v___y_3315_);
lean_dec_ref(v___y_3314_);
lean_dec(v___y_3313_);
lean_dec_ref(v___y_3312_);
return v_res_3317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__0(uint8_t v_zetaHave_3318_, lean_object* v___x_3319_, uint8_t v_zetaDelta_3320_, lean_object* v_fvarId_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_){
_start:
{
lean_object* v___x_3327_; 
v___x_3327_ = l_Lean_FVarId_findDecl_x3f___redArg(v_fvarId_3321_, v___y_3322_);
if (lean_obj_tag(v___x_3327_) == 0)
{
lean_object* v_a_3328_; lean_object* v___x_3330_; uint8_t v_isShared_3331_; uint8_t v_isSharedCheck_3356_; 
v_a_3328_ = lean_ctor_get(v___x_3327_, 0);
v_isSharedCheck_3356_ = !lean_is_exclusive(v___x_3327_);
if (v_isSharedCheck_3356_ == 0)
{
v___x_3330_ = v___x_3327_;
v_isShared_3331_ = v_isSharedCheck_3356_;
goto v_resetjp_3329_;
}
else
{
lean_inc(v_a_3328_);
lean_dec(v___x_3327_);
v___x_3330_ = lean_box(0);
v_isShared_3331_ = v_isSharedCheck_3356_;
goto v_resetjp_3329_;
}
v_resetjp_3329_:
{
if (lean_obj_tag(v_a_3328_) == 1)
{
lean_object* v_val_3332_; lean_object* v___x_3334_; uint8_t v_isShared_3335_; uint8_t v_isSharedCheck_3351_; 
v_val_3332_ = lean_ctor_get(v_a_3328_, 0);
v_isSharedCheck_3351_ = !lean_is_exclusive(v_a_3328_);
if (v_isSharedCheck_3351_ == 0)
{
v___x_3334_ = v_a_3328_;
v_isShared_3335_ = v_isSharedCheck_3351_;
goto v_resetjp_3333_;
}
else
{
lean_inc(v_val_3332_);
lean_dec(v_a_3328_);
v___x_3334_ = lean_box(0);
v_isShared_3335_ = v_isSharedCheck_3351_;
goto v_resetjp_3333_;
}
v_resetjp_3333_:
{
uint8_t v___y_3337_; 
if (v_zetaDelta_3320_ == 0)
{
lean_object* v___x_3345_; uint8_t v___x_3346_; 
v___x_3345_ = l_Lean_LocalDecl_index(v_val_3332_);
v___x_3346_ = lean_nat_dec_lt(v___x_3345_, v___x_3319_);
lean_dec(v___x_3345_);
if (v___x_3346_ == 0)
{
lean_del_object(v___x_3334_);
goto v___jp_3342_;
}
else
{
lean_object* v___x_3347_; lean_object* v___x_3349_; 
lean_dec(v_val_3332_);
lean_del_object(v___x_3330_);
v___x_3347_ = lean_box(0);
if (v_isShared_3335_ == 0)
{
lean_ctor_set_tag(v___x_3334_, 0);
lean_ctor_set(v___x_3334_, 0, v___x_3347_);
v___x_3349_ = v___x_3334_;
goto v_reusejp_3348_;
}
else
{
lean_object* v_reuseFailAlloc_3350_; 
v_reuseFailAlloc_3350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3350_, 0, v___x_3347_);
v___x_3349_ = v_reuseFailAlloc_3350_;
goto v_reusejp_3348_;
}
v_reusejp_3348_:
{
return v___x_3349_;
}
}
}
else
{
lean_del_object(v___x_3334_);
goto v___jp_3342_;
}
v___jp_3336_:
{
lean_object* v___x_3338_; lean_object* v___x_3340_; 
v___x_3338_ = l_Lean_LocalDecl_value_x3f(v_val_3332_, v___y_3337_);
lean_dec(v_val_3332_);
if (v_isShared_3331_ == 0)
{
lean_ctor_set(v___x_3330_, 0, v___x_3338_);
v___x_3340_ = v___x_3330_;
goto v_reusejp_3339_;
}
else
{
lean_object* v_reuseFailAlloc_3341_; 
v_reuseFailAlloc_3341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3341_, 0, v___x_3338_);
v___x_3340_ = v_reuseFailAlloc_3341_;
goto v_reusejp_3339_;
}
v_reusejp_3339_:
{
return v___x_3340_;
}
}
v___jp_3342_:
{
if (v_zetaHave_3318_ == 0)
{
v___y_3337_ = v_zetaHave_3318_;
goto v___jp_3336_;
}
else
{
lean_object* v___x_3343_; uint8_t v___x_3344_; 
v___x_3343_ = l_Lean_LocalDecl_index(v_val_3332_);
v___x_3344_ = lean_nat_dec_le(v___x_3319_, v___x_3343_);
lean_dec(v___x_3343_);
v___y_3337_ = v___x_3344_;
goto v___jp_3336_;
}
}
}
}
else
{
lean_object* v___x_3352_; lean_object* v___x_3354_; 
lean_dec(v_a_3328_);
v___x_3352_ = lean_box(0);
if (v_isShared_3331_ == 0)
{
lean_ctor_set(v___x_3330_, 0, v___x_3352_);
v___x_3354_ = v___x_3330_;
goto v_reusejp_3353_;
}
else
{
lean_object* v_reuseFailAlloc_3355_; 
v_reuseFailAlloc_3355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3355_, 0, v___x_3352_);
v___x_3354_ = v_reuseFailAlloc_3355_;
goto v_reusejp_3353_;
}
v_reusejp_3353_:
{
return v___x_3354_;
}
}
}
}
else
{
lean_object* v_a_3357_; lean_object* v___x_3359_; uint8_t v_isShared_3360_; uint8_t v_isSharedCheck_3364_; 
v_a_3357_ = lean_ctor_get(v___x_3327_, 0);
v_isSharedCheck_3364_ = !lean_is_exclusive(v___x_3327_);
if (v_isSharedCheck_3364_ == 0)
{
v___x_3359_ = v___x_3327_;
v_isShared_3360_ = v_isSharedCheck_3364_;
goto v_resetjp_3358_;
}
else
{
lean_inc(v_a_3357_);
lean_dec(v___x_3327_);
v___x_3359_ = lean_box(0);
v_isShared_3360_ = v_isSharedCheck_3364_;
goto v_resetjp_3358_;
}
v_resetjp_3358_:
{
lean_object* v___x_3362_; 
if (v_isShared_3360_ == 0)
{
v___x_3362_ = v___x_3359_;
goto v_reusejp_3361_;
}
else
{
lean_object* v_reuseFailAlloc_3363_; 
v_reuseFailAlloc_3363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3363_, 0, v_a_3357_);
v___x_3362_ = v_reuseFailAlloc_3363_;
goto v_reusejp_3361_;
}
v_reusejp_3361_:
{
return v___x_3362_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__0___boxed(lean_object* v_zetaHave_3365_, lean_object* v___x_3366_, lean_object* v_zetaDelta_3367_, lean_object* v_fvarId_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_){
_start:
{
uint8_t v_zetaHave_boxed_3374_; uint8_t v_zetaDelta_boxed_3375_; lean_object* v_res_3376_; 
v_zetaHave_boxed_3374_ = lean_unbox(v_zetaHave_3365_);
v_zetaDelta_boxed_3375_ = lean_unbox(v_zetaDelta_3367_);
v_res_3376_ = l_Lean_Meta_zetaReduce___lam__0(v_zetaHave_boxed_3374_, v___x_3366_, v_zetaDelta_boxed_3375_, v_fvarId_3368_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_);
lean_dec(v___y_3372_);
lean_dec_ref(v___y_3371_);
lean_dec(v___y_3370_);
lean_dec_ref(v___y_3369_);
lean_dec(v_fvarId_3368_);
lean_dec(v___x_3366_);
return v_res_3376_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__1(lean_object* v_e_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_, lean_object* v___y_3381_){
_start:
{
lean_object* v___x_3383_; lean_object* v___x_3384_; 
v___x_3383_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3383_, 0, v_e_3377_);
v___x_3384_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3384_, 0, v___x_3383_);
return v___x_3384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__1___boxed(lean_object* v_e_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_){
_start:
{
lean_object* v_res_3391_; 
v_res_3391_ = l_Lean_Meta_zetaReduce___lam__1(v_e_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_);
lean_dec(v___y_3389_);
lean_dec_ref(v___y_3388_);
lean_dec(v___y_3387_);
lean_dec_ref(v___y_3386_);
return v_res_3391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__2(lean_object* v___f_3392_, lean_object* v_e_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_){
_start:
{
if (lean_obj_tag(v_e_3393_) == 1)
{
lean_object* v_fvarId_3399_; lean_object* v___x_3400_; 
v_fvarId_3399_ = lean_ctor_get(v_e_3393_, 0);
lean_inc(v___y_3397_);
lean_inc_ref(v___y_3396_);
lean_inc(v___y_3395_);
lean_inc_ref(v___y_3394_);
lean_inc(v_fvarId_3399_);
v___x_3400_ = lean_apply_6(v___f_3392_, v_fvarId_3399_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, lean_box(0));
if (lean_obj_tag(v___x_3400_) == 0)
{
lean_object* v_a_3401_; lean_object* v___x_3403_; uint8_t v_isShared_3404_; uint8_t v_isSharedCheck_3426_; 
v_a_3401_ = lean_ctor_get(v___x_3400_, 0);
v_isSharedCheck_3426_ = !lean_is_exclusive(v___x_3400_);
if (v_isSharedCheck_3426_ == 0)
{
v___x_3403_ = v___x_3400_;
v_isShared_3404_ = v_isSharedCheck_3426_;
goto v_resetjp_3402_;
}
else
{
lean_inc(v_a_3401_);
lean_dec(v___x_3400_);
v___x_3403_ = lean_box(0);
v_isShared_3404_ = v_isSharedCheck_3426_;
goto v_resetjp_3402_;
}
v_resetjp_3402_:
{
if (lean_obj_tag(v_a_3401_) == 1)
{
lean_object* v_val_3405_; lean_object* v___x_3407_; uint8_t v_isShared_3408_; uint8_t v_isSharedCheck_3421_; 
lean_del_object(v___x_3403_);
lean_dec_ref_known(v_e_3393_, 1);
v_val_3405_ = lean_ctor_get(v_a_3401_, 0);
v_isSharedCheck_3421_ = !lean_is_exclusive(v_a_3401_);
if (v_isSharedCheck_3421_ == 0)
{
v___x_3407_ = v_a_3401_;
v_isShared_3408_ = v_isSharedCheck_3421_;
goto v_resetjp_3406_;
}
else
{
lean_inc(v_val_3405_);
lean_dec(v_a_3401_);
v___x_3407_ = lean_box(0);
v_isShared_3408_ = v_isSharedCheck_3421_;
goto v_resetjp_3406_;
}
v_resetjp_3406_:
{
lean_object* v___x_3409_; lean_object* v_a_3410_; lean_object* v___x_3412_; uint8_t v_isShared_3413_; uint8_t v_isSharedCheck_3420_; 
v___x_3409_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_val_3405_, v___y_3395_);
v_a_3410_ = lean_ctor_get(v___x_3409_, 0);
v_isSharedCheck_3420_ = !lean_is_exclusive(v___x_3409_);
if (v_isSharedCheck_3420_ == 0)
{
v___x_3412_ = v___x_3409_;
v_isShared_3413_ = v_isSharedCheck_3420_;
goto v_resetjp_3411_;
}
else
{
lean_inc(v_a_3410_);
lean_dec(v___x_3409_);
v___x_3412_ = lean_box(0);
v_isShared_3413_ = v_isSharedCheck_3420_;
goto v_resetjp_3411_;
}
v_resetjp_3411_:
{
lean_object* v___x_3415_; 
if (v_isShared_3408_ == 0)
{
lean_ctor_set(v___x_3407_, 0, v_a_3410_);
v___x_3415_ = v___x_3407_;
goto v_reusejp_3414_;
}
else
{
lean_object* v_reuseFailAlloc_3419_; 
v_reuseFailAlloc_3419_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3419_, 0, v_a_3410_);
v___x_3415_ = v_reuseFailAlloc_3419_;
goto v_reusejp_3414_;
}
v_reusejp_3414_:
{
lean_object* v___x_3417_; 
if (v_isShared_3413_ == 0)
{
lean_ctor_set(v___x_3412_, 0, v___x_3415_);
v___x_3417_ = v___x_3412_;
goto v_reusejp_3416_;
}
else
{
lean_object* v_reuseFailAlloc_3418_; 
v_reuseFailAlloc_3418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3418_, 0, v___x_3415_);
v___x_3417_ = v_reuseFailAlloc_3418_;
goto v_reusejp_3416_;
}
v_reusejp_3416_:
{
return v___x_3417_;
}
}
}
}
}
else
{
lean_object* v___x_3422_; lean_object* v___x_3424_; 
lean_dec(v_a_3401_);
v___x_3422_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3422_, 0, v_e_3393_);
if (v_isShared_3404_ == 0)
{
lean_ctor_set(v___x_3403_, 0, v___x_3422_);
v___x_3424_ = v___x_3403_;
goto v_reusejp_3423_;
}
else
{
lean_object* v_reuseFailAlloc_3425_; 
v_reuseFailAlloc_3425_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3425_, 0, v___x_3422_);
v___x_3424_ = v_reuseFailAlloc_3425_;
goto v_reusejp_3423_;
}
v_reusejp_3423_:
{
return v___x_3424_;
}
}
}
}
else
{
lean_object* v_a_3427_; lean_object* v___x_3429_; uint8_t v_isShared_3430_; uint8_t v_isSharedCheck_3434_; 
lean_dec_ref_known(v_e_3393_, 1);
v_a_3427_ = lean_ctor_get(v___x_3400_, 0);
v_isSharedCheck_3434_ = !lean_is_exclusive(v___x_3400_);
if (v_isSharedCheck_3434_ == 0)
{
v___x_3429_ = v___x_3400_;
v_isShared_3430_ = v_isSharedCheck_3434_;
goto v_resetjp_3428_;
}
else
{
lean_inc(v_a_3427_);
lean_dec(v___x_3400_);
v___x_3429_ = lean_box(0);
v_isShared_3430_ = v_isSharedCheck_3434_;
goto v_resetjp_3428_;
}
v_resetjp_3428_:
{
lean_object* v___x_3432_; 
if (v_isShared_3430_ == 0)
{
v___x_3432_ = v___x_3429_;
goto v_reusejp_3431_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v_a_3427_);
v___x_3432_ = v_reuseFailAlloc_3433_;
goto v_reusejp_3431_;
}
v_reusejp_3431_:
{
return v___x_3432_;
}
}
}
}
else
{
lean_object* v___x_3435_; lean_object* v___x_3436_; 
lean_dec_ref(v_e_3393_);
lean_dec_ref(v___f_3392_);
v___x_3435_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_3436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3436_, 0, v___x_3435_);
return v___x_3436_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__2___boxed(lean_object* v___f_3437_, lean_object* v_e_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_){
_start:
{
lean_object* v_res_3444_; 
v_res_3444_ = l_Lean_Meta_zetaReduce___lam__2(v___f_3437_, v_e_3438_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_);
lean_dec(v___y_3442_);
lean_dec_ref(v___y_3441_);
lean_dec(v___y_3440_);
lean_dec_ref(v___y_3439_);
return v_res_3444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__4(lean_object* v___f_3445_, lean_object* v_e_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_){
_start:
{
lean_object* v___x_3452_; 
v___x_3452_ = l_Lean_Expr_getAppFn(v_e_3446_);
if (lean_obj_tag(v___x_3452_) == 1)
{
lean_object* v_fvarId_3453_; lean_object* v___x_3454_; 
v_fvarId_3453_ = lean_ctor_get(v___x_3452_, 0);
lean_inc(v_fvarId_3453_);
lean_dec_ref_known(v___x_3452_, 1);
lean_inc(v___y_3450_);
lean_inc_ref(v___y_3449_);
lean_inc(v___y_3448_);
lean_inc_ref(v___y_3447_);
v___x_3454_ = lean_apply_6(v___f_3445_, v_fvarId_3453_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, lean_box(0));
if (lean_obj_tag(v___x_3454_) == 0)
{
lean_object* v_a_3455_; lean_object* v___x_3457_; uint8_t v_isShared_3458_; uint8_t v_isSharedCheck_3487_; 
v_a_3455_ = lean_ctor_get(v___x_3454_, 0);
v_isSharedCheck_3487_ = !lean_is_exclusive(v___x_3454_);
if (v_isSharedCheck_3487_ == 0)
{
v___x_3457_ = v___x_3454_;
v_isShared_3458_ = v_isSharedCheck_3487_;
goto v_resetjp_3456_;
}
else
{
lean_inc(v_a_3455_);
lean_dec(v___x_3454_);
v___x_3457_ = lean_box(0);
v_isShared_3458_ = v_isSharedCheck_3487_;
goto v_resetjp_3456_;
}
v_resetjp_3456_:
{
if (lean_obj_tag(v_a_3455_) == 1)
{
lean_object* v_val_3459_; lean_object* v___x_3461_; uint8_t v_isShared_3462_; uint8_t v_isSharedCheck_3482_; 
lean_del_object(v___x_3457_);
v_val_3459_ = lean_ctor_get(v_a_3455_, 0);
v_isSharedCheck_3482_ = !lean_is_exclusive(v_a_3455_);
if (v_isSharedCheck_3482_ == 0)
{
v___x_3461_ = v_a_3455_;
v_isShared_3462_ = v_isSharedCheck_3482_;
goto v_resetjp_3460_;
}
else
{
lean_inc(v_val_3459_);
lean_dec(v_a_3455_);
v___x_3461_ = lean_box(0);
v_isShared_3462_ = v_isSharedCheck_3482_;
goto v_resetjp_3460_;
}
v_resetjp_3460_:
{
lean_object* v___x_3463_; lean_object* v_a_3464_; lean_object* v___x_3466_; uint8_t v_isShared_3467_; uint8_t v_isSharedCheck_3481_; 
v___x_3463_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_val_3459_, v___y_3448_);
v_a_3464_ = lean_ctor_get(v___x_3463_, 0);
v_isSharedCheck_3481_ = !lean_is_exclusive(v___x_3463_);
if (v_isSharedCheck_3481_ == 0)
{
v___x_3466_ = v___x_3463_;
v_isShared_3467_ = v_isSharedCheck_3481_;
goto v_resetjp_3465_;
}
else
{
lean_inc(v_a_3464_);
lean_dec(v___x_3463_);
v___x_3466_ = lean_box(0);
v_isShared_3467_ = v_isSharedCheck_3481_;
goto v_resetjp_3465_;
}
v_resetjp_3465_:
{
lean_object* v___y_3469_; uint8_t v___x_3477_; 
v___x_3477_ = l_Lean_Expr_isApp(v_e_3446_);
if (v___x_3477_ == 0)
{
lean_object* v___x_3478_; 
v___x_3478_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_3469_ = v___x_3478_;
goto v___jp_3468_;
}
else
{
lean_object* v___x_3479_; lean_object* v___x_3480_; 
v___x_3479_ = l_Lean_Expr_getAppNumArgs(v_e_3446_);
v___x_3480_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3479_, v_e_3446_);
lean_dec(v___x_3479_);
v___y_3469_ = v___x_3480_;
goto v___jp_3468_;
}
v___jp_3468_:
{
lean_object* v___x_3470_; lean_object* v___x_3472_; 
v___x_3470_ = l_Lean_Expr_beta(v_a_3464_, v___y_3469_);
if (v_isShared_3462_ == 0)
{
lean_ctor_set(v___x_3461_, 0, v___x_3470_);
v___x_3472_ = v___x_3461_;
goto v_reusejp_3471_;
}
else
{
lean_object* v_reuseFailAlloc_3476_; 
v_reuseFailAlloc_3476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3476_, 0, v___x_3470_);
v___x_3472_ = v_reuseFailAlloc_3476_;
goto v_reusejp_3471_;
}
v_reusejp_3471_:
{
lean_object* v___x_3474_; 
if (v_isShared_3467_ == 0)
{
lean_ctor_set(v___x_3466_, 0, v___x_3472_);
v___x_3474_ = v___x_3466_;
goto v_reusejp_3473_;
}
else
{
lean_object* v_reuseFailAlloc_3475_; 
v_reuseFailAlloc_3475_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3475_, 0, v___x_3472_);
v___x_3474_ = v_reuseFailAlloc_3475_;
goto v_reusejp_3473_;
}
v_reusejp_3473_:
{
return v___x_3474_;
}
}
}
}
}
}
else
{
lean_object* v___x_3483_; lean_object* v___x_3485_; 
lean_dec(v_a_3455_);
v___x_3483_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
if (v_isShared_3458_ == 0)
{
lean_ctor_set(v___x_3457_, 0, v___x_3483_);
v___x_3485_ = v___x_3457_;
goto v_reusejp_3484_;
}
else
{
lean_object* v_reuseFailAlloc_3486_; 
v_reuseFailAlloc_3486_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3486_, 0, v___x_3483_);
v___x_3485_ = v_reuseFailAlloc_3486_;
goto v_reusejp_3484_;
}
v_reusejp_3484_:
{
return v___x_3485_;
}
}
}
}
else
{
lean_object* v_a_3488_; lean_object* v___x_3490_; uint8_t v_isShared_3491_; uint8_t v_isSharedCheck_3495_; 
v_a_3488_ = lean_ctor_get(v___x_3454_, 0);
v_isSharedCheck_3495_ = !lean_is_exclusive(v___x_3454_);
if (v_isSharedCheck_3495_ == 0)
{
v___x_3490_ = v___x_3454_;
v_isShared_3491_ = v_isSharedCheck_3495_;
goto v_resetjp_3489_;
}
else
{
lean_inc(v_a_3488_);
lean_dec(v___x_3454_);
v___x_3490_ = lean_box(0);
v_isShared_3491_ = v_isSharedCheck_3495_;
goto v_resetjp_3489_;
}
v_resetjp_3489_:
{
lean_object* v___x_3493_; 
if (v_isShared_3491_ == 0)
{
v___x_3493_ = v___x_3490_;
goto v_reusejp_3492_;
}
else
{
lean_object* v_reuseFailAlloc_3494_; 
v_reuseFailAlloc_3494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3494_, 0, v_a_3488_);
v___x_3493_ = v_reuseFailAlloc_3494_;
goto v_reusejp_3492_;
}
v_reusejp_3492_:
{
return v___x_3493_;
}
}
}
}
else
{
lean_object* v___x_3496_; lean_object* v___x_3497_; 
lean_dec_ref(v___x_3452_);
lean_dec_ref(v___f_3445_);
v___x_3496_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_3497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3497_, 0, v___x_3496_);
return v___x_3497_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___lam__4___boxed(lean_object* v___f_3498_, lean_object* v_e_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_){
_start:
{
lean_object* v_res_3505_; 
v_res_3505_ = l_Lean_Meta_zetaReduce___lam__4(v___f_3498_, v_e_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_);
lean_dec(v___y_3503_);
lean_dec_ref(v___y_3502_);
lean_dec(v___y_3501_);
lean_dec_ref(v___y_3500_);
lean_dec_ref(v_e_3499_);
return v_res_3505_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_object* v_00_u03b1_3506_, lean_object* v_x_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_){
_start:
{
lean_object* v___x_3513_; lean_object* v___x_3514_; 
v___x_3513_ = lean_apply_1(v_x_3507_, lean_box(0));
v___x_3514_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3514_, 0, v___x_3513_);
return v___x_3514_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0___boxed(lean_object* v_00_u03b1_3515_, lean_object* v_x_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_){
_start:
{
lean_object* v_res_3522_; 
v_res_3522_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(v_00_u03b1_3515_, v_x_3516_, v___y_3517_, v___y_3518_, v___y_3519_, v___y_3520_);
lean_dec(v___y_3520_);
lean_dec_ref(v___y_3519_);
lean_dec(v___y_3518_);
lean_dec_ref(v___y_3517_);
return v_res_3522_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2(lean_object* v___x_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_){
_start:
{
lean_object* v___x_3529_; 
v___x_3529_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3529_, 0, v___x_3523_);
return v___x_3529_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed(lean_object* v___x_3530_, lean_object* v___y_3531_, lean_object* v___y_3532_, lean_object* v___y_3533_, lean_object* v___y_3534_, lean_object* v___y_3535_){
_start:
{
lean_object* v_res_3536_; 
v_res_3536_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2(v___x_3530_, v___y_3531_, v___y_3532_, v___y_3533_, v___y_3534_);
lean_dec(v___y_3534_);
lean_dec_ref(v___y_3533_);
lean_dec(v___y_3532_);
lean_dec_ref(v___y_3531_);
return v_res_3536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0(lean_object* v_k_3537_, lean_object* v___y_3538_, lean_object* v_b_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_){
_start:
{
lean_object* v___x_3545_; 
lean_inc(v___y_3543_);
lean_inc_ref(v___y_3542_);
lean_inc(v___y_3541_);
lean_inc_ref(v___y_3540_);
lean_inc(v___y_3538_);
v___x_3545_ = lean_apply_7(v_k_3537_, v_b_3539_, v___y_3538_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_, lean_box(0));
return v___x_3545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed(lean_object* v_k_3546_, lean_object* v___y_3547_, lean_object* v_b_3548_, lean_object* v___y_3549_, lean_object* v___y_3550_, lean_object* v___y_3551_, lean_object* v___y_3552_, lean_object* v___y_3553_){
_start:
{
lean_object* v_res_3554_; 
v_res_3554_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0(v_k_3546_, v___y_3547_, v_b_3548_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_);
lean_dec(v___y_3552_);
lean_dec_ref(v___y_3551_);
lean_dec(v___y_3550_);
lean_dec_ref(v___y_3549_);
lean_dec(v___y_3547_);
return v_res_3554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(lean_object* v_name_3555_, uint8_t v_bi_3556_, lean_object* v_type_3557_, lean_object* v_k_3558_, uint8_t v_kind_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_){
_start:
{
lean_object* v___f_3566_; lean_object* v___x_3567_; 
lean_inc(v___y_3560_);
v___f_3566_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3566_, 0, v_k_3558_);
lean_closure_set(v___f_3566_, 1, v___y_3560_);
v___x_3567_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_3555_, v_bi_3556_, v_type_3557_, v___f_3566_, v_kind_3559_, v___y_3561_, v___y_3562_, v___y_3563_, v___y_3564_);
if (lean_obj_tag(v___x_3567_) == 0)
{
return v___x_3567_;
}
else
{
lean_object* v_a_3568_; lean_object* v___x_3570_; uint8_t v_isShared_3571_; uint8_t v_isSharedCheck_3575_; 
v_a_3568_ = lean_ctor_get(v___x_3567_, 0);
v_isSharedCheck_3575_ = !lean_is_exclusive(v___x_3567_);
if (v_isSharedCheck_3575_ == 0)
{
v___x_3570_ = v___x_3567_;
v_isShared_3571_ = v_isSharedCheck_3575_;
goto v_resetjp_3569_;
}
else
{
lean_inc(v_a_3568_);
lean_dec(v___x_3567_);
v___x_3570_ = lean_box(0);
v_isShared_3571_ = v_isSharedCheck_3575_;
goto v_resetjp_3569_;
}
v_resetjp_3569_:
{
lean_object* v___x_3573_; 
if (v_isShared_3571_ == 0)
{
v___x_3573_ = v___x_3570_;
goto v_reusejp_3572_;
}
else
{
lean_object* v_reuseFailAlloc_3574_; 
v_reuseFailAlloc_3574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3574_, 0, v_a_3568_);
v___x_3573_ = v_reuseFailAlloc_3574_;
goto v_reusejp_3572_;
}
v_reusejp_3572_:
{
return v___x_3573_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___boxed(lean_object* v_name_3576_, lean_object* v_bi_3577_, lean_object* v_type_3578_, lean_object* v_k_3579_, lean_object* v_kind_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_, lean_object* v___y_3586_){
_start:
{
uint8_t v_bi_boxed_3587_; uint8_t v_kind_boxed_3588_; lean_object* v_res_3589_; 
v_bi_boxed_3587_ = lean_unbox(v_bi_3577_);
v_kind_boxed_3588_ = lean_unbox(v_kind_3580_);
v_res_3589_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_name_3576_, v_bi_boxed_3587_, v_type_3578_, v_k_3579_, v_kind_boxed_3588_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_, v___y_3585_);
lean_dec(v___y_3585_);
lean_dec_ref(v___y_3584_);
lean_dec(v___y_3583_);
lean_dec_ref(v___y_3582_);
lean_dec(v___y_3581_);
return v_res_3589_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(lean_object* v_name_3590_, lean_object* v_type_3591_, lean_object* v_val_3592_, lean_object* v_k_3593_, uint8_t v_nondep_3594_, uint8_t v_kind_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_, lean_object* v___y_3599_, lean_object* v___y_3600_){
_start:
{
lean_object* v___f_3602_; lean_object* v___x_3603_; 
lean_inc(v___y_3596_);
v___f_3602_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg___lam__0___boxed), 8, 2);
lean_closure_set(v___f_3602_, 0, v_k_3593_);
lean_closure_set(v___f_3602_, 1, v___y_3596_);
v___x_3603_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_3590_, v_type_3591_, v_val_3592_, v___f_3602_, v_nondep_3594_, v_kind_3595_, v___y_3597_, v___y_3598_, v___y_3599_, v___y_3600_);
if (lean_obj_tag(v___x_3603_) == 0)
{
return v___x_3603_;
}
else
{
lean_object* v_a_3604_; lean_object* v___x_3606_; uint8_t v_isShared_3607_; uint8_t v_isSharedCheck_3611_; 
v_a_3604_ = lean_ctor_get(v___x_3603_, 0);
v_isSharedCheck_3611_ = !lean_is_exclusive(v___x_3603_);
if (v_isSharedCheck_3611_ == 0)
{
v___x_3606_ = v___x_3603_;
v_isShared_3607_ = v_isSharedCheck_3611_;
goto v_resetjp_3605_;
}
else
{
lean_inc(v_a_3604_);
lean_dec(v___x_3603_);
v___x_3606_ = lean_box(0);
v_isShared_3607_ = v_isSharedCheck_3611_;
goto v_resetjp_3605_;
}
v_resetjp_3605_:
{
lean_object* v___x_3609_; 
if (v_isShared_3607_ == 0)
{
v___x_3609_ = v___x_3606_;
goto v_reusejp_3608_;
}
else
{
lean_object* v_reuseFailAlloc_3610_; 
v_reuseFailAlloc_3610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3610_, 0, v_a_3604_);
v___x_3609_ = v_reuseFailAlloc_3610_;
goto v_reusejp_3608_;
}
v_reusejp_3608_:
{
return v___x_3609_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg___boxed(lean_object* v_name_3612_, lean_object* v_type_3613_, lean_object* v_val_3614_, lean_object* v_k_3615_, lean_object* v_nondep_3616_, lean_object* v_kind_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_){
_start:
{
uint8_t v_nondep_boxed_3624_; uint8_t v_kind_boxed_3625_; lean_object* v_res_3626_; 
v_nondep_boxed_3624_ = lean_unbox(v_nondep_3616_);
v_kind_boxed_3625_ = lean_unbox(v_kind_3617_);
v_res_3626_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(v_name_3612_, v_type_3613_, v_val_3614_, v_k_3615_, v_nondep_boxed_3624_, v_kind_boxed_3625_, v___y_3618_, v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_);
lean_dec(v___y_3622_);
lean_dec_ref(v___y_3621_);
lean_dec(v___y_3620_);
lean_dec_ref(v___y_3619_);
lean_dec(v___y_3618_);
return v_res_3626_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(lean_object* v_ref_3627_){
_start:
{
lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; 
v___x_3629_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Core_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__4_spec__6___redArg___closed__5);
v___x_3630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3630_, 0, v_ref_3627_);
lean_ctor_set(v___x_3630_, 1, v___x_3629_);
v___x_3631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3631_, 0, v___x_3630_);
return v___x_3631_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg___boxed(lean_object* v_ref_3632_, lean_object* v___y_3633_){
_start:
{
lean_object* v_res_3634_; 
v_res_3634_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_ref_3632_);
return v_res_3634_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(lean_object* v_x_3635_, lean_object* v___y_3636_, lean_object* v___y_3637_, lean_object* v___y_3638_, lean_object* v___y_3639_, lean_object* v___y_3640_){
_start:
{
lean_object* v___y_3643_; lean_object* v_toCold_3652_; lean_object* v_currRecDepth_3653_; lean_object* v_ref_3654_; uint16_t v_optionFlags_3655_; uint8_t v_suppressElabErrors_3656_; uint8_t v_checkDeprecated_3657_; uint8_t v_isRecordingDeps_3658_; lean_object* v_maxRecDepth_3664_; lean_object* v___x_3665_; uint8_t v___x_3666_; 
v_toCold_3652_ = lean_ctor_get(v___y_3639_, 0);
v_currRecDepth_3653_ = lean_ctor_get(v___y_3639_, 1);
v_ref_3654_ = lean_ctor_get(v___y_3639_, 2);
v_optionFlags_3655_ = lean_ctor_get_uint16(v___y_3639_, sizeof(void*)*3);
v_suppressElabErrors_3656_ = lean_ctor_get_uint8(v___y_3639_, sizeof(void*)*3 + 2);
v_checkDeprecated_3657_ = lean_ctor_get_uint8(v___y_3639_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3658_ = lean_ctor_get_uint8(v___y_3639_, sizeof(void*)*3 + 4);
v_maxRecDepth_3664_ = lean_ctor_get(v_toCold_3652_, 3);
v___x_3665_ = lean_unsigned_to_nat(0u);
v___x_3666_ = lean_nat_dec_eq(v_maxRecDepth_3664_, v___x_3665_);
if (v___x_3666_ == 0)
{
uint8_t v___x_3667_; 
v___x_3667_ = lean_nat_dec_eq(v_currRecDepth_3653_, v_maxRecDepth_3664_);
if (v___x_3667_ == 0)
{
goto v___jp_3659_;
}
else
{
lean_object* v___x_3668_; 
lean_dec_ref(v_x_3635_);
lean_inc(v_ref_3654_);
v___x_3668_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_ref_3654_);
v___y_3643_ = v___x_3668_;
goto v___jp_3642_;
}
}
else
{
goto v___jp_3659_;
}
v___jp_3642_:
{
if (lean_obj_tag(v___y_3643_) == 0)
{
return v___y_3643_;
}
else
{
lean_object* v_a_3644_; lean_object* v___x_3646_; uint8_t v_isShared_3647_; uint8_t v_isSharedCheck_3651_; 
v_a_3644_ = lean_ctor_get(v___y_3643_, 0);
v_isSharedCheck_3651_ = !lean_is_exclusive(v___y_3643_);
if (v_isSharedCheck_3651_ == 0)
{
v___x_3646_ = v___y_3643_;
v_isShared_3647_ = v_isSharedCheck_3651_;
goto v_resetjp_3645_;
}
else
{
lean_inc(v_a_3644_);
lean_dec(v___y_3643_);
v___x_3646_ = lean_box(0);
v_isShared_3647_ = v_isSharedCheck_3651_;
goto v_resetjp_3645_;
}
v_resetjp_3645_:
{
lean_object* v___x_3649_; 
if (v_isShared_3647_ == 0)
{
v___x_3649_ = v___x_3646_;
goto v_reusejp_3648_;
}
else
{
lean_object* v_reuseFailAlloc_3650_; 
v_reuseFailAlloc_3650_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3650_, 0, v_a_3644_);
v___x_3649_ = v_reuseFailAlloc_3650_;
goto v_reusejp_3648_;
}
v_reusejp_3648_:
{
return v___x_3649_;
}
}
}
}
v___jp_3659_:
{
lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3662_; lean_object* v___x_3663_; 
v___x_3660_ = lean_unsigned_to_nat(1u);
v___x_3661_ = lean_nat_add(v_currRecDepth_3653_, v___x_3660_);
lean_inc(v_ref_3654_);
lean_inc_ref(v_toCold_3652_);
v___x_3662_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3662_, 0, v_toCold_3652_);
lean_ctor_set(v___x_3662_, 1, v___x_3661_);
lean_ctor_set(v___x_3662_, 2, v_ref_3654_);
lean_ctor_set_uint16(v___x_3662_, sizeof(void*)*3, v_optionFlags_3655_);
lean_ctor_set_uint8(v___x_3662_, sizeof(void*)*3 + 2, v_suppressElabErrors_3656_);
lean_ctor_set_uint8(v___x_3662_, sizeof(void*)*3 + 3, v_checkDeprecated_3657_);
lean_ctor_set_uint8(v___x_3662_, sizeof(void*)*3 + 4, v_isRecordingDeps_3658_);
lean_inc(v___y_3640_);
lean_inc(v___y_3638_);
lean_inc_ref(v___y_3637_);
lean_inc(v___y_3636_);
v___x_3663_ = lean_apply_6(v_x_3635_, v___y_3636_, v___y_3637_, v___y_3638_, v___x_3662_, v___y_3640_, lean_box(0));
v___y_3643_ = v___x_3663_;
goto v___jp_3642_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg___boxed(lean_object* v_x_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_){
_start:
{
lean_object* v_res_3676_; 
v_res_3676_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(v_x_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_);
lean_dec(v___y_3674_);
lean_dec_ref(v___y_3673_);
lean_dec(v___y_3672_);
lean_dec_ref(v___y_3671_);
lean_dec(v___y_3670_);
return v_res_3676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_object* v_00_u03b1_3677_, lean_object* v_x_3678_, lean_object* v___y_3679_, lean_object* v___y_3680_, lean_object* v___y_3681_, lean_object* v___y_3682_){
_start:
{
lean_object* v___x_3684_; lean_object* v___x_3685_; 
v___x_3684_ = lean_apply_1(v_x_3678_, lean_box(0));
v___x_3685_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3685_, 0, v___x_3684_);
return v___x_3685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0___boxed(lean_object* v_00_u03b1_3686_, lean_object* v_x_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_){
_start:
{
lean_object* v_res_3693_; 
v_res_3693_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(v_00_u03b1_3686_, v_x_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_);
lean_dec(v___y_3691_);
lean_dec_ref(v___y_3690_);
lean_dec(v___y_3689_);
lean_dec_ref(v___y_3688_);
return v_res_3693_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0___boxed(lean_object* v_fvars_3694_, lean_object* v_pre_3695_, lean_object* v_post_3696_, lean_object* v_usedLetOnly_3697_, lean_object* v_skipConstInApp_3698_, lean_object* v_skipInstances_3699_, lean_object* v_body_3700_, lean_object* v_x_3701_, lean_object* v___y_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_, lean_object* v___y_3706_, lean_object* v___y_3707_){
_start:
{
uint8_t v_usedLetOnly_boxed_3708_; uint8_t v_skipConstInApp_boxed_3709_; uint8_t v_skipInstances_boxed_3710_; lean_object* v_res_3711_; 
v_usedLetOnly_boxed_3708_ = lean_unbox(v_usedLetOnly_3697_);
v_skipConstInApp_boxed_3709_ = lean_unbox(v_skipConstInApp_3698_);
v_skipInstances_boxed_3710_ = lean_unbox(v_skipInstances_3699_);
v_res_3711_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0(v_fvars_3694_, v_pre_3695_, v_post_3696_, v_usedLetOnly_boxed_3708_, v_skipConstInApp_boxed_3709_, v_skipInstances_boxed_3710_, v_body_3700_, v_x_3701_, v___y_3702_, v___y_3703_, v___y_3704_, v___y_3705_, v___y_3706_);
lean_dec(v___y_3706_);
lean_dec_ref(v___y_3705_);
lean_dec(v___y_3704_);
lean_dec_ref(v___y_3703_);
lean_dec(v___y_3702_);
return v_res_3711_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(lean_object* v_pre_3712_, lean_object* v_post_3713_, uint8_t v_usedLetOnly_3714_, uint8_t v_skipConstInApp_3715_, uint8_t v_skipInstances_3716_, size_t v_sz_3717_, size_t v_i_3718_, lean_object* v_bs_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_){
_start:
{
uint8_t v___x_3726_; 
v___x_3726_ = lean_usize_dec_lt(v_i_3718_, v_sz_3717_);
if (v___x_3726_ == 0)
{
lean_object* v___x_3727_; 
lean_dec_ref(v_post_3713_);
lean_dec_ref(v_pre_3712_);
v___x_3727_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3727_, 0, v_bs_3719_);
return v___x_3727_;
}
else
{
lean_object* v_v_3728_; lean_object* v___x_3729_; lean_object* v_bs_x27_3730_; lean_object* v___x_3731_; 
v_v_3728_ = lean_array_uget(v_bs_3719_, v_i_3718_);
v___x_3729_ = lean_unsigned_to_nat(0u);
v_bs_x27_3730_ = lean_array_uset(v_bs_3719_, v_i_3718_, v___x_3729_);
lean_inc_ref(v_post_3713_);
lean_inc_ref(v_pre_3712_);
v___x_3731_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3712_, v_post_3713_, v_usedLetOnly_3714_, v_skipConstInApp_3715_, v_skipInstances_3716_, v_v_3728_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_);
if (lean_obj_tag(v___x_3731_) == 0)
{
lean_object* v_a_3732_; size_t v___x_3733_; size_t v___x_3734_; lean_object* v___x_3735_; 
v_a_3732_ = lean_ctor_get(v___x_3731_, 0);
lean_inc(v_a_3732_);
lean_dec_ref_known(v___x_3731_, 1);
v___x_3733_ = ((size_t)1ULL);
v___x_3734_ = lean_usize_add(v_i_3718_, v___x_3733_);
v___x_3735_ = lean_array_uset(v_bs_x27_3730_, v_i_3718_, v_a_3732_);
v_i_3718_ = v___x_3734_;
v_bs_3719_ = v___x_3735_;
goto _start;
}
else
{
lean_object* v_a_3737_; lean_object* v___x_3739_; uint8_t v_isShared_3740_; uint8_t v_isSharedCheck_3744_; 
lean_dec_ref(v_bs_x27_3730_);
lean_dec_ref(v_post_3713_);
lean_dec_ref(v_pre_3712_);
v_a_3737_ = lean_ctor_get(v___x_3731_, 0);
v_isSharedCheck_3744_ = !lean_is_exclusive(v___x_3731_);
if (v_isSharedCheck_3744_ == 0)
{
v___x_3739_ = v___x_3731_;
v_isShared_3740_ = v_isSharedCheck_3744_;
goto v_resetjp_3738_;
}
else
{
lean_inc(v_a_3737_);
lean_dec(v___x_3731_);
v___x_3739_ = lean_box(0);
v_isShared_3740_ = v_isSharedCheck_3744_;
goto v_resetjp_3738_;
}
v_resetjp_3738_:
{
lean_object* v___x_3742_; 
if (v_isShared_3740_ == 0)
{
v___x_3742_ = v___x_3739_;
goto v_reusejp_3741_;
}
else
{
lean_object* v_reuseFailAlloc_3743_; 
v_reuseFailAlloc_3743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3743_, 0, v_a_3737_);
v___x_3742_ = v_reuseFailAlloc_3743_;
goto v_reusejp_3741_;
}
v_reusejp_3741_:
{
return v___x_3742_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(lean_object* v_pre_3745_, lean_object* v_post_3746_, uint8_t v_usedLetOnly_3747_, uint8_t v_skipConstInApp_3748_, uint8_t v_skipInstances_3749_, lean_object* v_e_3750_, lean_object* v_a_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_, lean_object* v___y_3755_){
_start:
{
lean_object* v___x_3757_; 
lean_inc_ref(v_post_3746_);
lean_inc(v___y_3755_);
lean_inc_ref(v___y_3754_);
lean_inc(v___y_3753_);
lean_inc_ref(v___y_3752_);
lean_inc_ref(v_e_3750_);
v___x_3757_ = lean_apply_6(v_post_3746_, v_e_3750_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_, lean_box(0));
if (lean_obj_tag(v___x_3757_) == 0)
{
lean_object* v_a_3758_; lean_object* v___x_3760_; uint8_t v_isShared_3761_; uint8_t v_isSharedCheck_3776_; 
v_a_3758_ = lean_ctor_get(v___x_3757_, 0);
v_isSharedCheck_3776_ = !lean_is_exclusive(v___x_3757_);
if (v_isSharedCheck_3776_ == 0)
{
v___x_3760_ = v___x_3757_;
v_isShared_3761_ = v_isSharedCheck_3776_;
goto v_resetjp_3759_;
}
else
{
lean_inc(v_a_3758_);
lean_dec(v___x_3757_);
v___x_3760_ = lean_box(0);
v_isShared_3761_ = v_isSharedCheck_3776_;
goto v_resetjp_3759_;
}
v_resetjp_3759_:
{
switch(lean_obj_tag(v_a_3758_))
{
case 0:
{
lean_object* v_e_3762_; lean_object* v___x_3764_; 
lean_dec_ref(v_e_3750_);
lean_dec_ref(v_post_3746_);
lean_dec_ref(v_pre_3745_);
v_e_3762_ = lean_ctor_get(v_a_3758_, 0);
lean_inc_ref(v_e_3762_);
lean_dec_ref_known(v_a_3758_, 1);
if (v_isShared_3761_ == 0)
{
lean_ctor_set(v___x_3760_, 0, v_e_3762_);
v___x_3764_ = v___x_3760_;
goto v_reusejp_3763_;
}
else
{
lean_object* v_reuseFailAlloc_3765_; 
v_reuseFailAlloc_3765_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3765_, 0, v_e_3762_);
v___x_3764_ = v_reuseFailAlloc_3765_;
goto v_reusejp_3763_;
}
v_reusejp_3763_:
{
return v___x_3764_;
}
}
case 1:
{
lean_object* v_e_3766_; lean_object* v___x_3767_; 
lean_del_object(v___x_3760_);
lean_dec_ref(v_e_3750_);
v_e_3766_ = lean_ctor_get(v_a_3758_, 0);
lean_inc_ref(v_e_3766_);
lean_dec_ref_known(v_a_3758_, 1);
v___x_3767_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3745_, v_post_3746_, v_usedLetOnly_3747_, v_skipConstInApp_3748_, v_skipInstances_3749_, v_e_3766_, v_a_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_);
return v___x_3767_;
}
default: 
{
lean_object* v_e_x3f_3768_; 
lean_dec_ref(v_post_3746_);
lean_dec_ref(v_pre_3745_);
v_e_x3f_3768_ = lean_ctor_get(v_a_3758_, 0);
lean_inc(v_e_x3f_3768_);
lean_dec_ref_known(v_a_3758_, 1);
if (lean_obj_tag(v_e_x3f_3768_) == 0)
{
lean_object* v___x_3770_; 
if (v_isShared_3761_ == 0)
{
lean_ctor_set(v___x_3760_, 0, v_e_3750_);
v___x_3770_ = v___x_3760_;
goto v_reusejp_3769_;
}
else
{
lean_object* v_reuseFailAlloc_3771_; 
v_reuseFailAlloc_3771_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3771_, 0, v_e_3750_);
v___x_3770_ = v_reuseFailAlloc_3771_;
goto v_reusejp_3769_;
}
v_reusejp_3769_:
{
return v___x_3770_;
}
}
else
{
lean_object* v_val_3772_; lean_object* v___x_3774_; 
lean_dec_ref(v_e_3750_);
v_val_3772_ = lean_ctor_get(v_e_x3f_3768_, 0);
lean_inc(v_val_3772_);
lean_dec_ref_known(v_e_x3f_3768_, 1);
if (v_isShared_3761_ == 0)
{
lean_ctor_set(v___x_3760_, 0, v_val_3772_);
v___x_3774_ = v___x_3760_;
goto v_reusejp_3773_;
}
else
{
lean_object* v_reuseFailAlloc_3775_; 
v_reuseFailAlloc_3775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3775_, 0, v_val_3772_);
v___x_3774_ = v_reuseFailAlloc_3775_;
goto v_reusejp_3773_;
}
v_reusejp_3773_:
{
return v___x_3774_;
}
}
}
}
}
}
else
{
lean_object* v_a_3777_; lean_object* v___x_3779_; uint8_t v_isShared_3780_; uint8_t v_isSharedCheck_3784_; 
lean_dec_ref(v_e_3750_);
lean_dec_ref(v_post_3746_);
lean_dec_ref(v_pre_3745_);
v_a_3777_ = lean_ctor_get(v___x_3757_, 0);
v_isSharedCheck_3784_ = !lean_is_exclusive(v___x_3757_);
if (v_isSharedCheck_3784_ == 0)
{
v___x_3779_ = v___x_3757_;
v_isShared_3780_ = v_isSharedCheck_3784_;
goto v_resetjp_3778_;
}
else
{
lean_inc(v_a_3777_);
lean_dec(v___x_3757_);
v___x_3779_ = lean_box(0);
v_isShared_3780_ = v_isSharedCheck_3784_;
goto v_resetjp_3778_;
}
v_resetjp_3778_:
{
lean_object* v___x_3782_; 
if (v_isShared_3780_ == 0)
{
v___x_3782_ = v___x_3779_;
goto v_reusejp_3781_;
}
else
{
lean_object* v_reuseFailAlloc_3783_; 
v_reuseFailAlloc_3783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3783_, 0, v_a_3777_);
v___x_3782_ = v_reuseFailAlloc_3783_;
goto v_reusejp_3781_;
}
v_reusejp_3781_:
{
return v___x_3782_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0(lean_object* v_pre_3785_, lean_object* v_post_3786_, uint8_t v_usedLetOnly_3787_, uint8_t v_skipConstInApp_3788_, uint8_t v_skipInstances_3789_, lean_object* v___x_3790_, lean_object* v___y_3791_, lean_object* v_b_3792_, lean_object* v_a_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_){
_start:
{
lean_object* v___x_3799_; 
v___x_3799_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3785_, v_post_3786_, v_usedLetOnly_3787_, v_skipConstInApp_3788_, v_skipInstances_3789_, v___x_3790_, v___y_3791_, v___y_3794_, v___y_3795_, v___y_3796_, v___y_3797_);
if (lean_obj_tag(v___x_3799_) == 0)
{
lean_object* v_a_3800_; lean_object* v___x_3802_; uint8_t v_isShared_3803_; uint8_t v_isSharedCheck_3809_; 
v_a_3800_ = lean_ctor_get(v___x_3799_, 0);
v_isSharedCheck_3809_ = !lean_is_exclusive(v___x_3799_);
if (v_isSharedCheck_3809_ == 0)
{
v___x_3802_ = v___x_3799_;
v_isShared_3803_ = v_isSharedCheck_3809_;
goto v_resetjp_3801_;
}
else
{
lean_inc(v_a_3800_);
lean_dec(v___x_3799_);
v___x_3802_ = lean_box(0);
v_isShared_3803_ = v_isSharedCheck_3809_;
goto v_resetjp_3801_;
}
v_resetjp_3801_:
{
lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___x_3807_; 
v___x_3804_ = lean_array_fset(v_b_3792_, v_a_3793_, v_a_3800_);
v___x_3805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3805_, 0, v___x_3804_);
if (v_isShared_3803_ == 0)
{
lean_ctor_set(v___x_3802_, 0, v___x_3805_);
v___x_3807_ = v___x_3802_;
goto v_reusejp_3806_;
}
else
{
lean_object* v_reuseFailAlloc_3808_; 
v_reuseFailAlloc_3808_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3808_, 0, v___x_3805_);
v___x_3807_ = v_reuseFailAlloc_3808_;
goto v_reusejp_3806_;
}
v_reusejp_3806_:
{
return v___x_3807_;
}
}
}
else
{
lean_object* v_a_3810_; lean_object* v___x_3812_; uint8_t v_isShared_3813_; uint8_t v_isSharedCheck_3817_; 
lean_dec_ref(v_b_3792_);
v_a_3810_ = lean_ctor_get(v___x_3799_, 0);
v_isSharedCheck_3817_ = !lean_is_exclusive(v___x_3799_);
if (v_isSharedCheck_3817_ == 0)
{
v___x_3812_ = v___x_3799_;
v_isShared_3813_ = v_isSharedCheck_3817_;
goto v_resetjp_3811_;
}
else
{
lean_inc(v_a_3810_);
lean_dec(v___x_3799_);
v___x_3812_ = lean_box(0);
v_isShared_3813_ = v_isSharedCheck_3817_;
goto v_resetjp_3811_;
}
v_resetjp_3811_:
{
lean_object* v___x_3815_; 
if (v_isShared_3813_ == 0)
{
v___x_3815_ = v___x_3812_;
goto v_reusejp_3814_;
}
else
{
lean_object* v_reuseFailAlloc_3816_; 
v_reuseFailAlloc_3816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3816_, 0, v_a_3810_);
v___x_3815_ = v_reuseFailAlloc_3816_;
goto v_reusejp_3814_;
}
v_reusejp_3814_:
{
return v___x_3815_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed(lean_object* v_pre_3818_, lean_object* v_post_3819_, lean_object* v_usedLetOnly_3820_, lean_object* v_skipConstInApp_3821_, lean_object* v_skipInstances_3822_, lean_object* v___x_3823_, lean_object* v___y_3824_, lean_object* v_b_3825_, lean_object* v_a_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_){
_start:
{
uint8_t v_usedLetOnly_boxed_3832_; uint8_t v_skipConstInApp_boxed_3833_; uint8_t v_skipInstances_boxed_3834_; lean_object* v_res_3835_; 
v_usedLetOnly_boxed_3832_ = lean_unbox(v_usedLetOnly_3820_);
v_skipConstInApp_boxed_3833_ = lean_unbox(v_skipConstInApp_3821_);
v_skipInstances_boxed_3834_ = lean_unbox(v_skipInstances_3822_);
v_res_3835_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0(v_pre_3818_, v_post_3819_, v_usedLetOnly_boxed_3832_, v_skipConstInApp_boxed_3833_, v_skipInstances_boxed_3834_, v___x_3823_, v___y_3824_, v_b_3825_, v_a_3826_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_);
lean_dec(v___y_3830_);
lean_dec_ref(v___y_3829_);
lean_dec(v___y_3828_);
lean_dec_ref(v___y_3827_);
lean_dec(v_a_3826_);
lean_dec(v___y_3824_);
return v_res_3835_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(lean_object* v_upperBound_3836_, lean_object* v___x_3837_, lean_object* v_pre_3838_, lean_object* v_post_3839_, uint8_t v_usedLetOnly_3840_, uint8_t v_skipConstInApp_3841_, uint8_t v_skipInstances_3842_, lean_object* v_a_3843_, lean_object* v_b_3844_, lean_object* v___y_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_){
_start:
{
lean_object* v___y_3852_; uint8_t v___x_3875_; 
v___x_3875_ = lean_nat_dec_lt(v_a_3843_, v_upperBound_3836_);
if (v___x_3875_ == 0)
{
lean_object* v___x_3876_; 
lean_dec(v_a_3843_);
lean_dec_ref(v_post_3839_);
lean_dec_ref(v_pre_3838_);
v___x_3876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3876_, 0, v_b_3844_);
return v___x_3876_;
}
else
{
lean_object* v___x_3877_; lean_object* v___x_3878_; uint8_t v___x_3879_; 
v___x_3877_ = lean_array_fget_borrowed(v_b_3844_, v_a_3843_);
v___x_3878_ = lean_array_get_size(v___x_3837_);
v___x_3879_ = lean_nat_dec_lt(v_a_3843_, v___x_3878_);
if (v___x_3879_ == 0)
{
lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___f_3883_; 
lean_inc(v___x_3877_);
v___x_3880_ = lean_box(v_usedLetOnly_3840_);
v___x_3881_ = lean_box(v_skipConstInApp_3841_);
v___x_3882_ = lean_box(v_skipInstances_3842_);
lean_inc(v_a_3843_);
lean_inc(v___y_3845_);
lean_inc_ref(v_post_3839_);
lean_inc_ref(v_pre_3838_);
v___f_3883_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_3883_, 0, v_pre_3838_);
lean_closure_set(v___f_3883_, 1, v_post_3839_);
lean_closure_set(v___f_3883_, 2, v___x_3880_);
lean_closure_set(v___f_3883_, 3, v___x_3881_);
lean_closure_set(v___f_3883_, 4, v___x_3882_);
lean_closure_set(v___f_3883_, 5, v___x_3877_);
lean_closure_set(v___f_3883_, 6, v___y_3845_);
lean_closure_set(v___f_3883_, 7, v_b_3844_);
lean_closure_set(v___f_3883_, 8, v_a_3843_);
v___y_3852_ = v___f_3883_;
goto v___jp_3851_;
}
else
{
lean_object* v___x_3884_; uint8_t v_isInstance_3885_; 
v___x_3884_ = lean_array_fget_borrowed(v___x_3837_, v_a_3843_);
v_isInstance_3885_ = lean_ctor_get_uint8(v___x_3884_, sizeof(void*)*1 + 4);
if (v_isInstance_3885_ == 0)
{
lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; lean_object* v___f_3889_; 
lean_inc(v___x_3877_);
v___x_3886_ = lean_box(v_usedLetOnly_3840_);
v___x_3887_ = lean_box(v_skipConstInApp_3841_);
v___x_3888_ = lean_box(v_skipInstances_3842_);
lean_inc(v_a_3843_);
lean_inc(v___y_3845_);
lean_inc_ref(v_post_3839_);
lean_inc_ref(v_pre_3838_);
v___f_3889_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__0___boxed), 14, 9);
lean_closure_set(v___f_3889_, 0, v_pre_3838_);
lean_closure_set(v___f_3889_, 1, v_post_3839_);
lean_closure_set(v___f_3889_, 2, v___x_3886_);
lean_closure_set(v___f_3889_, 3, v___x_3887_);
lean_closure_set(v___f_3889_, 4, v___x_3888_);
lean_closure_set(v___f_3889_, 5, v___x_3877_);
lean_closure_set(v___f_3889_, 6, v___y_3845_);
lean_closure_set(v___f_3889_, 7, v_b_3844_);
lean_closure_set(v___f_3889_, 8, v_a_3843_);
v___y_3852_ = v___f_3889_;
goto v___jp_3851_;
}
else
{
lean_object* v___x_3890_; lean_object* v___f_3891_; 
v___x_3890_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3890_, 0, v_b_3844_);
v___f_3891_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___lam__2___boxed), 6, 1);
lean_closure_set(v___f_3891_, 0, v___x_3890_);
v___y_3852_ = v___f_3891_;
goto v___jp_3851_;
}
}
}
v___jp_3851_:
{
lean_object* v___x_3853_; 
lean_inc(v___y_3849_);
lean_inc_ref(v___y_3848_);
lean_inc(v___y_3847_);
lean_inc_ref(v___y_3846_);
v___x_3853_ = lean_apply_5(v___y_3852_, v___y_3846_, v___y_3847_, v___y_3848_, v___y_3849_, lean_box(0));
if (lean_obj_tag(v___x_3853_) == 0)
{
lean_object* v_a_3854_; lean_object* v___x_3856_; uint8_t v_isShared_3857_; uint8_t v_isSharedCheck_3866_; 
v_a_3854_ = lean_ctor_get(v___x_3853_, 0);
v_isSharedCheck_3866_ = !lean_is_exclusive(v___x_3853_);
if (v_isSharedCheck_3866_ == 0)
{
v___x_3856_ = v___x_3853_;
v_isShared_3857_ = v_isSharedCheck_3866_;
goto v_resetjp_3855_;
}
else
{
lean_inc(v_a_3854_);
lean_dec(v___x_3853_);
v___x_3856_ = lean_box(0);
v_isShared_3857_ = v_isSharedCheck_3866_;
goto v_resetjp_3855_;
}
v_resetjp_3855_:
{
if (lean_obj_tag(v_a_3854_) == 0)
{
lean_object* v_a_3858_; lean_object* v___x_3860_; 
lean_dec(v_a_3843_);
lean_dec_ref(v_post_3839_);
lean_dec_ref(v_pre_3838_);
v_a_3858_ = lean_ctor_get(v_a_3854_, 0);
lean_inc(v_a_3858_);
lean_dec_ref_known(v_a_3854_, 1);
if (v_isShared_3857_ == 0)
{
lean_ctor_set(v___x_3856_, 0, v_a_3858_);
v___x_3860_ = v___x_3856_;
goto v_reusejp_3859_;
}
else
{
lean_object* v_reuseFailAlloc_3861_; 
v_reuseFailAlloc_3861_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3861_, 0, v_a_3858_);
v___x_3860_ = v_reuseFailAlloc_3861_;
goto v_reusejp_3859_;
}
v_reusejp_3859_:
{
return v___x_3860_;
}
}
else
{
lean_object* v_a_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; 
lean_del_object(v___x_3856_);
v_a_3862_ = lean_ctor_get(v_a_3854_, 0);
lean_inc(v_a_3862_);
lean_dec_ref_known(v_a_3854_, 1);
v___x_3863_ = lean_unsigned_to_nat(1u);
v___x_3864_ = lean_nat_add(v_a_3843_, v___x_3863_);
lean_dec(v_a_3843_);
v_a_3843_ = v___x_3864_;
v_b_3844_ = v_a_3862_;
goto _start;
}
}
}
else
{
lean_object* v_a_3867_; lean_object* v___x_3869_; uint8_t v_isShared_3870_; uint8_t v_isSharedCheck_3874_; 
lean_dec(v_a_3843_);
lean_dec_ref(v_post_3839_);
lean_dec_ref(v_pre_3838_);
v_a_3867_ = lean_ctor_get(v___x_3853_, 0);
v_isSharedCheck_3874_ = !lean_is_exclusive(v___x_3853_);
if (v_isSharedCheck_3874_ == 0)
{
v___x_3869_ = v___x_3853_;
v_isShared_3870_ = v_isSharedCheck_3874_;
goto v_resetjp_3868_;
}
else
{
lean_inc(v_a_3867_);
lean_dec(v___x_3853_);
v___x_3869_ = lean_box(0);
v_isShared_3870_ = v_isSharedCheck_3874_;
goto v_resetjp_3868_;
}
v_resetjp_3868_:
{
lean_object* v___x_3872_; 
if (v_isShared_3870_ == 0)
{
v___x_3872_ = v___x_3869_;
goto v_reusejp_3871_;
}
else
{
lean_object* v_reuseFailAlloc_3873_; 
v_reuseFailAlloc_3873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3873_, 0, v_a_3867_);
v___x_3872_ = v_reuseFailAlloc_3873_;
goto v_reusejp_3871_;
}
v_reusejp_3871_:
{
return v___x_3872_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0(lean_object* v_fvars_3892_, lean_object* v_pre_3893_, lean_object* v_post_3894_, uint8_t v_usedLetOnly_3895_, uint8_t v_skipConstInApp_3896_, uint8_t v_skipInstances_3897_, lean_object* v_body_3898_, lean_object* v_x_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_){
_start:
{
lean_object* v___x_3906_; lean_object* v___x_3907_; 
v___x_3906_ = lean_array_push(v_fvars_3892_, v_x_3899_);
v___x_3907_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(v_pre_3893_, v_post_3894_, v_usedLetOnly_3895_, v_skipConstInApp_3896_, v_skipInstances_3897_, v___x_3906_, v_body_3898_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_, v___y_3904_);
return v___x_3907_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0___boxed(lean_object* v_fvars_3908_, lean_object* v_pre_3909_, lean_object* v_post_3910_, lean_object* v_usedLetOnly_3911_, lean_object* v_skipConstInApp_3912_, lean_object* v_skipInstances_3913_, lean_object* v_body_3914_, lean_object* v_x_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_){
_start:
{
uint8_t v_usedLetOnly_boxed_3922_; uint8_t v_skipConstInApp_boxed_3923_; uint8_t v_skipInstances_boxed_3924_; lean_object* v_res_3925_; 
v_usedLetOnly_boxed_3922_ = lean_unbox(v_usedLetOnly_3911_);
v_skipConstInApp_boxed_3923_ = lean_unbox(v_skipConstInApp_3912_);
v_skipInstances_boxed_3924_ = lean_unbox(v_skipInstances_3913_);
v_res_3925_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0(v_fvars_3908_, v_pre_3909_, v_post_3910_, v_usedLetOnly_boxed_3922_, v_skipConstInApp_boxed_3923_, v_skipInstances_boxed_3924_, v_body_3914_, v_x_3915_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_, v___y_3920_);
lean_dec(v___y_3920_);
lean_dec_ref(v___y_3919_);
lean_dec(v___y_3918_);
lean_dec_ref(v___y_3917_);
lean_dec(v___y_3916_);
return v_res_3925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(lean_object* v_pre_3926_, lean_object* v_post_3927_, uint8_t v_usedLetOnly_3928_, uint8_t v_skipConstInApp_3929_, uint8_t v_skipInstances_3930_, lean_object* v_fvars_3931_, lean_object* v_e_3932_, lean_object* v_a_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_){
_start:
{
if (lean_obj_tag(v_e_3932_) == 6)
{
lean_object* v_binderName_3939_; lean_object* v_binderType_3940_; lean_object* v_body_3941_; uint8_t v_binderInfo_3942_; lean_object* v___x_3943_; lean_object* v___x_3944_; lean_object* v___x_3945_; lean_object* v___f_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; 
v_binderName_3939_ = lean_ctor_get(v_e_3932_, 0);
lean_inc(v_binderName_3939_);
v_binderType_3940_ = lean_ctor_get(v_e_3932_, 1);
lean_inc_ref(v_binderType_3940_);
v_body_3941_ = lean_ctor_get(v_e_3932_, 2);
lean_inc_ref(v_body_3941_);
v_binderInfo_3942_ = lean_ctor_get_uint8(v_e_3932_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_3932_, 3);
v___x_3943_ = lean_box(v_usedLetOnly_3928_);
v___x_3944_ = lean_box(v_skipConstInApp_3929_);
v___x_3945_ = lean_box(v_skipInstances_3930_);
lean_inc_ref(v_post_3927_);
lean_inc_ref(v_pre_3926_);
lean_inc_ref(v_fvars_3931_);
v___f_3946_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___lam__0___boxed), 14, 7);
lean_closure_set(v___f_3946_, 0, v_fvars_3931_);
lean_closure_set(v___f_3946_, 1, v_pre_3926_);
lean_closure_set(v___f_3946_, 2, v_post_3927_);
lean_closure_set(v___f_3946_, 3, v___x_3943_);
lean_closure_set(v___f_3946_, 4, v___x_3944_);
lean_closure_set(v___f_3946_, 5, v___x_3945_);
lean_closure_set(v___f_3946_, 6, v_body_3941_);
v___x_3947_ = lean_expr_instantiate_rev(v_binderType_3940_, v_fvars_3931_);
lean_dec_ref(v_fvars_3931_);
lean_dec_ref(v_binderType_3940_);
v___x_3948_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3926_, v_post_3927_, v_usedLetOnly_3928_, v_skipConstInApp_3929_, v_skipInstances_3930_, v___x_3947_, v_a_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
if (lean_obj_tag(v___x_3948_) == 0)
{
lean_object* v_a_3949_; uint8_t v___x_3950_; lean_object* v___x_3951_; 
v_a_3949_ = lean_ctor_get(v___x_3948_, 0);
lean_inc(v_a_3949_);
lean_dec_ref_known(v___x_3948_, 1);
v___x_3950_ = 0;
v___x_3951_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_binderName_3939_, v_binderInfo_3942_, v_a_3949_, v___f_3946_, v___x_3950_, v_a_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
return v___x_3951_;
}
else
{
lean_dec_ref(v___f_3946_);
lean_dec(v_binderName_3939_);
return v___x_3948_;
}
}
else
{
lean_object* v___x_3952_; lean_object* v___x_3953_; 
v___x_3952_ = lean_expr_instantiate_rev(v_e_3932_, v_fvars_3931_);
lean_dec_ref(v_e_3932_);
lean_inc_ref(v_post_3927_);
lean_inc_ref(v_pre_3926_);
v___x_3953_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3926_, v_post_3927_, v_usedLetOnly_3928_, v_skipConstInApp_3929_, v_skipInstances_3930_, v___x_3952_, v_a_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
if (lean_obj_tag(v___x_3953_) == 0)
{
lean_object* v_a_3954_; uint8_t v___x_3955_; uint8_t v___x_3956_; uint8_t v___x_3957_; lean_object* v___x_3958_; 
v_a_3954_ = lean_ctor_get(v___x_3953_, 0);
lean_inc(v_a_3954_);
lean_dec_ref_known(v___x_3953_, 1);
v___x_3955_ = 0;
v___x_3956_ = 1;
v___x_3957_ = 1;
v___x_3958_ = l_Lean_Meta_mkLambdaFVars(v_fvars_3931_, v_a_3954_, v___x_3955_, v_usedLetOnly_3928_, v___x_3955_, v___x_3956_, v___x_3957_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
lean_dec_ref(v_fvars_3931_);
if (lean_obj_tag(v___x_3958_) == 0)
{
lean_object* v_a_3959_; lean_object* v___x_3960_; 
v_a_3959_ = lean_ctor_get(v___x_3958_, 0);
lean_inc(v_a_3959_);
lean_dec_ref_known(v___x_3958_, 1);
v___x_3960_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3926_, v_post_3927_, v_usedLetOnly_3928_, v_skipConstInApp_3929_, v_skipInstances_3930_, v_a_3959_, v_a_3933_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
return v___x_3960_;
}
else
{
lean_dec_ref(v_post_3927_);
lean_dec_ref(v_pre_3926_);
return v___x_3958_;
}
}
else
{
lean_dec_ref(v_fvars_3931_);
lean_dec_ref(v_post_3927_);
lean_dec_ref(v_pre_3926_);
return v___x_3953_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0(lean_object* v_fvars_3961_, lean_object* v_pre_3962_, lean_object* v_post_3963_, uint8_t v_usedLetOnly_3964_, uint8_t v_skipConstInApp_3965_, uint8_t v_skipInstances_3966_, lean_object* v_body_3967_, lean_object* v_x_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_){
_start:
{
lean_object* v___x_3975_; lean_object* v___x_3976_; 
v___x_3975_ = lean_array_push(v_fvars_3961_, v_x_3968_);
v___x_3976_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(v_pre_3962_, v_post_3963_, v_usedLetOnly_3964_, v_skipConstInApp_3965_, v_skipInstances_3966_, v___x_3975_, v_body_3967_, v___y_3969_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_);
return v___x_3976_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0___boxed(lean_object* v_fvars_3977_, lean_object* v_pre_3978_, lean_object* v_post_3979_, lean_object* v_usedLetOnly_3980_, lean_object* v_skipConstInApp_3981_, lean_object* v_skipInstances_3982_, lean_object* v_body_3983_, lean_object* v_x_3984_, lean_object* v___y_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_){
_start:
{
uint8_t v_usedLetOnly_boxed_3991_; uint8_t v_skipConstInApp_boxed_3992_; uint8_t v_skipInstances_boxed_3993_; lean_object* v_res_3994_; 
v_usedLetOnly_boxed_3991_ = lean_unbox(v_usedLetOnly_3980_);
v_skipConstInApp_boxed_3992_ = lean_unbox(v_skipConstInApp_3981_);
v_skipInstances_boxed_3993_ = lean_unbox(v_skipInstances_3982_);
v_res_3994_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0(v_fvars_3977_, v_pre_3978_, v_post_3979_, v_usedLetOnly_boxed_3991_, v_skipConstInApp_boxed_3992_, v_skipInstances_boxed_3993_, v_body_3983_, v_x_3984_, v___y_3985_, v___y_3986_, v___y_3987_, v___y_3988_, v___y_3989_);
lean_dec(v___y_3989_);
lean_dec_ref(v___y_3988_);
lean_dec(v___y_3987_);
lean_dec_ref(v___y_3986_);
lean_dec(v___y_3985_);
return v_res_3994_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(lean_object* v_pre_3995_, lean_object* v_post_3996_, uint8_t v_usedLetOnly_3997_, uint8_t v_skipConstInApp_3998_, uint8_t v_skipInstances_3999_, lean_object* v_fvars_4000_, lean_object* v_e_4001_, lean_object* v_a_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_){
_start:
{
if (lean_obj_tag(v_e_4001_) == 8)
{
lean_object* v_declName_4008_; lean_object* v_type_4009_; lean_object* v_value_4010_; lean_object* v_body_4011_; uint8_t v_nondep_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___f_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; 
v_declName_4008_ = lean_ctor_get(v_e_4001_, 0);
lean_inc(v_declName_4008_);
v_type_4009_ = lean_ctor_get(v_e_4001_, 1);
lean_inc_ref(v_type_4009_);
v_value_4010_ = lean_ctor_get(v_e_4001_, 2);
lean_inc_ref(v_value_4010_);
v_body_4011_ = lean_ctor_get(v_e_4001_, 3);
lean_inc_ref(v_body_4011_);
v_nondep_4012_ = lean_ctor_get_uint8(v_e_4001_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_4001_, 4);
v___x_4013_ = lean_box(v_usedLetOnly_3997_);
v___x_4014_ = lean_box(v_skipConstInApp_3998_);
v___x_4015_ = lean_box(v_skipInstances_3999_);
lean_inc_ref_n(v_post_3996_, 2);
lean_inc_ref_n(v_pre_3995_, 2);
lean_inc_ref(v_fvars_4000_);
v___f_4016_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___lam__0___boxed), 14, 7);
lean_closure_set(v___f_4016_, 0, v_fvars_4000_);
lean_closure_set(v___f_4016_, 1, v_pre_3995_);
lean_closure_set(v___f_4016_, 2, v_post_3996_);
lean_closure_set(v___f_4016_, 3, v___x_4013_);
lean_closure_set(v___f_4016_, 4, v___x_4014_);
lean_closure_set(v___f_4016_, 5, v___x_4015_);
lean_closure_set(v___f_4016_, 6, v_body_4011_);
v___x_4017_ = lean_expr_instantiate_rev(v_type_4009_, v_fvars_4000_);
lean_dec_ref(v_type_4009_);
v___x_4018_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3995_, v_post_3996_, v_usedLetOnly_3997_, v_skipConstInApp_3998_, v_skipInstances_3999_, v___x_4017_, v_a_4002_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_);
if (lean_obj_tag(v___x_4018_) == 0)
{
lean_object* v_a_4019_; lean_object* v___x_4020_; lean_object* v___x_4021_; 
v_a_4019_ = lean_ctor_get(v___x_4018_, 0);
lean_inc(v_a_4019_);
lean_dec_ref_known(v___x_4018_, 1);
v___x_4020_ = lean_expr_instantiate_rev(v_value_4010_, v_fvars_4000_);
lean_dec_ref(v_fvars_4000_);
lean_dec_ref(v_value_4010_);
v___x_4021_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3995_, v_post_3996_, v_usedLetOnly_3997_, v_skipConstInApp_3998_, v_skipInstances_3999_, v___x_4020_, v_a_4002_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_);
if (lean_obj_tag(v___x_4021_) == 0)
{
lean_object* v_a_4022_; uint8_t v___x_4023_; lean_object* v___x_4024_; 
v_a_4022_ = lean_ctor_get(v___x_4021_, 0);
lean_inc(v_a_4022_);
lean_dec_ref_known(v___x_4021_, 1);
v___x_4023_ = 0;
v___x_4024_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(v_declName_4008_, v_a_4019_, v_a_4022_, v___f_4016_, v_nondep_4012_, v___x_4023_, v_a_4002_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_);
return v___x_4024_;
}
else
{
lean_dec(v_a_4019_);
lean_dec_ref(v___f_4016_);
lean_dec(v_declName_4008_);
return v___x_4021_;
}
}
else
{
lean_dec_ref(v___f_4016_);
lean_dec_ref(v_value_4010_);
lean_dec(v_declName_4008_);
lean_dec_ref(v_fvars_4000_);
lean_dec_ref(v_post_3996_);
lean_dec_ref(v_pre_3995_);
return v___x_4018_;
}
}
else
{
lean_object* v___x_4025_; lean_object* v___x_4026_; 
v___x_4025_ = lean_expr_instantiate_rev(v_e_4001_, v_fvars_4000_);
lean_dec_ref(v_e_4001_);
lean_inc_ref(v_post_3996_);
lean_inc_ref(v_pre_3995_);
v___x_4026_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_3995_, v_post_3996_, v_usedLetOnly_3997_, v_skipConstInApp_3998_, v_skipInstances_3999_, v___x_4025_, v_a_4002_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_);
if (lean_obj_tag(v___x_4026_) == 0)
{
lean_object* v_a_4027_; uint8_t v___x_4028_; uint8_t v___x_4029_; lean_object* v___x_4030_; 
v_a_4027_ = lean_ctor_get(v___x_4026_, 0);
lean_inc(v_a_4027_);
lean_dec_ref_known(v___x_4026_, 1);
v___x_4028_ = 0;
v___x_4029_ = 1;
v___x_4030_ = l_Lean_Meta_mkLetFVars(v_fvars_4000_, v_a_4027_, v_usedLetOnly_3997_, v___x_4028_, v___x_4029_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_);
lean_dec_ref(v_fvars_4000_);
if (lean_obj_tag(v___x_4030_) == 0)
{
lean_object* v_a_4031_; lean_object* v___x_4032_; 
v_a_4031_ = lean_ctor_get(v___x_4030_, 0);
lean_inc(v_a_4031_);
lean_dec_ref_known(v___x_4030_, 1);
v___x_4032_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_3995_, v_post_3996_, v_usedLetOnly_3997_, v_skipConstInApp_3998_, v_skipInstances_3999_, v_a_4031_, v_a_4002_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_);
return v___x_4032_;
}
else
{
lean_dec_ref(v_post_3996_);
lean_dec_ref(v_pre_3995_);
return v___x_4030_;
}
}
else
{
lean_dec_ref(v_fvars_4000_);
lean_dec_ref(v_post_3996_);
lean_dec_ref(v_pre_3995_);
return v___x_4026_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1(uint8_t v_skipInstances_4033_, lean_object* v_pre_4034_, lean_object* v_post_4035_, uint8_t v_usedLetOnly_4036_, uint8_t v_skipConstInApp_4037_, lean_object* v___x_4038_, lean_object* v_e_4039_, lean_object* v___y_4040_, lean_object* v___y_4041_, lean_object* v___y_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_){
_start:
{
lean_object* v___y_4047_; lean_object* v_f_4048_; lean_object* v___y_4049_; lean_object* v___x_4089_; 
v___x_4089_ = l_Lean_Core_checkSystem(v___x_4038_, v___y_4043_, v___y_4044_);
if (lean_obj_tag(v___x_4089_) == 0)
{
lean_object* v___x_4090_; 
lean_dec_ref_known(v___x_4089_, 1);
lean_inc_ref(v_pre_4034_);
lean_inc(v___y_4044_);
lean_inc_ref(v___y_4043_);
lean_inc(v___y_4042_);
lean_inc_ref(v___y_4041_);
lean_inc_ref(v_e_4039_);
v___x_4090_ = lean_apply_6(v_pre_4034_, v_e_4039_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_, lean_box(0));
if (lean_obj_tag(v___x_4090_) == 0)
{
lean_object* v_a_4091_; lean_object* v___x_4093_; uint8_t v_isShared_4094_; uint8_t v_isSharedCheck_4149_; 
v_a_4091_ = lean_ctor_get(v___x_4090_, 0);
v_isSharedCheck_4149_ = !lean_is_exclusive(v___x_4090_);
if (v_isSharedCheck_4149_ == 0)
{
v___x_4093_ = v___x_4090_;
v_isShared_4094_ = v_isSharedCheck_4149_;
goto v_resetjp_4092_;
}
else
{
lean_inc(v_a_4091_);
lean_dec(v___x_4090_);
v___x_4093_ = lean_box(0);
v_isShared_4094_ = v_isSharedCheck_4149_;
goto v_resetjp_4092_;
}
v_resetjp_4092_:
{
lean_object* v___y_4096_; lean_object* v___y_4097_; lean_object* v___y_4098_; lean_object* v_f_4102_; lean_object* v_args_4103_; lean_object* v___y_4104_; lean_object* v___y_4107_; 
switch(lean_obj_tag(v_a_4091_))
{
case 0:
{
lean_object* v_e_4141_; lean_object* v___x_4143_; 
lean_dec_ref(v_e_4039_);
lean_dec_ref(v_post_4035_);
lean_dec_ref(v_pre_4034_);
v_e_4141_ = lean_ctor_get(v_a_4091_, 0);
lean_inc_ref(v_e_4141_);
lean_dec_ref_known(v_a_4091_, 1);
if (v_isShared_4094_ == 0)
{
lean_ctor_set(v___x_4093_, 0, v_e_4141_);
v___x_4143_ = v___x_4093_;
goto v_reusejp_4142_;
}
else
{
lean_object* v_reuseFailAlloc_4144_; 
v_reuseFailAlloc_4144_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4144_, 0, v_e_4141_);
v___x_4143_ = v_reuseFailAlloc_4144_;
goto v_reusejp_4142_;
}
v_reusejp_4142_:
{
return v___x_4143_;
}
}
case 1:
{
lean_object* v_e_4145_; lean_object* v___x_4146_; 
lean_del_object(v___x_4093_);
lean_dec_ref(v_e_4039_);
v_e_4145_ = lean_ctor_get(v_a_4091_, 0);
lean_inc_ref(v_e_4145_);
lean_dec_ref_known(v_a_4091_, 1);
v___x_4146_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v_e_4145_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4146_;
}
default: 
{
lean_object* v_e_x3f_4147_; 
lean_del_object(v___x_4093_);
v_e_x3f_4147_ = lean_ctor_get(v_a_4091_, 0);
lean_inc(v_e_x3f_4147_);
lean_dec_ref_known(v_a_4091_, 1);
if (lean_obj_tag(v_e_x3f_4147_) == 0)
{
v___y_4107_ = v_e_4039_;
goto v___jp_4106_;
}
else
{
lean_object* v_val_4148_; 
lean_dec_ref(v_e_4039_);
v_val_4148_ = lean_ctor_get(v_e_x3f_4147_, 0);
lean_inc(v_val_4148_);
lean_dec_ref_known(v_e_x3f_4147_, 1);
v___y_4107_ = v_val_4148_;
goto v___jp_4106_;
}
}
}
v___jp_4095_:
{
lean_object* v___x_4099_; 
lean_inc_ref(v_post_4035_);
lean_inc_ref(v_pre_4034_);
v___x_4099_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___y_4097_, v___y_4096_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
if (lean_obj_tag(v___x_4099_) == 0)
{
lean_object* v_a_4100_; 
v_a_4100_ = lean_ctor_get(v___x_4099_, 0);
lean_inc(v_a_4100_);
lean_dec_ref_known(v___x_4099_, 1);
v___y_4047_ = v___y_4098_;
v_f_4048_ = v_a_4100_;
v___y_4049_ = v___y_4096_;
goto v___jp_4046_;
}
else
{
lean_dec_ref(v___y_4098_);
lean_dec_ref(v_post_4035_);
lean_dec_ref(v_pre_4034_);
return v___x_4099_;
}
}
v___jp_4101_:
{
if (v_skipConstInApp_4037_ == 0)
{
v___y_4096_ = v___y_4104_;
v___y_4097_ = v_f_4102_;
v___y_4098_ = v_args_4103_;
goto v___jp_4095_;
}
else
{
uint8_t v___x_4105_; 
v___x_4105_ = l_Lean_Expr_isConst(v_f_4102_);
if (v___x_4105_ == 0)
{
v___y_4096_ = v___y_4104_;
v___y_4097_ = v_f_4102_;
v___y_4098_ = v_args_4103_;
goto v___jp_4095_;
}
else
{
v___y_4047_ = v_args_4103_;
v_f_4048_ = v_f_4102_;
v___y_4049_ = v___y_4104_;
goto v___jp_4046_;
}
}
}
v___jp_4106_:
{
switch(lean_obj_tag(v___y_4107_))
{
case 7:
{
lean_object* v___x_4108_; lean_object* v___x_4109_; 
v___x_4108_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_4109_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___x_4108_, v___y_4107_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4109_;
}
case 6:
{
lean_object* v___x_4110_; lean_object* v___x_4111_; 
v___x_4110_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_4111_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___x_4110_, v___y_4107_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4111_;
}
case 8:
{
lean_object* v___x_4112_; lean_object* v___x_4113_; 
v___x_4112_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_4113_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___x_4112_, v___y_4107_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4113_;
}
case 5:
{
lean_object* v___x_4114_; uint8_t v___x_4115_; 
v___x_4114_ = l_Lean_Expr_getAppFn(v___y_4107_);
v___x_4115_ = l_Lean_Expr_isApp(v___y_4107_);
if (v___x_4115_ == 0)
{
lean_object* v___x_4116_; 
lean_dec_ref_known(v___y_4107_, 2);
v___x_4116_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v_f_4102_ = v___x_4114_;
v_args_4103_ = v___x_4116_;
v___y_4104_ = v___y_4040_;
goto v___jp_4101_;
}
else
{
lean_object* v___x_4117_; lean_object* v___x_4118_; 
v___x_4117_ = l_Lean_Expr_getAppNumArgs(v___y_4107_);
v___x_4118_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4117_, v___y_4107_);
lean_dec_ref_known(v___y_4107_, 2);
lean_dec(v___x_4117_);
v_f_4102_ = v___x_4114_;
v_args_4103_ = v___x_4118_;
v___y_4104_ = v___y_4040_;
goto v___jp_4101_;
}
}
case 10:
{
lean_object* v_data_4119_; lean_object* v_expr_4120_; lean_object* v___x_4121_; 
v_data_4119_ = lean_ctor_get(v___y_4107_, 0);
v_expr_4120_ = lean_ctor_get(v___y_4107_, 1);
lean_inc_ref(v_expr_4120_);
lean_inc_ref(v_post_4035_);
lean_inc_ref(v_pre_4034_);
v___x_4121_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v_expr_4120_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
if (lean_obj_tag(v___x_4121_) == 0)
{
lean_object* v_a_4122_; size_t v___x_4123_; size_t v___x_4124_; uint8_t v___x_4125_; 
v_a_4122_ = lean_ctor_get(v___x_4121_, 0);
lean_inc(v_a_4122_);
lean_dec_ref_known(v___x_4121_, 1);
v___x_4123_ = lean_ptr_addr(v_expr_4120_);
v___x_4124_ = lean_ptr_addr(v_a_4122_);
v___x_4125_ = lean_usize_dec_eq(v___x_4123_, v___x_4124_);
if (v___x_4125_ == 0)
{
lean_object* v___x_4126_; lean_object* v___x_4127_; 
lean_inc(v_data_4119_);
lean_dec_ref_known(v___y_4107_, 2);
v___x_4126_ = l_Lean_Expr_mdata___override(v_data_4119_, v_a_4122_);
v___x_4127_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___x_4126_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4127_;
}
else
{
lean_object* v___x_4128_; 
lean_dec(v_a_4122_);
v___x_4128_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___y_4107_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4128_;
}
}
else
{
lean_dec_ref_known(v___y_4107_, 2);
lean_dec_ref(v_post_4035_);
lean_dec_ref(v_pre_4034_);
return v___x_4121_;
}
}
case 11:
{
lean_object* v_typeName_4129_; lean_object* v_idx_4130_; lean_object* v_struct_4131_; lean_object* v___x_4132_; 
v_typeName_4129_ = lean_ctor_get(v___y_4107_, 0);
v_idx_4130_ = lean_ctor_get(v___y_4107_, 1);
v_struct_4131_ = lean_ctor_get(v___y_4107_, 2);
lean_inc_ref(v_struct_4131_);
lean_inc_ref(v_post_4035_);
lean_inc_ref(v_pre_4034_);
v___x_4132_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v_struct_4131_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
if (lean_obj_tag(v___x_4132_) == 0)
{
lean_object* v_a_4133_; size_t v___x_4134_; size_t v___x_4135_; uint8_t v___x_4136_; 
v_a_4133_ = lean_ctor_get(v___x_4132_, 0);
lean_inc(v_a_4133_);
lean_dec_ref_known(v___x_4132_, 1);
v___x_4134_ = lean_ptr_addr(v_struct_4131_);
v___x_4135_ = lean_ptr_addr(v_a_4133_);
v___x_4136_ = lean_usize_dec_eq(v___x_4134_, v___x_4135_);
if (v___x_4136_ == 0)
{
lean_object* v___x_4137_; lean_object* v___x_4138_; 
lean_inc(v_idx_4130_);
lean_inc(v_typeName_4129_);
lean_dec_ref_known(v___y_4107_, 3);
v___x_4137_ = l_Lean_Expr_proj___override(v_typeName_4129_, v_idx_4130_, v_a_4133_);
v___x_4138_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___x_4137_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4138_;
}
else
{
lean_object* v___x_4139_; 
lean_dec(v_a_4133_);
v___x_4139_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___y_4107_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4139_;
}
}
else
{
lean_dec_ref_known(v___y_4107_, 3);
lean_dec_ref(v_post_4035_);
lean_dec_ref(v_pre_4034_);
return v___x_4132_;
}
}
default: 
{
lean_object* v___x_4140_; 
v___x_4140_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___y_4107_, v___y_4040_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4140_;
}
}
}
}
}
else
{
lean_object* v_a_4150_; lean_object* v___x_4152_; uint8_t v_isShared_4153_; uint8_t v_isSharedCheck_4157_; 
lean_dec_ref(v_e_4039_);
lean_dec_ref(v_post_4035_);
lean_dec_ref(v_pre_4034_);
v_a_4150_ = lean_ctor_get(v___x_4090_, 0);
v_isSharedCheck_4157_ = !lean_is_exclusive(v___x_4090_);
if (v_isSharedCheck_4157_ == 0)
{
v___x_4152_ = v___x_4090_;
v_isShared_4153_ = v_isSharedCheck_4157_;
goto v_resetjp_4151_;
}
else
{
lean_inc(v_a_4150_);
lean_dec(v___x_4090_);
v___x_4152_ = lean_box(0);
v_isShared_4153_ = v_isSharedCheck_4157_;
goto v_resetjp_4151_;
}
v_resetjp_4151_:
{
lean_object* v___x_4155_; 
if (v_isShared_4153_ == 0)
{
v___x_4155_ = v___x_4152_;
goto v_reusejp_4154_;
}
else
{
lean_object* v_reuseFailAlloc_4156_; 
v_reuseFailAlloc_4156_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4156_, 0, v_a_4150_);
v___x_4155_ = v_reuseFailAlloc_4156_;
goto v_reusejp_4154_;
}
v_reusejp_4154_:
{
return v___x_4155_;
}
}
}
}
else
{
lean_object* v_a_4158_; lean_object* v___x_4160_; uint8_t v_isShared_4161_; uint8_t v_isSharedCheck_4165_; 
lean_dec_ref(v_e_4039_);
lean_dec_ref(v_post_4035_);
lean_dec_ref(v_pre_4034_);
v_a_4158_ = lean_ctor_get(v___x_4089_, 0);
v_isSharedCheck_4165_ = !lean_is_exclusive(v___x_4089_);
if (v_isSharedCheck_4165_ == 0)
{
v___x_4160_ = v___x_4089_;
v_isShared_4161_ = v_isSharedCheck_4165_;
goto v_resetjp_4159_;
}
else
{
lean_inc(v_a_4158_);
lean_dec(v___x_4089_);
v___x_4160_ = lean_box(0);
v_isShared_4161_ = v_isSharedCheck_4165_;
goto v_resetjp_4159_;
}
v_resetjp_4159_:
{
lean_object* v___x_4163_; 
if (v_isShared_4161_ == 0)
{
v___x_4163_ = v___x_4160_;
goto v_reusejp_4162_;
}
else
{
lean_object* v_reuseFailAlloc_4164_; 
v_reuseFailAlloc_4164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4164_, 0, v_a_4158_);
v___x_4163_ = v_reuseFailAlloc_4164_;
goto v_reusejp_4162_;
}
v_reusejp_4162_:
{
return v___x_4163_;
}
}
}
v___jp_4046_:
{
if (v_skipInstances_4033_ == 0)
{
size_t v_sz_4050_; size_t v___x_4051_; lean_object* v___x_4052_; 
v_sz_4050_ = lean_array_size(v___y_4047_);
v___x_4051_ = ((size_t)0ULL);
lean_inc_ref(v_post_4035_);
lean_inc_ref(v_pre_4034_);
v___x_4052_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v_sz_4050_, v___x_4051_, v___y_4047_, v___y_4049_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
if (lean_obj_tag(v___x_4052_) == 0)
{
lean_object* v_a_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; 
v_a_4053_ = lean_ctor_get(v___x_4052_, 0);
lean_inc(v_a_4053_);
lean_dec_ref_known(v___x_4052_, 1);
v___x_4054_ = l_Lean_mkAppN(v_f_4048_, v_a_4053_);
lean_dec(v_a_4053_);
v___x_4055_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___x_4054_, v___y_4049_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4055_;
}
else
{
lean_object* v_a_4056_; lean_object* v___x_4058_; uint8_t v_isShared_4059_; uint8_t v_isSharedCheck_4063_; 
lean_dec_ref(v_f_4048_);
lean_dec_ref(v_post_4035_);
lean_dec_ref(v_pre_4034_);
v_a_4056_ = lean_ctor_get(v___x_4052_, 0);
v_isSharedCheck_4063_ = !lean_is_exclusive(v___x_4052_);
if (v_isSharedCheck_4063_ == 0)
{
v___x_4058_ = v___x_4052_;
v_isShared_4059_ = v_isSharedCheck_4063_;
goto v_resetjp_4057_;
}
else
{
lean_inc(v_a_4056_);
lean_dec(v___x_4052_);
v___x_4058_ = lean_box(0);
v_isShared_4059_ = v_isSharedCheck_4063_;
goto v_resetjp_4057_;
}
v_resetjp_4057_:
{
lean_object* v___x_4061_; 
if (v_isShared_4059_ == 0)
{
v___x_4061_ = v___x_4058_;
goto v_reusejp_4060_;
}
else
{
lean_object* v_reuseFailAlloc_4062_; 
v_reuseFailAlloc_4062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4062_, 0, v_a_4056_);
v___x_4061_ = v_reuseFailAlloc_4062_;
goto v_reusejp_4060_;
}
v_reusejp_4060_:
{
return v___x_4061_;
}
}
}
}
else
{
lean_object* v___x_4064_; lean_object* v___x_4065_; 
v___x_4064_ = lean_array_get_size(v___y_4047_);
lean_inc_ref(v_f_4048_);
v___x_4065_ = l_Lean_Meta_getFunInfoNArgs(v_f_4048_, v___x_4064_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
if (lean_obj_tag(v___x_4065_) == 0)
{
lean_object* v_a_4066_; lean_object* v_paramInfo_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; 
v_a_4066_ = lean_ctor_get(v___x_4065_, 0);
lean_inc(v_a_4066_);
lean_dec_ref_known(v___x_4065_, 1);
v_paramInfo_4067_ = lean_ctor_get(v_a_4066_, 0);
lean_inc_ref(v_paramInfo_4067_);
lean_dec(v_a_4066_);
v___x_4068_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v_post_4035_);
lean_inc_ref(v_pre_4034_);
v___x_4069_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(v___x_4064_, v_paramInfo_4067_, v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___x_4068_, v___y_4047_, v___y_4049_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
lean_dec_ref(v_paramInfo_4067_);
if (lean_obj_tag(v___x_4069_) == 0)
{
lean_object* v_a_4070_; lean_object* v___x_4071_; lean_object* v___x_4072_; 
v_a_4070_ = lean_ctor_get(v___x_4069_, 0);
lean_inc(v_a_4070_);
lean_dec_ref_known(v___x_4069_, 1);
v___x_4071_ = l_Lean_mkAppN(v_f_4048_, v_a_4070_);
lean_dec(v_a_4070_);
v___x_4072_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4034_, v_post_4035_, v_usedLetOnly_4036_, v_skipConstInApp_4037_, v_skipInstances_4033_, v___x_4071_, v___y_4049_, v___y_4041_, v___y_4042_, v___y_4043_, v___y_4044_);
return v___x_4072_;
}
else
{
lean_object* v_a_4073_; lean_object* v___x_4075_; uint8_t v_isShared_4076_; uint8_t v_isSharedCheck_4080_; 
lean_dec_ref(v_f_4048_);
lean_dec_ref(v_post_4035_);
lean_dec_ref(v_pre_4034_);
v_a_4073_ = lean_ctor_get(v___x_4069_, 0);
v_isSharedCheck_4080_ = !lean_is_exclusive(v___x_4069_);
if (v_isSharedCheck_4080_ == 0)
{
v___x_4075_ = v___x_4069_;
v_isShared_4076_ = v_isSharedCheck_4080_;
goto v_resetjp_4074_;
}
else
{
lean_inc(v_a_4073_);
lean_dec(v___x_4069_);
v___x_4075_ = lean_box(0);
v_isShared_4076_ = v_isSharedCheck_4080_;
goto v_resetjp_4074_;
}
v_resetjp_4074_:
{
lean_object* v___x_4078_; 
if (v_isShared_4076_ == 0)
{
v___x_4078_ = v___x_4075_;
goto v_reusejp_4077_;
}
else
{
lean_object* v_reuseFailAlloc_4079_; 
v_reuseFailAlloc_4079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4079_, 0, v_a_4073_);
v___x_4078_ = v_reuseFailAlloc_4079_;
goto v_reusejp_4077_;
}
v_reusejp_4077_:
{
return v___x_4078_;
}
}
}
}
else
{
lean_object* v_a_4081_; lean_object* v___x_4083_; uint8_t v_isShared_4084_; uint8_t v_isSharedCheck_4088_; 
lean_dec_ref(v_f_4048_);
lean_dec_ref(v___y_4047_);
lean_dec_ref(v_post_4035_);
lean_dec_ref(v_pre_4034_);
v_a_4081_ = lean_ctor_get(v___x_4065_, 0);
v_isSharedCheck_4088_ = !lean_is_exclusive(v___x_4065_);
if (v_isSharedCheck_4088_ == 0)
{
v___x_4083_ = v___x_4065_;
v_isShared_4084_ = v_isSharedCheck_4088_;
goto v_resetjp_4082_;
}
else
{
lean_inc(v_a_4081_);
lean_dec(v___x_4065_);
v___x_4083_ = lean_box(0);
v_isShared_4084_ = v_isSharedCheck_4088_;
goto v_resetjp_4082_;
}
v_resetjp_4082_:
{
lean_object* v___x_4086_; 
if (v_isShared_4084_ == 0)
{
v___x_4086_ = v___x_4083_;
goto v_reusejp_4085_;
}
else
{
lean_object* v_reuseFailAlloc_4087_; 
v_reuseFailAlloc_4087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4087_, 0, v_a_4081_);
v___x_4086_ = v_reuseFailAlloc_4087_;
goto v_reusejp_4085_;
}
v_reusejp_4085_:
{
return v___x_4086_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1___boxed(lean_object* v_skipInstances_4166_, lean_object* v_pre_4167_, lean_object* v_post_4168_, lean_object* v_usedLetOnly_4169_, lean_object* v_skipConstInApp_4170_, lean_object* v___x_4171_, lean_object* v_e_4172_, lean_object* v___y_4173_, lean_object* v___y_4174_, lean_object* v___y_4175_, lean_object* v___y_4176_, lean_object* v___y_4177_, lean_object* v___y_4178_){
_start:
{
uint8_t v_skipInstances_boxed_4179_; uint8_t v_usedLetOnly_boxed_4180_; uint8_t v_skipConstInApp_boxed_4181_; lean_object* v_res_4182_; 
v_skipInstances_boxed_4179_ = lean_unbox(v_skipInstances_4166_);
v_usedLetOnly_boxed_4180_ = lean_unbox(v_usedLetOnly_4169_);
v_skipConstInApp_boxed_4181_ = lean_unbox(v_skipConstInApp_4170_);
v_res_4182_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1(v_skipInstances_boxed_4179_, v_pre_4167_, v_post_4168_, v_usedLetOnly_boxed_4180_, v_skipConstInApp_boxed_4181_, v___x_4171_, v_e_4172_, v___y_4173_, v___y_4174_, v___y_4175_, v___y_4176_, v___y_4177_);
lean_dec(v___y_4177_);
lean_dec_ref(v___y_4176_);
lean_dec(v___y_4175_);
lean_dec_ref(v___y_4174_);
lean_dec(v___y_4173_);
return v_res_4182_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(lean_object* v_pre_4183_, lean_object* v_post_4184_, uint8_t v_usedLetOnly_4185_, uint8_t v_skipConstInApp_4186_, uint8_t v_skipInstances_4187_, lean_object* v_e_4188_, lean_object* v_a_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_){
_start:
{
lean_object* v___x_4195_; lean_object* v___x_4196_; 
lean_inc(v_a_4189_);
v___x_4195_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_4195_, 0, lean_box(0));
lean_closure_set(v___x_4195_, 1, lean_box(0));
lean_closure_set(v___x_4195_, 2, v_a_4189_);
v___x_4196_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_box(0), v___x_4195_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_);
if (lean_obj_tag(v___x_4196_) == 0)
{
lean_object* v_a_4197_; lean_object* v___x_4199_; uint8_t v_isShared_4200_; uint8_t v_isSharedCheck_4231_; 
v_a_4197_ = lean_ctor_get(v___x_4196_, 0);
v_isSharedCheck_4231_ = !lean_is_exclusive(v___x_4196_);
if (v_isSharedCheck_4231_ == 0)
{
v___x_4199_ = v___x_4196_;
v_isShared_4200_ = v_isSharedCheck_4231_;
goto v_resetjp_4198_;
}
else
{
lean_inc(v_a_4197_);
lean_dec(v___x_4196_);
v___x_4199_ = lean_box(0);
v_isShared_4200_ = v_isSharedCheck_4231_;
goto v_resetjp_4198_;
}
v_resetjp_4198_:
{
lean_object* v___x_4201_; 
v___x_4201_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0_spec__1___redArg(v_a_4197_, v_e_4188_);
lean_dec(v_a_4197_);
if (lean_obj_tag(v___x_4201_) == 0)
{
lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4204_; lean_object* v___x_4205_; lean_object* v___f_4206_; lean_object* v___x_4207_; 
lean_del_object(v___x_4199_);
v___x_4202_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__19___closed__0));
v___x_4203_ = lean_box(v_skipInstances_4187_);
v___x_4204_ = lean_box(v_usedLetOnly_4185_);
v___x_4205_ = lean_box(v_skipConstInApp_4186_);
lean_inc_ref(v_e_4188_);
v___f_4206_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__1___boxed), 13, 7);
lean_closure_set(v___f_4206_, 0, v___x_4203_);
lean_closure_set(v___f_4206_, 1, v_pre_4183_);
lean_closure_set(v___f_4206_, 2, v_post_4184_);
lean_closure_set(v___f_4206_, 3, v___x_4204_);
lean_closure_set(v___f_4206_, 4, v___x_4205_);
lean_closure_set(v___f_4206_, 5, v___x_4202_);
lean_closure_set(v___f_4206_, 6, v_e_4188_);
v___x_4207_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(v___f_4206_, v_a_4189_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_);
if (lean_obj_tag(v___x_4207_) == 0)
{
lean_object* v_a_4208_; lean_object* v___f_4209_; lean_object* v___x_4210_; 
v_a_4208_ = lean_ctor_get(v___x_4207_, 0);
lean_inc_n(v_a_4208_, 2);
lean_dec_ref_known(v___x_4207_, 1);
lean_inc(v_a_4189_);
v___f_4209_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___at___00Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0_spec__0___lam__2___boxed), 4, 3);
lean_closure_set(v___f_4209_, 0, v_a_4189_);
lean_closure_set(v___f_4209_, 1, v_e_4188_);
lean_closure_set(v___f_4209_, 2, v_a_4208_);
v___x_4210_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___lam__0(lean_box(0), v___f_4209_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_);
if (lean_obj_tag(v___x_4210_) == 0)
{
lean_object* v___x_4212_; uint8_t v_isShared_4213_; uint8_t v_isSharedCheck_4217_; 
v_isSharedCheck_4217_ = !lean_is_exclusive(v___x_4210_);
if (v_isSharedCheck_4217_ == 0)
{
lean_object* v_unused_4218_; 
v_unused_4218_ = lean_ctor_get(v___x_4210_, 0);
lean_dec(v_unused_4218_);
v___x_4212_ = v___x_4210_;
v_isShared_4213_ = v_isSharedCheck_4217_;
goto v_resetjp_4211_;
}
else
{
lean_dec(v___x_4210_);
v___x_4212_ = lean_box(0);
v_isShared_4213_ = v_isSharedCheck_4217_;
goto v_resetjp_4211_;
}
v_resetjp_4211_:
{
lean_object* v___x_4215_; 
if (v_isShared_4213_ == 0)
{
lean_ctor_set(v___x_4212_, 0, v_a_4208_);
v___x_4215_ = v___x_4212_;
goto v_reusejp_4214_;
}
else
{
lean_object* v_reuseFailAlloc_4216_; 
v_reuseFailAlloc_4216_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4216_, 0, v_a_4208_);
v___x_4215_ = v_reuseFailAlloc_4216_;
goto v_reusejp_4214_;
}
v_reusejp_4214_:
{
return v___x_4215_;
}
}
}
else
{
lean_object* v_a_4219_; lean_object* v___x_4221_; uint8_t v_isShared_4222_; uint8_t v_isSharedCheck_4226_; 
lean_dec(v_a_4208_);
v_a_4219_ = lean_ctor_get(v___x_4210_, 0);
v_isSharedCheck_4226_ = !lean_is_exclusive(v___x_4210_);
if (v_isSharedCheck_4226_ == 0)
{
v___x_4221_ = v___x_4210_;
v_isShared_4222_ = v_isSharedCheck_4226_;
goto v_resetjp_4220_;
}
else
{
lean_inc(v_a_4219_);
lean_dec(v___x_4210_);
v___x_4221_ = lean_box(0);
v_isShared_4222_ = v_isSharedCheck_4226_;
goto v_resetjp_4220_;
}
v_resetjp_4220_:
{
lean_object* v___x_4224_; 
if (v_isShared_4222_ == 0)
{
v___x_4224_ = v___x_4221_;
goto v_reusejp_4223_;
}
else
{
lean_object* v_reuseFailAlloc_4225_; 
v_reuseFailAlloc_4225_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4225_, 0, v_a_4219_);
v___x_4224_ = v_reuseFailAlloc_4225_;
goto v_reusejp_4223_;
}
v_reusejp_4223_:
{
return v___x_4224_;
}
}
}
}
else
{
lean_dec_ref(v_e_4188_);
return v___x_4207_;
}
}
else
{
lean_object* v_val_4227_; lean_object* v___x_4229_; 
lean_dec_ref(v_e_4188_);
lean_dec_ref(v_post_4184_);
lean_dec_ref(v_pre_4183_);
v_val_4227_ = lean_ctor_get(v___x_4201_, 0);
lean_inc(v_val_4227_);
lean_dec_ref_known(v___x_4201_, 1);
if (v_isShared_4200_ == 0)
{
lean_ctor_set(v___x_4199_, 0, v_val_4227_);
v___x_4229_ = v___x_4199_;
goto v_reusejp_4228_;
}
else
{
lean_object* v_reuseFailAlloc_4230_; 
v_reuseFailAlloc_4230_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4230_, 0, v_val_4227_);
v___x_4229_ = v_reuseFailAlloc_4230_;
goto v_reusejp_4228_;
}
v_reusejp_4228_:
{
return v___x_4229_;
}
}
}
}
else
{
lean_object* v_a_4232_; lean_object* v___x_4234_; uint8_t v_isShared_4235_; uint8_t v_isSharedCheck_4239_; 
lean_dec_ref(v_e_4188_);
lean_dec_ref(v_post_4184_);
lean_dec_ref(v_pre_4183_);
v_a_4232_ = lean_ctor_get(v___x_4196_, 0);
v_isSharedCheck_4239_ = !lean_is_exclusive(v___x_4196_);
if (v_isSharedCheck_4239_ == 0)
{
v___x_4234_ = v___x_4196_;
v_isShared_4235_ = v_isSharedCheck_4239_;
goto v_resetjp_4233_;
}
else
{
lean_inc(v_a_4232_);
lean_dec(v___x_4196_);
v___x_4234_ = lean_box(0);
v_isShared_4235_ = v_isSharedCheck_4239_;
goto v_resetjp_4233_;
}
v_resetjp_4233_:
{
lean_object* v___x_4237_; 
if (v_isShared_4235_ == 0)
{
v___x_4237_ = v___x_4234_;
goto v_reusejp_4236_;
}
else
{
lean_object* v_reuseFailAlloc_4238_; 
v_reuseFailAlloc_4238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4238_, 0, v_a_4232_);
v___x_4237_ = v_reuseFailAlloc_4238_;
goto v_reusejp_4236_;
}
v_reusejp_4236_:
{
return v___x_4237_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(lean_object* v_pre_4240_, lean_object* v_post_4241_, uint8_t v_usedLetOnly_4242_, uint8_t v_skipConstInApp_4243_, uint8_t v_skipInstances_4244_, lean_object* v_fvars_4245_, lean_object* v_e_4246_, lean_object* v_a_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_){
_start:
{
if (lean_obj_tag(v_e_4246_) == 7)
{
lean_object* v_binderName_4253_; lean_object* v_binderType_4254_; lean_object* v_body_4255_; uint8_t v_binderInfo_4256_; lean_object* v___x_4257_; lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___f_4260_; lean_object* v___x_4261_; lean_object* v___x_4262_; 
v_binderName_4253_ = lean_ctor_get(v_e_4246_, 0);
lean_inc(v_binderName_4253_);
v_binderType_4254_ = lean_ctor_get(v_e_4246_, 1);
lean_inc_ref(v_binderType_4254_);
v_body_4255_ = lean_ctor_get(v_e_4246_, 2);
lean_inc_ref(v_body_4255_);
v_binderInfo_4256_ = lean_ctor_get_uint8(v_e_4246_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_4246_, 3);
v___x_4257_ = lean_box(v_usedLetOnly_4242_);
v___x_4258_ = lean_box(v_skipConstInApp_4243_);
v___x_4259_ = lean_box(v_skipInstances_4244_);
lean_inc_ref(v_post_4241_);
lean_inc_ref(v_pre_4240_);
lean_inc_ref(v_fvars_4245_);
v___f_4260_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0___boxed), 14, 7);
lean_closure_set(v___f_4260_, 0, v_fvars_4245_);
lean_closure_set(v___f_4260_, 1, v_pre_4240_);
lean_closure_set(v___f_4260_, 2, v_post_4241_);
lean_closure_set(v___f_4260_, 3, v___x_4257_);
lean_closure_set(v___f_4260_, 4, v___x_4258_);
lean_closure_set(v___f_4260_, 5, v___x_4259_);
lean_closure_set(v___f_4260_, 6, v_body_4255_);
v___x_4261_ = lean_expr_instantiate_rev(v_binderType_4254_, v_fvars_4245_);
lean_dec_ref(v_fvars_4245_);
lean_dec_ref(v_binderType_4254_);
v___x_4262_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4240_, v_post_4241_, v_usedLetOnly_4242_, v_skipConstInApp_4243_, v_skipInstances_4244_, v___x_4261_, v_a_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_);
if (lean_obj_tag(v___x_4262_) == 0)
{
lean_object* v_a_4263_; uint8_t v___x_4264_; lean_object* v___x_4265_; 
v_a_4263_ = lean_ctor_get(v___x_4262_, 0);
lean_inc(v_a_4263_);
lean_dec_ref_known(v___x_4262_, 1);
v___x_4264_ = 0;
v___x_4265_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_binderName_4253_, v_binderInfo_4256_, v_a_4263_, v___f_4260_, v___x_4264_, v_a_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_);
return v___x_4265_;
}
else
{
lean_dec_ref(v___f_4260_);
lean_dec(v_binderName_4253_);
return v___x_4262_;
}
}
else
{
lean_object* v___x_4266_; lean_object* v___x_4267_; 
v___x_4266_ = lean_expr_instantiate_rev(v_e_4246_, v_fvars_4245_);
lean_dec_ref(v_e_4246_);
lean_inc_ref(v_post_4241_);
lean_inc_ref(v_pre_4240_);
v___x_4267_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4240_, v_post_4241_, v_usedLetOnly_4242_, v_skipConstInApp_4243_, v_skipInstances_4244_, v___x_4266_, v_a_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_);
if (lean_obj_tag(v___x_4267_) == 0)
{
lean_object* v_a_4268_; uint8_t v___x_4269_; uint8_t v___x_4270_; uint8_t v___x_4271_; lean_object* v___x_4272_; 
v_a_4268_ = lean_ctor_get(v___x_4267_, 0);
lean_inc(v_a_4268_);
lean_dec_ref_known(v___x_4267_, 1);
v___x_4269_ = 0;
v___x_4270_ = 1;
v___x_4271_ = 1;
v___x_4272_ = l_Lean_Meta_mkForallFVars(v_fvars_4245_, v_a_4268_, v___x_4269_, v_usedLetOnly_4242_, v___x_4270_, v___x_4271_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_);
lean_dec_ref(v_fvars_4245_);
if (lean_obj_tag(v___x_4272_) == 0)
{
lean_object* v_a_4273_; lean_object* v___x_4274_; 
v_a_4273_ = lean_ctor_get(v___x_4272_, 0);
lean_inc(v_a_4273_);
lean_dec_ref_known(v___x_4272_, 1);
v___x_4274_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4240_, v_post_4241_, v_usedLetOnly_4242_, v_skipConstInApp_4243_, v_skipInstances_4244_, v_a_4273_, v_a_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_);
return v___x_4274_;
}
else
{
lean_dec_ref(v_post_4241_);
lean_dec_ref(v_pre_4240_);
return v___x_4272_;
}
}
else
{
lean_dec_ref(v_fvars_4245_);
lean_dec_ref(v_post_4241_);
lean_dec_ref(v_pre_4240_);
return v___x_4267_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___lam__0(lean_object* v_fvars_4275_, lean_object* v_pre_4276_, lean_object* v_post_4277_, uint8_t v_usedLetOnly_4278_, uint8_t v_skipConstInApp_4279_, uint8_t v_skipInstances_4280_, lean_object* v_body_4281_, lean_object* v_x_4282_, lean_object* v___y_4283_, lean_object* v___y_4284_, lean_object* v___y_4285_, lean_object* v___y_4286_, lean_object* v___y_4287_){
_start:
{
lean_object* v___x_4289_; lean_object* v___x_4290_; 
v___x_4289_ = lean_array_push(v_fvars_4275_, v_x_4282_);
v___x_4290_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(v_pre_4276_, v_post_4277_, v_usedLetOnly_4278_, v_skipConstInApp_4279_, v_skipInstances_4280_, v___x_4289_, v_body_4281_, v___y_4283_, v___y_4284_, v___y_4285_, v___y_4286_, v___y_4287_);
return v___x_4290_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3___boxed(lean_object* v_pre_4291_, lean_object* v_post_4292_, lean_object* v_usedLetOnly_4293_, lean_object* v_skipConstInApp_4294_, lean_object* v_skipInstances_4295_, lean_object* v_e_4296_, lean_object* v_a_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_, lean_object* v___y_4302_){
_start:
{
uint8_t v_usedLetOnly_boxed_4303_; uint8_t v_skipConstInApp_boxed_4304_; uint8_t v_skipInstances_boxed_4305_; lean_object* v_res_4306_; 
v_usedLetOnly_boxed_4303_ = lean_unbox(v_usedLetOnly_4293_);
v_skipConstInApp_boxed_4304_ = lean_unbox(v_skipConstInApp_4294_);
v_skipInstances_boxed_4305_ = lean_unbox(v_skipInstances_4295_);
v_res_4306_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitPost___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__3(v_pre_4291_, v_post_4292_, v_usedLetOnly_boxed_4303_, v_skipConstInApp_boxed_4304_, v_skipInstances_boxed_4305_, v_e_4296_, v_a_4297_, v___y_4298_, v___y_4299_, v___y_4300_, v___y_4301_);
lean_dec(v___y_4301_);
lean_dec_ref(v___y_4300_);
lean_dec(v___y_4299_);
lean_dec_ref(v___y_4298_);
lean_dec(v_a_4297_);
return v_res_4306_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2___boxed(lean_object* v_pre_4307_, lean_object* v_post_4308_, lean_object* v_usedLetOnly_4309_, lean_object* v_skipConstInApp_4310_, lean_object* v_skipInstances_4311_, lean_object* v_sz_4312_, lean_object* v_i_4313_, lean_object* v_bs_4314_, lean_object* v___y_4315_, lean_object* v___y_4316_, lean_object* v___y_4317_, lean_object* v___y_4318_, lean_object* v___y_4319_, lean_object* v___y_4320_){
_start:
{
uint8_t v_usedLetOnly_boxed_4321_; uint8_t v_skipConstInApp_boxed_4322_; uint8_t v_skipInstances_boxed_4323_; size_t v_sz_boxed_4324_; size_t v_i_boxed_4325_; lean_object* v_res_4326_; 
v_usedLetOnly_boxed_4321_ = lean_unbox(v_usedLetOnly_4309_);
v_skipConstInApp_boxed_4322_ = lean_unbox(v_skipConstInApp_4310_);
v_skipInstances_boxed_4323_ = lean_unbox(v_skipInstances_4311_);
v_sz_boxed_4324_ = lean_unbox_usize(v_sz_4312_);
lean_dec(v_sz_4312_);
v_i_boxed_4325_ = lean_unbox_usize(v_i_4313_);
lean_dec(v_i_4313_);
v_res_4326_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__2(v_pre_4307_, v_post_4308_, v_usedLetOnly_boxed_4321_, v_skipConstInApp_boxed_4322_, v_skipInstances_boxed_4323_, v_sz_boxed_4324_, v_i_boxed_4325_, v_bs_4314_, v___y_4315_, v___y_4316_, v___y_4317_, v___y_4318_, v___y_4319_);
lean_dec(v___y_4319_);
lean_dec_ref(v___y_4318_);
lean_dec(v___y_4317_);
lean_dec_ref(v___y_4316_);
lean_dec(v___y_4315_);
return v_res_4326_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1___boxed(lean_object* v_pre_4327_, lean_object* v_post_4328_, lean_object* v_usedLetOnly_4329_, lean_object* v_skipConstInApp_4330_, lean_object* v_skipInstances_4331_, lean_object* v_e_4332_, lean_object* v_a_4333_, lean_object* v___y_4334_, lean_object* v___y_4335_, lean_object* v___y_4336_, lean_object* v___y_4337_, lean_object* v___y_4338_){
_start:
{
uint8_t v_usedLetOnly_boxed_4339_; uint8_t v_skipConstInApp_boxed_4340_; uint8_t v_skipInstances_boxed_4341_; lean_object* v_res_4342_; 
v_usedLetOnly_boxed_4339_ = lean_unbox(v_usedLetOnly_4329_);
v_skipConstInApp_boxed_4340_ = lean_unbox(v_skipConstInApp_4330_);
v_skipInstances_boxed_4341_ = lean_unbox(v_skipInstances_4331_);
v_res_4342_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4327_, v_post_4328_, v_usedLetOnly_boxed_4339_, v_skipConstInApp_boxed_4340_, v_skipInstances_boxed_4341_, v_e_4332_, v_a_4333_, v___y_4334_, v___y_4335_, v___y_4336_, v___y_4337_);
lean_dec(v___y_4337_);
lean_dec_ref(v___y_4336_);
lean_dec(v___y_4335_);
lean_dec_ref(v___y_4334_);
lean_dec(v_a_4333_);
return v_res_4342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5___boxed(lean_object* v_pre_4343_, lean_object* v_post_4344_, lean_object* v_usedLetOnly_4345_, lean_object* v_skipConstInApp_4346_, lean_object* v_skipInstances_4347_, lean_object* v_fvars_4348_, lean_object* v_e_4349_, lean_object* v_a_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_, lean_object* v___y_4353_, lean_object* v___y_4354_, lean_object* v___y_4355_){
_start:
{
uint8_t v_usedLetOnly_boxed_4356_; uint8_t v_skipConstInApp_boxed_4357_; uint8_t v_skipInstances_boxed_4358_; lean_object* v_res_4359_; 
v_usedLetOnly_boxed_4356_ = lean_unbox(v_usedLetOnly_4345_);
v_skipConstInApp_boxed_4357_ = lean_unbox(v_skipConstInApp_4346_);
v_skipInstances_boxed_4358_ = lean_unbox(v_skipInstances_4347_);
v_res_4359_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5(v_pre_4343_, v_post_4344_, v_usedLetOnly_boxed_4356_, v_skipConstInApp_boxed_4357_, v_skipInstances_boxed_4358_, v_fvars_4348_, v_e_4349_, v_a_4350_, v___y_4351_, v___y_4352_, v___y_4353_, v___y_4354_);
lean_dec(v___y_4354_);
lean_dec_ref(v___y_4353_);
lean_dec(v___y_4352_);
lean_dec_ref(v___y_4351_);
lean_dec(v_a_4350_);
return v_res_4359_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6___boxed(lean_object* v_pre_4360_, lean_object* v_post_4361_, lean_object* v_usedLetOnly_4362_, lean_object* v_skipConstInApp_4363_, lean_object* v_skipInstances_4364_, lean_object* v_fvars_4365_, lean_object* v_e_4366_, lean_object* v_a_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_){
_start:
{
uint8_t v_usedLetOnly_boxed_4373_; uint8_t v_skipConstInApp_boxed_4374_; uint8_t v_skipInstances_boxed_4375_; lean_object* v_res_4376_; 
v_usedLetOnly_boxed_4373_ = lean_unbox(v_usedLetOnly_4362_);
v_skipConstInApp_boxed_4374_ = lean_unbox(v_skipConstInApp_4363_);
v_skipInstances_boxed_4375_ = lean_unbox(v_skipInstances_4364_);
v_res_4376_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLambda___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__6(v_pre_4360_, v_post_4361_, v_usedLetOnly_boxed_4373_, v_skipConstInApp_boxed_4374_, v_skipInstances_boxed_4375_, v_fvars_4365_, v_e_4366_, v_a_4367_, v___y_4368_, v___y_4369_, v___y_4370_, v___y_4371_);
lean_dec(v___y_4371_);
lean_dec_ref(v___y_4370_);
lean_dec(v___y_4369_);
lean_dec_ref(v___y_4368_);
lean_dec(v_a_4367_);
return v_res_4376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7___boxed(lean_object* v_pre_4377_, lean_object* v_post_4378_, lean_object* v_usedLetOnly_4379_, lean_object* v_skipConstInApp_4380_, lean_object* v_skipInstances_4381_, lean_object* v_fvars_4382_, lean_object* v_e_4383_, lean_object* v_a_4384_, lean_object* v___y_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_, lean_object* v___y_4389_){
_start:
{
uint8_t v_usedLetOnly_boxed_4390_; uint8_t v_skipConstInApp_boxed_4391_; uint8_t v_skipInstances_boxed_4392_; lean_object* v_res_4393_; 
v_usedLetOnly_boxed_4390_ = lean_unbox(v_usedLetOnly_4379_);
v_skipConstInApp_boxed_4391_ = lean_unbox(v_skipConstInApp_4380_);
v_skipInstances_boxed_4392_ = lean_unbox(v_skipInstances_4381_);
v_res_4393_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7(v_pre_4377_, v_post_4378_, v_usedLetOnly_boxed_4390_, v_skipConstInApp_boxed_4391_, v_skipInstances_boxed_4392_, v_fvars_4382_, v_e_4383_, v_a_4384_, v___y_4385_, v___y_4386_, v___y_4387_, v___y_4388_);
lean_dec(v___y_4388_);
lean_dec_ref(v___y_4387_);
lean_dec(v___y_4386_);
lean_dec_ref(v___y_4385_);
lean_dec(v_a_4384_);
return v_res_4393_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg___boxed(lean_object* v_upperBound_4394_, lean_object* v___x_4395_, lean_object* v_pre_4396_, lean_object* v_post_4397_, lean_object* v_usedLetOnly_4398_, lean_object* v_skipConstInApp_4399_, lean_object* v_skipInstances_4400_, lean_object* v_a_4401_, lean_object* v_b_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_){
_start:
{
uint8_t v_usedLetOnly_boxed_4409_; uint8_t v_skipConstInApp_boxed_4410_; uint8_t v_skipInstances_boxed_4411_; lean_object* v_res_4412_; 
v_usedLetOnly_boxed_4409_ = lean_unbox(v_usedLetOnly_4398_);
v_skipConstInApp_boxed_4410_ = lean_unbox(v_skipConstInApp_4399_);
v_skipInstances_boxed_4411_ = lean_unbox(v_skipInstances_4400_);
v_res_4412_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(v_upperBound_4394_, v___x_4395_, v_pre_4396_, v_post_4397_, v_usedLetOnly_boxed_4409_, v_skipConstInApp_boxed_4410_, v_skipInstances_boxed_4411_, v_a_4401_, v_b_4402_, v___y_4403_, v___y_4404_, v___y_4405_, v___y_4406_, v___y_4407_);
lean_dec(v___y_4407_);
lean_dec_ref(v___y_4406_);
lean_dec(v___y_4405_);
lean_dec_ref(v___y_4404_);
lean_dec(v___y_4403_);
lean_dec_ref(v___x_4395_);
lean_dec(v_upperBound_4394_);
return v_res_4412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(lean_object* v_input_4413_, lean_object* v_pre_4414_, lean_object* v_post_4415_, uint8_t v_usedLetOnly_4416_, uint8_t v_skipConstInApp_4417_, lean_object* v___y_4418_, lean_object* v___y_4419_, lean_object* v___y_4420_, lean_object* v___y_4421_){
_start:
{
uint8_t v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v_a_4426_; lean_object* v___x_4427_; 
v___x_4423_ = 0;
v___x_4424_ = lean_obj_once(&l_Lean_Core_transform___redArg___closed__2, &l_Lean_Core_transform___redArg___closed__2_once, _init_l_Lean_Core_transform___redArg___closed__2);
v___x_4425_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_box(0), v___x_4424_, v___y_4418_, v___y_4419_, v___y_4420_, v___y_4421_);
v_a_4426_ = lean_ctor_get(v___x_4425_, 0);
lean_inc(v_a_4426_);
lean_dec_ref(v___x_4425_);
v___x_4427_ = l___private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1(v_pre_4414_, v_post_4415_, v_usedLetOnly_4416_, v_skipConstInApp_4417_, v___x_4423_, v_input_4413_, v_a_4426_, v___y_4418_, v___y_4419_, v___y_4420_, v___y_4421_);
if (lean_obj_tag(v___x_4427_) == 0)
{
lean_object* v_a_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4432_; uint8_t v_isShared_4433_; uint8_t v_isSharedCheck_4437_; 
v_a_4428_ = lean_ctor_get(v___x_4427_, 0);
lean_inc(v_a_4428_);
lean_dec_ref_known(v___x_4427_, 1);
v___x_4429_ = lean_alloc_closure((void*)(l_ST_Prim_Ref_get___boxed), 4, 3);
lean_closure_set(v___x_4429_, 0, lean_box(0));
lean_closure_set(v___x_4429_, 1, lean_box(0));
lean_closure_set(v___x_4429_, 2, v_a_4426_);
v___x_4430_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___lam__0(lean_box(0), v___x_4429_, v___y_4418_, v___y_4419_, v___y_4420_, v___y_4421_);
v_isSharedCheck_4437_ = !lean_is_exclusive(v___x_4430_);
if (v_isSharedCheck_4437_ == 0)
{
lean_object* v_unused_4438_; 
v_unused_4438_ = lean_ctor_get(v___x_4430_, 0);
lean_dec(v_unused_4438_);
v___x_4432_ = v___x_4430_;
v_isShared_4433_ = v_isSharedCheck_4437_;
goto v_resetjp_4431_;
}
else
{
lean_dec(v___x_4430_);
v___x_4432_ = lean_box(0);
v_isShared_4433_ = v_isSharedCheck_4437_;
goto v_resetjp_4431_;
}
v_resetjp_4431_:
{
lean_object* v___x_4435_; 
if (v_isShared_4433_ == 0)
{
lean_ctor_set(v___x_4432_, 0, v_a_4428_);
v___x_4435_ = v___x_4432_;
goto v_reusejp_4434_;
}
else
{
lean_object* v_reuseFailAlloc_4436_; 
v_reuseFailAlloc_4436_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4436_, 0, v_a_4428_);
v___x_4435_ = v_reuseFailAlloc_4436_;
goto v_reusejp_4434_;
}
v_reusejp_4434_:
{
return v___x_4435_;
}
}
}
else
{
lean_dec(v_a_4426_);
return v___x_4427_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1___boxed(lean_object* v_input_4439_, lean_object* v_pre_4440_, lean_object* v_post_4441_, lean_object* v_usedLetOnly_4442_, lean_object* v_skipConstInApp_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_, lean_object* v___y_4447_, lean_object* v___y_4448_){
_start:
{
uint8_t v_usedLetOnly_boxed_4449_; uint8_t v_skipConstInApp_boxed_4450_; lean_object* v_res_4451_; 
v_usedLetOnly_boxed_4449_ = lean_unbox(v_usedLetOnly_4442_);
v_skipConstInApp_boxed_4450_ = lean_unbox(v_skipConstInApp_4443_);
v_res_4451_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_input_4439_, v_pre_4440_, v_post_4441_, v_usedLetOnly_boxed_4449_, v_skipConstInApp_boxed_4450_, v___y_4444_, v___y_4445_, v___y_4446_, v___y_4447_);
lean_dec(v___y_4447_);
lean_dec_ref(v___y_4446_);
lean_dec(v___y_4445_);
lean_dec_ref(v___y_4444_);
return v_res_4451_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce(lean_object* v_e_4453_, uint8_t v_zetaDelta_4454_, uint8_t v_zetaHave_4455_, uint8_t v_beta_4456_, lean_object* v_a_4457_, lean_object* v_a_4458_, lean_object* v_a_4459_, lean_object* v_a_4460_){
_start:
{
lean_object* v_lctx_4462_; lean_object* v___x_4463_; lean_object* v___x_4464_; lean_object* v___x_4465_; lean_object* v___f_4466_; uint8_t v___x_4467_; 
v_lctx_4462_ = lean_ctor_get(v_a_4457_, 2);
v___x_4463_ = lean_local_ctx_num_indices(v_lctx_4462_);
v___x_4464_ = lean_box(v_zetaHave_4455_);
v___x_4465_ = lean_box(v_zetaDelta_4454_);
v___f_4466_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaReduce___lam__0___boxed), 9, 3);
lean_closure_set(v___f_4466_, 0, v___x_4464_);
lean_closure_set(v___f_4466_, 1, v___x_4463_);
lean_closure_set(v___f_4466_, 2, v___x_4465_);
v___x_4467_ = 1;
if (v_beta_4456_ == 0)
{
lean_object* v___f_4468_; lean_object* v___f_4469_; lean_object* v___x_4470_; 
v___f_4468_ = ((lean_object*)(l_Lean_Meta_zetaReduce___closed__0));
v___f_4469_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaReduce___lam__2___boxed), 7, 1);
lean_closure_set(v___f_4469_, 0, v___f_4466_);
v___x_4470_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_e_4453_, v___f_4469_, v___f_4468_, v___x_4467_, v_beta_4456_, v_a_4457_, v_a_4458_, v_a_4459_, v_a_4460_);
return v___x_4470_;
}
else
{
lean_object* v___f_4471_; lean_object* v___f_4472_; uint8_t v___x_4473_; lean_object* v___x_4474_; 
v___f_4471_ = ((lean_object*)(l_Lean_Meta_zetaReduce___closed__0));
v___f_4472_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaReduce___lam__4___boxed), 7, 1);
lean_closure_set(v___f_4472_, 0, v___f_4466_);
v___x_4473_ = 0;
v___x_4474_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_e_4453_, v___f_4472_, v___f_4471_, v___x_4467_, v___x_4473_, v_a_4457_, v_a_4458_, v_a_4459_, v_a_4460_);
return v___x_4474_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaReduce___boxed(lean_object* v_e_4475_, lean_object* v_zetaDelta_4476_, lean_object* v_zetaHave_4477_, lean_object* v_beta_4478_, lean_object* v_a_4479_, lean_object* v_a_4480_, lean_object* v_a_4481_, lean_object* v_a_4482_, lean_object* v_a_4483_){
_start:
{
uint8_t v_zetaDelta_boxed_4484_; uint8_t v_zetaHave_boxed_4485_; uint8_t v_beta_boxed_4486_; lean_object* v_res_4487_; 
v_zetaDelta_boxed_4484_ = lean_unbox(v_zetaDelta_4476_);
v_zetaHave_boxed_4485_ = lean_unbox(v_zetaHave_4477_);
v_beta_boxed_4486_ = lean_unbox(v_beta_4478_);
v_res_4487_ = l_Lean_Meta_zetaReduce(v_e_4475_, v_zetaDelta_boxed_4484_, v_zetaHave_boxed_4485_, v_beta_boxed_4486_, v_a_4479_, v_a_4480_, v_a_4481_, v_a_4482_);
lean_dec(v_a_4482_);
lean_dec_ref(v_a_4481_);
lean_dec(v_a_4480_);
lean_dec_ref(v_a_4479_);
return v_res_4487_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4(lean_object* v_upperBound_4488_, lean_object* v___x_4489_, lean_object* v_pre_4490_, lean_object* v_post_4491_, uint8_t v_usedLetOnly_4492_, uint8_t v_skipConstInApp_4493_, uint8_t v_skipInstances_4494_, lean_object* v___x_4495_, lean_object* v_inst_4496_, lean_object* v_R_4497_, lean_object* v_a_4498_, lean_object* v_b_4499_, lean_object* v_c_4500_, lean_object* v___y_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_, lean_object* v___y_4505_){
_start:
{
lean_object* v___x_4507_; 
v___x_4507_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___redArg(v_upperBound_4488_, v___x_4489_, v_pre_4490_, v_post_4491_, v_usedLetOnly_4492_, v_skipConstInApp_4493_, v_skipInstances_4494_, v_a_4498_, v_b_4499_, v___y_4501_, v___y_4502_, v___y_4503_, v___y_4504_, v___y_4505_);
return v___x_4507_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4___boxed(lean_object** _args){
lean_object* v_upperBound_4508_ = _args[0];
lean_object* v___x_4509_ = _args[1];
lean_object* v_pre_4510_ = _args[2];
lean_object* v_post_4511_ = _args[3];
lean_object* v_usedLetOnly_4512_ = _args[4];
lean_object* v_skipConstInApp_4513_ = _args[5];
lean_object* v_skipInstances_4514_ = _args[6];
lean_object* v___x_4515_ = _args[7];
lean_object* v_inst_4516_ = _args[8];
lean_object* v_R_4517_ = _args[9];
lean_object* v_a_4518_ = _args[10];
lean_object* v_b_4519_ = _args[11];
lean_object* v_c_4520_ = _args[12];
lean_object* v___y_4521_ = _args[13];
lean_object* v___y_4522_ = _args[14];
lean_object* v___y_4523_ = _args[15];
lean_object* v___y_4524_ = _args[16];
lean_object* v___y_4525_ = _args[17];
lean_object* v___y_4526_ = _args[18];
_start:
{
uint8_t v_usedLetOnly_boxed_4527_; uint8_t v_skipConstInApp_boxed_4528_; uint8_t v_skipInstances_boxed_4529_; lean_object* v_res_4530_; 
v_usedLetOnly_boxed_4527_ = lean_unbox(v_usedLetOnly_4512_);
v_skipConstInApp_boxed_4528_ = lean_unbox(v_skipConstInApp_4513_);
v_skipInstances_boxed_4529_ = lean_unbox(v_skipInstances_4514_);
v_res_4530_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__4(v_upperBound_4508_, v___x_4509_, v_pre_4510_, v_post_4511_, v_usedLetOnly_boxed_4527_, v_skipConstInApp_boxed_4528_, v_skipInstances_boxed_4529_, v___x_4515_, v_inst_4516_, v_R_4517_, v_a_4518_, v_b_4519_, v_c_4520_, v___y_4521_, v___y_4522_, v___y_4523_, v___y_4524_, v___y_4525_);
lean_dec(v___y_4525_);
lean_dec_ref(v___y_4524_);
lean_dec(v___y_4523_);
lean_dec_ref(v___y_4522_);
lean_dec(v___y_4521_);
lean_dec(v___x_4515_);
lean_dec_ref(v___x_4509_);
lean_dec(v_upperBound_4508_);
return v_res_4530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6(lean_object* v_00_u03b1_4531_, lean_object* v_name_4532_, uint8_t v_bi_4533_, lean_object* v_type_4534_, lean_object* v_k_4535_, uint8_t v_kind_4536_, lean_object* v___y_4537_, lean_object* v___y_4538_, lean_object* v___y_4539_, lean_object* v___y_4540_, lean_object* v___y_4541_){
_start:
{
lean_object* v___x_4543_; 
v___x_4543_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___redArg(v_name_4532_, v_bi_4533_, v_type_4534_, v_k_4535_, v_kind_4536_, v___y_4537_, v___y_4538_, v___y_4539_, v___y_4540_, v___y_4541_);
return v___x_4543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6___boxed(lean_object* v_00_u03b1_4544_, lean_object* v_name_4545_, lean_object* v_bi_4546_, lean_object* v_type_4547_, lean_object* v_k_4548_, lean_object* v_kind_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_, lean_object* v___y_4553_, lean_object* v___y_4554_, lean_object* v___y_4555_){
_start:
{
uint8_t v_bi_boxed_4556_; uint8_t v_kind_boxed_4557_; lean_object* v_res_4558_; 
v_bi_boxed_4556_ = lean_unbox(v_bi_4546_);
v_kind_boxed_4557_ = lean_unbox(v_kind_4549_);
v_res_4558_ = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitForall___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__5_spec__6(v_00_u03b1_4544_, v_name_4545_, v_bi_boxed_4556_, v_type_4547_, v_k_4548_, v_kind_boxed_4557_, v___y_4550_, v___y_4551_, v___y_4552_, v___y_4553_, v___y_4554_);
lean_dec(v___y_4554_);
lean_dec_ref(v___y_4553_);
lean_dec(v___y_4552_);
lean_dec_ref(v___y_4551_);
lean_dec(v___y_4550_);
return v_res_4558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9(lean_object* v_00_u03b1_4559_, lean_object* v_name_4560_, lean_object* v_type_4561_, lean_object* v_val_4562_, lean_object* v_k_4563_, uint8_t v_nondep_4564_, uint8_t v_kind_4565_, lean_object* v___y_4566_, lean_object* v___y_4567_, lean_object* v___y_4568_, lean_object* v___y_4569_, lean_object* v___y_4570_){
_start:
{
lean_object* v___x_4572_; 
v___x_4572_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___redArg(v_name_4560_, v_type_4561_, v_val_4562_, v_k_4563_, v_nondep_4564_, v_kind_4565_, v___y_4566_, v___y_4567_, v___y_4568_, v___y_4569_, v___y_4570_);
return v___x_4572_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9___boxed(lean_object* v_00_u03b1_4573_, lean_object* v_name_4574_, lean_object* v_type_4575_, lean_object* v_val_4576_, lean_object* v_k_4577_, lean_object* v_nondep_4578_, lean_object* v_kind_4579_, lean_object* v___y_4580_, lean_object* v___y_4581_, lean_object* v___y_4582_, lean_object* v___y_4583_, lean_object* v___y_4584_, lean_object* v___y_4585_){
_start:
{
uint8_t v_nondep_boxed_4586_; uint8_t v_kind_boxed_4587_; lean_object* v_res_4588_; 
v_nondep_boxed_4586_ = lean_unbox(v_nondep_4578_);
v_kind_boxed_4587_ = lean_unbox(v_kind_4579_);
v_res_4588_ = l_Lean_Meta_withLetDecl___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit_visitLet___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__7_spec__9(v_00_u03b1_4573_, v_name_4574_, v_type_4575_, v_val_4576_, v_k_4577_, v_nondep_boxed_4586_, v_kind_boxed_4587_, v___y_4580_, v___y_4581_, v___y_4582_, v___y_4583_, v___y_4584_);
lean_dec(v___y_4584_);
lean_dec_ref(v___y_4583_);
lean_dec(v___y_4582_);
lean_dec_ref(v___y_4581_);
lean_dec(v___y_4580_);
return v_res_4588_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11(lean_object* v_00_u03b1_4589_, lean_object* v_ref_4590_, lean_object* v___y_4591_, lean_object* v___y_4592_, lean_object* v___y_4593_, lean_object* v___y_4594_){
_start:
{
lean_object* v___x_4596_; 
v___x_4596_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___redArg(v_ref_4590_);
return v___x_4596_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11___boxed(lean_object* v_00_u03b1_4597_, lean_object* v_ref_4598_, lean_object* v___y_4599_, lean_object* v___y_4600_, lean_object* v___y_4601_, lean_object* v___y_4602_, lean_object* v___y_4603_){
_start:
{
lean_object* v_res_4604_; 
v_res_4604_ = l_Lean_throwMaxRecDepthAt___at___00Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8_spec__11(v_00_u03b1_4597_, v_ref_4598_, v___y_4599_, v___y_4600_, v___y_4601_, v___y_4602_);
lean_dec(v___y_4602_);
lean_dec_ref(v___y_4601_);
lean_dec(v___y_4600_);
lean_dec_ref(v___y_4599_);
return v_res_4604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8(lean_object* v_00_u03b1_4605_, lean_object* v_x_4606_, lean_object* v___y_4607_, lean_object* v___y_4608_, lean_object* v___y_4609_, lean_object* v___y_4610_, lean_object* v___y_4611_){
_start:
{
lean_object* v___x_4613_; 
v___x_4613_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___redArg(v_x_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_, v___y_4611_);
return v___x_4613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8___boxed(lean_object* v_00_u03b1_4614_, lean_object* v_x_4615_, lean_object* v___y_4616_, lean_object* v___y_4617_, lean_object* v___y_4618_, lean_object* v___y_4619_, lean_object* v___y_4620_, lean_object* v___y_4621_){
_start:
{
lean_object* v_res_4622_; 
v_res_4622_ = l_Lean_Meta_withIncRecDepth___at___00__private_Lean_Meta_Transform_0__Lean_Meta_transformWithCache_visit___at___00Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1_spec__1_spec__8(v_00_u03b1_4614_, v_x_4615_, v___y_4616_, v___y_4617_, v___y_4618_, v___y_4619_, v___y_4620_);
lean_dec(v___y_4620_);
lean_dec_ref(v___y_4619_);
lean_dec(v___y_4618_);
lean_dec_ref(v___y_4617_);
lean_dec(v___y_4616_);
return v_res_4622_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(lean_object* v_a_4623_, lean_object* v_as_4624_, size_t v_i_4625_, size_t v_stop_4626_){
_start:
{
uint8_t v___x_4627_; 
v___x_4627_ = lean_usize_dec_eq(v_i_4625_, v_stop_4626_);
if (v___x_4627_ == 0)
{
lean_object* v___x_4628_; uint8_t v___x_4629_; 
v___x_4628_ = lean_array_uget_borrowed(v_as_4624_, v_i_4625_);
v___x_4629_ = l_Lean_instBEqFVarId_beq(v_a_4623_, v___x_4628_);
if (v___x_4629_ == 0)
{
size_t v___x_4630_; size_t v___x_4631_; 
v___x_4630_ = ((size_t)1ULL);
v___x_4631_ = lean_usize_add(v_i_4625_, v___x_4630_);
v_i_4625_ = v___x_4631_;
goto _start;
}
else
{
return v___x_4629_;
}
}
else
{
uint8_t v___x_4633_; 
v___x_4633_ = 0;
return v___x_4633_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0___boxed(lean_object* v_a_4634_, lean_object* v_as_4635_, lean_object* v_i_4636_, lean_object* v_stop_4637_){
_start:
{
size_t v_i_boxed_4638_; size_t v_stop_boxed_4639_; uint8_t v_res_4640_; lean_object* v_r_4641_; 
v_i_boxed_4638_ = lean_unbox_usize(v_i_4636_);
lean_dec(v_i_4636_);
v_stop_boxed_4639_ = lean_unbox_usize(v_stop_4637_);
lean_dec(v_stop_4637_);
v_res_4640_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(v_a_4634_, v_as_4635_, v_i_boxed_4638_, v_stop_boxed_4639_);
lean_dec_ref(v_as_4635_);
lean_dec(v_a_4634_);
v_r_4641_ = lean_box(v_res_4640_);
return v_r_4641_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(lean_object* v_as_4642_, lean_object* v_a_4643_){
_start:
{
lean_object* v___x_4644_; lean_object* v___x_4645_; uint8_t v___x_4646_; 
v___x_4644_ = lean_unsigned_to_nat(0u);
v___x_4645_ = lean_array_get_size(v_as_4642_);
v___x_4646_ = lean_nat_dec_lt(v___x_4644_, v___x_4645_);
if (v___x_4646_ == 0)
{
return v___x_4646_;
}
else
{
size_t v___x_4647_; size_t v___x_4648_; uint8_t v___x_4649_; 
v___x_4647_ = ((size_t)0ULL);
v___x_4648_ = lean_usize_of_nat(v___x_4645_);
v___x_4649_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0_spec__0(v_a_4643_, v_as_4642_, v___x_4647_, v___x_4648_);
return v___x_4649_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0___boxed(lean_object* v_as_4650_, lean_object* v_a_4651_){
_start:
{
uint8_t v_res_4652_; lean_object* v_r_4653_; 
v_res_4652_ = l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(v_as_4650_, v_a_4651_);
lean_dec(v_a_4651_);
lean_dec_ref(v_as_4650_);
v_r_4653_ = lean_box(v_res_4652_);
return v_r_4653_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___lam__1(lean_object* v_fvars_4654_, lean_object* v_e_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_){
_start:
{
lean_object* v___x_4664_; 
v___x_4664_ = l_Lean_Expr_getAppFn(v_e_4655_);
if (lean_obj_tag(v___x_4664_) == 1)
{
lean_object* v_fvarId_4665_; uint8_t v___x_4666_; 
v_fvarId_4665_ = lean_ctor_get(v___x_4664_, 0);
lean_inc(v_fvarId_4665_);
lean_dec_ref_known(v___x_4664_, 1);
v___x_4666_ = l_Array_contains___at___00Lean_Meta_zetaDeltaFVars_spec__0(v_fvars_4654_, v_fvarId_4665_);
if (v___x_4666_ == 0)
{
lean_dec(v_fvarId_4665_);
goto v___jp_4661_;
}
else
{
uint8_t v___x_4667_; lean_object* v___x_4668_; 
v___x_4667_ = 0;
v___x_4668_ = l_Lean_FVarId_getValue_x3f___redArg(v_fvarId_4665_, v___x_4667_, v___y_4656_, v___y_4658_, v___y_4659_);
if (lean_obj_tag(v___x_4668_) == 0)
{
lean_object* v_a_4669_; 
v_a_4669_ = lean_ctor_get(v___x_4668_, 0);
lean_inc(v_a_4669_);
lean_dec_ref_known(v___x_4668_, 1);
if (lean_obj_tag(v_a_4669_) == 1)
{
lean_object* v_val_4670_; lean_object* v___x_4672_; uint8_t v_isShared_4673_; uint8_t v_isSharedCheck_4693_; 
v_val_4670_ = lean_ctor_get(v_a_4669_, 0);
v_isSharedCheck_4693_ = !lean_is_exclusive(v_a_4669_);
if (v_isSharedCheck_4693_ == 0)
{
v___x_4672_ = v_a_4669_;
v_isShared_4673_ = v_isSharedCheck_4693_;
goto v_resetjp_4671_;
}
else
{
lean_inc(v_val_4670_);
lean_dec(v_a_4669_);
v___x_4672_ = lean_box(0);
v_isShared_4673_ = v_isSharedCheck_4693_;
goto v_resetjp_4671_;
}
v_resetjp_4671_:
{
lean_object* v___x_4674_; lean_object* v_a_4675_; lean_object* v___x_4677_; uint8_t v_isShared_4678_; uint8_t v_isSharedCheck_4692_; 
v___x_4674_ = l_Lean_instantiateMVars___at___00Lean_Meta_zetaReduce_spec__0___redArg(v_val_4670_, v___y_4657_);
v_a_4675_ = lean_ctor_get(v___x_4674_, 0);
v_isSharedCheck_4692_ = !lean_is_exclusive(v___x_4674_);
if (v_isSharedCheck_4692_ == 0)
{
v___x_4677_ = v___x_4674_;
v_isShared_4678_ = v_isSharedCheck_4692_;
goto v_resetjp_4676_;
}
else
{
lean_inc(v_a_4675_);
lean_dec(v___x_4674_);
v___x_4677_ = lean_box(0);
v_isShared_4678_ = v_isSharedCheck_4692_;
goto v_resetjp_4676_;
}
v_resetjp_4676_:
{
lean_object* v___y_4680_; uint8_t v___x_4688_; 
v___x_4688_ = l_Lean_Expr_isApp(v_e_4655_);
if (v___x_4688_ == 0)
{
lean_object* v___x_4689_; 
v___x_4689_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_4680_ = v___x_4689_;
goto v___jp_4679_;
}
else
{
lean_object* v___x_4690_; lean_object* v___x_4691_; 
v___x_4690_ = l_Lean_Expr_getAppNumArgs(v_e_4655_);
v___x_4691_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4690_, v_e_4655_);
lean_dec(v___x_4690_);
v___y_4680_ = v___x_4691_;
goto v___jp_4679_;
}
v___jp_4679_:
{
lean_object* v___x_4681_; lean_object* v___x_4683_; 
v___x_4681_ = l_Lean_Expr_beta(v_a_4675_, v___y_4680_);
if (v_isShared_4673_ == 0)
{
lean_ctor_set(v___x_4672_, 0, v___x_4681_);
v___x_4683_ = v___x_4672_;
goto v_reusejp_4682_;
}
else
{
lean_object* v_reuseFailAlloc_4687_; 
v_reuseFailAlloc_4687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4687_, 0, v___x_4681_);
v___x_4683_ = v_reuseFailAlloc_4687_;
goto v_reusejp_4682_;
}
v_reusejp_4682_:
{
lean_object* v___x_4685_; 
if (v_isShared_4678_ == 0)
{
lean_ctor_set(v___x_4677_, 0, v___x_4683_);
v___x_4685_ = v___x_4677_;
goto v_reusejp_4684_;
}
else
{
lean_object* v_reuseFailAlloc_4686_; 
v_reuseFailAlloc_4686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4686_, 0, v___x_4683_);
v___x_4685_ = v_reuseFailAlloc_4686_;
goto v_reusejp_4684_;
}
v_reusejp_4684_:
{
return v___x_4685_;
}
}
}
}
}
}
else
{
lean_dec(v_a_4669_);
goto v___jp_4661_;
}
}
else
{
lean_object* v_a_4694_; lean_object* v___x_4696_; uint8_t v_isShared_4697_; uint8_t v_isSharedCheck_4701_; 
v_a_4694_ = lean_ctor_get(v___x_4668_, 0);
v_isSharedCheck_4701_ = !lean_is_exclusive(v___x_4668_);
if (v_isSharedCheck_4701_ == 0)
{
v___x_4696_ = v___x_4668_;
v_isShared_4697_ = v_isSharedCheck_4701_;
goto v_resetjp_4695_;
}
else
{
lean_inc(v_a_4694_);
lean_dec(v___x_4668_);
v___x_4696_ = lean_box(0);
v_isShared_4697_ = v_isSharedCheck_4701_;
goto v_resetjp_4695_;
}
v_resetjp_4695_:
{
lean_object* v___x_4699_; 
if (v_isShared_4697_ == 0)
{
v___x_4699_ = v___x_4696_;
goto v_reusejp_4698_;
}
else
{
lean_object* v_reuseFailAlloc_4700_; 
v_reuseFailAlloc_4700_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4700_, 0, v_a_4694_);
v___x_4699_ = v_reuseFailAlloc_4700_;
goto v_reusejp_4698_;
}
v_reusejp_4698_:
{
return v___x_4699_;
}
}
}
}
}
else
{
lean_object* v___x_4702_; lean_object* v___x_4703_; 
lean_dec_ref(v___x_4664_);
v___x_4702_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_4703_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4703_, 0, v___x_4702_);
return v___x_4703_;
}
v___jp_4661_:
{
lean_object* v___x_4662_; lean_object* v___x_4663_; 
v___x_4662_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_4663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4663_, 0, v___x_4662_);
return v___x_4663_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___lam__1___boxed(lean_object* v_fvars_4704_, lean_object* v_e_4705_, lean_object* v___y_4706_, lean_object* v___y_4707_, lean_object* v___y_4708_, lean_object* v___y_4709_, lean_object* v___y_4710_){
_start:
{
lean_object* v_res_4711_; 
v_res_4711_ = l_Lean_Meta_zetaDeltaFVars___lam__1(v_fvars_4704_, v_e_4705_, v___y_4706_, v___y_4707_, v___y_4708_, v___y_4709_);
lean_dec(v___y_4709_);
lean_dec_ref(v___y_4708_);
lean_dec(v___y_4707_);
lean_dec_ref(v___y_4706_);
lean_dec_ref(v_e_4705_);
lean_dec_ref(v_fvars_4704_);
return v_res_4711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars(lean_object* v_e_4712_, lean_object* v_fvars_4713_, lean_object* v_a_4714_, lean_object* v_a_4715_, lean_object* v_a_4716_, lean_object* v_a_4717_){
_start:
{
lean_object* v___f_4719_; lean_object* v_pre_4720_; uint8_t v___x_4721_; lean_object* v___x_4722_; 
v___f_4719_ = ((lean_object*)(l_Lean_Meta_zetaReduce___closed__0));
v_pre_4720_ = lean_alloc_closure((void*)(l_Lean_Meta_zetaDeltaFVars___lam__1___boxed), 7, 1);
lean_closure_set(v_pre_4720_, 0, v_fvars_4713_);
v___x_4721_ = 0;
v___x_4722_ = l_Lean_Meta_transform___at___00Lean_Meta_zetaReduce_spec__1(v_e_4712_, v_pre_4720_, v___f_4719_, v___x_4721_, v___x_4721_, v_a_4714_, v_a_4715_, v_a_4716_, v_a_4717_);
return v___x_4722_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_zetaDeltaFVars___boxed(lean_object* v_e_4723_, lean_object* v_fvars_4724_, lean_object* v_a_4725_, lean_object* v_a_4726_, lean_object* v_a_4727_, lean_object* v_a_4728_, lean_object* v_a_4729_){
_start:
{
lean_object* v_res_4730_; 
v_res_4730_ = l_Lean_Meta_zetaDeltaFVars(v_e_4723_, v_fvars_4724_, v_a_4725_, v_a_4726_, v_a_4727_, v_a_4728_);
lean_dec(v_a_4728_);
lean_dec_ref(v_a_4727_);
lean_dec(v_a_4726_);
lean_dec_ref(v_a_4725_);
return v_res_4730_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_4731_; 
v___x_4731_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4731_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_4732_; lean_object* v___x_4733_; 
v___x_4732_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__0);
v___x_4733_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4733_, 0, v___x_4732_);
return v___x_4733_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_4734_; lean_object* v___x_4735_; 
v___x_4734_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__1);
v___x_4735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4735_, 0, v___x_4734_);
lean_ctor_set(v___x_4735_, 1, v___x_4734_);
return v___x_4735_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(lean_object* v_env_4736_, lean_object* v___y_4737_){
_start:
{
lean_object* v___x_4739_; lean_object* v_nextMacroScope_4740_; lean_object* v_ngen_4741_; lean_object* v_auxDeclNGen_4742_; lean_object* v_traceState_4743_; lean_object* v_recordedDeps_4744_; lean_object* v_messages_4745_; lean_object* v_infoState_4746_; lean_object* v_snapshotTasks_4747_; lean_object* v___x_4749_; uint8_t v_isShared_4750_; uint8_t v_isSharedCheck_4758_; 
v___x_4739_ = lean_st_ref_take(v___y_4737_);
v_nextMacroScope_4740_ = lean_ctor_get(v___x_4739_, 1);
v_ngen_4741_ = lean_ctor_get(v___x_4739_, 2);
v_auxDeclNGen_4742_ = lean_ctor_get(v___x_4739_, 3);
v_traceState_4743_ = lean_ctor_get(v___x_4739_, 4);
v_recordedDeps_4744_ = lean_ctor_get(v___x_4739_, 6);
v_messages_4745_ = lean_ctor_get(v___x_4739_, 7);
v_infoState_4746_ = lean_ctor_get(v___x_4739_, 8);
v_snapshotTasks_4747_ = lean_ctor_get(v___x_4739_, 9);
v_isSharedCheck_4758_ = !lean_is_exclusive(v___x_4739_);
if (v_isSharedCheck_4758_ == 0)
{
lean_object* v_unused_4759_; lean_object* v_unused_4760_; 
v_unused_4759_ = lean_ctor_get(v___x_4739_, 5);
lean_dec(v_unused_4759_);
v_unused_4760_ = lean_ctor_get(v___x_4739_, 0);
lean_dec(v_unused_4760_);
v___x_4749_ = v___x_4739_;
v_isShared_4750_ = v_isSharedCheck_4758_;
goto v_resetjp_4748_;
}
else
{
lean_inc(v_snapshotTasks_4747_);
lean_inc(v_infoState_4746_);
lean_inc(v_messages_4745_);
lean_inc(v_recordedDeps_4744_);
lean_inc(v_traceState_4743_);
lean_inc(v_auxDeclNGen_4742_);
lean_inc(v_ngen_4741_);
lean_inc(v_nextMacroScope_4740_);
lean_dec(v___x_4739_);
v___x_4749_ = lean_box(0);
v_isShared_4750_ = v_isSharedCheck_4758_;
goto v_resetjp_4748_;
}
v_resetjp_4748_:
{
lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___x_4754_; 
v___x_4751_ = lean_box(0);
v___x_4752_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2);
if (v_isShared_4750_ == 0)
{
lean_ctor_set(v___x_4749_, 5, v___x_4752_);
lean_ctor_set(v___x_4749_, 0, v_env_4736_);
v___x_4754_ = v___x_4749_;
goto v_reusejp_4753_;
}
else
{
lean_object* v_reuseFailAlloc_4757_; 
v_reuseFailAlloc_4757_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4757_, 0, v_env_4736_);
lean_ctor_set(v_reuseFailAlloc_4757_, 1, v_nextMacroScope_4740_);
lean_ctor_set(v_reuseFailAlloc_4757_, 2, v_ngen_4741_);
lean_ctor_set(v_reuseFailAlloc_4757_, 3, v_auxDeclNGen_4742_);
lean_ctor_set(v_reuseFailAlloc_4757_, 4, v_traceState_4743_);
lean_ctor_set(v_reuseFailAlloc_4757_, 5, v___x_4752_);
lean_ctor_set(v_reuseFailAlloc_4757_, 6, v_recordedDeps_4744_);
lean_ctor_set(v_reuseFailAlloc_4757_, 7, v_messages_4745_);
lean_ctor_set(v_reuseFailAlloc_4757_, 8, v_infoState_4746_);
lean_ctor_set(v_reuseFailAlloc_4757_, 9, v_snapshotTasks_4747_);
v___x_4754_ = v_reuseFailAlloc_4757_;
goto v_reusejp_4753_;
}
v_reusejp_4753_:
{
lean_object* v___x_4755_; lean_object* v___x_4756_; 
v___x_4755_ = lean_st_ref_put(v___y_4737_, v___x_4754_);
v___x_4756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4756_, 0, v___x_4751_);
return v___x_4756_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___boxed(lean_object* v_env_4761_, lean_object* v___y_4762_, lean_object* v___y_4763_){
_start:
{
lean_object* v_res_4764_; 
v_res_4764_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4761_, v___y_4762_);
lean_dec(v___y_4762_);
return v_res_4764_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0(lean_object* v_env_4765_, lean_object* v___y_4766_, lean_object* v___y_4767_){
_start:
{
lean_object* v___x_4769_; 
v___x_4769_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4765_, v___y_4767_);
return v___x_4769_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___boxed(lean_object* v_env_4770_, lean_object* v___y_4771_, lean_object* v___y_4772_, lean_object* v___y_4773_){
_start:
{
lean_object* v_res_4774_; 
v_res_4774_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0(v_env_4770_, v___y_4771_, v___y_4772_);
lean_dec(v___y_4772_);
lean_dec_ref(v___y_4771_);
return v_res_4774_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__1(lean_object* v_env_4775_, lean_object* v___x_4776_, uint8_t v___x_4777_, lean_object* v_e_4778_, lean_object* v___y_4779_, lean_object* v___y_4780_){
_start:
{
lean_object* v___x_4782_; 
v___x_4782_ = l_Lean_Expr_getAppFn(v_e_4778_);
if (lean_obj_tag(v___x_4782_) == 4)
{
lean_object* v_declName_4783_; lean_object* v_us_4784_; uint8_t v___x_4785_; uint8_t v___x_4786_; 
v_declName_4783_ = lean_ctor_get(v___x_4782_, 0);
lean_inc(v_declName_4783_);
v_us_4784_ = lean_ctor_get(v___x_4782_, 1);
lean_inc(v_us_4784_);
lean_dec_ref_known(v___x_4782_, 2);
v___x_4785_ = 1;
v___x_4786_ = l_Lean_Environment_contains(v_env_4775_, v_declName_4783_, v___x_4785_);
if (v___x_4786_ == 0)
{
lean_object* v___x_4787_; 
v___x_4787_ = l_Lean_Environment_find_x3f(v___x_4776_, v_declName_4783_, v___x_4777_);
lean_dec(v_declName_4783_);
if (lean_obj_tag(v___x_4787_) == 1)
{
lean_object* v_val_4788_; lean_object* v___x_4790_; uint8_t v_isShared_4791_; uint8_t v_isSharedCheck_4824_; 
v_val_4788_ = lean_ctor_get(v___x_4787_, 0);
v_isSharedCheck_4824_ = !lean_is_exclusive(v___x_4787_);
if (v_isSharedCheck_4824_ == 0)
{
v___x_4790_ = v___x_4787_;
v_isShared_4791_ = v_isSharedCheck_4824_;
goto v_resetjp_4789_;
}
else
{
lean_inc(v_val_4788_);
lean_dec(v___x_4787_);
v___x_4790_ = lean_box(0);
v_isShared_4791_ = v_isSharedCheck_4824_;
goto v_resetjp_4789_;
}
v_resetjp_4789_:
{
uint8_t v___x_4792_; 
v___x_4792_ = l_Lean_ConstantInfo_hasValue(v_val_4788_, v___x_4785_);
if (v___x_4792_ == 0)
{
lean_object* v___x_4793_; lean_object* v___x_4795_; 
lean_dec(v_val_4788_);
lean_dec(v_us_4784_);
v___x_4793_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
if (v_isShared_4791_ == 0)
{
lean_ctor_set_tag(v___x_4790_, 0);
lean_ctor_set(v___x_4790_, 0, v___x_4793_);
v___x_4795_ = v___x_4790_;
goto v_reusejp_4794_;
}
else
{
lean_object* v_reuseFailAlloc_4796_; 
v_reuseFailAlloc_4796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4796_, 0, v___x_4793_);
v___x_4795_ = v_reuseFailAlloc_4796_;
goto v_reusejp_4794_;
}
v_reusejp_4794_:
{
return v___x_4795_;
}
}
else
{
lean_object* v___x_4797_; 
v___x_4797_ = l_Lean_Core_instantiateValueLevelParams(v_val_4788_, v_us_4784_, v___x_4785_, v___y_4779_, v___y_4780_);
lean_dec(v_val_4788_);
if (lean_obj_tag(v___x_4797_) == 0)
{
lean_object* v_a_4798_; lean_object* v___x_4800_; uint8_t v_isShared_4801_; uint8_t v_isSharedCheck_4815_; 
v_a_4798_ = lean_ctor_get(v___x_4797_, 0);
v_isSharedCheck_4815_ = !lean_is_exclusive(v___x_4797_);
if (v_isSharedCheck_4815_ == 0)
{
v___x_4800_ = v___x_4797_;
v_isShared_4801_ = v_isSharedCheck_4815_;
goto v_resetjp_4799_;
}
else
{
lean_inc(v_a_4798_);
lean_dec(v___x_4797_);
v___x_4800_ = lean_box(0);
v_isShared_4801_ = v_isSharedCheck_4815_;
goto v_resetjp_4799_;
}
v_resetjp_4799_:
{
lean_object* v___y_4803_; uint8_t v___x_4811_; 
v___x_4811_ = l_Lean_Expr_isApp(v_e_4778_);
if (v___x_4811_ == 0)
{
lean_object* v___x_4812_; 
v___x_4812_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___y_4803_ = v___x_4812_;
goto v___jp_4802_;
}
else
{
lean_object* v___x_4813_; lean_object* v___x_4814_; 
v___x_4813_ = l_Lean_Expr_getAppNumArgs(v_e_4778_);
v___x_4814_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4813_, v_e_4778_);
lean_dec(v___x_4813_);
v___y_4803_ = v___x_4814_;
goto v___jp_4802_;
}
v___jp_4802_:
{
lean_object* v___x_4804_; lean_object* v___x_4806_; 
v___x_4804_ = l_Lean_Expr_beta(v_a_4798_, v___y_4803_);
if (v_isShared_4791_ == 0)
{
lean_ctor_set(v___x_4790_, 0, v___x_4804_);
v___x_4806_ = v___x_4790_;
goto v_reusejp_4805_;
}
else
{
lean_object* v_reuseFailAlloc_4810_; 
v_reuseFailAlloc_4810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4810_, 0, v___x_4804_);
v___x_4806_ = v_reuseFailAlloc_4810_;
goto v_reusejp_4805_;
}
v_reusejp_4805_:
{
lean_object* v___x_4808_; 
if (v_isShared_4801_ == 0)
{
lean_ctor_set(v___x_4800_, 0, v___x_4806_);
v___x_4808_ = v___x_4800_;
goto v_reusejp_4807_;
}
else
{
lean_object* v_reuseFailAlloc_4809_; 
v_reuseFailAlloc_4809_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4809_, 0, v___x_4806_);
v___x_4808_ = v_reuseFailAlloc_4809_;
goto v_reusejp_4807_;
}
v_reusejp_4807_:
{
return v___x_4808_;
}
}
}
}
}
else
{
lean_object* v_a_4816_; lean_object* v___x_4818_; uint8_t v_isShared_4819_; uint8_t v_isSharedCheck_4823_; 
lean_del_object(v___x_4790_);
v_a_4816_ = lean_ctor_get(v___x_4797_, 0);
v_isSharedCheck_4823_ = !lean_is_exclusive(v___x_4797_);
if (v_isSharedCheck_4823_ == 0)
{
v___x_4818_ = v___x_4797_;
v_isShared_4819_ = v_isSharedCheck_4823_;
goto v_resetjp_4817_;
}
else
{
lean_inc(v_a_4816_);
lean_dec(v___x_4797_);
v___x_4818_ = lean_box(0);
v_isShared_4819_ = v_isSharedCheck_4823_;
goto v_resetjp_4817_;
}
v_resetjp_4817_:
{
lean_object* v___x_4821_; 
if (v_isShared_4819_ == 0)
{
v___x_4821_ = v___x_4818_;
goto v_reusejp_4820_;
}
else
{
lean_object* v_reuseFailAlloc_4822_; 
v_reuseFailAlloc_4822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4822_, 0, v_a_4816_);
v___x_4821_ = v_reuseFailAlloc_4822_;
goto v_reusejp_4820_;
}
v_reusejp_4820_:
{
return v___x_4821_;
}
}
}
}
}
}
else
{
lean_object* v___x_4825_; lean_object* v___x_4826_; 
lean_dec(v___x_4787_);
lean_dec(v_us_4784_);
v___x_4825_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_4826_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4826_, 0, v___x_4825_);
return v___x_4826_;
}
}
else
{
lean_object* v___x_4827_; lean_object* v___x_4828_; 
lean_dec(v_us_4784_);
lean_dec(v_declName_4783_);
v___x_4827_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_4828_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4828_, 0, v___x_4827_);
return v___x_4828_;
}
}
else
{
lean_object* v___x_4829_; lean_object* v___x_4830_; 
lean_dec_ref(v___x_4782_);
v___x_4829_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_4830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4830_, 0, v___x_4829_);
return v___x_4830_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__1___boxed(lean_object* v_env_4831_, lean_object* v___x_4832_, lean_object* v___x_4833_, lean_object* v_e_4834_, lean_object* v___y_4835_, lean_object* v___y_4836_, lean_object* v___y_4837_){
_start:
{
uint8_t v___x_2104__boxed_4838_; lean_object* v_res_4839_; 
v___x_2104__boxed_4838_ = lean_unbox(v___x_4833_);
v_res_4839_ = l_Lean_Meta_unfoldDeclsFrom___lam__1(v_env_4831_, v___x_4832_, v___x_2104__boxed_4838_, v_e_4834_, v___y_4835_, v___y_4836_);
lean_dec(v___y_4836_);
lean_dec_ref(v___y_4835_);
lean_dec_ref(v_e_4834_);
lean_dec_ref(v___x_4832_);
lean_dec_ref(v_env_4831_);
return v_res_4839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__0(lean_object* v_biggerEnv_4840_, lean_object* v_e_4841_, lean_object* v___f_4842_, lean_object* v___y_4843_, lean_object* v___y_4844_){
_start:
{
lean_object* v___x_4846_; lean_object* v_env_4847_; uint8_t v___x_4848_; lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___f_4851_; lean_object* v___x_4852_; lean_object* v___x_4853_; 
v___x_4846_ = lean_st_ref_get(v___y_4844_);
v_env_4847_ = lean_ctor_get(v___x_4846_, 0);
lean_inc_ref(v_env_4847_);
lean_dec(v___x_4846_);
v___x_4848_ = 0;
v___x_4849_ = l_Lean_Environment_setExporting(v_biggerEnv_4840_, v___x_4848_);
v___x_4850_ = lean_box(v___x_4848_);
lean_inc_ref(v___x_4849_);
v___f_4851_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldDeclsFrom___lam__1___boxed), 7, 3);
lean_closure_set(v___f_4851_, 0, v_env_4847_);
lean_closure_set(v___f_4851_, 1, v___x_4849_);
lean_closure_set(v___f_4851_, 2, v___x_4850_);
v___x_4852_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v___x_4849_, v___y_4844_);
lean_dec_ref(v___x_4852_);
v___x_4853_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_4841_, v___f_4851_, v___f_4842_, v___y_4843_, v___y_4844_);
return v___x_4853_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___lam__0___boxed(lean_object* v_biggerEnv_4854_, lean_object* v_e_4855_, lean_object* v___f_4856_, lean_object* v___y_4857_, lean_object* v___y_4858_, lean_object* v___y_4859_){
_start:
{
lean_object* v_res_4860_; 
v_res_4860_ = l_Lean_Meta_unfoldDeclsFrom___lam__0(v_biggerEnv_4854_, v_e_4855_, v___f_4856_, v___y_4857_, v___y_4858_);
lean_dec(v___y_4858_);
lean_dec_ref(v___y_4857_);
return v_res_4860_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(lean_object* v_env_4861_, lean_object* v_x_4862_, lean_object* v___y_4863_, lean_object* v___y_4864_){
_start:
{
lean_object* v___x_4866_; lean_object* v_env_4867_; lean_object* v_a_4869_; lean_object* v___x_4879_; lean_object* v___x_4880_; 
v___x_4866_ = lean_st_ref_get(v___y_4864_);
v_env_4867_ = lean_ctor_get(v___x_4866_, 0);
lean_inc_ref(v_env_4867_);
lean_dec(v___x_4866_);
v___x_4879_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4861_, v___y_4864_);
lean_dec_ref(v___x_4879_);
lean_inc(v___y_4864_);
lean_inc_ref(v___y_4863_);
v___x_4880_ = lean_apply_3(v_x_4862_, v___y_4863_, v___y_4864_, lean_box(0));
if (lean_obj_tag(v___x_4880_) == 0)
{
lean_object* v_a_4881_; lean_object* v___x_4882_; lean_object* v___x_4884_; uint8_t v_isShared_4885_; uint8_t v_isSharedCheck_4889_; 
v_a_4881_ = lean_ctor_get(v___x_4880_, 0);
lean_inc(v_a_4881_);
lean_dec_ref_known(v___x_4880_, 1);
v___x_4882_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4867_, v___y_4864_);
v_isSharedCheck_4889_ = !lean_is_exclusive(v___x_4882_);
if (v_isSharedCheck_4889_ == 0)
{
lean_object* v_unused_4890_; 
v_unused_4890_ = lean_ctor_get(v___x_4882_, 0);
lean_dec(v_unused_4890_);
v___x_4884_ = v___x_4882_;
v_isShared_4885_ = v_isSharedCheck_4889_;
goto v_resetjp_4883_;
}
else
{
lean_dec(v___x_4882_);
v___x_4884_ = lean_box(0);
v_isShared_4885_ = v_isSharedCheck_4889_;
goto v_resetjp_4883_;
}
v_resetjp_4883_:
{
lean_object* v___x_4887_; 
if (v_isShared_4885_ == 0)
{
lean_ctor_set(v___x_4884_, 0, v_a_4881_);
v___x_4887_ = v___x_4884_;
goto v_reusejp_4886_;
}
else
{
lean_object* v_reuseFailAlloc_4888_; 
v_reuseFailAlloc_4888_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4888_, 0, v_a_4881_);
v___x_4887_ = v_reuseFailAlloc_4888_;
goto v_reusejp_4886_;
}
v_reusejp_4886_:
{
return v___x_4887_;
}
}
}
else
{
lean_object* v_a_4891_; 
v_a_4891_ = lean_ctor_get(v___x_4880_, 0);
lean_inc(v_a_4891_);
lean_dec_ref_known(v___x_4880_, 1);
v_a_4869_ = v_a_4891_;
goto v___jp_4868_;
}
v___jp_4868_:
{
lean_object* v___x_4870_; lean_object* v___x_4872_; uint8_t v_isShared_4873_; uint8_t v_isSharedCheck_4877_; 
v___x_4870_ = l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg(v_env_4867_, v___y_4864_);
v_isSharedCheck_4877_ = !lean_is_exclusive(v___x_4870_);
if (v_isSharedCheck_4877_ == 0)
{
lean_object* v_unused_4878_; 
v_unused_4878_ = lean_ctor_get(v___x_4870_, 0);
lean_dec(v_unused_4878_);
v___x_4872_ = v___x_4870_;
v_isShared_4873_ = v_isSharedCheck_4877_;
goto v_resetjp_4871_;
}
else
{
lean_dec(v___x_4870_);
v___x_4872_ = lean_box(0);
v_isShared_4873_ = v_isSharedCheck_4877_;
goto v_resetjp_4871_;
}
v_resetjp_4871_:
{
lean_object* v___x_4875_; 
if (v_isShared_4873_ == 0)
{
lean_ctor_set_tag(v___x_4872_, 1);
lean_ctor_set(v___x_4872_, 0, v_a_4869_);
v___x_4875_ = v___x_4872_;
goto v_reusejp_4874_;
}
else
{
lean_object* v_reuseFailAlloc_4876_; 
v_reuseFailAlloc_4876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4876_, 0, v_a_4869_);
v___x_4875_ = v_reuseFailAlloc_4876_;
goto v_reusejp_4874_;
}
v_reusejp_4874_:
{
return v___x_4875_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg___boxed(lean_object* v_env_4892_, lean_object* v_x_4893_, lean_object* v___y_4894_, lean_object* v___y_4895_, lean_object* v___y_4896_){
_start:
{
lean_object* v_res_4897_; 
v_res_4897_ = l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(v_env_4892_, v_x_4893_, v___y_4894_, v___y_4895_);
lean_dec(v___y_4895_);
lean_dec_ref(v___y_4894_);
return v_res_4897_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom(lean_object* v_biggerEnv_4898_, lean_object* v_e_4899_, lean_object* v_a_4900_, lean_object* v_a_4901_){
_start:
{
lean_object* v___f_4903_; lean_object* v___f_4904_; lean_object* v___x_4905_; lean_object* v_env_4906_; lean_object* v___x_4907_; lean_object* v___x_4908_; 
v___f_4903_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__1));
v___f_4904_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldDeclsFrom___lam__0___boxed), 6, 3);
lean_closure_set(v___f_4904_, 0, v_biggerEnv_4898_);
lean_closure_set(v___f_4904_, 1, v_e_4899_);
lean_closure_set(v___f_4904_, 2, v___f_4903_);
v___x_4905_ = lean_st_ref_get(v_a_4901_);
v_env_4906_ = lean_ctor_get(v___x_4905_, 0);
lean_inc_ref(v_env_4906_);
lean_dec(v___x_4905_);
v___x_4907_ = l_Lean_Environment_unlockAsync(v_env_4906_);
v___x_4908_ = l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(v___x_4907_, v___f_4904_, v_a_4900_, v_a_4901_);
return v___x_4908_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldDeclsFrom___boxed(lean_object* v_biggerEnv_4909_, lean_object* v_e_4910_, lean_object* v_a_4911_, lean_object* v_a_4912_, lean_object* v_a_4913_){
_start:
{
lean_object* v_res_4914_; 
v_res_4914_ = l_Lean_Meta_unfoldDeclsFrom(v_biggerEnv_4909_, v_e_4910_, v_a_4911_, v_a_4912_);
lean_dec(v_a_4912_);
lean_dec_ref(v_a_4911_);
return v_res_4914_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1(lean_object* v_00_u03b1_4915_, lean_object* v_env_4916_, lean_object* v_x_4917_, lean_object* v___y_4918_, lean_object* v___y_4919_){
_start:
{
lean_object* v___x_4921_; 
v___x_4921_ = l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___redArg(v_env_4916_, v_x_4917_, v___y_4918_, v___y_4919_);
return v___x_4921_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1___boxed(lean_object* v_00_u03b1_4922_, lean_object* v_env_4923_, lean_object* v_x_4924_, lean_object* v___y_4925_, lean_object* v___y_4926_, lean_object* v___y_4927_){
_start:
{
lean_object* v_res_4928_; 
v_res_4928_ = l_Lean_withEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__1(v_00_u03b1_4922_, v_env_4923_, v_x_4924_, v___y_4925_, v___y_4926_);
lean_dec(v___y_4926_);
lean_dec_ref(v___y_4925_);
return v_res_4928_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(lean_object* v_af_4929_, lean_object* v_axs_4930_, lean_object* v_as_4931_, size_t v_i_4932_, size_t v_stop_4933_){
_start:
{
uint8_t v___x_4938_; 
v___x_4938_ = lean_usize_dec_eq(v_i_4932_, v_stop_4933_);
if (v___x_4938_ == 0)
{
lean_object* v___x_4939_; lean_object* v_fst_4940_; lean_object* v_snd_4941_; lean_object* v___x_4942_; uint8_t v___x_4943_; 
v___x_4939_ = lean_array_uget_borrowed(v_as_4931_, v_i_4932_);
v_fst_4940_ = lean_ctor_get(v___x_4939_, 0);
v_snd_4941_ = lean_ctor_get(v___x_4939_, 1);
v___x_4942_ = l_Lean_Expr_constName_x21(v_af_4929_);
v___x_4943_ = lean_name_eq(v___x_4942_, v_fst_4940_);
lean_dec(v___x_4942_);
if (v___x_4943_ == 0)
{
goto v___jp_4934_;
}
else
{
lean_object* v___x_4944_; uint8_t v___x_4945_; 
v___x_4944_ = lean_array_get_size(v_axs_4930_);
v___x_4945_ = lean_nat_dec_le(v___x_4944_, v_snd_4941_);
if (v___x_4945_ == 0)
{
goto v___jp_4934_;
}
else
{
return v___x_4945_;
}
}
}
else
{
uint8_t v___x_4946_; 
v___x_4946_ = 0;
return v___x_4946_;
}
v___jp_4934_:
{
size_t v___x_4935_; size_t v___x_4936_; 
v___x_4935_ = ((size_t)1ULL);
v___x_4936_ = lean_usize_add(v_i_4932_, v___x_4935_);
v_i_4932_ = v___x_4936_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0___boxed(lean_object* v_af_4947_, lean_object* v_axs_4948_, lean_object* v_as_4949_, lean_object* v_i_4950_, lean_object* v_stop_4951_){
_start:
{
size_t v_i_boxed_4952_; size_t v_stop_boxed_4953_; uint8_t v_res_4954_; lean_object* v_r_4955_; 
v_i_boxed_4952_ = lean_unbox_usize(v_i_4950_);
lean_dec(v_i_4950_);
v_stop_boxed_4953_ = lean_unbox_usize(v_stop_4951_);
lean_dec(v_stop_4951_);
v_res_4954_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(v_af_4947_, v_axs_4948_, v_as_4949_, v_i_boxed_4952_, v_stop_boxed_4953_);
lean_dec_ref(v_as_4949_);
lean_dec_ref(v_axs_4948_);
lean_dec_ref(v_af_4947_);
v_r_4955_ = lean_box(v_res_4954_);
return v_r_4955_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(lean_object* v_fns_4956_, lean_object* v_a_4957_){
_start:
{
lean_object* v_af_4959_; lean_object* v_axs_4960_; lean_object* v___x_4968_; uint8_t v___x_4969_; 
v___x_4968_ = l_Lean_Expr_getAppFn(v_a_4957_);
v___x_4969_ = l_Lean_Expr_isApp(v_a_4957_);
if (v___x_4969_ == 0)
{
lean_object* v___x_4970_; 
v___x_4970_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v_af_4959_ = v___x_4968_;
v_axs_4960_ = v___x_4970_;
goto v___jp_4958_;
}
else
{
lean_object* v___x_4971_; lean_object* v___x_4972_; 
v___x_4971_ = l_Lean_Expr_getAppNumArgs(v_a_4957_);
v___x_4972_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4971_, v_a_4957_);
lean_dec(v___x_4971_);
v_af_4959_ = v___x_4968_;
v_axs_4960_ = v___x_4972_;
goto v___jp_4958_;
}
v___jp_4958_:
{
uint8_t v___x_4961_; 
v___x_4961_ = l_Lean_Expr_isConst(v_af_4959_);
if (v___x_4961_ == 0)
{
lean_dec_ref(v_axs_4960_);
lean_dec_ref(v_af_4959_);
return v___x_4961_;
}
else
{
lean_object* v___x_4962_; lean_object* v___x_4963_; uint8_t v___x_4964_; 
v___x_4962_ = lean_unsigned_to_nat(0u);
v___x_4963_ = lean_array_get_size(v_fns_4956_);
v___x_4964_ = lean_nat_dec_lt(v___x_4962_, v___x_4963_);
if (v___x_4964_ == 0)
{
lean_dec_ref(v_axs_4960_);
lean_dec_ref(v_af_4959_);
return v___x_4964_;
}
else
{
if (v___x_4964_ == 0)
{
lean_dec_ref(v_axs_4960_);
lean_dec_ref(v_af_4959_);
return v___x_4964_;
}
else
{
size_t v___x_4965_; size_t v___x_4966_; uint8_t v___x_4967_; 
v___x_4965_ = ((size_t)0ULL);
v___x_4966_ = lean_usize_of_nat(v___x_4963_);
v___x_4967_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg_spec__0(v_af_4959_, v_axs_4960_, v_fns_4956_, v___x_4965_, v___x_4966_);
lean_dec_ref(v_axs_4960_);
lean_dec_ref(v_af_4959_);
return v___x_4967_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg___boxed(lean_object* v_fns_4973_, lean_object* v_a_4974_){
_start:
{
uint8_t v_res_4975_; lean_object* v_r_4976_; 
v_res_4975_ = l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(v_fns_4973_, v_a_4974_);
lean_dec_ref(v_a_4974_);
lean_dec_ref(v_fns_4973_);
v_r_4976_ = lean_box(v_res_4975_);
return v_r_4976_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(lean_object* v_fns_4977_, lean_object* v_as_4978_, size_t v_i_4979_, size_t v_stop_4980_){
_start:
{
uint8_t v___x_4981_; 
v___x_4981_ = lean_usize_dec_eq(v_i_4979_, v_stop_4980_);
if (v___x_4981_ == 0)
{
lean_object* v___x_4982_; uint8_t v___x_4983_; 
v___x_4982_ = lean_array_uget_borrowed(v_as_4978_, v_i_4979_);
v___x_4983_ = l___private_Lean_Meta_Transform_0__Lean_Meta_unfoldIfArgIsAppOf_isInterestingArg(v_fns_4977_, v___x_4982_);
if (v___x_4983_ == 0)
{
size_t v___x_4984_; size_t v___x_4985_; 
v___x_4984_ = ((size_t)1ULL);
v___x_4985_ = lean_usize_add(v_i_4979_, v___x_4984_);
v_i_4979_ = v___x_4985_;
goto _start;
}
else
{
return v___x_4983_;
}
}
else
{
uint8_t v___x_4987_; 
v___x_4987_ = 0;
return v___x_4987_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0___boxed(lean_object* v_fns_4988_, lean_object* v_as_4989_, lean_object* v_i_4990_, lean_object* v_stop_4991_){
_start:
{
size_t v_i_boxed_4992_; size_t v_stop_boxed_4993_; uint8_t v_res_4994_; lean_object* v_r_4995_; 
v_i_boxed_4992_ = lean_unbox_usize(v_i_4990_);
lean_dec(v_i_4990_);
v_stop_boxed_4993_ = lean_unbox_usize(v_stop_4991_);
lean_dec(v_stop_4991_);
v_res_4994_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(v_fns_4988_, v_as_4989_, v_i_boxed_4992_, v_stop_boxed_4993_);
lean_dec_ref(v_as_4989_);
lean_dec_ref(v_fns_4988_);
v_r_4995_ = lean_box(v_res_4994_);
return v_r_4995_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(lean_object* v_fns_4996_, lean_object* v___x_4997_, lean_object* v_x_4998_, lean_object* v_x_4999_, lean_object* v___y_5000_, lean_object* v___y_5001_){
_start:
{
if (lean_obj_tag(v_x_4998_) == 5)
{
lean_object* v_fn_5006_; lean_object* v_arg_5007_; lean_object* v___x_5008_; 
v_fn_5006_ = lean_ctor_get(v_x_4998_, 0);
v_arg_5007_ = lean_ctor_get(v_x_4998_, 1);
lean_inc_ref(v_arg_5007_);
v___x_5008_ = lean_array_push(v_x_4999_, v_arg_5007_);
v_x_4998_ = v_fn_5006_;
v_x_4999_ = v___x_5008_;
goto _start;
}
else
{
uint8_t v___x_5010_; 
v___x_5010_ = l_Lean_Expr_isConst(v_x_4998_);
if (v___x_5010_ == 0)
{
lean_dec_ref(v_x_4999_);
goto v___jp_5003_;
}
else
{
lean_object* v___x_5011_; lean_object* v___x_5012_; uint8_t v___x_5013_; 
v___x_5011_ = lean_unsigned_to_nat(0u);
v___x_5012_ = lean_array_get_size(v_x_4999_);
v___x_5013_ = lean_nat_dec_lt(v___x_5011_, v___x_5012_);
if (v___x_5013_ == 0)
{
lean_dec_ref(v_x_4999_);
goto v___jp_5003_;
}
else
{
if (v___x_5013_ == 0)
{
lean_dec_ref(v_x_4999_);
goto v___jp_5003_;
}
else
{
size_t v___x_5014_; size_t v___x_5015_; uint8_t v___x_5016_; 
v___x_5014_ = ((size_t)0ULL);
v___x_5015_ = lean_usize_of_nat(v___x_5012_);
v___x_5016_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(v_fns_4996_, v_x_4999_, v___x_5014_, v___x_5015_);
if (v___x_5016_ == 0)
{
lean_dec_ref(v_x_4999_);
goto v___jp_5003_;
}
else
{
lean_object* v___x_5017_; uint8_t v___x_5018_; lean_object* v___x_5019_; 
v___x_5017_ = l_Lean_Expr_constName_x21(v_x_4998_);
v___x_5018_ = 0;
v___x_5019_ = l_Lean_Environment_find_x3f(v___x_4997_, v___x_5017_, v___x_5018_);
lean_dec(v___x_5017_);
if (lean_obj_tag(v___x_5019_) == 1)
{
lean_object* v_val_5020_; 
v_val_5020_ = lean_ctor_get(v___x_5019_, 0);
lean_inc(v_val_5020_);
lean_dec_ref_known(v___x_5019_, 1);
if (lean_obj_tag(v_val_5020_) == 2)
{
lean_object* v___x_5021_; lean_object* v___x_5022_; lean_object* v___x_5024_; uint8_t v_isShared_5025_; uint8_t v_isSharedCheck_5046_; 
v___x_5021_ = l_Lean_Expr_constLevels_x21(v_x_4998_);
v___x_5022_ = l_Lean_Core_instantiateValueLevelParams(v_val_5020_, v___x_5021_, v___x_5013_, v___y_5000_, v___y_5001_);
v_isSharedCheck_5046_ = !lean_is_exclusive(v_val_5020_);
if (v_isSharedCheck_5046_ == 0)
{
lean_object* v_unused_5047_; 
v_unused_5047_ = lean_ctor_get(v_val_5020_, 0);
lean_dec(v_unused_5047_);
v___x_5024_ = v_val_5020_;
v_isShared_5025_ = v_isSharedCheck_5046_;
goto v_resetjp_5023_;
}
else
{
lean_dec(v_val_5020_);
v___x_5024_ = lean_box(0);
v_isShared_5025_ = v_isSharedCheck_5046_;
goto v_resetjp_5023_;
}
v_resetjp_5023_:
{
if (lean_obj_tag(v___x_5022_) == 0)
{
lean_object* v_a_5026_; lean_object* v___x_5028_; uint8_t v_isShared_5029_; uint8_t v_isSharedCheck_5037_; 
v_a_5026_ = lean_ctor_get(v___x_5022_, 0);
v_isSharedCheck_5037_ = !lean_is_exclusive(v___x_5022_);
if (v_isSharedCheck_5037_ == 0)
{
v___x_5028_ = v___x_5022_;
v_isShared_5029_ = v_isSharedCheck_5037_;
goto v_resetjp_5027_;
}
else
{
lean_inc(v_a_5026_);
lean_dec(v___x_5022_);
v___x_5028_ = lean_box(0);
v_isShared_5029_ = v_isSharedCheck_5037_;
goto v_resetjp_5027_;
}
v_resetjp_5027_:
{
lean_object* v___x_5030_; lean_object* v___x_5032_; 
v___x_5030_ = l_Lean_Expr_betaRev(v_a_5026_, v_x_4999_, v___x_5018_, v___x_5018_);
lean_dec_ref(v_x_4999_);
if (v_isShared_5025_ == 0)
{
lean_ctor_set_tag(v___x_5024_, 1);
lean_ctor_set(v___x_5024_, 0, v___x_5030_);
v___x_5032_ = v___x_5024_;
goto v_reusejp_5031_;
}
else
{
lean_object* v_reuseFailAlloc_5036_; 
v_reuseFailAlloc_5036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5036_, 0, v___x_5030_);
v___x_5032_ = v_reuseFailAlloc_5036_;
goto v_reusejp_5031_;
}
v_reusejp_5031_:
{
lean_object* v___x_5034_; 
if (v_isShared_5029_ == 0)
{
lean_ctor_set(v___x_5028_, 0, v___x_5032_);
v___x_5034_ = v___x_5028_;
goto v_reusejp_5033_;
}
else
{
lean_object* v_reuseFailAlloc_5035_; 
v_reuseFailAlloc_5035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5035_, 0, v___x_5032_);
v___x_5034_ = v_reuseFailAlloc_5035_;
goto v_reusejp_5033_;
}
v_reusejp_5033_:
{
return v___x_5034_;
}
}
}
}
else
{
lean_object* v_a_5038_; lean_object* v___x_5040_; uint8_t v_isShared_5041_; uint8_t v_isSharedCheck_5045_; 
lean_del_object(v___x_5024_);
lean_dec_ref(v_x_4999_);
v_a_5038_ = lean_ctor_get(v___x_5022_, 0);
v_isSharedCheck_5045_ = !lean_is_exclusive(v___x_5022_);
if (v_isSharedCheck_5045_ == 0)
{
v___x_5040_ = v___x_5022_;
v_isShared_5041_ = v_isSharedCheck_5045_;
goto v_resetjp_5039_;
}
else
{
lean_inc(v_a_5038_);
lean_dec(v___x_5022_);
v___x_5040_ = lean_box(0);
v_isShared_5041_ = v_isSharedCheck_5045_;
goto v_resetjp_5039_;
}
v_resetjp_5039_:
{
lean_object* v___x_5043_; 
if (v_isShared_5041_ == 0)
{
v___x_5043_ = v___x_5040_;
goto v_reusejp_5042_;
}
else
{
lean_object* v_reuseFailAlloc_5044_; 
v_reuseFailAlloc_5044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5044_, 0, v_a_5038_);
v___x_5043_ = v_reuseFailAlloc_5044_;
goto v_reusejp_5042_;
}
v_reusejp_5042_:
{
return v___x_5043_;
}
}
}
}
}
else
{
lean_dec(v_val_5020_);
lean_dec_ref(v_x_4999_);
goto v___jp_5003_;
}
}
else
{
lean_dec(v___x_5019_);
lean_dec_ref(v_x_4999_);
goto v___jp_5003_;
}
}
}
}
}
}
v___jp_5003_:
{
lean_object* v___x_5004_; lean_object* v___x_5005_; 
v___x_5004_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_5005_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5005_, 0, v___x_5004_);
return v___x_5005_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1___boxed(lean_object* v_fns_5048_, lean_object* v___x_5049_, lean_object* v_x_5050_, lean_object* v_x_5051_, lean_object* v___y_5052_, lean_object* v___y_5053_, lean_object* v___y_5054_){
_start:
{
lean_object* v_res_5055_; 
v_res_5055_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(v_fns_5048_, v___x_5049_, v_x_5050_, v_x_5051_, v___y_5052_, v___y_5053_);
lean_dec(v___y_5053_);
lean_dec_ref(v___y_5052_);
lean_dec_ref(v_x_5050_);
lean_dec_ref(v___x_5049_);
lean_dec_ref(v_fns_5048_);
return v_res_5055_;
}
}
static lean_object* _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0(void){
_start:
{
lean_object* v___x_5056_; lean_object* v___x_5057_; 
v___x_5056_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_5057_ = lean_array_get_size(v___x_5056_);
return v___x_5057_;
}
}
static uint8_t _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1(void){
_start:
{
lean_object* v___x_5058_; lean_object* v___x_5059_; uint8_t v___x_5060_; 
v___x_5058_ = lean_obj_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0);
v___x_5059_ = lean_unsigned_to_nat(0u);
v___x_5060_ = lean_nat_dec_lt(v___x_5059_, v___x_5058_);
return v___x_5060_;
}
}
static size_t _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2(void){
_start:
{
lean_object* v___x_5061_; size_t v___x_5062_; 
v___x_5061_ = lean_obj_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__0);
v___x_5062_ = lean_usize_of_nat(v___x_5061_);
return v___x_5062_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__1(lean_object* v_fns_5063_, lean_object* v_env_5064_, lean_object* v_e_5065_, lean_object* v___y_5066_, lean_object* v___y_5067_){
_start:
{
uint8_t v___x_5072_; 
v___x_5072_ = l_Lean_Expr_isApp(v_e_5065_);
if (v___x_5072_ == 0)
{
uint8_t v___x_5073_; 
v___x_5073_ = l_Lean_Expr_isConst(v_e_5065_);
if (v___x_5073_ == 0)
{
goto v___jp_5069_;
}
else
{
lean_object* v___x_5074_; uint8_t v___x_5075_; 
v___x_5074_ = ((lean_object*)(l___private_Lean_Meta_Transform_0__Lean_Core_transform_visit___redArg___lam__17___closed__0));
v___x_5075_ = lean_uint8_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__1);
if (v___x_5075_ == 0)
{
goto v___jp_5069_;
}
else
{
if (v___x_5075_ == 0)
{
goto v___jp_5069_;
}
else
{
size_t v___x_5076_; size_t v___x_5077_; uint8_t v___x_5078_; 
v___x_5076_ = ((size_t)0ULL);
v___x_5077_ = lean_usize_once(&l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2, &l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2_once, _init_l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___closed__2);
v___x_5078_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__0(v_fns_5063_, v___x_5074_, v___x_5076_, v___x_5077_);
if (v___x_5078_ == 0)
{
goto v___jp_5069_;
}
else
{
lean_object* v___x_5079_; lean_object* v___x_5080_; 
v___x_5079_ = l_Lean_Expr_constName_x21(v_e_5065_);
v___x_5080_ = l_Lean_Environment_find_x3f(v_env_5064_, v___x_5079_, v___x_5072_);
lean_dec(v___x_5079_);
if (lean_obj_tag(v___x_5080_) == 1)
{
lean_object* v_val_5081_; 
v_val_5081_ = lean_ctor_get(v___x_5080_, 0);
lean_inc(v_val_5081_);
lean_dec_ref_known(v___x_5080_, 1);
if (lean_obj_tag(v_val_5081_) == 2)
{
lean_object* v___x_5082_; lean_object* v___x_5083_; lean_object* v___x_5085_; uint8_t v_isShared_5086_; uint8_t v_isSharedCheck_5107_; 
v___x_5082_ = l_Lean_Expr_constLevels_x21(v_e_5065_);
v___x_5083_ = l_Lean_Core_instantiateValueLevelParams(v_val_5081_, v___x_5082_, v___x_5075_, v___y_5066_, v___y_5067_);
v_isSharedCheck_5107_ = !lean_is_exclusive(v_val_5081_);
if (v_isSharedCheck_5107_ == 0)
{
lean_object* v_unused_5108_; 
v_unused_5108_ = lean_ctor_get(v_val_5081_, 0);
lean_dec(v_unused_5108_);
v___x_5085_ = v_val_5081_;
v_isShared_5086_ = v_isSharedCheck_5107_;
goto v_resetjp_5084_;
}
else
{
lean_dec(v_val_5081_);
v___x_5085_ = lean_box(0);
v_isShared_5086_ = v_isSharedCheck_5107_;
goto v_resetjp_5084_;
}
v_resetjp_5084_:
{
if (lean_obj_tag(v___x_5083_) == 0)
{
lean_object* v_a_5087_; lean_object* v___x_5089_; uint8_t v_isShared_5090_; uint8_t v_isSharedCheck_5098_; 
v_a_5087_ = lean_ctor_get(v___x_5083_, 0);
v_isSharedCheck_5098_ = !lean_is_exclusive(v___x_5083_);
if (v_isSharedCheck_5098_ == 0)
{
v___x_5089_ = v___x_5083_;
v_isShared_5090_ = v_isSharedCheck_5098_;
goto v_resetjp_5088_;
}
else
{
lean_inc(v_a_5087_);
lean_dec(v___x_5083_);
v___x_5089_ = lean_box(0);
v_isShared_5090_ = v_isSharedCheck_5098_;
goto v_resetjp_5088_;
}
v_resetjp_5088_:
{
lean_object* v___x_5091_; lean_object* v___x_5093_; 
v___x_5091_ = l_Lean_Expr_betaRev(v_a_5087_, v___x_5074_, v___x_5072_, v___x_5072_);
if (v_isShared_5086_ == 0)
{
lean_ctor_set_tag(v___x_5085_, 1);
lean_ctor_set(v___x_5085_, 0, v___x_5091_);
v___x_5093_ = v___x_5085_;
goto v_reusejp_5092_;
}
else
{
lean_object* v_reuseFailAlloc_5097_; 
v_reuseFailAlloc_5097_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5097_, 0, v___x_5091_);
v___x_5093_ = v_reuseFailAlloc_5097_;
goto v_reusejp_5092_;
}
v_reusejp_5092_:
{
lean_object* v___x_5095_; 
if (v_isShared_5090_ == 0)
{
lean_ctor_set(v___x_5089_, 0, v___x_5093_);
v___x_5095_ = v___x_5089_;
goto v_reusejp_5094_;
}
else
{
lean_object* v_reuseFailAlloc_5096_; 
v_reuseFailAlloc_5096_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5096_, 0, v___x_5093_);
v___x_5095_ = v_reuseFailAlloc_5096_;
goto v_reusejp_5094_;
}
v_reusejp_5094_:
{
return v___x_5095_;
}
}
}
}
else
{
lean_object* v_a_5099_; lean_object* v___x_5101_; uint8_t v_isShared_5102_; uint8_t v_isSharedCheck_5106_; 
lean_del_object(v___x_5085_);
v_a_5099_ = lean_ctor_get(v___x_5083_, 0);
v_isSharedCheck_5106_ = !lean_is_exclusive(v___x_5083_);
if (v_isSharedCheck_5106_ == 0)
{
v___x_5101_ = v___x_5083_;
v_isShared_5102_ = v_isSharedCheck_5106_;
goto v_resetjp_5100_;
}
else
{
lean_inc(v_a_5099_);
lean_dec(v___x_5083_);
v___x_5101_ = lean_box(0);
v_isShared_5102_ = v_isSharedCheck_5106_;
goto v_resetjp_5100_;
}
v_resetjp_5100_:
{
lean_object* v___x_5104_; 
if (v_isShared_5102_ == 0)
{
v___x_5104_ = v___x_5101_;
goto v_reusejp_5103_;
}
else
{
lean_object* v_reuseFailAlloc_5105_; 
v_reuseFailAlloc_5105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5105_, 0, v_a_5099_);
v___x_5104_ = v_reuseFailAlloc_5105_;
goto v_reusejp_5103_;
}
v_reusejp_5103_:
{
return v___x_5104_;
}
}
}
}
}
else
{
lean_dec(v_val_5081_);
goto v___jp_5069_;
}
}
else
{
lean_dec(v___x_5080_);
goto v___jp_5069_;
}
}
}
}
}
}
else
{
lean_object* v___x_5109_; lean_object* v___x_5110_; lean_object* v___x_5111_; 
v___x_5109_ = l_Lean_Expr_getAppNumArgs(v_e_5065_);
v___x_5110_ = lean_mk_empty_array_with_capacity(v___x_5109_);
lean_dec(v___x_5109_);
v___x_5111_ = l___private_Lean_Expr_0__Lean_Expr_withAppRevAux___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__1(v_fns_5063_, v_env_5064_, v_e_5065_, v___x_5110_, v___y_5066_, v___y_5067_);
return v___x_5111_;
}
v___jp_5069_:
{
lean_object* v___x_5070_; lean_object* v___x_5071_; 
v___x_5070_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_5071_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5071_, 0, v___x_5070_);
return v___x_5071_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___boxed(lean_object* v_fns_5112_, lean_object* v_env_5113_, lean_object* v_e_5114_, lean_object* v___y_5115_, lean_object* v___y_5116_, lean_object* v___y_5117_){
_start:
{
lean_object* v_res_5118_; 
v_res_5118_ = l_Lean_Meta_unfoldIfArgIsAppOf___lam__1(v_fns_5112_, v_env_5113_, v_e_5114_, v___y_5115_, v___y_5116_);
lean_dec(v___y_5116_);
lean_dec_ref(v___y_5115_);
lean_dec_ref(v_e_5114_);
lean_dec_ref(v_env_5113_);
lean_dec_ref(v_fns_5112_);
return v_res_5118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__0(lean_object* v_fns_5119_, lean_object* v_e_5120_, lean_object* v___f_5121_, lean_object* v___y_5122_, lean_object* v___y_5123_){
_start:
{
lean_object* v___x_5125_; lean_object* v_env_5126_; lean_object* v___f_5127_; lean_object* v___x_5128_; 
v___x_5125_ = lean_st_ref_get(v___y_5123_);
v_env_5126_ = lean_ctor_get(v___x_5125_, 0);
lean_inc_ref(v_env_5126_);
lean_dec(v___x_5125_);
v___f_5127_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldIfArgIsAppOf___lam__1___boxed), 6, 2);
lean_closure_set(v___f_5127_, 0, v_fns_5119_);
lean_closure_set(v___f_5127_, 1, v_env_5126_);
v___x_5128_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_5120_, v___f_5127_, v___f_5121_, v___y_5122_, v___y_5123_);
return v___x_5128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___lam__0___boxed(lean_object* v_fns_5129_, lean_object* v_e_5130_, lean_object* v___f_5131_, lean_object* v___y_5132_, lean_object* v___y_5133_, lean_object* v___y_5134_){
_start:
{
lean_object* v_res_5135_; 
v_res_5135_ = l_Lean_Meta_unfoldIfArgIsAppOf___lam__0(v_fns_5129_, v_e_5130_, v___f_5131_, v___y_5132_, v___y_5133_);
lean_dec(v___y_5133_);
lean_dec_ref(v___y_5132_);
return v_res_5135_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(lean_object* v___y_5136_, uint8_t v_isExporting_5137_, lean_object* v___x_5138_, lean_object* v_a_x3f_5139_){
_start:
{
lean_object* v___x_5141_; lean_object* v_env_5142_; lean_object* v_nextMacroScope_5143_; lean_object* v_ngen_5144_; lean_object* v_auxDeclNGen_5145_; lean_object* v_traceState_5146_; lean_object* v_recordedDeps_5147_; lean_object* v_messages_5148_; lean_object* v_infoState_5149_; lean_object* v_snapshotTasks_5150_; lean_object* v___x_5152_; uint8_t v_isShared_5153_; uint8_t v_isSharedCheck_5161_; 
v___x_5141_ = lean_st_ref_take(v___y_5136_);
v_env_5142_ = lean_ctor_get(v___x_5141_, 0);
v_nextMacroScope_5143_ = lean_ctor_get(v___x_5141_, 1);
v_ngen_5144_ = lean_ctor_get(v___x_5141_, 2);
v_auxDeclNGen_5145_ = lean_ctor_get(v___x_5141_, 3);
v_traceState_5146_ = lean_ctor_get(v___x_5141_, 4);
v_recordedDeps_5147_ = lean_ctor_get(v___x_5141_, 6);
v_messages_5148_ = lean_ctor_get(v___x_5141_, 7);
v_infoState_5149_ = lean_ctor_get(v___x_5141_, 8);
v_snapshotTasks_5150_ = lean_ctor_get(v___x_5141_, 9);
v_isSharedCheck_5161_ = !lean_is_exclusive(v___x_5141_);
if (v_isSharedCheck_5161_ == 0)
{
lean_object* v_unused_5162_; 
v_unused_5162_ = lean_ctor_get(v___x_5141_, 5);
lean_dec(v_unused_5162_);
v___x_5152_ = v___x_5141_;
v_isShared_5153_ = v_isSharedCheck_5161_;
goto v_resetjp_5151_;
}
else
{
lean_inc(v_snapshotTasks_5150_);
lean_inc(v_infoState_5149_);
lean_inc(v_messages_5148_);
lean_inc(v_recordedDeps_5147_);
lean_inc(v_traceState_5146_);
lean_inc(v_auxDeclNGen_5145_);
lean_inc(v_ngen_5144_);
lean_inc(v_nextMacroScope_5143_);
lean_inc(v_env_5142_);
lean_dec(v___x_5141_);
v___x_5152_ = lean_box(0);
v_isShared_5153_ = v_isSharedCheck_5161_;
goto v_resetjp_5151_;
}
v_resetjp_5151_:
{
lean_object* v___x_5154_; lean_object* v___x_5155_; lean_object* v___x_5157_; 
v___x_5154_ = lean_box(0);
v___x_5155_ = l_Lean_Environment_setExporting(v_env_5142_, v_isExporting_5137_);
if (v_isShared_5153_ == 0)
{
lean_ctor_set(v___x_5152_, 5, v___x_5138_);
lean_ctor_set(v___x_5152_, 0, v___x_5155_);
v___x_5157_ = v___x_5152_;
goto v_reusejp_5156_;
}
else
{
lean_object* v_reuseFailAlloc_5160_; 
v_reuseFailAlloc_5160_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5160_, 0, v___x_5155_);
lean_ctor_set(v_reuseFailAlloc_5160_, 1, v_nextMacroScope_5143_);
lean_ctor_set(v_reuseFailAlloc_5160_, 2, v_ngen_5144_);
lean_ctor_set(v_reuseFailAlloc_5160_, 3, v_auxDeclNGen_5145_);
lean_ctor_set(v_reuseFailAlloc_5160_, 4, v_traceState_5146_);
lean_ctor_set(v_reuseFailAlloc_5160_, 5, v___x_5138_);
lean_ctor_set(v_reuseFailAlloc_5160_, 6, v_recordedDeps_5147_);
lean_ctor_set(v_reuseFailAlloc_5160_, 7, v_messages_5148_);
lean_ctor_set(v_reuseFailAlloc_5160_, 8, v_infoState_5149_);
lean_ctor_set(v_reuseFailAlloc_5160_, 9, v_snapshotTasks_5150_);
v___x_5157_ = v_reuseFailAlloc_5160_;
goto v_reusejp_5156_;
}
v_reusejp_5156_:
{
lean_object* v___x_5158_; lean_object* v___x_5159_; 
v___x_5158_ = lean_st_ref_put(v___y_5136_, v___x_5157_);
v___x_5159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5159_, 0, v___x_5154_);
return v___x_5159_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v___y_5163_, lean_object* v_isExporting_5164_, lean_object* v___x_5165_, lean_object* v_a_x3f_5166_, lean_object* v___y_5167_){
_start:
{
uint8_t v_isExporting_boxed_5168_; lean_object* v_res_5169_; 
v_isExporting_boxed_5168_ = lean_unbox(v_isExporting_5164_);
v_res_5169_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(v___y_5163_, v_isExporting_boxed_5168_, v___x_5165_, v_a_x3f_5166_);
lean_dec(v_a_x3f_5166_);
lean_dec(v___y_5163_);
return v_res_5169_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(lean_object* v_x_5170_, uint8_t v_isExporting_5171_, lean_object* v___y_5172_, lean_object* v___y_5173_){
_start:
{
lean_object* v___x_5175_; lean_object* v_env_5176_; lean_object* v___x_5177_; uint8_t v_isModule_5178_; 
v___x_5175_ = lean_st_ref_get(v___y_5173_);
v_env_5176_ = lean_ctor_get(v___x_5175_, 0);
lean_inc_ref(v_env_5176_);
lean_dec(v___x_5175_);
v___x_5177_ = l_Lean_Environment_header(v_env_5176_);
v_isModule_5178_ = lean_ctor_get_uint8(v___x_5177_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_5177_);
if (v_isModule_5178_ == 0)
{
lean_object* v___x_5179_; 
lean_dec_ref(v_env_5176_);
lean_inc(v___y_5173_);
lean_inc_ref(v___y_5172_);
v___x_5179_ = lean_apply_3(v_x_5170_, v___y_5172_, v___y_5173_, lean_box(0));
return v___x_5179_;
}
else
{
uint8_t v_isExporting_5180_; 
v_isExporting_5180_ = lean_ctor_get_uint8(v_env_5176_, sizeof(void*)*13);
lean_dec_ref(v_env_5176_);
if (v_isExporting_5171_ == 0)
{
if (v_isExporting_5180_ == 0)
{
lean_object* v___x_5232_; 
lean_inc(v___y_5173_);
lean_inc_ref(v___y_5172_);
v___x_5232_ = lean_apply_3(v_x_5170_, v___y_5172_, v___y_5173_, lean_box(0));
return v___x_5232_;
}
else
{
goto v___jp_5181_;
}
}
else
{
if (v_isExporting_5180_ == 0)
{
goto v___jp_5181_;
}
else
{
lean_object* v___x_5233_; 
lean_inc(v___y_5173_);
lean_inc_ref(v___y_5172_);
v___x_5233_ = lean_apply_3(v_x_5170_, v___y_5172_, v___y_5173_, lean_box(0));
return v___x_5233_;
}
}
v___jp_5181_:
{
lean_object* v___x_5182_; lean_object* v_env_5183_; lean_object* v_nextMacroScope_5184_; lean_object* v_ngen_5185_; lean_object* v_auxDeclNGen_5186_; lean_object* v_traceState_5187_; lean_object* v_recordedDeps_5188_; lean_object* v_messages_5189_; lean_object* v_infoState_5190_; lean_object* v_snapshotTasks_5191_; lean_object* v___x_5193_; uint8_t v_isShared_5194_; uint8_t v_isSharedCheck_5230_; 
v___x_5182_ = lean_st_ref_take(v___y_5173_);
v_env_5183_ = lean_ctor_get(v___x_5182_, 0);
v_nextMacroScope_5184_ = lean_ctor_get(v___x_5182_, 1);
v_ngen_5185_ = lean_ctor_get(v___x_5182_, 2);
v_auxDeclNGen_5186_ = lean_ctor_get(v___x_5182_, 3);
v_traceState_5187_ = lean_ctor_get(v___x_5182_, 4);
v_recordedDeps_5188_ = lean_ctor_get(v___x_5182_, 6);
v_messages_5189_ = lean_ctor_get(v___x_5182_, 7);
v_infoState_5190_ = lean_ctor_get(v___x_5182_, 8);
v_snapshotTasks_5191_ = lean_ctor_get(v___x_5182_, 9);
v_isSharedCheck_5230_ = !lean_is_exclusive(v___x_5182_);
if (v_isSharedCheck_5230_ == 0)
{
lean_object* v_unused_5231_; 
v_unused_5231_ = lean_ctor_get(v___x_5182_, 5);
lean_dec(v_unused_5231_);
v___x_5193_ = v___x_5182_;
v_isShared_5194_ = v_isSharedCheck_5230_;
goto v_resetjp_5192_;
}
else
{
lean_inc(v_snapshotTasks_5191_);
lean_inc(v_infoState_5190_);
lean_inc(v_messages_5189_);
lean_inc(v_recordedDeps_5188_);
lean_inc(v_traceState_5187_);
lean_inc(v_auxDeclNGen_5186_);
lean_inc(v_ngen_5185_);
lean_inc(v_nextMacroScope_5184_);
lean_inc(v_env_5183_);
lean_dec(v___x_5182_);
v___x_5193_ = lean_box(0);
v_isShared_5194_ = v_isSharedCheck_5230_;
goto v_resetjp_5192_;
}
v_resetjp_5192_:
{
lean_object* v___x_5195_; lean_object* v___x_5196_; lean_object* v___x_5198_; 
v___x_5195_ = l_Lean_Environment_setExporting(v_env_5183_, v_isExporting_5171_);
v___x_5196_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Meta_unfoldDeclsFrom_spec__0___redArg___closed__2);
if (v_isShared_5194_ == 0)
{
lean_ctor_set(v___x_5193_, 5, v___x_5196_);
lean_ctor_set(v___x_5193_, 0, v___x_5195_);
v___x_5198_ = v___x_5193_;
goto v_reusejp_5197_;
}
else
{
lean_object* v_reuseFailAlloc_5229_; 
v_reuseFailAlloc_5229_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5229_, 0, v___x_5195_);
lean_ctor_set(v_reuseFailAlloc_5229_, 1, v_nextMacroScope_5184_);
lean_ctor_set(v_reuseFailAlloc_5229_, 2, v_ngen_5185_);
lean_ctor_set(v_reuseFailAlloc_5229_, 3, v_auxDeclNGen_5186_);
lean_ctor_set(v_reuseFailAlloc_5229_, 4, v_traceState_5187_);
lean_ctor_set(v_reuseFailAlloc_5229_, 5, v___x_5196_);
lean_ctor_set(v_reuseFailAlloc_5229_, 6, v_recordedDeps_5188_);
lean_ctor_set(v_reuseFailAlloc_5229_, 7, v_messages_5189_);
lean_ctor_set(v_reuseFailAlloc_5229_, 8, v_infoState_5190_);
lean_ctor_set(v_reuseFailAlloc_5229_, 9, v_snapshotTasks_5191_);
v___x_5198_ = v_reuseFailAlloc_5229_;
goto v_reusejp_5197_;
}
v_reusejp_5197_:
{
lean_object* v___x_5199_; lean_object* v_r_5200_; 
v___x_5199_ = lean_st_ref_put(v___y_5173_, v___x_5198_);
lean_inc(v___y_5173_);
lean_inc_ref(v___y_5172_);
v_r_5200_ = lean_apply_3(v_x_5170_, v___y_5172_, v___y_5173_, lean_box(0));
if (lean_obj_tag(v_r_5200_) == 0)
{
lean_object* v_a_5201_; lean_object* v___x_5203_; uint8_t v_isShared_5204_; uint8_t v_isSharedCheck_5217_; 
v_a_5201_ = lean_ctor_get(v_r_5200_, 0);
v_isSharedCheck_5217_ = !lean_is_exclusive(v_r_5200_);
if (v_isSharedCheck_5217_ == 0)
{
v___x_5203_ = v_r_5200_;
v_isShared_5204_ = v_isSharedCheck_5217_;
goto v_resetjp_5202_;
}
else
{
lean_inc(v_a_5201_);
lean_dec(v_r_5200_);
v___x_5203_ = lean_box(0);
v_isShared_5204_ = v_isSharedCheck_5217_;
goto v_resetjp_5202_;
}
v_resetjp_5202_:
{
lean_object* v___x_5206_; 
lean_inc(v_a_5201_);
if (v_isShared_5204_ == 0)
{
lean_ctor_set_tag(v___x_5203_, 1);
v___x_5206_ = v___x_5203_;
goto v_reusejp_5205_;
}
else
{
lean_object* v_reuseFailAlloc_5216_; 
v_reuseFailAlloc_5216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5216_, 0, v_a_5201_);
v___x_5206_ = v_reuseFailAlloc_5216_;
goto v_reusejp_5205_;
}
v_reusejp_5205_:
{
lean_object* v___x_5207_; lean_object* v___x_5209_; uint8_t v_isShared_5210_; uint8_t v_isSharedCheck_5214_; 
v___x_5207_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(v___y_5173_, v_isExporting_5180_, v___x_5196_, v___x_5206_);
lean_dec_ref(v___x_5206_);
v_isSharedCheck_5214_ = !lean_is_exclusive(v___x_5207_);
if (v_isSharedCheck_5214_ == 0)
{
lean_object* v_unused_5215_; 
v_unused_5215_ = lean_ctor_get(v___x_5207_, 0);
lean_dec(v_unused_5215_);
v___x_5209_ = v___x_5207_;
v_isShared_5210_ = v_isSharedCheck_5214_;
goto v_resetjp_5208_;
}
else
{
lean_dec(v___x_5207_);
v___x_5209_ = lean_box(0);
v_isShared_5210_ = v_isSharedCheck_5214_;
goto v_resetjp_5208_;
}
v_resetjp_5208_:
{
lean_object* v___x_5212_; 
if (v_isShared_5210_ == 0)
{
lean_ctor_set(v___x_5209_, 0, v_a_5201_);
v___x_5212_ = v___x_5209_;
goto v_reusejp_5211_;
}
else
{
lean_object* v_reuseFailAlloc_5213_; 
v_reuseFailAlloc_5213_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5213_, 0, v_a_5201_);
v___x_5212_ = v_reuseFailAlloc_5213_;
goto v_reusejp_5211_;
}
v_reusejp_5211_:
{
return v___x_5212_;
}
}
}
}
}
else
{
lean_object* v_a_5218_; lean_object* v___x_5219_; lean_object* v___x_5220_; lean_object* v___x_5222_; uint8_t v_isShared_5223_; uint8_t v_isSharedCheck_5227_; 
v_a_5218_ = lean_ctor_get(v_r_5200_, 0);
lean_inc(v_a_5218_);
lean_dec_ref_known(v_r_5200_, 1);
v___x_5219_ = lean_box(0);
v___x_5220_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___lam__0(v___y_5173_, v_isExporting_5180_, v___x_5196_, v___x_5219_);
v_isSharedCheck_5227_ = !lean_is_exclusive(v___x_5220_);
if (v_isSharedCheck_5227_ == 0)
{
lean_object* v_unused_5228_; 
v_unused_5228_ = lean_ctor_get(v___x_5220_, 0);
lean_dec(v_unused_5228_);
v___x_5222_ = v___x_5220_;
v_isShared_5223_ = v_isSharedCheck_5227_;
goto v_resetjp_5221_;
}
else
{
lean_dec(v___x_5220_);
v___x_5222_ = lean_box(0);
v_isShared_5223_ = v_isSharedCheck_5227_;
goto v_resetjp_5221_;
}
v_resetjp_5221_:
{
lean_object* v___x_5225_; 
if (v_isShared_5223_ == 0)
{
lean_ctor_set_tag(v___x_5222_, 1);
lean_ctor_set(v___x_5222_, 0, v_a_5218_);
v___x_5225_ = v___x_5222_;
goto v_reusejp_5224_;
}
else
{
lean_object* v_reuseFailAlloc_5226_; 
v_reuseFailAlloc_5226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5226_, 0, v_a_5218_);
v___x_5225_ = v_reuseFailAlloc_5226_;
goto v_reusejp_5224_;
}
v_reusejp_5224_:
{
return v___x_5225_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg___boxed(lean_object* v_x_5234_, lean_object* v_isExporting_5235_, lean_object* v___y_5236_, lean_object* v___y_5237_, lean_object* v___y_5238_){
_start:
{
uint8_t v_isExporting_boxed_5239_; lean_object* v_res_5240_; 
v_isExporting_boxed_5239_ = lean_unbox(v_isExporting_5235_);
v_res_5240_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(v_x_5234_, v_isExporting_boxed_5239_, v___y_5236_, v___y_5237_);
lean_dec(v___y_5237_);
lean_dec_ref(v___y_5236_);
return v_res_5240_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(lean_object* v_x_5241_, uint8_t v_when_5242_, lean_object* v___y_5243_, lean_object* v___y_5244_){
_start:
{
if (v_when_5242_ == 0)
{
lean_object* v___x_5246_; 
lean_inc(v___y_5244_);
lean_inc_ref(v___y_5243_);
v___x_5246_ = lean_apply_3(v_x_5241_, v___y_5243_, v___y_5244_, lean_box(0));
return v___x_5246_;
}
else
{
uint8_t v___x_5247_; lean_object* v___x_5248_; 
v___x_5247_ = 0;
v___x_5248_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(v_x_5241_, v___x_5247_, v___y_5243_, v___y_5244_);
return v___x_5248_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg___boxed(lean_object* v_x_5249_, lean_object* v_when_5250_, lean_object* v___y_5251_, lean_object* v___y_5252_, lean_object* v___y_5253_){
_start:
{
uint8_t v_when_boxed_5254_; lean_object* v_res_5255_; 
v_when_boxed_5254_ = lean_unbox(v_when_5250_);
v_res_5255_ = l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(v_x_5249_, v_when_boxed_5254_, v___y_5251_, v___y_5252_);
lean_dec(v___y_5252_);
lean_dec_ref(v___y_5251_);
return v_res_5255_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf(lean_object* v_fns_5256_, lean_object* v_e_5257_, lean_object* v_a_5258_, lean_object* v_a_5259_){
_start:
{
lean_object* v___f_5261_; lean_object* v___f_5262_; uint8_t v___x_5263_; lean_object* v___x_5264_; 
v___f_5261_ = ((lean_object*)(l_Lean_Core_betaReduce___closed__1));
v___f_5262_ = lean_alloc_closure((void*)(l_Lean_Meta_unfoldIfArgIsAppOf___lam__0___boxed), 6, 3);
lean_closure_set(v___f_5262_, 0, v_fns_5256_);
lean_closure_set(v___f_5262_, 1, v_e_5257_);
lean_closure_set(v___f_5262_, 2, v___f_5261_);
v___x_5263_ = 1;
v___x_5264_ = l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(v___f_5262_, v___x_5263_, v_a_5258_, v_a_5259_);
return v___x_5264_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_unfoldIfArgIsAppOf___boxed(lean_object* v_fns_5265_, lean_object* v_e_5266_, lean_object* v_a_5267_, lean_object* v_a_5268_, lean_object* v_a_5269_){
_start:
{
lean_object* v_res_5270_; 
v_res_5270_ = l_Lean_Meta_unfoldIfArgIsAppOf(v_fns_5265_, v_e_5266_, v_a_5267_, v_a_5268_);
lean_dec(v_a_5268_);
lean_dec_ref(v_a_5267_);
return v_res_5270_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2(lean_object* v_00_u03b1_5271_, lean_object* v_x_5272_, uint8_t v_isExporting_5273_, lean_object* v___y_5274_, lean_object* v___y_5275_){
_start:
{
lean_object* v___x_5277_; 
v___x_5277_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___redArg(v_x_5272_, v_isExporting_5273_, v___y_5274_, v___y_5275_);
return v___x_5277_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2___boxed(lean_object* v_00_u03b1_5278_, lean_object* v_x_5279_, lean_object* v_isExporting_5280_, lean_object* v___y_5281_, lean_object* v___y_5282_, lean_object* v___y_5283_){
_start:
{
uint8_t v_isExporting_boxed_5284_; lean_object* v_res_5285_; 
v_isExporting_boxed_5284_ = lean_unbox(v_isExporting_5280_);
v_res_5285_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2_spec__2(v_00_u03b1_5278_, v_x_5279_, v_isExporting_boxed_5284_, v___y_5281_, v___y_5282_);
lean_dec(v___y_5282_);
lean_dec_ref(v___y_5281_);
return v_res_5285_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2(lean_object* v_00_u03b1_5286_, lean_object* v_x_5287_, uint8_t v_when_5288_, lean_object* v___y_5289_, lean_object* v___y_5290_){
_start:
{
lean_object* v___x_5292_; 
v___x_5292_ = l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___redArg(v_x_5287_, v_when_5288_, v___y_5289_, v___y_5290_);
return v___x_5292_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2___boxed(lean_object* v_00_u03b1_5293_, lean_object* v_x_5294_, lean_object* v_when_5295_, lean_object* v___y_5296_, lean_object* v___y_5297_, lean_object* v___y_5298_){
_start:
{
uint8_t v_when_boxed_5299_; lean_object* v_res_5300_; 
v_when_boxed_5299_ = lean_unbox(v_when_5295_);
v_res_5300_ = l_Lean_withoutExporting___at___00Lean_Meta_unfoldIfArgIsAppOf_spec__2(v_00_u03b1_5293_, v_x_5294_, v_when_boxed_5299_, v___y_5296_, v___y_5297_);
lean_dec(v___y_5297_);
lean_dec_ref(v___y_5296_);
return v_res_5300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__0(lean_object* v_x_5301_, lean_object* v___y_5302_, lean_object* v___y_5303_){
_start:
{
lean_object* v___x_5305_; lean_object* v___x_5306_; 
v___x_5305_ = ((lean_object*)(l_Lean_Core_betaReduce___lam__0___closed__0));
v___x_5306_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5306_, 0, v___x_5305_);
return v___x_5306_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__0___boxed(lean_object* v_x_5307_, lean_object* v___y_5308_, lean_object* v___y_5309_, lean_object* v___y_5310_){
_start:
{
lean_object* v_res_5311_; 
v_res_5311_ = l_Lean_Meta_eraseInaccessibleAnnotations___lam__0(v_x_5307_, v___y_5308_, v___y_5309_);
lean_dec(v___y_5309_);
lean_dec_ref(v___y_5308_);
lean_dec_ref(v_x_5307_);
return v_res_5311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__1(lean_object* v_e_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_){
_start:
{
lean_object* v___y_5317_; lean_object* v___x_5320_; 
v___x_5320_ = l_Lean_inaccessible_x3f(v_e_5312_);
if (lean_obj_tag(v___x_5320_) == 1)
{
lean_object* v_val_5321_; 
lean_dec_ref(v_e_5312_);
v_val_5321_ = lean_ctor_get(v___x_5320_, 0);
lean_inc(v_val_5321_);
lean_dec_ref_known(v___x_5320_, 1);
v___y_5317_ = v_val_5321_;
goto v___jp_5316_;
}
else
{
lean_dec(v___x_5320_);
v___y_5317_ = v_e_5312_;
goto v___jp_5316_;
}
v___jp_5316_:
{
lean_object* v___x_5318_; lean_object* v___x_5319_; 
v___x_5318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5318_, 0, v___y_5317_);
v___x_5319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5319_, 0, v___x_5318_);
return v___x_5319_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___lam__1___boxed(lean_object* v_e_5322_, lean_object* v___y_5323_, lean_object* v___y_5324_, lean_object* v___y_5325_){
_start:
{
lean_object* v_res_5326_; 
v_res_5326_ = l_Lean_Meta_eraseInaccessibleAnnotations___lam__1(v_e_5322_, v___y_5323_, v___y_5324_);
lean_dec(v___y_5324_);
lean_dec_ref(v___y_5323_);
return v_res_5326_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations(lean_object* v_e_5329_, lean_object* v_a_5330_, lean_object* v_a_5331_){
_start:
{
lean_object* v___f_5333_; lean_object* v___f_5334_; lean_object* v___x_5335_; 
v___f_5333_ = ((lean_object*)(l_Lean_Meta_eraseInaccessibleAnnotations___closed__0));
v___f_5334_ = ((lean_object*)(l_Lean_Meta_eraseInaccessibleAnnotations___closed__1));
v___x_5335_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_5329_, v___f_5333_, v___f_5334_, v_a_5330_, v_a_5331_);
return v___x_5335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_eraseInaccessibleAnnotations___boxed(lean_object* v_e_5336_, lean_object* v_a_5337_, lean_object* v_a_5338_, lean_object* v_a_5339_){
_start:
{
lean_object* v_res_5340_; 
v_res_5340_ = l_Lean_Meta_eraseInaccessibleAnnotations(v_e_5336_, v_a_5337_, v_a_5338_);
lean_dec(v_a_5338_);
lean_dec_ref(v_a_5337_);
return v_res_5340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___lam__1(lean_object* v_e_5341_, lean_object* v___y_5342_, lean_object* v___y_5343_){
_start:
{
lean_object* v___y_5346_; lean_object* v___x_5349_; 
v___x_5349_ = l_Lean_patternWithRef_x3f(v_e_5341_);
if (lean_obj_tag(v___x_5349_) == 1)
{
lean_object* v_val_5350_; lean_object* v_snd_5351_; 
lean_dec_ref(v_e_5341_);
v_val_5350_ = lean_ctor_get(v___x_5349_, 0);
lean_inc(v_val_5350_);
lean_dec_ref_known(v___x_5349_, 1);
v_snd_5351_ = lean_ctor_get(v_val_5350_, 1);
lean_inc(v_snd_5351_);
lean_dec(v_val_5350_);
v___y_5346_ = v_snd_5351_;
goto v___jp_5345_;
}
else
{
lean_dec(v___x_5349_);
v___y_5346_ = v_e_5341_;
goto v___jp_5345_;
}
v___jp_5345_:
{
lean_object* v___x_5347_; lean_object* v___x_5348_; 
v___x_5347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5347_, 0, v___y_5346_);
v___x_5348_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5348_, 0, v___x_5347_);
return v___x_5348_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___lam__1___boxed(lean_object* v_e_5352_, lean_object* v___y_5353_, lean_object* v___y_5354_, lean_object* v___y_5355_){
_start:
{
lean_object* v_res_5356_; 
v_res_5356_ = l_Lean_Meta_erasePatternRefAnnotations___lam__1(v_e_5352_, v___y_5353_, v___y_5354_);
lean_dec(v___y_5354_);
lean_dec_ref(v___y_5353_);
return v_res_5356_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations(lean_object* v_e_5358_, lean_object* v_a_5359_, lean_object* v_a_5360_){
_start:
{
lean_object* v___f_5362_; lean_object* v___f_5363_; lean_object* v___x_5364_; 
v___f_5362_ = ((lean_object*)(l_Lean_Meta_eraseInaccessibleAnnotations___closed__0));
v___f_5363_ = ((lean_object*)(l_Lean_Meta_erasePatternRefAnnotations___closed__0));
v___x_5364_ = l_Lean_Core_transform___at___00Lean_Core_betaReduce_spec__0(v_e_5358_, v___f_5362_, v___f_5363_, v_a_5359_, v_a_5360_);
return v___x_5364_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_erasePatternRefAnnotations___boxed(lean_object* v_e_5365_, lean_object* v_a_5366_, lean_object* v_a_5367_, lean_object* v_a_5368_){
_start:
{
lean_object* v_res_5369_; 
v_res_5369_ = l_Lean_Meta_erasePatternRefAnnotations(v_e_5365_, v_a_5366_, v_a_5367_);
lean_dec(v_a_5367_);
lean_dec_ref(v_a_5366_);
return v_res_5369_;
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
