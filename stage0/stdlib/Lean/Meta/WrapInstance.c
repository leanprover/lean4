// Lean compiler output
// Module: Lean.Meta.WrapInstance
// Imports: public import Lean.Meta.Closure public import Lean.Meta.SynthInstance public import Lean.Meta.CtorRecognizer public import Lean.Meta.AppBuilder import Lean.Structure import Lean.ExtraModUses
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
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
lean_object* l_OptionT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_instMonad___redArg___lam__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_pure(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_OptionT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l___private_Lean_ExtraModUses_0__Lean_extraModUses;
lean_object* l_Lean_PersistentHashMap_empty___redArg();
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
uint64_t l_Lean_instHashableExtraModUse_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqExtraModUse_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_DeclNameGenerator_mkUniqueName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_compileDecls(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_setInlineAttribute(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_markMeta(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAuxDefinition___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_isStructure(lean_object*, lean_object*);
uint8_t l_Lean_hasEta(lean_object*, lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* l_List_head_x3f___redArg(lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_AsyncConstantInfo_toConstantInfo(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_shrink___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* l_Lean_getStructureInfo_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_mkProj(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_StructureInfo_getProjFn_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescope(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAuxTheorem(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
extern lean_object* l_Lean_instInhabitedExpr;
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_getStructureParentInfo(lean_object*, lean_object*);
lean_object* l_Lean_findField_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getFieldInfo_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_getPathToBaseStructure_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l_Lean_Expr_containsFVar(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkProjection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "backward"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "inferInstanceAs"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "wrap"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(6, 203, 50, 196, 213, 242, 67, 10)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(208, 252, 45, 86, 202, 182, 131, 2)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 77, .m_capacity = 77, .m_length = 76, .m_data = "wrap instance bodies in `inferInstanceAs` and the default `deriving` handler"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(32, 38, 242, 87, 165, 12, 140, 145)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(191, 243, 171, 62, 165, 244, 129, 95)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(221, 185, 124, 149, 229, 249, 47, 175)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_backward_inferInstanceAs_wrap;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "reuseSubInstances"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(6, 203, 50, 196, 213, 242, 67, 10)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(208, 252, 45, 86, 202, 182, 131, 2)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(10, 196, 243, 125, 230, 240, 101, 207)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 169, .m_capacity = 169, .m_length = 168, .m_data = "when recursing into sub-instances, reuse existing instances for the target type instead of re-wrapping them, which can be important to avoid non-defeq instance diamonds"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(32, 38, 242, 87, 165, 12, 140, 145)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(191, 243, 171, 62, 165, 244, 129, 95)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(221, 185, 124, 149, 229, 249, 47, 175)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value_aux_4),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(155, 247, 150, 241, 101, 127, 32, 183)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instances"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(6, 203, 50, 196, 213, 242, 67, 10)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(208, 252, 45, 86, 202, 182, 131, 2)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(154, 83, 182, 188, 30, 204, 110, 119)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = "wrap non-reducible instances in auxiliary definitions to fix their types"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(32, 38, 242, 87, 165, 12, 140, 145)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(191, 243, 171, 62, 165, 244, 129, 95)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(221, 185, 124, 149, 229, 249, 47, 175)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value_aux_4),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(43, 217, 132, 111, 195, 190, 14, 255)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_backward_inferInstanceAs_wrap_instances;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "data"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(77, 196, 98, 49, 58, 220, 29, 220)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(6, 203, 50, 196, 213, 242, 67, 10)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(208, 252, 45, 86, 202, 182, 131, 2)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(170, 208, 243, 158, 154, 215, 49, 58)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "wrap data fields in auxiliary definitions to fix their types"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(32, 38, 242, 87, 165, 12, 140, 145)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(191, 243, 171, 62, 165, 244, 129, 95)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_4 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(221, 185, 124, 149, 229, 249, 47, 175)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value_aux_4),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(59, 4, 237, 30, 122, 190, 35, 247)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_backward_inferInstanceAs_wrap_data;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "wrapInstance"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(119, 191, 244, 235, 250, 100, 130, 195)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "WrapInstance"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 173, 45, 246, 47, 55, 243, 119)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(185, 135, 228, 210, 15, 68, 162, 204)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(28, 3, 219, 249, 198, 148, 9, 129)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(224, 244, 76, 43, 236, 107, 113, 110)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(173, 218, 192, 96, 244, 90, 226, 106)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(112, 37, 133, 70, 202, 123, 99, 119)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(201, 48, 88, 11, 50, 139, 104, 61)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(89, 200, 58, 34, 117, 240, 39, 228)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(83, 33, 3, 130, 142, 149, 29, 62)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "no such field "};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__0 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__1;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " in "};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__2 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__1_value;
static const lean_ctor_object l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__0 = (const lean_object*)&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__0_value;
static const lean_string_object l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__1 = (const lean_object*)&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__1_value;
static const lean_ctor_object l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__2 = (const lean_object*)&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__2_value;
static lean_once_cell_t l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3;
static const lean_string_object l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "could not reduce type `"};
static const lean_object* l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__4 = (const lean_object*)&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__4_value;
static lean_once_cell_t l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__5;
static const lean_string_object l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__6 = (const lean_object*)&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__6_value;
static lean_once_cell_t l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7;
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "parent type depends on instance fields"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "self"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(120, 226, 111, 209, 39, 160, 197, 219)}};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__0;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__1 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__1_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__2 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__2_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__3 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__3_value;
static const lean_closure_object l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__4 = (const lean_object*)&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "` is not a constructor"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__0 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__1;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean.MonadEnv"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__2 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__2_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Lean.isCtor\?"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__3 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__3_value;
static const lean_string_object l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__4 = (const lean_object*)&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__4_value;
static lean_once_cell_t l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__11(lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "type: "};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__3;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__4;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__5;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__9(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__3;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__4 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__4_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__4_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__5 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__5_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__6 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__6_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__7;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__8 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__8_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__9;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__10;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__11;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__12 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__12_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__13;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__14 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__14_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__15;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__16_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__17 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__17_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__18 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__18_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__19_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__19(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__13(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27_spec__34___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__8(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_aux"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__0_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(239, 43, 245, 0, 252, 151, 26, 151)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__6(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "error when attempting to reuse existing instance for `"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__1;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`: "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "using projection of existing instance `"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__4_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__5;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "did not find existing instance for `"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___closed__0_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__25(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__25___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23_spec__28(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23_spec__28___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__26(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__26___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__2_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "did not reduce to constructor application: "};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1;
static const lean_closure_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0___boxed, .m_arity = 6, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__value)} };
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "found inherited field `"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__1_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__2;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "` from parent `"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__3_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__4;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__5_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "using existing instance "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__6_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__7;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "proof field "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__8 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__8_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__9;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = " does not have expected type "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__10 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__10_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__11;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " but "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__12 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__12_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__13;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = ", wrapping in auxiliary theorem: "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__14 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__14_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__15;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "wrapInstance: incorrect number of arguments for constructor application `"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__2 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "wrapInstance: `"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__4 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "` does not unify with the conclusion of `"};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__6 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7;
static const lean_string_object l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "class is "};
static const lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg___lam__4(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__4(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2(uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27_spec__34(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_wrapInstance___lam__0(uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_wrapInstance___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_wrapInstance(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_wrapInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
_start:
{
lean_object* v_defValue_5_; lean_object* v_descr_6_; lean_object* v_deprecation_x3f_7_; lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; 
v_defValue_5_ = lean_ctor_get(v_decl_2_, 0);
v_descr_6_ = lean_ctor_get(v_decl_2_, 1);
v_deprecation_x3f_7_ = lean_ctor_get(v_decl_2_, 2);
v___x_8_ = lean_alloc_ctor(1, 0, 1);
v___x_9_ = lean_unbox(v_defValue_5_);
lean_ctor_set_uint8(v___x_8_, 0, v___x_9_);
lean_inc(v_deprecation_x3f_7_);
lean_inc_ref(v_descr_6_);
lean_inc_n(v_name_1_, 2);
v___x_10_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_10_, 0, v_name_1_);
lean_ctor_set(v___x_10_, 1, v_ref_3_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v_descr_6_);
lean_ctor_set(v___x_10_, 4, v_deprecation_x3f_7_);
v___x_11_ = lean_register_option(v_name_1_, v___x_10_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; uint8_t v_tag_13_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_defValue_5_);
v___x_12_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_12_, 0, v_name_1_);
lean_ctor_set(v___x_12_, 1, v_defValue_5_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec(v_name_1_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_43_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_));
v___x_44_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_));
v___x_45_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__spec__0(v___x_43_, v___x_44_, v___x_45_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4____boxed(lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4_();
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
return v_res_49_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_70_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_));
v___x_71_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_));
v___x_72_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__spec__0(v___x_70_, v___x_71_, v___x_72_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4____boxed(lean_object* v_a_75_){
_start:
{
lean_object* v_res_76_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4_();
v_res_76_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_76_, 0, _res.v0);
}
return v_res_76_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_97_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_));
v___x_98_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_));
v___x_99_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__spec__0(v___x_97_, v___x_98_, v___x_99_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4____boxed(lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4_();
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
return v_res_103_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_124_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_));
v___x_125_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_));
v___x_126_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4__spec__0(v___x_124_, v___x_125_, v___x_126_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4____boxed(lean_object* v_a_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4_();
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
return v_res_130_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_175_ = lean_unsigned_to_nat(3246864463u);
v___x_176_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_));
v___x_177_ = l_Lean_Name_num___override(v___x_176_, v___x_175_);
return v___x_177_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_179_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_));
v___x_180_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_);
v___x_181_ = l_Lean_Name_str___override(v___x_180_, v___x_179_);
return v___x_181_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_183_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_));
v___x_184_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_);
v___x_185_ = l_Lean_Name_str___override(v___x_184_, v___x_183_);
return v___x_185_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_186_ = lean_unsigned_to_nat(2u);
v___x_187_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_);
v___x_188_ = l_Lean_Name_num___override(v___x_187_, v___x_186_);
return v___x_188_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_190_; uint8_t v___x_191_; lean_object* v___x_192_; 
v___x_190_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_));
v___x_191_ = 0;
v___x_192_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_190_, v___x_191_, v___x_192_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2____boxed(lean_object* v_a_195_){
_start:
{
lean_object* v_res_196_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_();
v_res_196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_196_, 0, _res.v0);
}
return v_res_196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1_spec__1(lean_object* v_msgData_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_){
_start:
{
lean_object* v___x_203_; lean_object* v_env_204_; uint8_t v___x_205_; lean_object* v_env_206_; lean_object* v___x_207_; lean_object* v_toCold_208_; lean_object* v_mctx_209_; lean_object* v_lctx_210_; lean_object* v_options_211_; lean_object* v___x_212_; lean_object* v___x_213_; uint8_t v_tag_214_; 
v___x_203_ = lean_st_ref_get(v___y_201_);
v_env_204_ = lean_ctor_get(v___x_203_, 0);
lean_inc_ref(v_env_204_);
lean_dec(v___x_203_);
v___x_205_ = 0;
v_env_206_ = l_Lean_Environment_setRecordingDeps(v_env_204_, v___x_205_);
v___x_207_ = lean_st_ref_get(v___y_199_);
v_toCold_208_ = lean_ctor_get(v___y_200_, 0);
v_mctx_209_ = lean_ctor_get(v___x_207_, 0);
lean_inc_ref(v_mctx_209_);
lean_dec(v___x_207_);
v_lctx_210_ = lean_ctor_get(v___y_198_, 2);
v_options_211_ = lean_ctor_get(v_toCold_208_, 2);
lean_inc_ref(v_options_211_);
lean_inc_ref(v_lctx_210_);
v___x_212_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_212_, 0, v_env_206_);
lean_ctor_set(v___x_212_, 1, v_mctx_209_);
lean_ctor_set(v___x_212_, 2, v_lctx_210_);
lean_ctor_set(v___x_212_, 3, v_options_211_);
v___x_213_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_213_, 0, v___x_212_);
lean_ctor_set(v___x_213_, 1, v_msgData_197_);
v_tag_214_ = 0;
struct lean_results_1 _res = {v___x_213_, v_tag_214_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1_spec__1___boxed(lean_object* v_msgData_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_){
_start:
{
lean_object* v_res_221_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1_spec__1(v_msgData_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_);
v_res_221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_221_, 0, _res.v0);
}
lean_dec(v___y_219_);
lean_dec_ref(v___y_218_);
lean_dec(v___y_217_);
lean_dec_ref(v___y_216_);
return v_res_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(lean_object* v_msg_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_){
_start:
{
lean_object* v_ref_228_; lean_object* v___y_229_; uint8_t v___y_230_; lean_object* v___x_231_; uint8_t v_tag_232_; 
v_ref_228_ = lean_ctor_get(v___y_225_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1_spec__1(v_msg_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_);
v___y_229_ = _res.v0;
v___y_230_ = _res.v1;
}
lean_inc(v_ref_228_);
v___x_231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_231_, 0, v_ref_228_);
lean_ctor_set(v___x_231_, 1, v___y_229_);
v_tag_232_ = 1;
struct lean_results_1 _res = {v___x_231_, v_tag_232_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg___boxed(lean_object* v_msg_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_){
_start:
{
lean_object* v_res_239_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v_msg_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_);
v_res_239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_239_, 0, _res.v0);
}
lean_dec(v___y_237_);
lean_dec_ref(v___y_236_);
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
return v_res_239_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__1(void){
_start:
{
lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_244_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__0));
v___x_245_ = l_Lean_stringToMessageData(v___x_244_);
return v___x_245_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__3(void){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_247_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__2));
v___x_248_ = l_Lean_stringToMessageData(v___x_247_);
return v___x_248_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin(lean_object* v_structName_249_, lean_object* v_field_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_){
_start:
{
lean_object* v___x_256_; lean_object* v_env_257_; lean_object* v___x_258_; lean_object* v___x_259_; size_t v_sz_260_; size_t v___x_261_; lean_object* v___y_262_; uint8_t v___y_263_; 
v___x_256_ = lean_st_ref_get(v_a_254_);
v_env_257_ = lean_ctor_get(v___x_256_, 0);
lean_inc_ref(v_env_257_);
lean_dec(v___x_256_);
lean_inc(v_structName_249_);
v___x_258_ = l_Lean_getStructureParentInfo(v_env_257_, v_structName_249_);
v___x_259_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0___closed__0));
v_sz_260_ = lean_array_size(v___x_258_);
v___x_261_ = ((size_t)0ULL);
lean_inc(v_field_250_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0(v_env_257_, v_field_250_, v___x_258_, v_sz_260_, v___x_261_, v___x_259_, v_a_251_, v_a_252_, v_a_253_, v_a_254_);
v___y_262_ = _res.v0;
v___y_263_ = _res.v1;
}
lean_dec_ref(v___x_258_);
if (v___y_263_ == 0)
{
lean_object* v_fst_264_; lean_object* v___x_266_; uint8_t v_isShared_267_; uint8_t v_isSharedCheck_285_; 
v_fst_264_ = lean_ctor_get(v___y_262_, 0);
v_isSharedCheck_285_ = !lean_is_exclusive(v___y_262_);
if (v_isSharedCheck_285_ == 0)
{
lean_object* v_unused_286_; 
v_unused_286_ = lean_ctor_get(v___y_262_, 1);
lean_dec(v_unused_286_);
v___x_266_ = v___y_262_;
v_isShared_267_ = v_isSharedCheck_285_;
goto v_resetjp_265_;
}
else
{
lean_inc(v_fst_264_);
lean_dec(v___y_262_);
v___x_266_ = lean_box(0);
v_isShared_267_ = v_isSharedCheck_285_;
goto v_resetjp_265_;
}
v_resetjp_265_:
{
if (!lean_is_scalar(v_fst_264_))
{
lean_object* v_val_283_; uint8_t v_tag_284_; 
lean_del_object(v___x_266_);
lean_dec_ref(v_env_257_);
lean_dec(v_field_250_);
lean_dec(v_structName_249_);
v_val_283_ = lean_ctor_get(v_fst_264_, 0);
lean_inc(v_val_283_);
lean_dec_ref_known(v_fst_264_, 1);
v_tag_284_ = 0;
struct lean_results_1 _res = {v_val_283_, v_tag_284_};
return _res;
}
else
{
lean_object* v___x_268_; 
lean_inc(v_field_250_);
lean_inc(v_structName_249_);
v___x_268_ = l_Lean_getFieldInfo_x3f(v_env_257_, v_structName_249_, v_field_250_);
lean_dec_ref(v_env_257_);
if (lean_obj_tag(v___x_268_) == 1)
{
lean_object* v_val_269_; lean_object* v___x_271_; 
lean_dec(v_field_250_);
v_val_269_ = lean_ctor_get(v___x_268_, 0);
lean_inc(v_val_269_);
lean_dec_ref_known(v___x_268_, 1);
if (v_isShared_267_ == 0)
{
lean_ctor_set(v___x_266_, 1, v_val_269_);
lean_ctor_set(v___x_266_, 0, v_structName_249_);
v___x_271_ = v___x_266_;
goto v_reusejp_270_;
}
else
{
lean_object* v_reuseFailAlloc_273_; 
v_reuseFailAlloc_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_273_, 0, v_structName_249_);
lean_ctor_set(v_reuseFailAlloc_273_, 1, v_val_269_);
v___x_271_ = v_reuseFailAlloc_273_;
goto v_reusejp_270_;
}
v_reusejp_270_:
{
uint8_t v_tag_272_; 
v_tag_272_ = 0;
struct lean_results_1 _res = {v___x_271_, v_tag_272_};
return _res;
}
}
else
{
lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
lean_dec(v___x_268_);
lean_del_object(v___x_266_);
v___x_274_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__1);
v___x_275_ = l_Lean_MessageData_ofName(v_field_250_);
v___x_276_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_276_, 0, v___x_274_);
lean_ctor_set(v___x_276_, 1, v___x_275_);
v___x_277_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__3, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__3_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___closed__3);
v___x_278_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_278_, 0, v___x_276_);
lean_ctor_set(v___x_278_, 1, v___x_277_);
v___x_279_ = l_Lean_MessageData_ofName(v_structName_249_);
v___x_280_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_280_, 0, v___x_278_);
lean_ctor_set(v___x_280_, 1, v___x_279_);
return l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v___x_280_, v_a_251_, v_a_252_, v_a_253_, v_a_254_);
}
}
}
}
else
{
uint8_t v_tag_287_; 
lean_dec_ref(v_env_257_);
lean_dec(v_field_250_);
lean_dec(v_structName_249_);
v_tag_287_ = 1;
struct lean_results_1 _res = {v___y_262_, v_tag_287_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0(lean_object* v___x_288_, lean_object* v_field_289_, lean_object* v_as_290_, size_t v_sz_291_, size_t v_i_292_, lean_object* v_b_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_){
_start:
{
uint8_t v___x_299_; 
v___x_299_ = lean_usize_dec_lt(v_i_292_, v_sz_291_);
if (v___x_299_ == 0)
{
uint8_t v_tag_300_; 
lean_dec(v_field_289_);
v_tag_300_ = 0;
struct lean_results_1 _res = {v_b_293_, v_tag_300_};
return _res;
}
else
{
lean_object* v_a_301_; lean_object* v_structName_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
lean_dec_ref(v_b_293_);
v_a_301_ = lean_array_uget_borrowed(v_as_290_, v_i_292_);
v_structName_302_ = lean_ctor_get(v_a_301_, 0);
v___x_303_ = lean_box(0);
lean_inc(v_structName_302_);
v___x_304_ = l_Lean_findField_x3f(v___x_288_, v_structName_302_, v_field_289_);
if (!lean_is_scalar(v___x_304_))
{
lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_321_; 
v_isSharedCheck_321_ = !lean_is_exclusive(v___x_304_);
if (v_isSharedCheck_321_ == 0)
{
lean_object* v_unused_322_; 
v_unused_322_ = lean_ctor_get(v___x_304_, 0);
lean_dec(v_unused_322_);
v___x_311_ = v___x_304_;
v_isShared_312_ = v_isSharedCheck_321_;
goto v_resetjp_310_;
}
else
{
lean_dec(v___x_304_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_321_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___y_313_; uint8_t v___y_314_; 
lean_inc(v_structName_302_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin(v_structName_302_, v_field_289_, v___y_294_, v___y_295_, v___y_296_, v___y_297_);
v___y_313_ = _res.v0;
v___y_314_ = _res.v1;
}
if (v___y_314_ == 0)
{
lean_object* v___x_316_; 
if (v_isShared_312_ == 0)
{
lean_ctor_set(v___x_311_, 0, v___y_313_);
v___x_316_ = v___x_311_;
goto v_reusejp_315_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___y_313_);
v___x_316_ = v_reuseFailAlloc_319_;
goto v_reusejp_315_;
}
v_reusejp_315_:
{
lean_object* v___x_317_; uint8_t v_tag_318_; 
v___x_317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_317_, 0, v___x_316_);
lean_ctor_set(v___x_317_, 1, v___x_303_);
v_tag_318_ = 0;
struct lean_results_1 _res = {v___x_317_, v_tag_318_};
return _res;
}
}
else
{
uint8_t v_tag_320_; 
lean_del_object(v___x_311_);
v_tag_320_ = 1;
struct lean_results_1 _res = {v___y_313_, v_tag_320_};
return _res;
}
}
}
else
{
lean_object* v___x_305_; size_t v___x_306_; size_t v___x_307_; 
v___x_305_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0___closed__0));
v___x_306_ = ((size_t)1ULL);
v___x_307_ = lean_usize_add(v_i_292_, v___x_306_);
v_i_292_ = v___x_307_;
v_b_293_ = v___x_305_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0___boxed(lean_object* v___x_323_, lean_object* v_field_324_, lean_object* v_as_325_, lean_object* v_sz_326_, lean_object* v_i_327_, lean_object* v_b_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
size_t v_sz_boxed_334_; size_t v_i_boxed_335_; lean_object* v_res_336_; 
v_sz_boxed_334_ = lean_unbox_usize(v_sz_326_);
lean_dec(v_sz_326_);
v_i_boxed_335_ = lean_unbox_usize(v_i_327_);
lean_dec(v_i_327_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__0(v___x_323_, v_field_324_, v_as_325_, v_sz_boxed_334_, v_i_boxed_335_, v_b_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_);
v_res_336_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_336_, 0, _res.v0);
}
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec(v___y_330_);
lean_dec_ref(v___y_329_);
lean_dec_ref(v_as_325_);
lean_dec_ref(v___x_323_);
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin___boxed(lean_object* v_structName_337_, lean_object* v_field_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin(v_structName_337_, v_field_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
v_res_344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_344_, 0, _res.v0);
}
lean_dec(v_a_342_);
lean_dec_ref(v_a_341_);
lean_dec(v_a_340_);
lean_dec_ref(v_a_339_);
return v_res_344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1(lean_object* v_00_u03b1_345_, lean_object* v_msg_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v_msg_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___boxed(lean_object* v_00_u03b1_354_, lean_object* v_msg_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_){
_start:
{
lean_object* v_res_361_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1(v_00_u03b1_354_, v_msg_355_, v___y_356_, v___y_357_, v___y_358_, v___y_359_);
v_res_361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_361_, 0, _res.v0);
}
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
lean_dec(v___y_357_);
lean_dec_ref(v___y_356_);
return v_res_361_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0(lean_object* v_cls_367_, lean_object* v_msg_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_){
_start:
{
lean_object* v_ref_374_; lean_object* v___y_375_; uint8_t v___y_376_; lean_object* v___x_377_; lean_object* v_traceState_378_; lean_object* v_env_379_; lean_object* v_nextMacroScope_380_; lean_object* v_ngen_381_; lean_object* v_auxDeclNGen_382_; lean_object* v_cache_383_; lean_object* v_recordedDeps_384_; lean_object* v_messages_385_; lean_object* v_infoState_386_; lean_object* v_snapshotTasks_387_; lean_object* v___x_389_; uint8_t v_isShared_390_; uint8_t v_isSharedCheck_415_; 
v_ref_374_ = lean_ctor_get(v___y_371_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1_spec__1(v_msg_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
v___x_377_ = lean_st_ref_take(v___y_372_);
v_traceState_378_ = lean_ctor_get(v___x_377_, 4);
v_env_379_ = lean_ctor_get(v___x_377_, 0);
v_nextMacroScope_380_ = lean_ctor_get(v___x_377_, 1);
v_ngen_381_ = lean_ctor_get(v___x_377_, 2);
v_auxDeclNGen_382_ = lean_ctor_get(v___x_377_, 3);
v_cache_383_ = lean_ctor_get(v___x_377_, 5);
v_recordedDeps_384_ = lean_ctor_get(v___x_377_, 6);
v_messages_385_ = lean_ctor_get(v___x_377_, 7);
v_infoState_386_ = lean_ctor_get(v___x_377_, 8);
v_snapshotTasks_387_ = lean_ctor_get(v___x_377_, 9);
v_isSharedCheck_415_ = !lean_is_exclusive(v___x_377_);
if (v_isSharedCheck_415_ == 0)
{
v___x_389_ = v___x_377_;
v_isShared_390_ = v_isSharedCheck_415_;
goto v_resetjp_388_;
}
else
{
lean_inc(v_snapshotTasks_387_);
lean_inc(v_infoState_386_);
lean_inc(v_messages_385_);
lean_inc(v_recordedDeps_384_);
lean_inc(v_cache_383_);
lean_inc(v_traceState_378_);
lean_inc(v_auxDeclNGen_382_);
lean_inc(v_ngen_381_);
lean_inc(v_nextMacroScope_380_);
lean_inc(v_env_379_);
lean_dec(v___x_377_);
v___x_389_ = lean_box(0);
v_isShared_390_ = v_isSharedCheck_415_;
goto v_resetjp_388_;
}
v_resetjp_388_:
{
uint64_t v_tid_391_; lean_object* v_traces_392_; lean_object* v___x_394_; uint8_t v_isShared_395_; uint8_t v_isSharedCheck_414_; 
v_tid_391_ = lean_ctor_get_uint64(v_traceState_378_, sizeof(void*)*1);
v_traces_392_ = lean_ctor_get(v_traceState_378_, 0);
v_isSharedCheck_414_ = !lean_is_exclusive(v_traceState_378_);
if (v_isSharedCheck_414_ == 0)
{
v___x_394_ = v_traceState_378_;
v_isShared_395_ = v_isSharedCheck_414_;
goto v_resetjp_393_;
}
else
{
lean_inc(v_traces_392_);
lean_dec(v_traceState_378_);
v___x_394_ = lean_box(0);
v_isShared_395_ = v_isSharedCheck_414_;
goto v_resetjp_393_;
}
v_resetjp_393_:
{
lean_object* v___x_396_; double v___x_397_; uint8_t v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_406_; 
v___x_396_ = lean_box(0);
v___x_397_ = lean_float_of_bits(0ULL);
v___x_398_ = 0;
v___x_399_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__0));
v___x_400_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_400_, 0, v_cls_367_);
lean_ctor_set(v___x_400_, 1, v___x_396_);
lean_ctor_set(v___x_400_, 2, v___x_399_);
lean_ctor_set_float(v___x_400_, sizeof(void*)*3, v___x_397_);
lean_ctor_set_float(v___x_400_, sizeof(void*)*3 + 8, v___x_397_);
lean_ctor_set_uint8(v___x_400_, sizeof(void*)*3 + 16, v___x_398_);
v___x_401_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__1));
v___x_402_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_402_, 0, v___x_400_);
lean_ctor_set(v___x_402_, 1, v___y_375_);
lean_ctor_set(v___x_402_, 2, v___x_401_);
lean_inc(v_ref_374_);
v___x_403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_403_, 0, v_ref_374_);
lean_ctor_set(v___x_403_, 1, v___x_402_);
v___x_404_ = l_Lean_PersistentArray_push___redArg(v_traces_392_, v___x_403_);
if (v_isShared_395_ == 0)
{
lean_ctor_set(v___x_394_, 0, v___x_404_);
v___x_406_ = v___x_394_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v___x_404_);
lean_ctor_set_uint64(v_reuseFailAlloc_413_, sizeof(void*)*1, v_tid_391_);
v___x_406_ = v_reuseFailAlloc_413_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
lean_object* v___x_408_; 
if (v_isShared_390_ == 0)
{
lean_ctor_set(v___x_389_, 4, v___x_406_);
v___x_408_ = v___x_389_;
goto v_reusejp_407_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v_env_379_);
lean_ctor_set(v_reuseFailAlloc_412_, 1, v_nextMacroScope_380_);
lean_ctor_set(v_reuseFailAlloc_412_, 2, v_ngen_381_);
lean_ctor_set(v_reuseFailAlloc_412_, 3, v_auxDeclNGen_382_);
lean_ctor_set(v_reuseFailAlloc_412_, 4, v___x_406_);
lean_ctor_set(v_reuseFailAlloc_412_, 5, v_cache_383_);
lean_ctor_set(v_reuseFailAlloc_412_, 6, v_recordedDeps_384_);
lean_ctor_set(v_reuseFailAlloc_412_, 7, v_messages_385_);
lean_ctor_set(v_reuseFailAlloc_412_, 8, v_infoState_386_);
lean_ctor_set(v_reuseFailAlloc_412_, 9, v_snapshotTasks_387_);
v___x_408_ = v_reuseFailAlloc_412_;
goto v_reusejp_407_;
}
v_reusejp_407_:
{
lean_object* v___x_409_; lean_object* v___x_410_; uint8_t v_tag_411_; 
v___x_409_ = lean_st_ref_put(v___y_372_, v___x_408_);
v___x_410_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__2));
v_tag_411_ = 0;
struct lean_results_1 _res = {v___x_410_, v_tag_411_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___boxed(lean_object* v_cls_416_, lean_object* v_msg_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_){
_start:
{
lean_object* v_res_423_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0(v_cls_416_, v_msg_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
v_res_423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_423_, 0, _res.v0);
}
lean_dec(v___y_421_);
lean_dec_ref(v___y_420_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
return v_res_423_;
}
}
static lean_object* _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3(void){
_start:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_429_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_));
v___x_430_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__2));
v___x_431_ = l_Lean_Name_append(v___x_430_, v___x_429_);
return v___x_431_;
}
}
static lean_object* _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__5(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_433_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__4));
v___x_434_ = l_Lean_stringToMessageData(v___x_433_);
return v___x_434_;
}
}
static lean_object* _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7(void){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__6));
v___x_437_ = l_Lean_stringToMessageData(v___x_436_);
return v___x_437_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1(lean_object* v_x_438_, lean_object* v_x_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
if (!lean_is_scalar(v_x_439_))
{
lean_object* v_head_450_; lean_object* v_tail_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_493_; 
v_head_450_ = lean_ctor_get(v_x_439_, 0);
v_tail_451_ = lean_ctor_get(v_x_439_, 1);
v_isSharedCheck_493_ = !lean_is_exclusive(v_x_439_);
if (v_isSharedCheck_493_ == 0)
{
v___x_453_ = v_x_439_;
v_isShared_454_ = v_isSharedCheck_493_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_tail_451_);
lean_inc(v_head_450_);
lean_dec(v_x_439_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_493_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_455_; 
lean_inc_ref(v_x_438_);
v___x_455_ = lean_infer_type(v_x_438_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
if (lean_ptr_tag(v___x_455_) == 0)
{
lean_object* v_a_456_; lean_object* v___x_457_; 
v_a_456_ = lean_ctor_get(v___x_455_, 0);
lean_inc(v_a_456_);
lean_dec_ref_known(v___x_455_, 1);
v___x_457_ = lean_whnf(v_a_456_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
if (lean_ptr_tag(v___x_457_) == 0)
{
lean_object* v_a_458_; lean_object* v___x_459_; 
v_a_458_ = lean_ctor_get(v___x_457_, 0);
lean_inc(v_a_458_);
lean_dec_ref_known(v___x_457_, 1);
v___x_459_ = l_Lean_Expr_getAppFn(v_a_458_);
if (lean_ptr_tag(v___x_459_) == 4)
{
lean_object* v_us_460_; lean_object* v___y_462_; uint8_t v___x_468_; 
lean_del_object(v___x_453_);
v_us_460_ = lean_ctor_get(v___x_459_, 1);
lean_inc(v_us_460_);
lean_dec_ref_known(v___x_459_, 2);
v___x_468_ = l_Lean_Expr_isApp(v_a_458_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; 
lean_dec(v_a_458_);
v___x_469_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__0));
v___y_462_ = v___x_469_;
goto v___jp_461_;
}
else
{
lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_470_ = l_Lean_Expr_getAppNumArgs(v_a_458_);
v___x_471_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_470_, v_a_458_);
lean_dec(v_a_458_);
lean_dec(v___x_470_);
v___y_462_ = v___x_471_;
goto v___jp_461_;
}
v___jp_461_:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_463_ = l_Lean_Expr_const___override(v_head_450_, v_us_460_);
v___x_464_ = l_Lean_mkAppN(v___x_463_, v___y_462_);
lean_dec_ref(v___y_462_);
v___x_465_ = l_Lean_Expr_app___override(v___x_464_, v_x_438_);
v_x_438_ = v___x_465_;
v_x_439_ = v_tail_451_;
goto _start;
}
}
else
{
lean_object* v_toCold_472_; lean_object* v_options_473_; uint8_t v_hasTrace_474_; 
lean_dec_ref(v___x_459_);
lean_dec(v_tail_451_);
lean_dec(v_head_450_);
lean_dec_ref(v_x_438_);
v_toCold_472_ = lean_ctor_get(v___y_442_, 0);
v_options_473_ = lean_ctor_get(v_toCold_472_, 2);
v_hasTrace_474_ = lean_ctor_get_uint8(v_options_473_, sizeof(void*)*1);
if (v_hasTrace_474_ == 0)
{
lean_dec(v_a_458_);
lean_del_object(v___x_453_);
goto v___jp_445_;
}
else
{
lean_object* v_inheritedTraceOptions_475_; lean_object* v___x_476_; lean_object* v___x_477_; uint8_t v___x_478_; 
v_inheritedTraceOptions_475_ = lean_ctor_get(v_toCold_472_, 11);
v___x_476_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_));
v___x_477_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3);
v___x_478_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_475_, v_options_473_, v___x_477_);
if (v___x_478_ == 0)
{
lean_dec(v_a_458_);
lean_del_object(v___x_453_);
goto v___jp_445_;
}
else
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_482_; 
v___x_479_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__5, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__5_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__5);
v___x_480_ = l_Lean_MessageData_ofExpr(v_a_458_);
if (v_isShared_454_ == 0)
{
lean_ctor_set_tag(v___x_453_, 8);
lean_ctor_set(v___x_453_, 1, v___x_480_);
lean_ctor_set(v___x_453_, 0, v___x_479_);
v___x_482_ = v___x_453_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v___x_479_);
lean_ctor_set(v_reuseFailAlloc_488_, 1, v___x_480_);
v___x_482_ = v_reuseFailAlloc_488_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___y_485_; uint8_t v___y_486_; 
v___x_483_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_484_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_484_, 0, v___x_482_);
lean_ctor_set(v___x_484_, 1, v___x_483_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0(v___x_476_, v___x_484_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
v___y_485_ = _res.v0;
v___y_486_ = _res.v1;
}
if (v___y_486_ == 0)
{
lean_dec(v___y_485_);
goto v___jp_445_;
}
else
{
uint8_t v_tag_487_; 
v_tag_487_ = 1;
struct lean_results_1 _res = {v___y_485_, v_tag_487_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_a_489_; uint8_t v_tag_490_; 
lean_del_object(v___x_453_);
lean_dec(v_tail_451_);
lean_dec(v_head_450_);
lean_dec_ref(v_x_438_);
v_a_489_ = lean_ctor_get(v___x_457_, 0);
lean_inc(v_a_489_);
lean_dec_ref_known(v___x_457_, 1);
v_tag_490_ = 1;
struct lean_results_1 _res = {v_a_489_, v_tag_490_};
return _res;
}
}
else
{
lean_object* v_a_491_; uint8_t v_tag_492_; 
lean_del_object(v___x_453_);
lean_dec(v_tail_451_);
lean_dec(v_head_450_);
lean_dec_ref(v_x_438_);
v_a_491_ = lean_ctor_get(v___x_455_, 0);
lean_inc(v_a_491_);
lean_dec_ref_known(v___x_455_, 1);
v_tag_492_ = 1;
struct lean_results_1 _res = {v_a_491_, v_tag_492_};
return _res;
}
}
}
else
{
lean_object* v___x_448_; uint8_t v_tag_449_; 
v___x_448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_448_, 0, v_x_438_);
v_tag_449_ = 0;
struct lean_results_1 _res = {v___x_448_, v_tag_449_};
return _res;
}
v___jp_445_:
{
lean_object* v___x_446_; uint8_t v_tag_447_; 
v___x_446_ = lean_box(0);
v_tag_447_ = 0;
struct lean_results_1 _res = {v___x_446_, v_tag_447_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___boxed(lean_object* v_x_494_, lean_object* v_x_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
lean_object* v_res_501_; 
{
struct lean_results_1 _res = l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1(v_x_494_, v_x_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_);
v_res_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_501_, 0, _res.v0);
}
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
return v_res_501_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___closed__1(void){
_start:
{
lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_503_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___closed__0));
v___x_504_ = l_Lean_stringToMessageData(v___x_503_);
return v___x_504_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0(lean_object* v_val_505_, lean_object* v_self_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_){
_start:
{
lean_object* v___y_515_; uint8_t v___y_516_; 
lean_inc_ref(v_self_506_);
{
struct lean_results_1 _res = l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1(v_self_506_, v_val_505_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
v___y_515_ = _res.v0;
v___y_516_ = _res.v1;
}
if (v___y_516_ == 0)
{
if (!lean_is_scalar(v___y_515_))
{
lean_object* v_val_517_; lean_object* v___x_519_; uint8_t v_isShared_520_; uint8_t v_isSharedCheck_548_; 
v_val_517_ = lean_ctor_get(v___y_515_, 0);
v_isSharedCheck_548_ = !lean_is_exclusive(v___y_515_);
if (v_isSharedCheck_548_ == 0)
{
v___x_519_ = v___y_515_;
v_isShared_520_ = v_isSharedCheck_548_;
goto v_resetjp_518_;
}
else
{
lean_inc(v_val_517_);
lean_dec(v___y_515_);
v___x_519_ = lean_box(0);
v_isShared_520_ = v_isSharedCheck_548_;
goto v_resetjp_518_;
}
v_resetjp_518_:
{
lean_object* v___x_521_; 
v___x_521_ = lean_infer_type(v_val_517_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
if (lean_ptr_tag(v___x_521_) == 0)
{
lean_object* v_a_522_; lean_object* v___x_523_; 
v_a_522_ = lean_ctor_get(v___x_521_, 0);
lean_inc(v_a_522_);
lean_dec_ref_known(v___x_521_, 1);
v___x_523_ = lean_whnf(v_a_522_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
if (lean_ptr_tag(v___x_523_) == 0)
{
lean_object* v_a_524_; lean_object* v___x_525_; uint8_t v___x_526_; 
v_a_524_ = lean_ctor_get(v___x_523_, 0);
lean_inc(v_a_524_);
lean_dec_ref_known(v___x_523_, 1);
v___x_525_ = l_Lean_Expr_fvarId_x21(v_self_506_);
lean_dec_ref(v_self_506_);
v___x_526_ = l_Lean_Expr_containsFVar(v_a_524_, v___x_525_);
if (v___x_526_ == 0)
{
lean_object* v___x_528_; 
if (v_isShared_520_ == 0)
{
lean_ctor_set(v___x_519_, 0, v_a_524_);
v___x_528_ = v___x_519_;
goto v_reusejp_527_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_a_524_);
v___x_528_ = v_reuseFailAlloc_530_;
goto v_reusejp_527_;
}
v_reusejp_527_:
{
uint8_t v_tag_529_; 
v_tag_529_ = 0;
struct lean_results_1 _res = {v___x_528_, v_tag_529_};
return _res;
}
}
else
{
lean_object* v_toCold_531_; lean_object* v_options_532_; uint8_t v_hasTrace_533_; 
lean_del_object(v___x_519_);
v_toCold_531_ = lean_ctor_get(v___y_509_, 0);
v_options_532_ = lean_ctor_get(v_toCold_531_, 2);
v_hasTrace_533_ = lean_ctor_get_uint8(v_options_532_, sizeof(void*)*1);
if (v_hasTrace_533_ == 0)
{
lean_dec(v_a_524_);
goto v___jp_512_;
}
else
{
lean_object* v_inheritedTraceOptions_534_; lean_object* v___x_535_; lean_object* v___x_536_; uint8_t v___x_537_; 
v_inheritedTraceOptions_534_ = lean_ctor_get(v_toCold_531_, 11);
v___x_535_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_));
v___x_536_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3);
v___x_537_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_534_, v_options_532_, v___x_536_);
if (v___x_537_ == 0)
{
lean_dec(v_a_524_);
goto v___jp_512_;
}
else
{
lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___y_541_; uint8_t v___y_542_; 
v___x_538_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___closed__1);
v___x_539_ = l_Lean_indentExpr(v_a_524_);
v___x_540_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_540_, 0, v___x_538_);
lean_ctor_set(v___x_540_, 1, v___x_539_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0(v___x_535_, v___x_540_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
v___y_541_ = _res.v0;
v___y_542_ = _res.v1;
}
if (v___y_542_ == 0)
{
lean_dec(v___y_541_);
goto v___jp_512_;
}
else
{
uint8_t v_tag_543_; 
v_tag_543_ = 1;
struct lean_results_1 _res = {v___y_541_, v_tag_543_};
return _res;
}
}
}
}
}
else
{
lean_object* v_a_544_; uint8_t v_tag_545_; 
lean_del_object(v___x_519_);
lean_dec_ref(v_self_506_);
v_a_544_ = lean_ctor_get(v___x_523_, 0);
lean_inc(v_a_544_);
lean_dec_ref_known(v___x_523_, 1);
v_tag_545_ = 1;
struct lean_results_1 _res = {v_a_544_, v_tag_545_};
return _res;
}
}
else
{
lean_object* v_a_546_; uint8_t v_tag_547_; 
lean_del_object(v___x_519_);
lean_dec_ref(v_self_506_);
v_a_546_ = lean_ctor_get(v___x_521_, 0);
lean_inc(v_a_546_);
lean_dec_ref_known(v___x_521_, 1);
v_tag_547_ = 1;
struct lean_results_1 _res = {v_a_546_, v_tag_547_};
return _res;
}
}
}
else
{
lean_dec_ref(v_self_506_);
struct lean_results_1 _res = {v___y_515_, v___y_516_};
return _res;
}
}
else
{
lean_dec_ref(v_self_506_);
struct lean_results_1 _res = {v___y_515_, v___y_516_};
return _res;
}
v___jp_512_:
{
lean_object* v___x_513_; uint8_t v_tag_514_; 
v___x_513_ = lean_box(0);
v_tag_514_ = 0;
struct lean_results_1 _res = {v___x_513_, v_tag_514_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___boxed(lean_object* v_val_549_, lean_object* v_self_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
lean_object* v_res_556_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0(v_val_549_, v_self_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
v_res_556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_556_, 0, _res.v0);
}
lean_dec(v___y_554_);
lean_dec_ref(v___y_553_);
lean_dec(v___y_552_);
lean_dec_ref(v___y_551_);
return v_res_556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg___lam__0(lean_object* v_k_557_, lean_object* v_b_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_){
_start:
{
lean_object* v___x_564_; 
lean_inc(v___y_562_);
lean_inc_ref(v___y_561_);
lean_inc(v___y_560_);
lean_inc_ref(v___y_559_);
v___x_564_ = lean_apply_6(v_k_557_, v_b_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_564_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_564_);
lean_dec_ref(v___x_564_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v_k_565_, lean_object* v_b_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_){
_start:
{
lean_object* v_res_572_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg___lam__0(v_k_565_, v_b_566_, v___y_567_, v___y_568_, v___y_569_, v___y_570_);
v_res_572_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_572_, 0, _res.v0);
}
lean_dec(v___y_570_);
lean_dec_ref(v___y_569_);
lean_dec(v___y_568_);
lean_dec_ref(v___y_567_);
return v_res_572_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg(lean_object* v_name_573_, uint8_t v_bi_574_, lean_object* v_type_575_, lean_object* v_k_576_, uint8_t v_kind_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_){
_start:
{
lean_object* v___f_583_; lean_object* v___y_584_; uint8_t v___y_585_; 
v___f_583_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_583_, 0, v_k_576_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_573_, v_bi_574_, v_type_575_, v___f_583_, v_kind_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_);
v___y_584_ = _res.v0;
v___y_585_ = _res.v1;
}
if (v___y_585_ == 0)
{
struct lean_results_1 _res = {v___y_584_, v___y_585_};
return _res;
}
else
{
uint8_t v_tag_586_; 
v_tag_586_ = 1;
struct lean_results_1 _res = {v___y_584_, v_tag_586_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg___boxed(lean_object* v_name_587_, lean_object* v_bi_588_, lean_object* v_type_589_, lean_object* v_k_590_, lean_object* v_kind_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_){
_start:
{
uint8_t v_bi_boxed_597_; uint8_t v_kind_boxed_598_; lean_object* v_res_599_; 
v_bi_boxed_597_ = lean_unbox(v_bi_588_);
v_kind_boxed_598_ = lean_unbox(v_kind_591_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg(v_name_587_, v_bi_boxed_597_, v_type_589_, v_k_590_, v_kind_boxed_598_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
v_res_599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_599_, 0, _res.v0);
}
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec(v___y_593_);
lean_dec_ref(v___y_592_);
return v_res_599_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2___redArg(lean_object* v_name_600_, lean_object* v_type_601_, lean_object* v_k_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_){
_start:
{
uint8_t v___x_608_; uint8_t v___x_609_; 
v___x_608_ = 0;
v___x_609_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg(v_name_600_, v___x_608_, v_type_601_, v_k_602_, v___x_609_, v___y_603_, v___y_604_, v___y_605_, v___y_606_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2___redArg___boxed(lean_object* v_name_612_, lean_object* v_type_613_, lean_object* v_k_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_){
_start:
{
lean_object* v_res_620_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2___redArg(v_name_612_, v_type_613_, v_k_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_);
v_res_620_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_620_, 0, _res.v0);
}
lean_dec(v___y_618_);
lean_dec_ref(v___y_617_);
lean_dec(v___y_616_);
lean_dec_ref(v___y_615_);
return v_res_620_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f(lean_object* v_structName_624_, lean_object* v_parentStructName_625_, lean_object* v_structType_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_){
_start:
{
lean_object* v___x_632_; lean_object* v_env_633_; lean_object* v___x_634_; 
v___x_632_ = lean_st_ref_get(v_a_630_);
v_env_633_ = lean_ctor_get(v___x_632_, 0);
lean_inc_ref(v_env_633_);
lean_dec(v___x_632_);
v___x_634_ = l_Lean_getPathToBaseStructure_x3f(v_env_633_, v_parentStructName_625_, v_structName_624_);
lean_dec_ref(v_env_633_);
if (lean_obj_tag(v___x_634_) == 1)
{
lean_object* v_val_635_; lean_object* v___f_636_; lean_object* v___x_637_; 
v_val_635_ = lean_ctor_get(v___x_634_, 0);
lean_inc(v_val_635_);
lean_dec_ref_known(v___x_634_, 1);
v___f_636_ = lean_alloc_closure((void*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___lam__0___boxed), 7, 1);
lean_closure_set(v___f_636_, 0, v_val_635_);
v___x_637_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2___redArg(v___x_637_, v_structType_626_, v___f_636_, v_a_627_, v_a_628_, v_a_629_, v_a_630_);
}
else
{
lean_object* v___x_640_; uint8_t v_tag_641_; 
lean_dec(v___x_634_);
lean_dec_ref(v_structType_626_);
v___x_640_ = lean_box(0);
v_tag_641_ = 0;
struct lean_results_1 _res = {v___x_640_, v_tag_641_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f___boxed(lean_object* v_structName_642_, lean_object* v_parentStructName_643_, lean_object* v_structType_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_){
_start:
{
lean_object* v_res_650_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f(v_structName_642_, v_parentStructName_643_, v_structType_644_, v_a_645_, v_a_646_, v_a_647_, v_a_648_);
v_res_650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_650_, 0, _res.v0);
}
lean_dec(v_a_648_);
lean_dec_ref(v_a_647_);
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec(v_parentStructName_643_);
return v_res_650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2(lean_object* v_00_u03b1_651_, lean_object* v_name_652_, uint8_t v_bi_653_, lean_object* v_type_654_, lean_object* v_k_655_, uint8_t v_kind_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___redArg(v_name_652_, v_bi_653_, v_type_654_, v_k_655_, v_kind_656_, v___y_657_, v___y_658_, v___y_659_, v___y_660_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2___boxed(lean_object* v_00_u03b1_664_, lean_object* v_name_665_, lean_object* v_bi_666_, lean_object* v_type_667_, lean_object* v_k_668_, lean_object* v_kind_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_){
_start:
{
uint8_t v_bi_boxed_675_; uint8_t v_kind_boxed_676_; lean_object* v_res_677_; 
v_bi_boxed_675_ = lean_unbox(v_bi_666_);
v_kind_boxed_676_ = lean_unbox(v_kind_669_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2_spec__2(v_00_u03b1_664_, v_name_665_, v_bi_boxed_675_, v_type_667_, v_k_668_, v_kind_boxed_676_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v_res_677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_677_, 0, _res.v0);
}
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
return v_res_677_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2(lean_object* v_00_u03b1_678_, lean_object* v_name_679_, lean_object* v_type_680_, lean_object* v_k_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2___redArg(v_name_679_, v_type_680_, v_k_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2___boxed(lean_object* v_00_u03b1_689_, lean_object* v_name_690_, lean_object* v_type_691_, lean_object* v_k_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_){
_start:
{
lean_object* v_res_698_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__2(v_00_u03b1_689_, v_name_690_, v_type_691_, v_k_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_);
v_res_698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_698_, 0, _res.v0);
}
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
return v_res_698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0___redArg(lean_object* v_e_699_, lean_object* v___y_700_){
_start:
{
uint8_t v___x_702_; 
v___x_702_ = l_Lean_Expr_hasMVar(v_e_699_);
if (v___x_702_ == 0)
{
lean_object* v___x_703_; uint8_t v_tag_704_; 
v___x_703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_703_, 0, v_e_699_);
v_tag_704_ = 0;
struct lean_results_1 _res = {v___x_703_, v_tag_704_};
return _res;
}
else
{
lean_object* v___x_705_; lean_object* v_mctx_706_; lean_object* v___x_707_; lean_object* v_fst_708_; lean_object* v_snd_709_; lean_object* v___x_710_; lean_object* v_cache_711_; lean_object* v_zetaDeltaFVarIds_712_; lean_object* v_postponed_713_; lean_object* v_diag_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_724_; 
v___x_705_ = lean_st_ref_get(v___y_700_);
v_mctx_706_ = lean_ctor_get(v___x_705_, 0);
lean_inc_ref(v_mctx_706_);
lean_dec(v___x_705_);
v___x_707_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_699_, v_mctx_706_);
v_fst_708_ = lean_ctor_get(v___x_707_, 0);
lean_inc(v_fst_708_);
v_snd_709_ = lean_ctor_get(v___x_707_, 1);
lean_inc(v_snd_709_);
lean_dec_ref(v___x_707_);
v___x_710_ = lean_st_ref_take(v___y_700_);
v_cache_711_ = lean_ctor_get(v___x_710_, 1);
v_zetaDeltaFVarIds_712_ = lean_ctor_get(v___x_710_, 2);
v_postponed_713_ = lean_ctor_get(v___x_710_, 3);
v_diag_714_ = lean_ctor_get(v___x_710_, 4);
v_isSharedCheck_724_ = !lean_is_exclusive(v___x_710_);
if (v_isSharedCheck_724_ == 0)
{
lean_object* v_unused_725_; 
v_unused_725_ = lean_ctor_get(v___x_710_, 0);
lean_dec(v_unused_725_);
v___x_716_ = v___x_710_;
v_isShared_717_ = v_isSharedCheck_724_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_diag_714_);
lean_inc(v_postponed_713_);
lean_inc(v_zetaDeltaFVarIds_712_);
lean_inc(v_cache_711_);
lean_dec(v___x_710_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_724_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v___x_719_; 
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v_snd_709_);
v___x_719_ = v___x_716_;
goto v_reusejp_718_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_snd_709_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_cache_711_);
lean_ctor_set(v_reuseFailAlloc_723_, 2, v_zetaDeltaFVarIds_712_);
lean_ctor_set(v_reuseFailAlloc_723_, 3, v_postponed_713_);
lean_ctor_set(v_reuseFailAlloc_723_, 4, v_diag_714_);
v___x_719_ = v_reuseFailAlloc_723_;
goto v_reusejp_718_;
}
v_reusejp_718_:
{
lean_object* v___x_720_; lean_object* v___x_721_; uint8_t v_tag_722_; 
v___x_720_ = lean_st_ref_put(v___y_700_, v___x_719_);
v___x_721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_721_, 0, v_fst_708_);
v_tag_722_ = 0;
struct lean_results_1 _res = {v___x_721_, v_tag_722_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0___redArg___boxed(lean_object* v_e_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v_res_729_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0___redArg(v_e_726_, v___y_727_);
v_res_729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_729_, 0, _res.v0);
}
lean_dec(v___y_727_);
return v_res_729_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0(lean_object* v_e_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0___redArg(v_e_730_, v___y_732_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0___boxed(lean_object* v_e_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_){
_start:
{
lean_object* v_res_744_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0(v_e_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_);
v_res_744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_744_, 0, _res.v0);
}
lean_dec(v___y_742_);
lean_dec_ref(v___y_741_);
lean_dec(v___y_740_);
lean_dec_ref(v___y_739_);
return v_res_744_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1___redArg(lean_object* v_msg_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_){
_start:
{
lean_object* v_ref_751_; lean_object* v___y_752_; uint8_t v___y_753_; lean_object* v___x_754_; uint8_t v_tag_755_; 
v_ref_751_ = lean_ctor_get(v___y_748_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1_spec__1(v_msg_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_);
v___y_752_ = _res.v0;
v___y_753_ = _res.v1;
}
lean_inc(v_ref_751_);
v___x_754_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_754_, 0, v_ref_751_);
lean_ctor_set(v___x_754_, 1, v___y_752_);
v_tag_755_ = 1;
struct lean_results_1 _res = {v___x_754_, v_tag_755_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_msg_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_){
_start:
{
lean_object* v_res_762_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1___redArg(v_msg_756_, v___y_757_, v___y_758_, v___y_759_, v___y_760_);
v_res_762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_762_, 0, _res.v0);
}
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
lean_dec(v___y_758_);
lean_dec_ref(v___y_757_);
return v_res_762_;
}
}
static lean_object* _init_l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__0(void){
_start:
{
lean_object* v___x_763_; 
v___x_763_ = l_instMonadEIO___redArg();
return v___x_763_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3(lean_object* v_msg_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v_toApplicative_776_; lean_object* v___x_778_; uint8_t v_isShared_779_; uint8_t v_isSharedCheck_847_; 
v___x_774_ = lean_obj_once(&l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__0, &l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__0_once, _init_l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__0);
v___x_775_ = l_StateRefT_x27_instMonad___redArg(v___x_774_);
v_toApplicative_776_ = lean_ctor_get(v___x_775_, 0);
v_isSharedCheck_847_ = !lean_is_exclusive(v___x_775_);
if (v_isSharedCheck_847_ == 0)
{
lean_object* v_unused_848_; 
v_unused_848_ = lean_ctor_get(v___x_775_, 1);
lean_dec(v_unused_848_);
v___x_778_ = v___x_775_;
v_isShared_779_ = v_isSharedCheck_847_;
goto v_resetjp_777_;
}
else
{
lean_inc(v_toApplicative_776_);
lean_dec(v___x_775_);
v___x_778_ = lean_box(0);
v_isShared_779_ = v_isSharedCheck_847_;
goto v_resetjp_777_;
}
v_resetjp_777_:
{
lean_object* v_toFunctor_780_; lean_object* v_toSeq_781_; lean_object* v_toSeqLeft_782_; lean_object* v_toSeqRight_783_; lean_object* v___x_785_; uint8_t v_isShared_786_; uint8_t v_isSharedCheck_845_; 
v_toFunctor_780_ = lean_ctor_get(v_toApplicative_776_, 0);
v_toSeq_781_ = lean_ctor_get(v_toApplicative_776_, 2);
v_toSeqLeft_782_ = lean_ctor_get(v_toApplicative_776_, 3);
v_toSeqRight_783_ = lean_ctor_get(v_toApplicative_776_, 4);
v_isSharedCheck_845_ = !lean_is_exclusive(v_toApplicative_776_);
if (v_isSharedCheck_845_ == 0)
{
lean_object* v_unused_846_; 
v_unused_846_ = lean_ctor_get(v_toApplicative_776_, 1);
lean_dec(v_unused_846_);
v___x_785_ = v_toApplicative_776_;
v_isShared_786_ = v_isSharedCheck_845_;
goto v_resetjp_784_;
}
else
{
lean_inc(v_toSeqRight_783_);
lean_inc(v_toSeqLeft_782_);
lean_inc(v_toSeq_781_);
lean_inc(v_toFunctor_780_);
lean_dec(v_toApplicative_776_);
v___x_785_ = lean_box(0);
v_isShared_786_ = v_isSharedCheck_845_;
goto v_resetjp_784_;
}
v_resetjp_784_:
{
lean_object* v___f_787_; lean_object* v___f_788_; lean_object* v___f_789_; lean_object* v___f_790_; lean_object* v___x_791_; lean_object* v___f_792_; lean_object* v___f_793_; lean_object* v___f_794_; lean_object* v___x_796_; 
v___f_787_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__1));
v___f_788_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__2));
lean_inc_ref(v_toFunctor_780_);
v___f_789_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_789_, 0, v_toFunctor_780_);
v___f_790_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_790_, 0, v_toFunctor_780_);
v___x_791_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_791_, 0, v___f_789_);
lean_ctor_set(v___x_791_, 1, v___f_790_);
v___f_792_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_792_, 0, v_toSeqRight_783_);
v___f_793_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_793_, 0, v_toSeqLeft_782_);
v___f_794_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_794_, 0, v_toSeq_781_);
if (v_isShared_786_ == 0)
{
lean_ctor_set(v___x_785_, 4, v___f_792_);
lean_ctor_set(v___x_785_, 3, v___f_793_);
lean_ctor_set(v___x_785_, 2, v___f_794_);
lean_ctor_set(v___x_785_, 1, v___f_787_);
lean_ctor_set(v___x_785_, 0, v___x_791_);
v___x_796_ = v___x_785_;
goto v_reusejp_795_;
}
else
{
lean_object* v_reuseFailAlloc_844_; 
v_reuseFailAlloc_844_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_844_, 0, v___x_791_);
lean_ctor_set(v_reuseFailAlloc_844_, 1, v___f_787_);
lean_ctor_set(v_reuseFailAlloc_844_, 2, v___f_794_);
lean_ctor_set(v_reuseFailAlloc_844_, 3, v___f_793_);
lean_ctor_set(v_reuseFailAlloc_844_, 4, v___f_792_);
v___x_796_ = v_reuseFailAlloc_844_;
goto v_reusejp_795_;
}
v_reusejp_795_:
{
lean_object* v___x_798_; 
if (v_isShared_779_ == 0)
{
lean_ctor_set(v___x_778_, 1, v___f_788_);
lean_ctor_set(v___x_778_, 0, v___x_796_);
v___x_798_ = v___x_778_;
goto v_reusejp_797_;
}
else
{
lean_object* v_reuseFailAlloc_843_; 
v_reuseFailAlloc_843_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_843_, 0, v___x_796_);
lean_ctor_set(v_reuseFailAlloc_843_, 1, v___f_788_);
v___x_798_ = v_reuseFailAlloc_843_;
goto v_reusejp_797_;
}
v_reusejp_797_:
{
lean_object* v___x_799_; lean_object* v_toApplicative_800_; lean_object* v___x_802_; uint8_t v_isShared_803_; uint8_t v_isSharedCheck_841_; 
v___x_799_ = l_StateRefT_x27_instMonad___redArg(v___x_798_);
v_toApplicative_800_ = lean_ctor_get(v___x_799_, 0);
v_isSharedCheck_841_ = !lean_is_exclusive(v___x_799_);
if (v_isSharedCheck_841_ == 0)
{
lean_object* v_unused_842_; 
v_unused_842_ = lean_ctor_get(v___x_799_, 1);
lean_dec(v_unused_842_);
v___x_802_ = v___x_799_;
v_isShared_803_ = v_isSharedCheck_841_;
goto v_resetjp_801_;
}
else
{
lean_inc(v_toApplicative_800_);
lean_dec(v___x_799_);
v___x_802_ = lean_box(0);
v_isShared_803_ = v_isSharedCheck_841_;
goto v_resetjp_801_;
}
v_resetjp_801_:
{
lean_object* v_toFunctor_804_; lean_object* v_toSeq_805_; lean_object* v_toSeqLeft_806_; lean_object* v_toSeqRight_807_; lean_object* v___x_809_; uint8_t v_isShared_810_; uint8_t v_isSharedCheck_839_; 
v_toFunctor_804_ = lean_ctor_get(v_toApplicative_800_, 0);
v_toSeq_805_ = lean_ctor_get(v_toApplicative_800_, 2);
v_toSeqLeft_806_ = lean_ctor_get(v_toApplicative_800_, 3);
v_toSeqRight_807_ = lean_ctor_get(v_toApplicative_800_, 4);
v_isSharedCheck_839_ = !lean_is_exclusive(v_toApplicative_800_);
if (v_isSharedCheck_839_ == 0)
{
lean_object* v_unused_840_; 
v_unused_840_ = lean_ctor_get(v_toApplicative_800_, 1);
lean_dec(v_unused_840_);
v___x_809_ = v_toApplicative_800_;
v_isShared_810_ = v_isSharedCheck_839_;
goto v_resetjp_808_;
}
else
{
lean_inc(v_toSeqRight_807_);
lean_inc(v_toSeqLeft_806_);
lean_inc(v_toSeq_805_);
lean_inc(v_toFunctor_804_);
lean_dec(v_toApplicative_800_);
v___x_809_ = lean_box(0);
v_isShared_810_ = v_isSharedCheck_839_;
goto v_resetjp_808_;
}
v_resetjp_808_:
{
lean_object* v___f_811_; lean_object* v___f_812_; lean_object* v___f_813_; lean_object* v___f_814_; lean_object* v___x_815_; lean_object* v___f_816_; lean_object* v___f_817_; lean_object* v___f_818_; lean_object* v___x_820_; 
v___f_811_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__3));
v___f_812_ = ((lean_object*)(l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___closed__4));
lean_inc_ref(v_toFunctor_804_);
v___f_813_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_813_, 0, v_toFunctor_804_);
v___f_814_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_814_, 0, v_toFunctor_804_);
v___x_815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_815_, 0, v___f_813_);
lean_ctor_set(v___x_815_, 1, v___f_814_);
v___f_816_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_816_, 0, v_toSeqRight_807_);
v___f_817_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_817_, 0, v_toSeqLeft_806_);
v___f_818_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_818_, 0, v_toSeq_805_);
if (v_isShared_810_ == 0)
{
lean_ctor_set(v___x_809_, 4, v___f_816_);
lean_ctor_set(v___x_809_, 3, v___f_817_);
lean_ctor_set(v___x_809_, 2, v___f_818_);
lean_ctor_set(v___x_809_, 1, v___f_811_);
lean_ctor_set(v___x_809_, 0, v___x_815_);
v___x_820_ = v___x_809_;
goto v_reusejp_819_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v___x_815_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v___f_811_);
lean_ctor_set(v_reuseFailAlloc_838_, 2, v___f_818_);
lean_ctor_set(v_reuseFailAlloc_838_, 3, v___f_817_);
lean_ctor_set(v_reuseFailAlloc_838_, 4, v___f_816_);
v___x_820_ = v_reuseFailAlloc_838_;
goto v_reusejp_819_;
}
v_reusejp_819_:
{
lean_object* v___x_822_; 
if (v_isShared_803_ == 0)
{
lean_ctor_set(v___x_802_, 1, v___f_812_);
lean_ctor_set(v___x_802_, 0, v___x_820_);
v___x_822_ = v___x_802_;
goto v_reusejp_821_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v___x_820_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v___f_812_);
v___x_822_ = v_reuseFailAlloc_837_;
goto v_reusejp_821_;
}
v_reusejp_821_:
{
lean_object* v___f_823_; lean_object* v___f_824_; lean_object* v___f_825_; lean_object* v___f_826_; lean_object* v___f_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_13829__overap_835_; lean_object* v___x_836_; 
lean_inc_ref_n(v___x_822_, 6);
v___f_823_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__1), 5, 1);
lean_closure_set(v___f_823_, 0, v___x_822_);
v___f_824_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__3), 5, 1);
lean_closure_set(v___f_824_, 0, v___x_822_);
v___f_825_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__6), 5, 1);
lean_closure_set(v___f_825_, 0, v___x_822_);
v___f_826_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__9), 5, 1);
lean_closure_set(v___f_826_, 0, v___x_822_);
v___f_827_ = lean_alloc_closure((void*)(l_OptionT_instMonad___redArg___lam__11), 5, 1);
lean_closure_set(v___f_827_, 0, v___x_822_);
v___x_828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_828_, 0, v___f_823_);
lean_ctor_set(v___x_828_, 1, v___f_824_);
v___x_829_ = lean_alloc_closure((void*)(l_OptionT_pure), 4, 2);
lean_closure_set(v___x_829_, 0, lean_box(0));
lean_closure_set(v___x_829_, 1, v___x_822_);
v___x_830_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_830_, 0, v___x_828_);
lean_ctor_set(v___x_830_, 1, v___x_829_);
lean_ctor_set(v___x_830_, 2, v___f_825_);
lean_ctor_set(v___x_830_, 3, v___f_826_);
lean_ctor_set(v___x_830_, 4, v___f_827_);
v___x_831_ = lean_alloc_closure((void*)(l_OptionT_bind), 6, 2);
lean_closure_set(v___x_831_, 0, lean_box(0));
lean_closure_set(v___x_831_, 1, v___x_822_);
v___x_832_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_832_, 0, v___x_830_);
lean_ctor_set(v___x_832_, 1, v___x_831_);
v___x_833_ = lean_box(0);
v___x_834_ = l_instInhabitedOfMonad___redArg(v___x_832_, v___x_833_);
v___x_13829__overap_835_ = lean_panic_fn_borrowed(v___x_834_, v_msg_768_);
lean_dec(v___x_834_);
lean_inc(v___y_772_);
lean_inc_ref(v___y_771_);
lean_inc(v___y_770_);
lean_inc_ref(v___y_769_);
v___x_836_ = lean_apply_5(v___x_13829__overap_835_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_836_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_836_);
lean_dec_ref(v___x_836_);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3___boxed(lean_object* v_msg_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_){
_start:
{
lean_object* v_res_855_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3(v_msg_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_);
v_res_855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_855_, 0, _res.v0);
}
lean_dec(v___y_853_);
lean_dec_ref(v___y_852_);
lean_dec(v___y_851_);
lean_dec_ref(v___y_850_);
return v_res_855_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__1(void){
_start:
{
lean_object* v___x_857_; lean_object* v___x_858_; 
v___x_857_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__0));
v___x_858_ = l_Lean_stringToMessageData(v___x_857_);
return v___x_858_;
}
}
static lean_object* _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__5(void){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; 
v___x_862_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__4));
v___x_863_ = lean_unsigned_to_nat(11u);
v___x_864_ = lean_unsigned_to_nat(122u);
v___x_865_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__3));
v___x_866_ = ((lean_object*)(l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__2));
v___x_867_ = l_mkPanicMessageWithDecl(v___x_866_, v___x_865_, v___x_864_, v___x_863_, v___x_862_);
return v___x_867_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2(lean_object* v_constName_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
lean_object* v___x_883_; lean_object* v_env_884_; uint8_t v___x_885_; lean_object* v___x_886_; 
v___x_883_ = lean_st_ref_get(v___y_872_);
v_env_884_ = lean_ctor_get(v___x_883_, 0);
lean_inc_ref(v_env_884_);
lean_dec(v___x_883_);
v___x_885_ = 0;
v___x_886_ = l_Lean_Environment_findAsync_x3f(v_env_884_, v_constName_868_, v___x_885_);
lean_dec_ref(v_env_884_);
if (lean_obj_tag(v___x_886_) == 1)
{
lean_object* v_val_887_; lean_object* v___x_889_; uint8_t v_isShared_890_; uint8_t v_isSharedCheck_906_; 
v_val_887_ = lean_ctor_get(v___x_886_, 0);
v_isSharedCheck_906_ = !lean_is_exclusive(v___x_886_);
if (v_isSharedCheck_906_ == 0)
{
v___x_889_ = v___x_886_;
v_isShared_890_ = v_isSharedCheck_906_;
goto v_resetjp_888_;
}
else
{
lean_inc(v_val_887_);
lean_dec(v___x_886_);
v___x_889_ = lean_box(0);
v_isShared_890_ = v_isSharedCheck_906_;
goto v_resetjp_888_;
}
v_resetjp_888_:
{
uint8_t v_kind_891_; 
v_kind_891_ = lean_ctor_get_uint8(v_val_887_, sizeof(void*)*3);
if (v_kind_891_ == 6)
{
lean_object* v___x_892_; 
v___x_892_ = l_Lean_AsyncConstantInfo_toConstantInfo(v_val_887_);
if (lean_ptr_tag(v___x_892_) == 6)
{
lean_object* v_val_893_; lean_object* v___x_895_; 
lean_dec(v_constName_868_);
v_val_893_ = lean_ctor_get(v___x_892_, 0);
lean_inc_ref(v_val_893_);
lean_dec_ref_known(v___x_892_, 1);
if (v_isShared_890_ == 0)
{
lean_ctor_set(v___x_889_, 0, v_val_893_);
v___x_895_ = v___x_889_;
goto v_reusejp_894_;
}
else
{
lean_object* v_reuseFailAlloc_897_; 
v_reuseFailAlloc_897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_897_, 0, v_val_893_);
v___x_895_ = v_reuseFailAlloc_897_;
goto v_reusejp_894_;
}
v_reusejp_894_:
{
uint8_t v_tag_896_; 
v_tag_896_ = 0;
struct lean_results_1 _res = {v___x_895_, v_tag_896_};
return _res;
}
}
else
{
lean_object* v___x_898_; lean_object* v___y_899_; uint8_t v___y_900_; 
lean_dec_ref(v___x_892_);
lean_del_object(v___x_889_);
v___x_898_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__5, &l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__5_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__5);
{
struct lean_results_1 _res = l_panic___at___00Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2_spec__3(v___x_898_, v___y_869_, v___y_870_, v___y_871_, v___y_872_);
v___y_899_ = _res.v0;
v___y_900_ = _res.v1;
}
if (v___y_900_ == 0)
{
if (!lean_is_scalar(v___y_899_))
{
lean_object* v_val_903_; 
v_val_903_ = lean_ctor_get(v___y_899_, 0);
lean_inc(v_val_903_);
lean_dec_ref_known(v___y_899_, 1);
if (!lean_is_scalar(v_val_903_))
{
uint8_t v_tag_904_; 
lean_dec(v_constName_868_);
v_tag_904_ = 0;
struct lean_results_1 _res = {v_val_903_, v_tag_904_};
return _res;
}
else
{
goto v___jp_874_;
}
}
else
{
lean_object* v___x_901_; uint8_t v_tag_902_; 
lean_dec(v_constName_868_);
v___x_901_ = lean_box(0);
v_tag_902_ = 0;
struct lean_results_1 _res = {v___x_901_, v_tag_902_};
return _res;
}
}
else
{
uint8_t v_tag_905_; 
lean_dec(v_constName_868_);
v_tag_905_ = 1;
struct lean_results_1 _res = {v___y_899_, v_tag_905_};
return _res;
}
}
}
else
{
lean_del_object(v___x_889_);
lean_dec(v_val_887_);
goto v___jp_874_;
}
}
}
else
{
lean_dec(v___x_886_);
goto v___jp_874_;
}
v___jp_874_:
{
lean_object* v___x_875_; uint8_t v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; 
v___x_875_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_876_ = 0;
v___x_877_ = l_Lean_MessageData_ofConstName(v_constName_868_, v___x_876_);
v___x_878_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_878_, 0, v___x_875_);
lean_ctor_set(v___x_878_, 1, v___x_877_);
v___x_879_ = lean_obj_once(&l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__1, &l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__1_once, _init_l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___closed__1);
v___x_880_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_878_);
lean_ctor_set(v___x_880_, 1, v___x_879_);
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1___redArg(v___x_880_, v___y_869_, v___y_870_, v___y_871_, v___y_872_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2___boxed(lean_object* v_constName_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_){
_start:
{
lean_object* v_res_913_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2(v_constName_907_, v___y_908_, v___y_909_, v___y_910_, v___y_911_);
v_res_913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_913_, 0, _res.v0);
}
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
return v_res_913_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___closed__1(void){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_915_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___closed__0));
v___x_916_ = l_Lean_stringToMessageData(v___x_915_);
return v___x_916_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1(lean_object* v_constName_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_){
_start:
{
lean_object* v___x_923_; lean_object* v_env_924_; lean_object* v___x_925_; 
v___x_923_ = lean_st_ref_get(v___y_921_);
v_env_924_ = lean_ctor_get(v___x_923_, 0);
lean_inc_ref(v_env_924_);
lean_dec(v___x_923_);
v___x_925_ = l_Lean_isInductiveCore_x3f(v_env_924_, v_constName_917_);
lean_dec_ref(v_env_924_);
if (!lean_is_scalar(v___x_925_))
{
uint8_t v_tag_934_; 
lean_dec(v_constName_917_);
v_tag_934_ = 0;
struct lean_results_1 _res = {v___x_925_, v_tag_934_};
return _res;
}
else
{
lean_object* v___x_926_; uint8_t v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_926_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_927_ = 0;
v___x_928_ = l_Lean_MessageData_ofConstName(v_constName_917_, v___x_927_);
v___x_929_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_929_, 0, v___x_926_);
lean_ctor_set(v___x_929_, 1, v___x_928_);
v___x_930_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___closed__1, &l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___closed__1);
v___x_931_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_929_);
lean_ctor_set(v___x_931_, 1, v___x_930_);
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1___redArg(v___x_931_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1___boxed(lean_object* v_constName_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_){
_start:
{
lean_object* v_res_941_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1(v_constName_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_);
v_res_941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_941_, 0, _res.v0);
}
lean_dec(v___y_939_);
lean_dec_ref(v___y_938_);
lean_dec(v___y_937_);
lean_dec_ref(v___y_936_);
return v_res_941_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3___redArg(lean_object* v_declName_942_, lean_object* v_e_943_, lean_object* v_upperBound_944_, lean_object* v___x_945_, lean_object* v_us_946_, lean_object* v___x_947_, lean_object* v_a_948_, lean_object* v_b_949_){
_start:
{
lean_object* v___y_952_; uint8_t v___x_960_; 
v___x_960_ = lean_nat_dec_lt(v_a_948_, v_upperBound_944_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; uint8_t v_tag_962_; 
lean_dec(v_a_948_);
lean_dec(v_us_946_);
lean_dec_ref(v_e_943_);
lean_dec(v_declName_942_);
v___x_961_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_961_, 0, v_b_949_);
v_tag_962_ = 0;
struct lean_results_1 _res = {v___x_961_, v_tag_962_};
return _res;
}
else
{
if (!lean_is_scalar(v___x_945_))
{
lean_object* v_val_963_; lean_object* v___x_964_; 
v_val_963_ = lean_ctor_get(v___x_945_, 0);
v___x_964_ = l_Lean_StructureInfo_getProjFn_x3f(v_val_963_, v_a_948_);
if (!lean_is_scalar(v___x_964_))
{
lean_object* v_val_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; 
v_val_965_ = lean_ctor_get(v___x_964_, 0);
lean_inc(v_val_965_);
lean_dec_ref_known(v___x_964_, 1);
lean_inc(v_us_946_);
v___x_966_ = l_Lean_mkConst(v_val_965_, v_us_946_);
v___x_967_ = l_Lean_mkAppN(v___x_966_, v___x_947_);
lean_inc_ref(v_e_943_);
v___x_968_ = l_Lean_Expr_app___override(v___x_967_, v_e_943_);
v___y_952_ = v___x_968_;
goto v___jp_951_;
}
else
{
goto v___jp_958_;
}
}
else
{
goto v___jp_958_;
}
}
v___jp_951_:
{
lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_953_ = l_Lean_Expr_app___override(v_b_949_, v___y_952_);
v___x_954_ = lean_unsigned_to_nat(1u);
v___x_955_ = lean_nat_add(v_a_948_, v___x_954_);
lean_dec(v_a_948_);
v_a_948_ = v___x_955_;
v_b_949_ = v___x_953_;
goto _start;
}
v___jp_958_:
{
lean_object* v___x_959_; 
lean_inc_ref(v_e_943_);
lean_inc(v_a_948_);
lean_inc(v_declName_942_);
v___x_959_ = l_Lean_mkProj(v_declName_942_, v_a_948_, v_e_943_);
v___y_952_ = v___x_959_;
goto v___jp_951_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3___redArg___boxed(lean_object* v_declName_969_, lean_object* v_e_970_, lean_object* v_upperBound_971_, lean_object* v___x_972_, lean_object* v_us_973_, lean_object* v___x_974_, lean_object* v_a_975_, lean_object* v_b_976_, lean_object* v___y_977_){
_start:
{
lean_object* v_res_978_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3___redArg(v_declName_969_, v_e_970_, v_upperBound_971_, v___x_972_, v_us_973_, v___x_974_, v_a_975_, v_b_976_);
v_res_978_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_978_, 0, _res.v0);
}
lean_dec_ref(v___x_974_);
lean_dec(v___x_972_);
lean_dec(v_upperBound_971_);
return v_res_978_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f(lean_object* v_e_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_){
_start:
{
lean_object* v___y_985_; uint8_t v___y_986_; 
lean_inc_ref(v_e_979_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_e_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_);
v___y_985_ = _res.v0;
v___y_986_ = _res.v1;
}
if (v___y_986_ == 0)
{
if (!lean_is_scalar(v___y_985_))
{
lean_object* v___x_1043_; uint8_t v_tag_1044_; 
lean_dec_ref_known(v___y_985_, 1);
lean_dec_ref(v_e_979_);
v___x_1043_ = lean_box(0);
v_tag_1044_ = 0;
struct lean_results_1 _res = {v___x_1043_, v_tag_1044_};
return _res;
}
else
{
lean_object* v___x_987_; 
lean_inc_ref(v_e_979_);
v___x_987_ = lean_infer_type(v_e_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_);
if (lean_ptr_tag(v___x_987_) == 0)
{
lean_object* v_a_988_; lean_object* v___x_989_; 
v_a_988_ = lean_ctor_get(v___x_987_, 0);
lean_inc(v_a_988_);
lean_dec_ref_known(v___x_987_, 1);
v___x_989_ = lean_whnf(v_a_988_, v_a_980_, v_a_981_, v_a_982_, v_a_983_);
if (lean_ptr_tag(v___x_989_) == 0)
{
lean_object* v_a_990_; lean_object* v___y_991_; uint8_t v___y_992_; lean_object* v_val_993_; lean_object* v___x_994_; 
v_a_990_ = lean_ctor_get(v___x_989_, 0);
lean_inc(v_a_990_);
lean_dec_ref_known(v___x_989_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__0___redArg(v_a_990_, v_a_981_);
v___y_991_ = _res.v0;
v___y_992_ = _res.v1;
}
v_val_993_ = lean_ctor_get(v___y_991_, 0);
lean_inc(v_val_993_);
lean_dec(v___y_991_);
v___x_994_ = l_Lean_Expr_getAppFn(v_val_993_);
if (lean_ptr_tag(v___x_994_) == 4)
{
lean_object* v_declName_995_; lean_object* v_us_996_; lean_object* v___x_997_; lean_object* v_env_998_; uint8_t v___x_999_; 
v_declName_995_ = lean_ctor_get(v___x_994_, 0);
lean_inc_n(v_declName_995_, 2);
v_us_996_ = lean_ctor_get(v___x_994_, 1);
lean_inc(v_us_996_);
lean_dec_ref_known(v___x_994_, 2);
v___x_997_ = lean_st_ref_get(v_a_983_);
v_env_998_ = lean_ctor_get(v___x_997_, 0);
lean_inc_ref(v_env_998_);
lean_dec(v___x_997_);
v___x_999_ = l_Lean_isStructure(v_env_998_, v_declName_995_);
if (v___x_999_ == 0)
{
lean_object* v___x_1000_; uint8_t v_tag_1001_; 
lean_dec_ref(v_env_998_);
lean_dec(v_us_996_);
lean_dec(v_declName_995_);
lean_dec(v_val_993_);
lean_dec_ref(v_e_979_);
v___x_1000_ = lean_box(0);
v_tag_1001_ = 0;
struct lean_results_1 _res = {v___x_1000_, v_tag_1001_};
return _res;
}
else
{
uint8_t v___x_1002_; 
v___x_1002_ = l_Lean_hasEta(v_env_998_, v_declName_995_);
if (v___x_1002_ == 0)
{
lean_object* v___x_1003_; uint8_t v_tag_1004_; 
lean_dec_ref(v_env_998_);
lean_dec(v_us_996_);
lean_dec(v_declName_995_);
lean_dec(v_val_993_);
lean_dec_ref(v_e_979_);
v___x_1003_ = lean_box(0);
v_tag_1004_ = 0;
struct lean_results_1 _res = {v___x_1003_, v_tag_1004_};
return _res;
}
else
{
lean_object* v___y_1005_; uint8_t v___y_1006_; 
lean_inc(v_declName_995_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1(v_declName_995_, v_a_980_, v_a_981_, v_a_982_, v_a_983_);
v___y_1005_ = _res.v0;
v___y_1006_ = _res.v1;
}
if (v___y_1006_ == 0)
{
if (!lean_is_scalar(v___y_1005_))
{
lean_object* v_val_1009_; lean_object* v_ctors_1010_; lean_object* v___x_1011_; 
v_val_1009_ = lean_ctor_get(v___y_1005_, 0);
lean_inc(v_val_1009_);
lean_dec_ref_known(v___y_1005_, 1);
v_ctors_1010_ = lean_ctor_get(v_val_1009_, 4);
lean_inc(v_ctors_1010_);
lean_dec(v_val_1009_);
v___x_1011_ = l_List_head_x3f___redArg(v_ctors_1010_);
lean_dec(v_ctors_1010_);
if (lean_obj_tag(v___x_1011_) == 1)
{
lean_object* v_val_1012_; lean_object* v___y_1013_; uint8_t v___y_1014_; 
v_val_1012_ = lean_ctor_get(v___x_1011_, 0);
lean_inc_n(v_val_1012_, 2);
lean_dec_ref_known(v___x_1011_, 1);
{
struct lean_results_1 _res = l_Lean_getConstInfoCtor___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__2(v_val_1012_, v_a_980_, v_a_981_, v_a_982_, v_a_983_);
v___y_1013_ = _res.v0;
v___y_1014_ = _res.v1;
}
if (v___y_1014_ == 0)
{
if (!lean_is_scalar(v___y_1013_))
{
lean_object* v_val_1017_; lean_object* v___y_1019_; uint8_t v___x_1029_; 
v_val_1017_ = lean_ctor_get(v___y_1013_, 0);
lean_inc(v_val_1017_);
lean_dec_ref_known(v___y_1013_, 1);
v___x_1029_ = l_Lean_Expr_isApp(v_val_993_);
if (v___x_1029_ == 0)
{
lean_object* v___x_1030_; 
lean_dec(v_val_993_);
v___x_1030_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__0));
v___y_1019_ = v___x_1030_;
goto v___jp_1018_;
}
else
{
lean_object* v___x_1031_; lean_object* v___x_1032_; 
v___x_1031_ = l_Lean_Expr_getAppNumArgs(v_val_993_);
v___x_1032_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1031_, v_val_993_);
lean_dec(v_val_993_);
lean_dec(v___x_1031_);
v___y_1019_ = v___x_1032_;
goto v___jp_1018_;
}
v___jp_1018_:
{
lean_object* v_numParams_1020_; lean_object* v_numFields_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___y_1027_; uint8_t v___y_1028_; 
v_numParams_1020_ = lean_ctor_get(v_val_1017_, 3);
lean_inc(v_numParams_1020_);
v_numFields_1021_ = lean_ctor_get(v_val_1017_, 4);
lean_inc(v_numFields_1021_);
lean_dec(v_val_1017_);
v___x_1022_ = lean_unsigned_to_nat(0u);
v___x_1023_ = l_Array_shrink___redArg(v___y_1019_, v_numParams_1020_);
lean_dec(v_numParams_1020_);
lean_inc(v_us_996_);
v___x_1024_ = l_Lean_mkConst(v_val_1012_, v_us_996_);
v___x_1025_ = l_Lean_mkAppN(v___x_1024_, v___x_1023_);
lean_inc(v_declName_995_);
v___x_1026_ = l_Lean_getStructureInfo_x3f(v_env_998_, v_declName_995_);
lean_dec_ref(v_env_998_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3___redArg(v_declName_995_, v_e_979_, v_numFields_1021_, v___x_1026_, v_us_996_, v___x_1023_, v___x_1022_, v___x_1025_);
v___y_1027_ = _res.v0;
v___y_1028_ = _res.v1;
}
lean_dec_ref(v___x_1023_);
lean_dec(v___x_1026_);
lean_dec(v_numFields_1021_);
struct lean_results_1 _res = {v___y_1027_, v___y_1028_};
return _res;
}
}
else
{
lean_object* v___x_1015_; uint8_t v_tag_1016_; 
lean_dec(v_val_1012_);
lean_dec_ref(v_env_998_);
lean_dec(v_us_996_);
lean_dec(v_declName_995_);
lean_dec(v_val_993_);
lean_dec_ref(v_e_979_);
v___x_1015_ = lean_box(0);
v_tag_1016_ = 0;
struct lean_results_1 _res = {v___x_1015_, v_tag_1016_};
return _res;
}
}
else
{
uint8_t v_tag_1033_; 
lean_dec(v_val_1012_);
lean_dec_ref(v_env_998_);
lean_dec(v_us_996_);
lean_dec(v_declName_995_);
lean_dec(v_val_993_);
lean_dec_ref(v_e_979_);
v_tag_1033_ = 1;
struct lean_results_1 _res = {v___y_1013_, v_tag_1033_};
return _res;
}
}
else
{
lean_object* v___x_1034_; uint8_t v_tag_1035_; 
lean_dec(v___x_1011_);
lean_dec_ref(v_env_998_);
lean_dec(v_us_996_);
lean_dec(v_declName_995_);
lean_dec(v_val_993_);
lean_dec_ref(v_e_979_);
v___x_1034_ = lean_box(0);
v_tag_1035_ = 0;
struct lean_results_1 _res = {v___x_1034_, v_tag_1035_};
return _res;
}
}
else
{
lean_object* v___x_1007_; uint8_t v_tag_1008_; 
lean_dec_ref(v_env_998_);
lean_dec(v_us_996_);
lean_dec(v_declName_995_);
lean_dec(v_val_993_);
lean_dec_ref(v_e_979_);
v___x_1007_ = lean_box(0);
v_tag_1008_ = 0;
struct lean_results_1 _res = {v___x_1007_, v_tag_1008_};
return _res;
}
}
else
{
uint8_t v_tag_1036_; 
lean_dec_ref(v_env_998_);
lean_dec(v_us_996_);
lean_dec(v_declName_995_);
lean_dec(v_val_993_);
lean_dec_ref(v_e_979_);
v_tag_1036_ = 1;
struct lean_results_1 _res = {v___y_1005_, v_tag_1036_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1037_; uint8_t v_tag_1038_; 
lean_dec_ref(v___x_994_);
lean_dec(v_val_993_);
lean_dec_ref(v_e_979_);
v___x_1037_ = lean_box(0);
v_tag_1038_ = 0;
struct lean_results_1 _res = {v___x_1037_, v_tag_1038_};
return _res;
}
}
else
{
lean_object* v_a_1039_; uint8_t v_tag_1040_; 
lean_dec_ref(v_e_979_);
v_a_1039_ = lean_ctor_get(v___x_989_, 0);
lean_inc(v_a_1039_);
lean_dec_ref_known(v___x_989_, 1);
v_tag_1040_ = 1;
struct lean_results_1 _res = {v_a_1039_, v_tag_1040_};
return _res;
}
}
else
{
lean_object* v_a_1041_; uint8_t v_tag_1042_; 
lean_dec_ref(v_e_979_);
v_a_1041_ = lean_ctor_get(v___x_987_, 0);
lean_inc(v_a_1041_);
lean_dec_ref_known(v___x_987_, 1);
v_tag_1042_ = 1;
struct lean_results_1 _res = {v_a_1041_, v_tag_1042_};
return _res;
}
}
}
else
{
uint8_t v_tag_1045_; 
lean_dec_ref(v_e_979_);
v_tag_1045_ = 1;
struct lean_results_1 _res = {v___y_985_, v_tag_1045_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f___boxed(lean_object* v_e_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_){
_start:
{
lean_object* v_res_1052_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f(v_e_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_);
v_res_1052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1052_, 0, _res.v0);
}
lean_dec(v_a_1050_);
lean_dec_ref(v_a_1049_);
lean_dec(v_a_1048_);
lean_dec_ref(v_a_1047_);
return v_res_1052_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3(lean_object* v_declName_1053_, lean_object* v_e_1054_, lean_object* v_upperBound_1055_, lean_object* v___x_1056_, lean_object* v_us_1057_, lean_object* v___x_1058_, lean_object* v_inst_1059_, lean_object* v_R_1060_, lean_object* v_a_1061_, lean_object* v_b_1062_, lean_object* v_c_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3___redArg(v_declName_1053_, v_e_1054_, v_upperBound_1055_, v___x_1056_, v_us_1057_, v___x_1058_, v_a_1061_, v_b_1062_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3___boxed(lean_object* v_declName_1071_, lean_object* v_e_1072_, lean_object* v_upperBound_1073_, lean_object* v___x_1074_, lean_object* v_us_1075_, lean_object* v___x_1076_, lean_object* v_inst_1077_, lean_object* v_R_1078_, lean_object* v_a_1079_, lean_object* v_b_1080_, lean_object* v_c_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_){
_start:
{
lean_object* v_res_1087_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__3(v_declName_1071_, v_e_1072_, v_upperBound_1073_, v___x_1074_, v_us_1075_, v___x_1076_, v_inst_1077_, v_R_1078_, v_a_1079_, v_b_1080_, v_c_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
v_res_1087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1087_, 0, _res.v0);
}
lean_dec(v___y_1085_);
lean_dec_ref(v___y_1084_);
lean_dec(v___y_1083_);
lean_dec_ref(v___y_1082_);
lean_dec_ref(v___x_1076_);
lean_dec(v___x_1074_);
lean_dec(v_upperBound_1073_);
return v_res_1087_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1(lean_object* v_00_u03b1_1088_, lean_object* v_msg_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
return l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1___redArg(v_msg_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1___boxed(lean_object* v_00_u03b1_1097_, lean_object* v_msg_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
lean_object* v_res_1104_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_getConstInfoInduct___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f_spec__1_spec__1(v_00_u03b1_1097_, v_msg_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_);
v_res_1104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1104_, 0, _res.v0);
}
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
return v_res_1104_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(lean_object* v_opts_1105_, lean_object* v_opt_1106_){
_start:
{
lean_object* v_name_1107_; lean_object* v_defValue_1108_; lean_object* v_map_1109_; lean_object* v___x_1110_; 
v_name_1107_ = lean_ctor_get(v_opt_1106_, 0);
v_defValue_1108_ = lean_ctor_get(v_opt_1106_, 1);
v_map_1109_ = lean_ctor_get(v_opts_1105_, 0);
v___x_1110_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1109_, v_name_1107_);
if (!lean_is_scalar(v___x_1110_))
{
lean_object* v_val_1112_; 
v_val_1112_ = lean_ctor_get(v___x_1110_, 0);
lean_inc(v_val_1112_);
lean_dec_ref_known(v___x_1110_, 1);
if (lean_obj_tag(v_val_1112_) == 1)
{
uint8_t v_v_1113_; 
v_v_1113_ = lean_ctor_get_uint8(v_val_1112_, 0);
lean_dec_ref_known(v_val_1112_, 0);
return v_v_1113_;
}
else
{
uint8_t v___x_1114_; 
lean_dec(v_val_1112_);
v___x_1114_ = lean_unbox(v_defValue_1108_);
return v___x_1114_;
}
}
else
{
uint8_t v___x_1111_; 
v___x_1111_ = lean_unbox(v_defValue_1108_);
return v___x_1111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0___boxed(lean_object* v_opts_1115_, lean_object* v_opt_1116_){
_start:
{
uint8_t v_res_1117_; lean_object* v_r_1118_; 
v_res_1117_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v_opts_1115_, v_opt_1116_);
lean_dec_ref(v_opt_1116_);
lean_dec_ref(v_opts_1115_);
v_r_1118_ = lean_box(v_res_1117_);
return v_r_1118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg(lean_object* v_kind_1119_, lean_object* v___y_1120_){
_start:
{
lean_object* v___x_1122_; lean_object* v_auxDeclNGen_1123_; lean_object* v___x_1124_; lean_object* v_env_1125_; lean_object* v___x_1126_; lean_object* v_fst_1127_; lean_object* v_snd_1128_; lean_object* v___x_1129_; lean_object* v_env_1130_; lean_object* v_nextMacroScope_1131_; lean_object* v_ngen_1132_; lean_object* v_traceState_1133_; lean_object* v_cache_1134_; lean_object* v_recordedDeps_1135_; lean_object* v_messages_1136_; lean_object* v_infoState_1137_; lean_object* v_snapshotTasks_1138_; lean_object* v___x_1140_; uint8_t v_isShared_1141_; uint8_t v_isSharedCheck_1147_; 
v___x_1122_ = lean_st_ref_get(v___y_1120_);
v_auxDeclNGen_1123_ = lean_ctor_get(v___x_1122_, 3);
lean_inc_ref(v_auxDeclNGen_1123_);
lean_dec(v___x_1122_);
v___x_1124_ = lean_st_ref_get(v___y_1120_);
v_env_1125_ = lean_ctor_get(v___x_1124_, 0);
lean_inc_ref(v_env_1125_);
lean_dec(v___x_1124_);
v___x_1126_ = l_Lean_DeclNameGenerator_mkUniqueName(v_env_1125_, v_auxDeclNGen_1123_, v_kind_1119_);
v_fst_1127_ = lean_ctor_get(v___x_1126_, 0);
lean_inc(v_fst_1127_);
v_snd_1128_ = lean_ctor_get(v___x_1126_, 1);
lean_inc(v_snd_1128_);
lean_dec_ref(v___x_1126_);
v___x_1129_ = lean_st_ref_take(v___y_1120_);
v_env_1130_ = lean_ctor_get(v___x_1129_, 0);
v_nextMacroScope_1131_ = lean_ctor_get(v___x_1129_, 1);
v_ngen_1132_ = lean_ctor_get(v___x_1129_, 2);
v_traceState_1133_ = lean_ctor_get(v___x_1129_, 4);
v_cache_1134_ = lean_ctor_get(v___x_1129_, 5);
v_recordedDeps_1135_ = lean_ctor_get(v___x_1129_, 6);
v_messages_1136_ = lean_ctor_get(v___x_1129_, 7);
v_infoState_1137_ = lean_ctor_get(v___x_1129_, 8);
v_snapshotTasks_1138_ = lean_ctor_get(v___x_1129_, 9);
v_isSharedCheck_1147_ = !lean_is_exclusive(v___x_1129_);
if (v_isSharedCheck_1147_ == 0)
{
lean_object* v_unused_1148_; 
v_unused_1148_ = lean_ctor_get(v___x_1129_, 3);
lean_dec(v_unused_1148_);
v___x_1140_ = v___x_1129_;
v_isShared_1141_ = v_isSharedCheck_1147_;
goto v_resetjp_1139_;
}
else
{
lean_inc(v_snapshotTasks_1138_);
lean_inc(v_infoState_1137_);
lean_inc(v_messages_1136_);
lean_inc(v_recordedDeps_1135_);
lean_inc(v_cache_1134_);
lean_inc(v_traceState_1133_);
lean_inc(v_ngen_1132_);
lean_inc(v_nextMacroScope_1131_);
lean_inc(v_env_1130_);
lean_dec(v___x_1129_);
v___x_1140_ = lean_box(0);
v_isShared_1141_ = v_isSharedCheck_1147_;
goto v_resetjp_1139_;
}
v_resetjp_1139_:
{
lean_object* v___x_1143_; 
if (v_isShared_1141_ == 0)
{
lean_ctor_set(v___x_1140_, 3, v_snd_1128_);
v___x_1143_ = v___x_1140_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v_env_1130_);
lean_ctor_set(v_reuseFailAlloc_1146_, 1, v_nextMacroScope_1131_);
lean_ctor_set(v_reuseFailAlloc_1146_, 2, v_ngen_1132_);
lean_ctor_set(v_reuseFailAlloc_1146_, 3, v_snd_1128_);
lean_ctor_set(v_reuseFailAlloc_1146_, 4, v_traceState_1133_);
lean_ctor_set(v_reuseFailAlloc_1146_, 5, v_cache_1134_);
lean_ctor_set(v_reuseFailAlloc_1146_, 6, v_recordedDeps_1135_);
lean_ctor_set(v_reuseFailAlloc_1146_, 7, v_messages_1136_);
lean_ctor_set(v_reuseFailAlloc_1146_, 8, v_infoState_1137_);
lean_ctor_set(v_reuseFailAlloc_1146_, 9, v_snapshotTasks_1138_);
v___x_1143_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
lean_object* v___x_1144_; uint8_t v_tag_1145_; 
v___x_1144_ = lean_st_ref_put(v___y_1120_, v___x_1143_);
v_tag_1145_ = 0;
struct lean_results_1 _res = {v_fst_1127_, v_tag_1145_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg___boxed(lean_object* v_kind_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_){
_start:
{
lean_object* v_res_1152_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg(v_kind_1149_, v___y_1150_);
v_res_1152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1152_, 0, _res.v0);
}
lean_dec(v___y_1150_);
return v_res_1152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1(lean_object* v_kind_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
return l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg(v_kind_1153_, v___y_1157_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___boxed(lean_object* v_kind_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_){
_start:
{
lean_object* v_res_1167_; 
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1(v_kind_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_);
v_res_1167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1167_, 0, _res.v0);
}
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
lean_dec(v___y_1163_);
lean_dec_ref(v___y_1162_);
return v_res_1167_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1168_; 
v___x_1168_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1168_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1169_; lean_object* v___x_1170_; 
v___x_1169_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0);
v___x_1170_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1170_, 0, v___x_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg(){
_start:
{
lean_object* v___x_1172_; 
v___x_1172_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__1);
return v___x_1172_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___boxed(lean_object* v___dummy_1173_){
_start:
{
lean_object* v_res_1174_; 
v_res_1174_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg();
return v_res_1174_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0(void){
_start:
{
lean_object* v___x_1175_; 
v___x_1175_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg();
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5(lean_object* v_00_u03b2_1176_){
_start:
{
lean_object* v___x_1177_; 
v___x_1177_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0);
return v___x_1177_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___redArg(lean_object* v_e_1178_, lean_object* v___y_1179_){
_start:
{
uint8_t v___x_1181_; 
v___x_1181_ = l_Lean_Expr_hasMVar(v_e_1178_);
if (v___x_1181_ == 0)
{
uint8_t v_tag_1182_; 
v_tag_1182_ = 0;
struct lean_results_1 _res = {v_e_1178_, v_tag_1182_};
return _res;
}
else
{
lean_object* v___x_1183_; lean_object* v_mctx_1184_; lean_object* v___x_1185_; lean_object* v_fst_1186_; lean_object* v_snd_1187_; lean_object* v___x_1188_; lean_object* v_cache_1189_; lean_object* v_zetaDeltaFVarIds_1190_; lean_object* v_postponed_1191_; lean_object* v_diag_1192_; lean_object* v___x_1194_; uint8_t v_isShared_1195_; uint8_t v_isSharedCheck_1201_; 
v___x_1183_ = lean_st_ref_get(v___y_1179_);
v_mctx_1184_ = lean_ctor_get(v___x_1183_, 0);
lean_inc_ref(v_mctx_1184_);
lean_dec(v___x_1183_);
v___x_1185_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1178_, v_mctx_1184_);
v_fst_1186_ = lean_ctor_get(v___x_1185_, 0);
lean_inc(v_fst_1186_);
v_snd_1187_ = lean_ctor_get(v___x_1185_, 1);
lean_inc(v_snd_1187_);
lean_dec_ref(v___x_1185_);
v___x_1188_ = lean_st_ref_take(v___y_1179_);
v_cache_1189_ = lean_ctor_get(v___x_1188_, 1);
v_zetaDeltaFVarIds_1190_ = lean_ctor_get(v___x_1188_, 2);
v_postponed_1191_ = lean_ctor_get(v___x_1188_, 3);
v_diag_1192_ = lean_ctor_get(v___x_1188_, 4);
v_isSharedCheck_1201_ = !lean_is_exclusive(v___x_1188_);
if (v_isSharedCheck_1201_ == 0)
{
lean_object* v_unused_1202_; 
v_unused_1202_ = lean_ctor_get(v___x_1188_, 0);
lean_dec(v_unused_1202_);
v___x_1194_ = v___x_1188_;
v_isShared_1195_ = v_isSharedCheck_1201_;
goto v_resetjp_1193_;
}
else
{
lean_inc(v_diag_1192_);
lean_inc(v_postponed_1191_);
lean_inc(v_zetaDeltaFVarIds_1190_);
lean_inc(v_cache_1189_);
lean_dec(v___x_1188_);
v___x_1194_ = lean_box(0);
v_isShared_1195_ = v_isSharedCheck_1201_;
goto v_resetjp_1193_;
}
v_resetjp_1193_:
{
lean_object* v___x_1197_; 
if (v_isShared_1195_ == 0)
{
lean_ctor_set(v___x_1194_, 0, v_snd_1187_);
v___x_1197_ = v___x_1194_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1200_; 
v_reuseFailAlloc_1200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1200_, 0, v_snd_1187_);
lean_ctor_set(v_reuseFailAlloc_1200_, 1, v_cache_1189_);
lean_ctor_set(v_reuseFailAlloc_1200_, 2, v_zetaDeltaFVarIds_1190_);
lean_ctor_set(v_reuseFailAlloc_1200_, 3, v_postponed_1191_);
lean_ctor_set(v_reuseFailAlloc_1200_, 4, v_diag_1192_);
v___x_1197_ = v_reuseFailAlloc_1200_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
lean_object* v___x_1198_; uint8_t v_tag_1199_; 
v___x_1198_ = lean_st_ref_put(v___y_1179_, v___x_1197_);
v_tag_1199_ = 0;
struct lean_results_1 _res = {v_fst_1186_, v_tag_1199_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___redArg___boxed(lean_object* v_e_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_){
_start:
{
lean_object* v_res_1206_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___redArg(v_e_1203_, v___y_1204_);
v_res_1206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1206_, 0, _res.v0);
}
lean_dec(v___y_1204_);
return v_res_1206_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8(lean_object* v_e_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___redArg(v_e_1207_, v___y_1209_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___boxed(lean_object* v_e_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v_res_1221_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8(v_e_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_);
v_res_1221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1221_, 0, _res.v0);
}
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
return v_res_1221_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__11(lean_object* v_msg_1222_){
_start:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; 
v___x_1223_ = l_Lean_instInhabitedExpr;
v___x_1224_ = lean_panic_fn_borrowed(v___x_1223_, v_msg_1222_);
return v___x_1224_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__0(void){
_start:
{
lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1225_ = lean_unsigned_to_nat(32u);
v___x_1226_ = lean_mk_empty_array_with_capacity(v___x_1225_);
v___x_1227_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1227_, 0, v___x_1226_);
return v___x_1227_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__1(void){
_start:
{
size_t v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1228_ = ((size_t)5ULL);
v___x_1229_ = lean_unsigned_to_nat(0u);
v___x_1230_ = lean_unsigned_to_nat(32u);
v___x_1231_ = lean_mk_empty_array_with_capacity(v___x_1230_);
v___x_1232_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__0);
v___x_1233_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1233_, 0, v___x_1232_);
lean_ctor_set(v___x_1233_, 1, v___x_1231_);
lean_ctor_set(v___x_1233_, 2, v___x_1229_);
lean_ctor_set(v___x_1233_, 3, v___x_1229_);
lean_ctor_set_usize(v___x_1233_, 4, v___x_1228_);
return v___x_1233_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg(lean_object* v___y_1234_){
_start:
{
lean_object* v___x_1236_; lean_object* v_traceState_1237_; lean_object* v_traces_1238_; lean_object* v___x_1239_; lean_object* v_traceState_1240_; lean_object* v_env_1241_; lean_object* v_nextMacroScope_1242_; lean_object* v_ngen_1243_; lean_object* v_auxDeclNGen_1244_; lean_object* v_cache_1245_; lean_object* v_recordedDeps_1246_; lean_object* v_messages_1247_; lean_object* v_infoState_1248_; lean_object* v_snapshotTasks_1249_; lean_object* v___x_1251_; uint8_t v_isShared_1252_; uint8_t v_isSharedCheck_1268_; 
v___x_1236_ = lean_st_ref_get(v___y_1234_);
v_traceState_1237_ = lean_ctor_get(v___x_1236_, 4);
lean_inc_ref(v_traceState_1237_);
lean_dec(v___x_1236_);
v_traces_1238_ = lean_ctor_get(v_traceState_1237_, 0);
lean_inc_ref(v_traces_1238_);
lean_dec_ref(v_traceState_1237_);
v___x_1239_ = lean_st_ref_take(v___y_1234_);
v_traceState_1240_ = lean_ctor_get(v___x_1239_, 4);
v_env_1241_ = lean_ctor_get(v___x_1239_, 0);
v_nextMacroScope_1242_ = lean_ctor_get(v___x_1239_, 1);
v_ngen_1243_ = lean_ctor_get(v___x_1239_, 2);
v_auxDeclNGen_1244_ = lean_ctor_get(v___x_1239_, 3);
v_cache_1245_ = lean_ctor_get(v___x_1239_, 5);
v_recordedDeps_1246_ = lean_ctor_get(v___x_1239_, 6);
v_messages_1247_ = lean_ctor_get(v___x_1239_, 7);
v_infoState_1248_ = lean_ctor_get(v___x_1239_, 8);
v_snapshotTasks_1249_ = lean_ctor_get(v___x_1239_, 9);
v_isSharedCheck_1268_ = !lean_is_exclusive(v___x_1239_);
if (v_isSharedCheck_1268_ == 0)
{
v___x_1251_ = v___x_1239_;
v_isShared_1252_ = v_isSharedCheck_1268_;
goto v_resetjp_1250_;
}
else
{
lean_inc(v_snapshotTasks_1249_);
lean_inc(v_infoState_1248_);
lean_inc(v_messages_1247_);
lean_inc(v_recordedDeps_1246_);
lean_inc(v_cache_1245_);
lean_inc(v_traceState_1240_);
lean_inc(v_auxDeclNGen_1244_);
lean_inc(v_ngen_1243_);
lean_inc(v_nextMacroScope_1242_);
lean_inc(v_env_1241_);
lean_dec(v___x_1239_);
v___x_1251_ = lean_box(0);
v_isShared_1252_ = v_isSharedCheck_1268_;
goto v_resetjp_1250_;
}
v_resetjp_1250_:
{
uint64_t v_tid_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1266_; 
v_tid_1253_ = lean_ctor_get_uint64(v_traceState_1240_, sizeof(void*)*1);
v_isSharedCheck_1266_ = !lean_is_exclusive(v_traceState_1240_);
if (v_isSharedCheck_1266_ == 0)
{
lean_object* v_unused_1267_; 
v_unused_1267_ = lean_ctor_get(v_traceState_1240_, 0);
lean_dec(v_unused_1267_);
v___x_1255_ = v_traceState_1240_;
v_isShared_1256_ = v_isSharedCheck_1266_;
goto v_resetjp_1254_;
}
else
{
lean_dec(v_traceState_1240_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1266_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v___x_1257_; lean_object* v___x_1259_; 
v___x_1257_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___closed__1);
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 0, v___x_1257_);
v___x_1259_ = v___x_1255_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v___x_1257_);
lean_ctor_set_uint64(v_reuseFailAlloc_1265_, sizeof(void*)*1, v_tid_1253_);
v___x_1259_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
lean_object* v___x_1261_; 
if (v_isShared_1252_ == 0)
{
lean_ctor_set(v___x_1251_, 4, v___x_1259_);
v___x_1261_ = v___x_1251_;
goto v_reusejp_1260_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v_env_1241_);
lean_ctor_set(v_reuseFailAlloc_1264_, 1, v_nextMacroScope_1242_);
lean_ctor_set(v_reuseFailAlloc_1264_, 2, v_ngen_1243_);
lean_ctor_set(v_reuseFailAlloc_1264_, 3, v_auxDeclNGen_1244_);
lean_ctor_set(v_reuseFailAlloc_1264_, 4, v___x_1259_);
lean_ctor_set(v_reuseFailAlloc_1264_, 5, v_cache_1245_);
lean_ctor_set(v_reuseFailAlloc_1264_, 6, v_recordedDeps_1246_);
lean_ctor_set(v_reuseFailAlloc_1264_, 7, v_messages_1247_);
lean_ctor_set(v_reuseFailAlloc_1264_, 8, v_infoState_1248_);
lean_ctor_set(v_reuseFailAlloc_1264_, 9, v_snapshotTasks_1249_);
v___x_1261_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1260_;
}
v_reusejp_1260_:
{
lean_object* v___x_1262_; uint8_t v_tag_1263_; 
v___x_1262_ = lean_st_ref_put(v___y_1234_, v___x_1261_);
v_tag_1263_ = 0;
struct lean_results_1 _res = {v_traces_1238_, v_tag_1263_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg___boxed(lean_object* v___y_1269_, lean_object* v___y_1270_){
_start:
{
lean_object* v_res_1271_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg(v___y_1269_);
v_res_1271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1271_, 0, _res.v0);
}
lean_dec(v___y_1269_);
return v_res_1271_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15(lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg(v___y_1275_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___boxed(lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
lean_object* v_res_1284_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15(v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v_res_1284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1284_, 0, _res.v0);
}
lean_dec(v___y_1282_);
lean_dec_ref(v___y_1281_);
lean_dec(v___y_1280_);
lean_dec_ref(v___y_1279_);
return v_res_1284_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(lean_object* v_cls_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_){
_start:
{
lean_object* v_toCold_1291_; lean_object* v_options_1292_; uint8_t v_hasTrace_1293_; 
v_toCold_1291_ = lean_ctor_get(v___y_1288_, 0);
v_options_1292_ = lean_ctor_get(v_toCold_1291_, 2);
v_hasTrace_1293_ = lean_ctor_get_uint8(v_options_1292_, sizeof(void*)*1);
if (v_hasTrace_1293_ == 0)
{
uint8_t v_tag_1294_; lean_object* v___x_1295_; 
lean_dec(v_cls_1285_);
v_tag_1294_ = 0;
v___x_1295_ = lean_box(v_hasTrace_1293_);
struct lean_results_1 _res = {v___x_1295_, v_tag_1294_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; uint8_t v___x_1299_; uint8_t v_tag_1300_; lean_object* v___x_1301_; 
v_inheritedTraceOptions_1296_ = lean_ctor_get(v_toCold_1291_, 11);
v___x_1297_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__2));
v___x_1298_ = l_Lean_Name_append(v___x_1297_, v_cls_1285_);
v___x_1299_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1296_, v_options_1292_, v___x_1298_);
lean_dec(v___x_1298_);
v_tag_1300_ = 0;
v___x_1301_ = lean_box(v___x_1299_);
struct lean_results_1 _res = {v___x_1301_, v_tag_1300_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0___boxed(lean_object* v_cls_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
lean_object* v_res_1308_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_1302_, v___y_1303_, v___y_1304_, v___y_1305_, v___y_1306_);
v_res_1308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1308_, 0, _res.v0);
}
lean_dec(v___y_1306_);
lean_dec_ref(v___y_1305_);
lean_dec(v___y_1304_);
lean_dec_ref(v___y_1303_);
return v_res_1308_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; 
v___x_1310_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___closed__0));
v___x_1311_ = l_Lean_stringToMessageData(v___x_1310_);
return v___x_1311_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1(lean_object* v_expectedType_1312_, lean_object* v_x_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_){
_start:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; uint8_t v_tag_1322_; 
v___x_1319_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___closed__1);
v___x_1320_ = l_Lean_MessageData_ofExpr(v_expectedType_1312_);
v___x_1321_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1321_, 0, v___x_1319_);
lean_ctor_set(v___x_1321_, 1, v___x_1320_);
v_tag_1322_ = 0;
struct lean_results_1 _res = {v___x_1321_, v_tag_1322_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___boxed(lean_object* v_expectedType_1323_, lean_object* v_x_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
lean_object* v_res_1330_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1(v_expectedType_1323_, v_x_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_);
v_res_1330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1330_, 0, _res.v0);
}
lean_dec(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec(v___y_1326_);
lean_dec_ref(v___y_1325_);
lean_dec_ref(v_x_1324_);
return v_res_1330_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__0(void){
_start:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; 
v___x_1331_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0);
v___x_1332_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1332_, 0, v___x_1331_);
return v___x_1332_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__1(void){
_start:
{
lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; 
v___x_1333_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__0);
v___x_1334_ = lean_unsigned_to_nat(0u);
v___x_1335_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1335_, 0, v___x_1334_);
lean_ctor_set(v___x_1335_, 1, v___x_1334_);
lean_ctor_set(v___x_1335_, 2, v___x_1334_);
lean_ctor_set(v___x_1335_, 3, v___x_1334_);
lean_ctor_set(v___x_1335_, 4, v___x_1333_);
lean_ctor_set(v___x_1335_, 5, v___x_1333_);
lean_ctor_set(v___x_1335_, 6, v___x_1333_);
lean_ctor_set(v___x_1335_, 7, v___x_1333_);
lean_ctor_set(v___x_1335_, 8, v___x_1333_);
lean_ctor_set(v___x_1335_, 9, v___x_1333_);
lean_ctor_set(v___x_1335_, 10, v___x_1333_);
return v___x_1335_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__2(void){
_start:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; 
v___x_1336_ = lean_unsigned_to_nat(32u);
v___x_1337_ = lean_mk_empty_array_with_capacity(v___x_1336_);
v___x_1338_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1338_, 0, v___x_1337_);
return v___x_1338_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__3(void){
_start:
{
size_t v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; 
v___x_1339_ = ((size_t)5ULL);
v___x_1340_ = lean_unsigned_to_nat(0u);
v___x_1341_ = lean_unsigned_to_nat(32u);
v___x_1342_ = lean_mk_empty_array_with_capacity(v___x_1341_);
v___x_1343_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__2);
v___x_1344_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1344_, 0, v___x_1343_);
lean_ctor_set(v___x_1344_, 1, v___x_1342_);
lean_ctor_set(v___x_1344_, 2, v___x_1340_);
lean_ctor_set(v___x_1344_, 3, v___x_1340_);
lean_ctor_set_usize(v___x_1344_, 4, v___x_1339_);
return v___x_1344_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__4(void){
_start:
{
lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; 
v___x_1345_ = lean_box(1);
v___x_1346_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__3);
v___x_1347_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__0);
v___x_1348_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1348_, 0, v___x_1347_);
lean_ctor_set(v___x_1348_, 1, v___x_1346_);
lean_ctor_set(v___x_1348_, 2, v___x_1345_);
return v___x_1348_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__6(void){
_start:
{
lean_object* v___x_1350_; lean_object* v___x_1351_; 
v___x_1350_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__5));
v___x_1351_ = l_Lean_stringToMessageData(v___x_1350_);
return v___x_1351_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__8(void){
_start:
{
lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1353_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__7));
v___x_1354_ = l_Lean_stringToMessageData(v___x_1353_);
return v___x_1354_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__10(void){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; 
v___x_1356_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__9));
v___x_1357_ = l_Lean_stringToMessageData(v___x_1356_);
return v___x_1357_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__12(void){
_start:
{
lean_object* v___x_1359_; lean_object* v___x_1360_; 
v___x_1359_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__11));
v___x_1360_ = l_Lean_stringToMessageData(v___x_1359_);
return v___x_1360_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__14(void){
_start:
{
lean_object* v___x_1362_; lean_object* v___x_1363_; 
v___x_1362_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__13));
v___x_1363_ = l_Lean_stringToMessageData(v___x_1362_);
return v___x_1363_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__16(void){
_start:
{
lean_object* v___x_1365_; lean_object* v___x_1366_; 
v___x_1365_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__15));
v___x_1366_ = l_Lean_stringToMessageData(v___x_1365_);
return v___x_1366_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__18(void){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1368_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__17));
v___x_1369_ = l_Lean_stringToMessageData(v___x_1368_);
return v___x_1369_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__20(void){
_start:
{
lean_object* v___x_1371_; lean_object* v___x_1372_; 
v___x_1371_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__19));
v___x_1372_ = l_Lean_stringToMessageData(v___x_1371_);
return v___x_1372_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__22(void){
_start:
{
lean_object* v___x_1374_; lean_object* v___x_1375_; 
v___x_1374_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__21));
v___x_1375_ = l_Lean_stringToMessageData(v___x_1374_);
return v___x_1375_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__24(void){
_start:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; 
v___x_1377_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__23));
v___x_1378_ = l_Lean_stringToMessageData(v___x_1377_);
return v___x_1378_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__26(void){
_start:
{
lean_object* v___x_1380_; lean_object* v___x_1381_; 
v___x_1380_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__25));
v___x_1381_ = l_Lean_stringToMessageData(v___x_1380_);
return v___x_1381_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg(lean_object* v_msg_1382_, lean_object* v_declHint_1383_, lean_object* v___y_1384_){
_start:
{
lean_object* v___x_1386_; lean_object* v___x_1387_; lean_object* v_env_1388_; uint8_t v___x_1389_; 
v___x_1386_ = lean_box(0);
v___x_1387_ = lean_st_ref_get(v___y_1384_);
v_env_1388_ = lean_ctor_get(v___x_1387_, 0);
lean_inc_ref(v_env_1388_);
lean_dec(v___x_1387_);
v___x_1389_ = l_Lean_Name_isAnonymous(v_declHint_1383_);
if (v___x_1389_ == 0)
{
uint8_t v_isExporting_1390_; 
v_isExporting_1390_ = lean_ctor_get_uint8(v_env_1388_, sizeof(void*)*13);
if (v_isExporting_1390_ == 0)
{
uint8_t v_tag_1391_; 
lean_dec_ref(v_env_1388_);
lean_dec(v_declHint_1383_);
v_tag_1391_ = 0;
struct lean_results_1 _res = {v_msg_1382_, v_tag_1391_};
return _res;
}
else
{
lean_object* v___x_1392_; uint8_t v___x_1393_; 
lean_inc_ref(v_env_1388_);
v___x_1392_ = l_Lean_Environment_setExporting(v_env_1388_, v___x_1389_);
v___x_1393_ = l_Lean_Environment_contains(v___x_1392_, v_declHint_1383_, v_isExporting_1390_);
if (v___x_1393_ == 0)
{
uint8_t v_tag_1394_; 
lean_dec_ref(v___x_1392_);
lean_dec_ref(v_env_1388_);
lean_dec(v_declHint_1383_);
v_tag_1394_ = 0;
struct lean_results_1 _res = {v_msg_1382_, v_tag_1394_};
return _res;
}
else
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v_c_1400_; lean_object* v___x_1401_; 
v___x_1395_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__1);
v___x_1396_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__4);
v___x_1397_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1392_);
v___x_1398_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1398_, 0, v___x_1392_);
lean_ctor_set(v___x_1398_, 1, v___x_1395_);
lean_ctor_set(v___x_1398_, 2, v___x_1396_);
lean_ctor_set(v___x_1398_, 3, v___x_1397_);
lean_inc(v_declHint_1383_);
v___x_1399_ = l_Lean_MessageData_ofConstName(v_declHint_1383_, v___x_1389_);
v_c_1400_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1400_, 0, v___x_1398_);
lean_ctor_set(v_c_1400_, 1, v___x_1399_);
v___x_1401_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1392_, v_declHint_1383_);
lean_dec_ref(v___x_1392_);
if (!lean_is_scalar(v___x_1401_))
{
lean_object* v_val_1409_; lean_object* v___x_1410_; lean_object* v_modules_1411_; lean_object* v_moduleNames_1412_; lean_object* v_mod_1413_; uint8_t v___x_1426_; 
v_val_1409_ = lean_ctor_get(v___x_1401_, 0);
lean_inc(v_val_1409_);
lean_dec_ref_known(v___x_1401_, 1);
v___x_1410_ = l_Lean_Environment_header(v_env_1388_);
lean_dec_ref(v_env_1388_);
v_modules_1411_ = lean_ctor_get(v___x_1410_, 3);
lean_inc_ref(v_modules_1411_);
v_moduleNames_1412_ = lean_ctor_get(v___x_1410_, 4);
lean_inc_ref(v_moduleNames_1412_);
lean_dec_ref(v___x_1410_);
v_mod_1413_ = lean_array_get(v___x_1386_, v_moduleNames_1412_, v_val_1409_);
lean_dec_ref(v_moduleNames_1412_);
v___x_1426_ = l_Lean_isPrivateName(v_declHint_1383_);
lean_dec(v_declHint_1383_);
if (v___x_1426_ == 0)
{
lean_object* v___x_1427_; uint8_t v___x_1428_; 
v___x_1427_ = lean_array_get_size(v_modules_1411_);
v___x_1428_ = lean_nat_dec_lt(v_val_1409_, v___x_1427_);
if (v___x_1428_ == 0)
{
lean_dec_ref(v_modules_1411_);
lean_dec(v_val_1409_);
goto v___jp_1414_;
}
else
{
lean_object* v___x_1429_; lean_object* v_toImport_1430_; uint8_t v_isExported_1431_; 
v___x_1429_ = lean_array_fget(v_modules_1411_, v_val_1409_);
lean_dec(v_val_1409_);
lean_dec_ref(v_modules_1411_);
v_toImport_1430_ = lean_ctor_get(v___x_1429_, 0);
lean_inc_ref(v_toImport_1430_);
lean_dec(v___x_1429_);
v_isExported_1431_ = lean_ctor_get_uint8(v_toImport_1430_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1430_);
if (v_isExported_1431_ == 0)
{
goto v___jp_1414_;
}
else
{
lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; uint8_t v_tag_1445_; 
v___x_1432_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__16);
v___x_1433_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1433_, 0, v___x_1432_);
lean_ctor_set(v___x_1433_, 1, v_c_1400_);
v___x_1434_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__18);
v___x_1435_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1435_, 0, v___x_1433_);
lean_ctor_set(v___x_1435_, 1, v___x_1434_);
v___x_1436_ = l_Lean_MessageData_ofName(v_mod_1413_);
lean_inc_ref(v___x_1436_);
v___x_1437_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1437_, 0, v___x_1435_);
lean_ctor_set(v___x_1437_, 1, v___x_1436_);
v___x_1438_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__20);
v___x_1439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1439_, 0, v___x_1437_);
lean_ctor_set(v___x_1439_, 1, v___x_1438_);
v___x_1440_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1440_, 0, v___x_1439_);
lean_ctor_set(v___x_1440_, 1, v___x_1436_);
v___x_1441_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__22);
v___x_1442_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1442_, 0, v___x_1440_);
lean_ctor_set(v___x_1442_, 1, v___x_1441_);
v___x_1443_ = l_Lean_MessageData_note(v___x_1442_);
v___x_1444_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1444_, 0, v_msg_1382_);
lean_ctor_set(v___x_1444_, 1, v___x_1443_);
v_tag_1445_ = 0;
struct lean_results_1 _res = {v___x_1444_, v_tag_1445_};
return _res;
}
}
}
else
{
lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; uint8_t v_tag_1456_; 
lean_dec_ref(v_modules_1411_);
lean_dec(v_val_1409_);
v___x_1446_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__6);
v___x_1447_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1447_, 0, v___x_1446_);
lean_ctor_set(v___x_1447_, 1, v_c_1400_);
v___x_1448_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__24);
v___x_1449_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1449_, 0, v___x_1447_);
lean_ctor_set(v___x_1449_, 1, v___x_1448_);
v___x_1450_ = l_Lean_MessageData_ofName(v_mod_1413_);
v___x_1451_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1449_);
lean_ctor_set(v___x_1451_, 1, v___x_1450_);
v___x_1452_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__26);
v___x_1453_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1453_, 0, v___x_1451_);
lean_ctor_set(v___x_1453_, 1, v___x_1452_);
v___x_1454_ = l_Lean_MessageData_note(v___x_1453_);
v___x_1455_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1455_, 0, v_msg_1382_);
lean_ctor_set(v___x_1455_, 1, v___x_1454_);
v_tag_1456_ = 0;
struct lean_results_1 _res = {v___x_1455_, v_tag_1456_};
return _res;
}
v___jp_1414_:
{
lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; uint8_t v_tag_1425_; 
v___x_1415_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__10);
v___x_1416_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1416_, 0, v___x_1415_);
lean_ctor_set(v___x_1416_, 1, v_c_1400_);
v___x_1417_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__12);
v___x_1418_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1418_, 0, v___x_1416_);
lean_ctor_set(v___x_1418_, 1, v___x_1417_);
v___x_1419_ = l_Lean_MessageData_ofName(v_mod_1413_);
v___x_1420_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1420_, 0, v___x_1418_);
lean_ctor_set(v___x_1420_, 1, v___x_1419_);
v___x_1421_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__14);
v___x_1422_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1422_, 0, v___x_1420_);
lean_ctor_set(v___x_1422_, 1, v___x_1421_);
v___x_1423_ = l_Lean_MessageData_note(v___x_1422_);
v___x_1424_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1424_, 0, v_msg_1382_);
lean_ctor_set(v___x_1424_, 1, v___x_1423_);
v_tag_1425_ = 0;
struct lean_results_1 _res = {v___x_1424_, v_tag_1425_};
return _res;
}
}
else
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; uint8_t v_tag_1408_; 
lean_dec_ref(v_env_1388_);
lean_dec(v_declHint_1383_);
v___x_1402_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__6);
v___x_1403_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1402_);
lean_ctor_set(v___x_1403_, 1, v_c_1400_);
v___x_1404_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___closed__8);
v___x_1405_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1405_, 0, v___x_1403_);
lean_ctor_set(v___x_1405_, 1, v___x_1404_);
v___x_1406_ = l_Lean_MessageData_note(v___x_1405_);
v___x_1407_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1407_, 0, v_msg_1382_);
lean_ctor_set(v___x_1407_, 1, v___x_1406_);
v_tag_1408_ = 0;
struct lean_results_1 _res = {v___x_1407_, v_tag_1408_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1457_; 
lean_dec_ref(v_env_1388_);
lean_dec(v_declHint_1383_);
v_tag_1457_ = 0;
struct lean_results_1 _res = {v_msg_1382_, v_tag_1457_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg___boxed(lean_object* v_msg_1458_, lean_object* v_declHint_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_){
_start:
{
lean_object* v_res_1462_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg(v_msg_1458_, v_declHint_1459_, v___y_1460_);
v_res_1462_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1462_, 0, _res.v0);
}
lean_dec(v___y_1460_);
return v_res_1462_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30(lean_object* v_msg_1463_, lean_object* v_declHint_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_){
_start:
{
lean_object* v___y_1470_; uint8_t v___y_1471_; lean_object* v___x_1472_; lean_object* v___x_1473_; uint8_t v_tag_1474_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg(v_msg_1463_, v_declHint_1464_, v___y_1468_);
v___y_1470_ = _res.v0;
v___y_1471_ = _res.v1;
}
v___x_1472_ = l_Lean_unknownIdentifierMessageTag;
v___x_1473_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1473_, 0, v___x_1472_);
lean_ctor_set(v___x_1473_, 1, v___y_1470_);
v_tag_1474_ = 0;
struct lean_results_1 _res = {v___x_1473_, v_tag_1474_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30___boxed(lean_object* v_msg_1475_, lean_object* v_declHint_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_){
_start:
{
lean_object* v_res_1482_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30(v_msg_1475_, v_declHint_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_);
v_res_1482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1482_, 0, _res.v0);
}
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v___y_1478_);
lean_dec_ref(v___y_1477_);
return v_res_1482_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31___redArg(lean_object* v_ref_1483_, lean_object* v_msg_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_){
_start:
{
lean_object* v_toCold_1490_; lean_object* v_currRecDepth_1491_; lean_object* v_ref_1492_; uint16_t v_optionFlags_1493_; uint8_t v_suppressElabErrors_1494_; uint8_t v_checkDeprecated_1495_; uint8_t v_isRecordingDeps_1496_; lean_object* v_ref_1497_; lean_object* v___x_1498_; lean_object* v___y_1499_; uint8_t v___y_1500_; 
v_toCold_1490_ = lean_ctor_get(v___y_1487_, 0);
v_currRecDepth_1491_ = lean_ctor_get(v___y_1487_, 1);
v_ref_1492_ = lean_ctor_get(v___y_1487_, 2);
v_optionFlags_1493_ = lean_ctor_get_uint16(v___y_1487_, sizeof(void*)*3);
v_suppressElabErrors_1494_ = lean_ctor_get_uint8(v___y_1487_, sizeof(void*)*3 + 2);
v_checkDeprecated_1495_ = lean_ctor_get_uint8(v___y_1487_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1496_ = lean_ctor_get_uint8(v___y_1487_, sizeof(void*)*3 + 4);
v_ref_1497_ = l_Lean_replaceRef(v_ref_1483_, v_ref_1492_);
lean_inc(v_currRecDepth_1491_);
lean_inc_ref(v_toCold_1490_);
v___x_1498_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1498_, 0, v_toCold_1490_);
lean_ctor_set(v___x_1498_, 1, v_currRecDepth_1491_);
lean_ctor_set(v___x_1498_, 2, v_ref_1497_);
lean_ctor_set_uint16(v___x_1498_, sizeof(void*)*3, v_optionFlags_1493_);
lean_ctor_set_uint8(v___x_1498_, sizeof(void*)*3 + 2, v_suppressElabErrors_1494_);
lean_ctor_set_uint8(v___x_1498_, sizeof(void*)*3 + 3, v_checkDeprecated_1495_);
lean_ctor_set_uint8(v___x_1498_, sizeof(void*)*3 + 4, v_isRecordingDeps_1496_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v_msg_1484_, v___y_1485_, v___y_1486_, v___x_1498_, v___y_1488_);
v___y_1499_ = _res.v0;
v___y_1500_ = _res.v1;
}
lean_dec_ref_known(v___x_1498_, 3);
struct lean_results_1 _res = {v___y_1499_, v___y_1500_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31___redArg___boxed(lean_object* v_ref_1501_, lean_object* v_msg_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
lean_object* v_res_1508_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31___redArg(v_ref_1501_, v_msg_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_);
v_res_1508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1508_, 0, _res.v0);
}
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec(v___y_1504_);
lean_dec_ref(v___y_1503_);
lean_dec(v_ref_1501_);
return v_res_1508_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24___redArg(lean_object* v_ref_1509_, lean_object* v_msg_1510_, lean_object* v_declHint_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
lean_object* v___y_1517_; uint8_t v___y_1518_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30(v_msg_1510_, v_declHint_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31___redArg(v_ref_1509_, v___y_1517_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24___redArg___boxed(lean_object* v_ref_1521_, lean_object* v_msg_1522_, lean_object* v_declHint_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
lean_object* v_res_1529_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24___redArg(v_ref_1521_, v_msg_1522_, v_declHint_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
v_res_1529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1529_, 0, _res.v0);
}
lean_dec(v___y_1527_);
lean_dec_ref(v___y_1526_);
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
lean_dec(v_ref_1521_);
return v_res_1529_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___closed__1(void){
_start:
{
lean_object* v___x_1531_; lean_object* v___x_1532_; 
v___x_1531_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___closed__0));
v___x_1532_ = l_Lean_stringToMessageData(v___x_1531_);
return v___x_1532_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg(lean_object* v_ref_1533_, lean_object* v_constName_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_){
_start:
{
lean_object* v___x_1540_; uint8_t v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; 
v___x_1540_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___closed__1);
v___x_1541_ = 0;
lean_inc(v_constName_1534_);
v___x_1542_ = l_Lean_MessageData_ofConstName(v_constName_1534_, v___x_1541_);
v___x_1543_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1543_, 0, v___x_1540_);
lean_ctor_set(v___x_1543_, 1, v___x_1542_);
v___x_1544_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_1545_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1545_, 0, v___x_1543_);
lean_ctor_set(v___x_1545_, 1, v___x_1544_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24___redArg(v_ref_1533_, v___x_1545_, v_constName_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg___boxed(lean_object* v_ref_1548_, lean_object* v_constName_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_){
_start:
{
lean_object* v_res_1555_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg(v_ref_1548_, v_constName_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_);
v_res_1555_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1555_, 0, _res.v0);
}
lean_dec(v___y_1553_);
lean_dec_ref(v___y_1552_);
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
lean_dec(v_ref_1548_);
return v_res_1555_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9___redArg(lean_object* v_constName_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
lean_object* v_ref_1562_; 
v_ref_1562_ = lean_ctor_get(v___y_1559_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg(v_ref_1562_, v_constName_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9___redArg___boxed(lean_object* v_constName_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_){
_start:
{
lean_object* v_res_1571_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9___redArg(v_constName_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_);
v_res_1571_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1571_, 0, _res.v0);
}
lean_dec(v___y_1569_);
lean_dec_ref(v___y_1568_);
lean_dec(v___y_1567_);
lean_dec_ref(v___y_1566_);
return v_res_1571_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7(lean_object* v_constName_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_){
_start:
{
lean_object* v___x_1578_; lean_object* v_env_1579_; uint8_t v___x_1580_; lean_object* v___x_1581_; 
v___x_1578_ = lean_st_ref_get(v___y_1576_);
v_env_1579_ = lean_ctor_get(v___x_1578_, 0);
lean_inc_ref(v_env_1579_);
lean_dec(v___x_1578_);
v___x_1580_ = 0;
v___x_1581_ = l_Lean_Environment_find_x3f(v_env_1579_, v_constName_1572_, v___x_1580_);
lean_dec_ref(v_env_1579_);
if (!lean_is_scalar(v___x_1581_))
{
lean_object* v_val_1584_; uint8_t v_tag_1585_; 
lean_dec(v_constName_1572_);
v_val_1584_ = lean_ctor_get(v___x_1581_, 0);
lean_inc(v_val_1584_);
lean_dec_ref_known(v___x_1581_, 1);
v_tag_1585_ = 0;
struct lean_results_1 _res = {v_val_1584_, v_tag_1585_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9___redArg(v_constName_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7___boxed(lean_object* v_constName_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_){
_start:
{
lean_object* v_res_1592_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7(v_constName_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_);
v_res_1592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1592_, 0, _res.v0);
}
lean_dec(v___y_1590_);
lean_dec_ref(v___y_1589_);
lean_dec(v___y_1588_);
lean_dec_ref(v___y_1587_);
return v_res_1592_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1593_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0);
v___x_1594_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1593_);
return v___x_1594_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg(){
_start:
{
lean_object* v___x_1596_; 
v___x_1596_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg___closed__0);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg___boxed(lean_object* v___dummy_1597_){
_start:
{
lean_object* v_res_1598_; 
v_res_1598_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg();
return v_res_1598_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_1599_; lean_object* v___x_1600_; 
v___x_1599_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___redArg___closed__0);
v___x_1600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1600_, 0, v___x_1599_);
return v___x_1600_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; 
v___x_1601_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0);
v___x_1602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1602_, 0, v___x_1601_);
lean_ctor_set(v___x_1602_, 1, v___x_1601_);
return v___x_1602_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_1603_; 
v___x_1603_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5___redArg();
return v___x_1603_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1604_; lean_object* v___x_1605_; 
v___x_1604_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0);
v___x_1605_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1604_);
lean_ctor_set(v___x_1605_, 1, v___x_1604_);
return v___x_1605_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__4(void){
_start:
{
lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1606_ = lean_unsigned_to_nat(0u);
v___x_1607_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0);
v___x_1608_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1608_, 0, v___x_1607_);
lean_ctor_set(v___x_1608_, 1, v___x_1607_);
lean_ctor_set(v___x_1608_, 2, v___x_1606_);
return v___x_1608_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__5(void){
_start:
{
lean_object* v___x_1609_; lean_object* v___x_1610_; 
v___x_1609_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0);
v___x_1610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1610_, 0, v___x_1609_);
lean_ctor_set(v___x_1610_, 1, v___x_1609_);
return v___x_1610_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6(void){
_start:
{
lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; 
v___x_1611_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__5___closed__0);
v___x_1612_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__5);
v___x_1613_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__4, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__4_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__4);
v___x_1614_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__3);
v___x_1615_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__0);
v___x_1616_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2);
v___x_1617_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1617_, 0, v___x_1616_);
lean_ctor_set(v___x_1617_, 1, v___x_1615_);
lean_ctor_set(v___x_1617_, 2, v___x_1614_);
lean_ctor_set(v___x_1617_, 3, v___x_1615_);
lean_ctor_set(v___x_1617_, 4, v___x_1615_);
lean_ctor_set(v___x_1617_, 5, v___x_1615_);
lean_ctor_set(v___x_1617_, 6, v___x_1613_);
lean_ctor_set(v___x_1617_, 7, v___x_1612_);
lean_ctor_set(v___x_1617_, 8, v___x_1611_);
return v___x_1617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg(lean_object* v_declName_1618_, uint8_t v_s_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_){
_start:
{
lean_object* v___x_1623_; lean_object* v_env_1624_; lean_object* v_nextMacroScope_1625_; lean_object* v_ngen_1626_; lean_object* v_auxDeclNGen_1627_; lean_object* v_traceState_1628_; lean_object* v_recordedDeps_1629_; lean_object* v_messages_1630_; lean_object* v_infoState_1631_; lean_object* v_snapshotTasks_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1661_; 
v___x_1623_ = lean_st_ref_take(v___y_1621_);
v_env_1624_ = lean_ctor_get(v___x_1623_, 0);
v_nextMacroScope_1625_ = lean_ctor_get(v___x_1623_, 1);
v_ngen_1626_ = lean_ctor_get(v___x_1623_, 2);
v_auxDeclNGen_1627_ = lean_ctor_get(v___x_1623_, 3);
v_traceState_1628_ = lean_ctor_get(v___x_1623_, 4);
v_recordedDeps_1629_ = lean_ctor_get(v___x_1623_, 6);
v_messages_1630_ = lean_ctor_get(v___x_1623_, 7);
v_infoState_1631_ = lean_ctor_get(v___x_1623_, 8);
v_snapshotTasks_1632_ = lean_ctor_get(v___x_1623_, 9);
v_isSharedCheck_1661_ = !lean_is_exclusive(v___x_1623_);
if (v_isSharedCheck_1661_ == 0)
{
lean_object* v_unused_1662_; 
v_unused_1662_ = lean_ctor_get(v___x_1623_, 5);
lean_dec(v_unused_1662_);
v___x_1634_ = v___x_1623_;
v_isShared_1635_ = v_isSharedCheck_1661_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_snapshotTasks_1632_);
lean_inc(v_infoState_1631_);
lean_inc(v_messages_1630_);
lean_inc(v_recordedDeps_1629_);
lean_inc(v_traceState_1628_);
lean_inc(v_auxDeclNGen_1627_);
lean_inc(v_ngen_1626_);
lean_inc(v_nextMacroScope_1625_);
lean_inc(v_env_1624_);
lean_dec(v___x_1623_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1661_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
uint8_t v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1641_; 
v___x_1636_ = 0;
v___x_1637_ = lean_box(0);
v___x_1638_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_1624_, v_declName_1618_, v_s_1619_, v___x_1636_, v___x_1637_);
v___x_1639_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1);
if (v_isShared_1635_ == 0)
{
lean_ctor_set(v___x_1634_, 5, v___x_1639_);
lean_ctor_set(v___x_1634_, 0, v___x_1638_);
v___x_1641_ = v___x_1634_;
goto v_reusejp_1640_;
}
else
{
lean_object* v_reuseFailAlloc_1660_; 
v_reuseFailAlloc_1660_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1660_, 0, v___x_1638_);
lean_ctor_set(v_reuseFailAlloc_1660_, 1, v_nextMacroScope_1625_);
lean_ctor_set(v_reuseFailAlloc_1660_, 2, v_ngen_1626_);
lean_ctor_set(v_reuseFailAlloc_1660_, 3, v_auxDeclNGen_1627_);
lean_ctor_set(v_reuseFailAlloc_1660_, 4, v_traceState_1628_);
lean_ctor_set(v_reuseFailAlloc_1660_, 5, v___x_1639_);
lean_ctor_set(v_reuseFailAlloc_1660_, 6, v_recordedDeps_1629_);
lean_ctor_set(v_reuseFailAlloc_1660_, 7, v_messages_1630_);
lean_ctor_set(v_reuseFailAlloc_1660_, 8, v_infoState_1631_);
lean_ctor_set(v_reuseFailAlloc_1660_, 9, v_snapshotTasks_1632_);
v___x_1641_ = v_reuseFailAlloc_1660_;
goto v_reusejp_1640_;
}
v_reusejp_1640_:
{
lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v_mctx_1644_; lean_object* v_zetaDeltaFVarIds_1645_; lean_object* v_postponed_1646_; lean_object* v_diag_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1658_; 
v___x_1642_ = lean_st_ref_put(v___y_1621_, v___x_1641_);
v___x_1643_ = lean_st_ref_take(v___y_1620_);
v_mctx_1644_ = lean_ctor_get(v___x_1643_, 0);
v_zetaDeltaFVarIds_1645_ = lean_ctor_get(v___x_1643_, 2);
v_postponed_1646_ = lean_ctor_get(v___x_1643_, 3);
v_diag_1647_ = lean_ctor_get(v___x_1643_, 4);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1643_);
if (v_isSharedCheck_1658_ == 0)
{
lean_object* v_unused_1659_; 
v_unused_1659_ = lean_ctor_get(v___x_1643_, 1);
lean_dec(v_unused_1659_);
v___x_1649_ = v___x_1643_;
v_isShared_1650_ = v_isSharedCheck_1658_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_diag_1647_);
lean_inc(v_postponed_1646_);
lean_inc(v_zetaDeltaFVarIds_1645_);
lean_inc(v_mctx_1644_);
lean_dec(v___x_1643_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1658_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1654_; 
v___x_1651_ = lean_box(0);
v___x_1652_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6);
if (v_isShared_1650_ == 0)
{
lean_ctor_set(v___x_1649_, 1, v___x_1652_);
v___x_1654_ = v___x_1649_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v_mctx_1644_);
lean_ctor_set(v_reuseFailAlloc_1657_, 1, v___x_1652_);
lean_ctor_set(v_reuseFailAlloc_1657_, 2, v_zetaDeltaFVarIds_1645_);
lean_ctor_set(v_reuseFailAlloc_1657_, 3, v_postponed_1646_);
lean_ctor_set(v_reuseFailAlloc_1657_, 4, v_diag_1647_);
v___x_1654_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1653_;
}
v_reusejp_1653_:
{
lean_object* v___x_1655_; uint8_t v_tag_1656_; 
v___x_1655_ = lean_st_ref_put(v___y_1620_, v___x_1654_);
v_tag_1656_ = 0;
struct lean_results_1 _res = {v___x_1651_, v_tag_1656_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___boxed(lean_object* v_declName_1663_, lean_object* v_s_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_){
_start:
{
uint8_t v_s_boxed_1668_; lean_object* v_res_1669_; 
v_s_boxed_1668_ = lean_unbox(v_s_1664_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg(v_declName_1663_, v_s_boxed_1668_, v___y_1665_, v___y_1666_);
v_res_1669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1669_, 0, _res.v0);
}
lean_dec(v___y_1666_);
lean_dec(v___y_1665_);
return v_res_1669_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg___lam__0(lean_object* v___y_1670_, uint8_t v_isExporting_1671_, lean_object* v___x_1672_, lean_object* v___y_1673_, lean_object* v___x_1674_, lean_object* v_a_x3f_1675_){
_start:
{
lean_object* v___x_1677_; lean_object* v_env_1678_; lean_object* v_nextMacroScope_1679_; lean_object* v_ngen_1680_; lean_object* v_auxDeclNGen_1681_; lean_object* v_traceState_1682_; lean_object* v_recordedDeps_1683_; lean_object* v_messages_1684_; lean_object* v_infoState_1685_; lean_object* v_snapshotTasks_1686_; lean_object* v___x_1688_; uint8_t v_isShared_1689_; uint8_t v_isSharedCheck_1711_; 
v___x_1677_ = lean_st_ref_take(v___y_1670_);
v_env_1678_ = lean_ctor_get(v___x_1677_, 0);
v_nextMacroScope_1679_ = lean_ctor_get(v___x_1677_, 1);
v_ngen_1680_ = lean_ctor_get(v___x_1677_, 2);
v_auxDeclNGen_1681_ = lean_ctor_get(v___x_1677_, 3);
v_traceState_1682_ = lean_ctor_get(v___x_1677_, 4);
v_recordedDeps_1683_ = lean_ctor_get(v___x_1677_, 6);
v_messages_1684_ = lean_ctor_get(v___x_1677_, 7);
v_infoState_1685_ = lean_ctor_get(v___x_1677_, 8);
v_snapshotTasks_1686_ = lean_ctor_get(v___x_1677_, 9);
v_isSharedCheck_1711_ = !lean_is_exclusive(v___x_1677_);
if (v_isSharedCheck_1711_ == 0)
{
lean_object* v_unused_1712_; 
v_unused_1712_ = lean_ctor_get(v___x_1677_, 5);
lean_dec(v_unused_1712_);
v___x_1688_ = v___x_1677_;
v_isShared_1689_ = v_isSharedCheck_1711_;
goto v_resetjp_1687_;
}
else
{
lean_inc(v_snapshotTasks_1686_);
lean_inc(v_infoState_1685_);
lean_inc(v_messages_1684_);
lean_inc(v_recordedDeps_1683_);
lean_inc(v_traceState_1682_);
lean_inc(v_auxDeclNGen_1681_);
lean_inc(v_ngen_1680_);
lean_inc(v_nextMacroScope_1679_);
lean_inc(v_env_1678_);
lean_dec(v___x_1677_);
v___x_1688_ = lean_box(0);
v_isShared_1689_ = v_isSharedCheck_1711_;
goto v_resetjp_1687_;
}
v_resetjp_1687_:
{
lean_object* v___x_1690_; lean_object* v___x_1692_; 
v___x_1690_ = l_Lean_Environment_setExporting(v_env_1678_, v_isExporting_1671_);
if (v_isShared_1689_ == 0)
{
lean_ctor_set(v___x_1688_, 5, v___x_1672_);
lean_ctor_set(v___x_1688_, 0, v___x_1690_);
v___x_1692_ = v___x_1688_;
goto v_reusejp_1691_;
}
else
{
lean_object* v_reuseFailAlloc_1710_; 
v_reuseFailAlloc_1710_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1710_, 0, v___x_1690_);
lean_ctor_set(v_reuseFailAlloc_1710_, 1, v_nextMacroScope_1679_);
lean_ctor_set(v_reuseFailAlloc_1710_, 2, v_ngen_1680_);
lean_ctor_set(v_reuseFailAlloc_1710_, 3, v_auxDeclNGen_1681_);
lean_ctor_set(v_reuseFailAlloc_1710_, 4, v_traceState_1682_);
lean_ctor_set(v_reuseFailAlloc_1710_, 5, v___x_1672_);
lean_ctor_set(v_reuseFailAlloc_1710_, 6, v_recordedDeps_1683_);
lean_ctor_set(v_reuseFailAlloc_1710_, 7, v_messages_1684_);
lean_ctor_set(v_reuseFailAlloc_1710_, 8, v_infoState_1685_);
lean_ctor_set(v_reuseFailAlloc_1710_, 9, v_snapshotTasks_1686_);
v___x_1692_ = v_reuseFailAlloc_1710_;
goto v_reusejp_1691_;
}
v_reusejp_1691_:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v_mctx_1695_; lean_object* v_zetaDeltaFVarIds_1696_; lean_object* v_postponed_1697_; lean_object* v_diag_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1708_; 
v___x_1693_ = lean_st_ref_put(v___y_1670_, v___x_1692_);
v___x_1694_ = lean_st_ref_take(v___y_1673_);
v_mctx_1695_ = lean_ctor_get(v___x_1694_, 0);
v_zetaDeltaFVarIds_1696_ = lean_ctor_get(v___x_1694_, 2);
v_postponed_1697_ = lean_ctor_get(v___x_1694_, 3);
v_diag_1698_ = lean_ctor_get(v___x_1694_, 4);
v_isSharedCheck_1708_ = !lean_is_exclusive(v___x_1694_);
if (v_isSharedCheck_1708_ == 0)
{
lean_object* v_unused_1709_; 
v_unused_1709_ = lean_ctor_get(v___x_1694_, 1);
lean_dec(v_unused_1709_);
v___x_1700_ = v___x_1694_;
v_isShared_1701_ = v_isSharedCheck_1708_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_diag_1698_);
lean_inc(v_postponed_1697_);
lean_inc(v_zetaDeltaFVarIds_1696_);
lean_inc(v_mctx_1695_);
lean_dec(v___x_1694_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1708_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v___x_1702_; lean_object* v___x_1704_; 
v___x_1702_ = lean_box(0);
if (v_isShared_1701_ == 0)
{
lean_ctor_set(v___x_1700_, 1, v___x_1674_);
v___x_1704_ = v___x_1700_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1707_; 
v_reuseFailAlloc_1707_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1707_, 0, v_mctx_1695_);
lean_ctor_set(v_reuseFailAlloc_1707_, 1, v___x_1674_);
lean_ctor_set(v_reuseFailAlloc_1707_, 2, v_zetaDeltaFVarIds_1696_);
lean_ctor_set(v_reuseFailAlloc_1707_, 3, v_postponed_1697_);
lean_ctor_set(v_reuseFailAlloc_1707_, 4, v_diag_1698_);
v___x_1704_ = v_reuseFailAlloc_1707_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
lean_object* v___x_1705_; uint8_t v_tag_1706_; 
v___x_1705_ = lean_st_ref_put(v___y_1673_, v___x_1704_);
v_tag_1706_ = 0;
struct lean_results_1 _res = {v___x_1702_, v_tag_1706_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg___lam__0___boxed(lean_object* v___y_1713_, lean_object* v_isExporting_1714_, lean_object* v___x_1715_, lean_object* v___y_1716_, lean_object* v___x_1717_, lean_object* v_a_x3f_1718_, lean_object* v___y_1719_){
_start:
{
uint8_t v_isExporting_boxed_1720_; lean_object* v_res_1721_; 
v_isExporting_boxed_1720_ = lean_unbox(v_isExporting_1714_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg___lam__0(v___y_1713_, v_isExporting_boxed_1720_, v___x_1715_, v___y_1716_, v___x_1717_, v_a_x3f_1718_);
v_res_1721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1721_, 0, _res.v0);
}
lean_dec(v_a_x3f_1718_);
lean_dec(v___y_1716_);
lean_dec(v___y_1713_);
return v_res_1721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg(lean_object* v_x_1722_, uint8_t v_isExporting_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_){
_start:
{
lean_object* v___x_1729_; lean_object* v_env_1730_; lean_object* v___x_1731_; uint8_t v_isModule_1732_; 
v___x_1729_ = lean_st_ref_get(v___y_1727_);
v_env_1730_ = lean_ctor_get(v___x_1729_, 0);
lean_inc_ref(v_env_1730_);
lean_dec(v___x_1729_);
v___x_1731_ = l_Lean_Environment_header(v_env_1730_);
v_isModule_1732_ = lean_ctor_get_uint8(v___x_1731_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1731_);
if (v_isModule_1732_ == 0)
{
lean_object* v___x_1733_; 
lean_dec_ref(v_env_1730_);
lean_inc(v___y_1727_);
lean_inc_ref(v___y_1726_);
lean_inc(v___y_1725_);
lean_inc_ref(v___y_1724_);
v___x_1733_ = lean_apply_5(v_x_1722_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1733_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1733_);
lean_dec_ref(v___x_1733_);
return _res;
}
else
{
uint8_t v_isExporting_1734_; 
v_isExporting_1734_ = lean_ctor_get_uint8(v_env_1730_, sizeof(void*)*13);
lean_dec_ref(v_env_1730_);
if (v_isExporting_1723_ == 0)
{
if (v_isExporting_1734_ == 0)
{
lean_object* v___x_1789_; 
lean_inc(v___y_1727_);
lean_inc_ref(v___y_1726_);
lean_inc(v___y_1725_);
lean_inc_ref(v___y_1724_);
v___x_1789_ = lean_apply_5(v_x_1722_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1789_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1789_);
lean_dec_ref(v___x_1789_);
return _res;
}
else
{
goto v___jp_1735_;
}
}
else
{
if (v_isExporting_1734_ == 0)
{
goto v___jp_1735_;
}
else
{
lean_object* v___x_1790_; 
lean_inc(v___y_1727_);
lean_inc_ref(v___y_1726_);
lean_inc(v___y_1725_);
lean_inc_ref(v___y_1724_);
v___x_1790_ = lean_apply_5(v_x_1722_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1790_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1790_);
lean_dec_ref(v___x_1790_);
return _res;
}
}
v___jp_1735_:
{
lean_object* v___x_1736_; lean_object* v_env_1737_; lean_object* v_nextMacroScope_1738_; lean_object* v_ngen_1739_; lean_object* v_auxDeclNGen_1740_; lean_object* v_traceState_1741_; lean_object* v_recordedDeps_1742_; lean_object* v_messages_1743_; lean_object* v_infoState_1744_; lean_object* v_snapshotTasks_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1787_; 
v___x_1736_ = lean_st_ref_take(v___y_1727_);
v_env_1737_ = lean_ctor_get(v___x_1736_, 0);
v_nextMacroScope_1738_ = lean_ctor_get(v___x_1736_, 1);
v_ngen_1739_ = lean_ctor_get(v___x_1736_, 2);
v_auxDeclNGen_1740_ = lean_ctor_get(v___x_1736_, 3);
v_traceState_1741_ = lean_ctor_get(v___x_1736_, 4);
v_recordedDeps_1742_ = lean_ctor_get(v___x_1736_, 6);
v_messages_1743_ = lean_ctor_get(v___x_1736_, 7);
v_infoState_1744_ = lean_ctor_get(v___x_1736_, 8);
v_snapshotTasks_1745_ = lean_ctor_get(v___x_1736_, 9);
v_isSharedCheck_1787_ = !lean_is_exclusive(v___x_1736_);
if (v_isSharedCheck_1787_ == 0)
{
lean_object* v_unused_1788_; 
v_unused_1788_ = lean_ctor_get(v___x_1736_, 5);
lean_dec(v_unused_1788_);
v___x_1747_ = v___x_1736_;
v_isShared_1748_ = v_isSharedCheck_1787_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_snapshotTasks_1745_);
lean_inc(v_infoState_1744_);
lean_inc(v_messages_1743_);
lean_inc(v_recordedDeps_1742_);
lean_inc(v_traceState_1741_);
lean_inc(v_auxDeclNGen_1740_);
lean_inc(v_ngen_1739_);
lean_inc(v_nextMacroScope_1738_);
lean_inc(v_env_1737_);
lean_dec(v___x_1736_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1787_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1752_; 
v___x_1749_ = l_Lean_Environment_setExporting(v_env_1737_, v_isExporting_1723_);
v___x_1750_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1);
if (v_isShared_1748_ == 0)
{
lean_ctor_set(v___x_1747_, 5, v___x_1750_);
lean_ctor_set(v___x_1747_, 0, v___x_1749_);
v___x_1752_ = v___x_1747_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v___x_1749_);
lean_ctor_set(v_reuseFailAlloc_1786_, 1, v_nextMacroScope_1738_);
lean_ctor_set(v_reuseFailAlloc_1786_, 2, v_ngen_1739_);
lean_ctor_set(v_reuseFailAlloc_1786_, 3, v_auxDeclNGen_1740_);
lean_ctor_set(v_reuseFailAlloc_1786_, 4, v_traceState_1741_);
lean_ctor_set(v_reuseFailAlloc_1786_, 5, v___x_1750_);
lean_ctor_set(v_reuseFailAlloc_1786_, 6, v_recordedDeps_1742_);
lean_ctor_set(v_reuseFailAlloc_1786_, 7, v_messages_1743_);
lean_ctor_set(v_reuseFailAlloc_1786_, 8, v_infoState_1744_);
lean_ctor_set(v_reuseFailAlloc_1786_, 9, v_snapshotTasks_1745_);
v___x_1752_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v_mctx_1755_; lean_object* v_zetaDeltaFVarIds_1756_; lean_object* v_postponed_1757_; lean_object* v_diag_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1784_; 
v___x_1753_ = lean_st_ref_put(v___y_1727_, v___x_1752_);
v___x_1754_ = lean_st_ref_take(v___y_1725_);
v_mctx_1755_ = lean_ctor_get(v___x_1754_, 0);
v_zetaDeltaFVarIds_1756_ = lean_ctor_get(v___x_1754_, 2);
v_postponed_1757_ = lean_ctor_get(v___x_1754_, 3);
v_diag_1758_ = lean_ctor_get(v___x_1754_, 4);
v_isSharedCheck_1784_ = !lean_is_exclusive(v___x_1754_);
if (v_isSharedCheck_1784_ == 0)
{
lean_object* v_unused_1785_; 
v_unused_1785_ = lean_ctor_get(v___x_1754_, 1);
lean_dec(v_unused_1785_);
v___x_1760_ = v___x_1754_;
v_isShared_1761_ = v_isSharedCheck_1784_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_diag_1758_);
lean_inc(v_postponed_1757_);
lean_inc(v_zetaDeltaFVarIds_1756_);
lean_inc(v_mctx_1755_);
lean_dec(v___x_1754_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1784_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
lean_object* v___x_1762_; lean_object* v___x_1764_; 
v___x_1762_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6);
if (v_isShared_1761_ == 0)
{
lean_ctor_set(v___x_1760_, 1, v___x_1762_);
v___x_1764_ = v___x_1760_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1783_; 
v_reuseFailAlloc_1783_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1783_, 0, v_mctx_1755_);
lean_ctor_set(v_reuseFailAlloc_1783_, 1, v___x_1762_);
lean_ctor_set(v_reuseFailAlloc_1783_, 2, v_zetaDeltaFVarIds_1756_);
lean_ctor_set(v_reuseFailAlloc_1783_, 3, v_postponed_1757_);
lean_ctor_set(v_reuseFailAlloc_1783_, 4, v_diag_1758_);
v___x_1764_ = v_reuseFailAlloc_1783_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
lean_object* v___x_1765_; lean_object* v_r_1766_; 
v___x_1765_ = lean_st_ref_put(v___y_1725_, v___x_1764_);
lean_inc(v___y_1727_);
lean_inc_ref(v___y_1726_);
lean_inc(v___y_1725_);
lean_inc_ref(v___y_1724_);
v_r_1766_ = lean_apply_5(v_x_1722_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, lean_box(0));
if (lean_ptr_tag(v_r_1766_) == 0)
{
lean_object* v_a_1767_; lean_object* v___x_1769_; uint8_t v_isShared_1770_; uint8_t v_isSharedCheck_1777_; 
v_a_1767_ = lean_ctor_get(v_r_1766_, 0);
v_isSharedCheck_1777_ = !lean_is_exclusive(v_r_1766_);
if (v_isSharedCheck_1777_ == 0)
{
v___x_1769_ = v_r_1766_;
v_isShared_1770_ = v_isSharedCheck_1777_;
goto v_resetjp_1768_;
}
else
{
lean_inc(v_a_1767_);
lean_dec(v_r_1766_);
v___x_1769_ = lean_box(0);
v_isShared_1770_ = v_isSharedCheck_1777_;
goto v_resetjp_1768_;
}
v_resetjp_1768_:
{
lean_object* v___x_1772_; 
lean_inc(v_a_1767_);
if (v_isShared_1770_ == 0)
{
lean_ctor_set_tag(v___x_1769_, 1);
v___x_1772_ = v___x_1769_;
goto v_reusejp_1771_;
}
else
{
lean_object* v_reuseFailAlloc_1776_; 
v_reuseFailAlloc_1776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1776_, 0, v_a_1767_);
v___x_1772_ = v_reuseFailAlloc_1776_;
goto v_reusejp_1771_;
}
v_reusejp_1771_:
{
lean_object* v___y_1773_; uint8_t v___y_1774_; uint8_t v_tag_1775_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg___lam__0(v___y_1727_, v_isExporting_1734_, v___x_1750_, v___y_1725_, v___x_1762_, v___x_1772_);
v___y_1773_ = _res.v0;
v___y_1774_ = _res.v1;
}
lean_dec_ref(v___x_1772_);
lean_dec(v___y_1773_);
v_tag_1775_ = 0;
struct lean_results_1 _res = {v_a_1767_, v_tag_1775_};
return _res;
}
}
}
else
{
lean_object* v_a_1778_; lean_object* v___x_1779_; lean_object* v___y_1780_; uint8_t v___y_1781_; uint8_t v_tag_1782_; 
v_a_1778_ = lean_ctor_get(v_r_1766_, 0);
lean_inc(v_a_1778_);
lean_dec_ref_known(v_r_1766_, 1);
v___x_1779_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg___lam__0(v___y_1727_, v_isExporting_1734_, v___x_1750_, v___y_1725_, v___x_1762_, v___x_1779_);
v___y_1780_ = _res.v0;
v___y_1781_ = _res.v1;
}
lean_dec(v___y_1780_);
v_tag_1782_ = 1;
struct lean_results_1 _res = {v_a_1778_, v_tag_1782_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg___boxed(lean_object* v_x_1791_, lean_object* v_isExporting_1792_, lean_object* v___y_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_){
_start:
{
uint8_t v_isExporting_boxed_1798_; lean_object* v_res_1799_; 
v_isExporting_boxed_1798_ = lean_unbox(v_isExporting_1792_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg(v_x_1791_, v_isExporting_boxed_1798_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_);
v_res_1799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1799_, 0, _res.v0);
}
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
lean_dec(v___y_1794_);
lean_dec_ref(v___y_1793_);
return v_res_1799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(lean_object* v_x_1800_, uint8_t v_when_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_){
_start:
{
if (v_when_1801_ == 0)
{
lean_object* v___x_1807_; 
lean_inc(v___y_1805_);
lean_inc_ref(v___y_1804_);
lean_inc(v___y_1803_);
lean_inc_ref(v___y_1802_);
v___x_1807_ = lean_apply_5(v_x_1800_, v___y_1802_, v___y_1803_, v___y_1804_, v___y_1805_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1807_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1807_);
lean_dec_ref(v___x_1807_);
return _res;
}
else
{
uint8_t v___x_1808_; 
v___x_1808_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg(v_x_1800_, v___x_1808_, v___y_1802_, v___y_1803_, v___y_1804_, v___y_1805_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg___boxed(lean_object* v_x_1811_, lean_object* v_when_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_){
_start:
{
uint8_t v_when_boxed_1818_; lean_object* v_res_1819_; 
v_when_boxed_1818_ = lean_unbox(v_when_1812_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(v_x_1811_, v_when_boxed_1818_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_);
v_res_1819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1819_, 0, _res.v0);
}
lean_dec(v___y_1816_);
lean_dec_ref(v___y_1815_);
lean_dec(v___y_1814_);
lean_dec_ref(v___y_1813_);
return v_res_1819_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__9(size_t v_sz_1820_, size_t v_i_1821_, lean_object* v_bs_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_){
_start:
{
uint8_t v___x_1828_; 
v___x_1828_ = lean_usize_dec_lt(v_i_1821_, v_sz_1820_);
if (v___x_1828_ == 0)
{
uint8_t v_tag_1829_; 
v_tag_1829_ = 0;
struct lean_results_1 _res = {v_bs_1822_, v_tag_1829_};
return _res;
}
else
{
lean_object* v_v_1830_; lean_object* v___x_1831_; lean_object* v_bs_x27_1832_; lean_object* v___y_1833_; uint8_t v___y_1834_; 
v_v_1830_ = lean_array_uget(v_bs_1822_, v_i_1821_);
v___x_1831_ = lean_unsigned_to_nat(0u);
v_bs_x27_1832_ = lean_array_uset(v_bs_1822_, v_i_1821_, v___x_1831_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___redArg(v_v_1830_, v___y_1824_);
v___y_1833_ = _res.v0;
v___y_1834_ = _res.v1;
}
if (v___y_1834_ == 0)
{
size_t v___x_1835_; size_t v___x_1836_; lean_object* v___x_1837_; 
v___x_1835_ = ((size_t)1ULL);
v___x_1836_ = lean_usize_add(v_i_1821_, v___x_1835_);
v___x_1837_ = lean_array_uset(v_bs_x27_1832_, v_i_1821_, v___y_1833_);
v_i_1821_ = v___x_1836_;
v_bs_1822_ = v___x_1837_;
goto _start;
}
else
{
uint8_t v_tag_1840_; 
lean_dec_ref(v_bs_x27_1832_);
v_tag_1840_ = 1;
struct lean_results_1 _res = {v___y_1833_, v_tag_1840_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__9___boxed(lean_object* v_sz_1841_, lean_object* v_i_1842_, lean_object* v_bs_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_){
_start:
{
size_t v_sz_boxed_1849_; size_t v_i_boxed_1850_; lean_object* v_res_1851_; 
v_sz_boxed_1849_ = lean_unbox_usize(v_sz_1841_);
lean_dec(v_sz_1841_);
v_i_boxed_1850_ = lean_unbox_usize(v_i_1842_);
lean_dec(v_i_1842_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__9(v_sz_boxed_1849_, v_i_boxed_1850_, v_bs_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
v_res_1851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1851_, 0, _res.v0);
}
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
lean_dec(v___y_1845_);
lean_dec_ref(v___y_1844_);
return v_res_1851_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25___redArg(lean_object* v_a_1852_, lean_object* v_x_1853_){
_start:
{
if (!lean_is_scalar(v_x_1853_))
{
lean_object* v_key_1855_; lean_object* v_value_1856_; lean_object* v_tail_1857_; uint8_t v___x_1858_; 
v_key_1855_ = lean_ctor_get(v_x_1853_, 0);
v_value_1856_ = lean_ctor_get(v_x_1853_, 1);
v_tail_1857_ = lean_ctor_get(v_x_1853_, 2);
v___x_1858_ = lean_name_eq(v_key_1855_, v_a_1852_);
if (v___x_1858_ == 0)
{
v_x_1853_ = v_tail_1857_;
goto _start;
}
else
{
lean_object* v___x_1860_; 
lean_inc(v_value_1856_);
v___x_1860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1860_, 0, v_value_1856_);
return v___x_1860_;
}
}
else
{
lean_object* v___x_1854_; 
v___x_1854_ = lean_box(0);
return v___x_1854_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25___redArg___boxed(lean_object* v_a_1861_, lean_object* v_x_1862_){
_start:
{
lean_object* v_res_1863_; 
v_res_1863_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25___redArg(v_a_1861_, v_x_1862_);
lean_dec(v_x_1862_);
lean_dec(v_a_1861_);
return v_res_1863_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20___redArg(lean_object* v_m_1864_, lean_object* v_a_1865_){
_start:
{
lean_object* v_buckets_1866_; lean_object* v___x_1867_; uint64_t v___y_1869_; 
v_buckets_1866_ = lean_ctor_get(v_m_1864_, 1);
v___x_1867_ = lean_array_get_size(v_buckets_1866_);
if (lean_obj_tag(v_a_1865_) == 0)
{
uint64_t v___x_1883_; 
v___x_1883_ = 1723ULL;
v___y_1869_ = v___x_1883_;
goto v___jp_1868_;
}
else
{
uint64_t v_hash_1884_; 
v_hash_1884_ = lean_ctor_get_uint64(v_a_1865_, sizeof(void*)*2);
v___y_1869_ = v_hash_1884_;
goto v___jp_1868_;
}
v___jp_1868_:
{
uint64_t v___x_1870_; uint64_t v___x_1871_; uint64_t v_fold_1872_; uint64_t v___x_1873_; uint64_t v___x_1874_; uint64_t v___x_1875_; size_t v___x_1876_; size_t v___x_1877_; size_t v___x_1878_; size_t v___x_1879_; size_t v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; 
v___x_1870_ = 32ULL;
v___x_1871_ = lean_uint64_shift_right(v___y_1869_, v___x_1870_);
v_fold_1872_ = lean_uint64_xor(v___y_1869_, v___x_1871_);
v___x_1873_ = 16ULL;
v___x_1874_ = lean_uint64_shift_right(v_fold_1872_, v___x_1873_);
v___x_1875_ = lean_uint64_xor(v_fold_1872_, v___x_1874_);
v___x_1876_ = lean_uint64_to_usize(v___x_1875_);
v___x_1877_ = lean_usize_of_nat(v___x_1867_);
v___x_1878_ = ((size_t)1ULL);
v___x_1879_ = lean_usize_sub(v___x_1877_, v___x_1878_);
v___x_1880_ = lean_usize_land(v___x_1876_, v___x_1879_);
v___x_1881_ = lean_array_uget_borrowed(v_buckets_1866_, v___x_1880_);
v___x_1882_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25___redArg(v_a_1865_, v___x_1881_);
return v___x_1882_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20___redArg___boxed(lean_object* v_m_1885_, lean_object* v_a_1886_){
_start:
{
lean_object* v_res_1887_; 
v_res_1887_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20___redArg(v_m_1885_, v_a_1886_);
lean_dec(v_a_1886_);
lean_dec_ref(v_m_1885_);
return v_res_1887_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38___redArg(lean_object* v_keys_1888_, lean_object* v_k_1889_, uint8_t v_miss_1890_, size_t v_i_1891_){
_start:
{
size_t v___x_1892_; uint8_t v___x_1893_; 
v___x_1892_ = lean_array_size(v_keys_1888_);
v___x_1893_ = lean_usize_dec_lt(v_i_1891_, v___x_1892_);
if (v___x_1893_ == 0)
{
return v_miss_1890_;
}
else
{
lean_object* v_key_1894_; uint8_t v___x_1895_; 
v_key_1894_ = lean_array_uget_borrowed(v_keys_1888_, v_i_1891_);
v___x_1895_ = l_Lean_instBEqExtraModUse_beq(v_k_1889_, v_key_1894_);
if (v___x_1895_ == 0)
{
size_t v___x_1896_; size_t v___x_1897_; 
v___x_1896_ = ((size_t)1ULL);
v___x_1897_ = lean_usize_add(v_i_1891_, v___x_1896_);
v_i_1891_ = v___x_1897_;
goto _start;
}
else
{
return v___x_1895_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38___redArg___boxed(lean_object* v_keys_1899_, lean_object* v_k_1900_, lean_object* v_miss_1901_, lean_object* v_i_1902_){
_start:
{
uint8_t v_miss_boxed_1903_; size_t v_i_boxed_1904_; uint8_t v_res_1905_; lean_object* v_r_1906_; 
v_miss_boxed_1903_ = lean_unbox(v_miss_1901_);
v_i_boxed_1904_ = lean_unbox_usize(v_i_1902_);
lean_dec(v_i_1902_);
v_res_1905_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38___redArg(v_keys_1899_, v_k_1900_, v_miss_boxed_1903_, v_i_boxed_1904_);
lean_dec_ref(v_k_1900_);
lean_dec_ref(v_keys_1899_);
v_r_1906_ = lean_box(v_res_1905_);
return v_r_1906_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31___redArg(lean_object* v_x_1907_, size_t v_x_1908_, lean_object* v_x_1909_){
_start:
{
if (lean_ptr_tag(v_x_1907_) == 0)
{
lean_object* v_es_1910_; lean_object* v___x_1911_; size_t v___x_1912_; size_t v___x_1913_; lean_object* v_j_1914_; lean_object* v___x_1915_; 
v_es_1910_ = lean_ctor_get(v_x_1907_, 0);
v___x_1911_ = lean_box(2);
v___x_1912_ = ((size_t)31ULL);
v___x_1913_ = lean_usize_land(v_x_1908_, v___x_1912_);
v_j_1914_ = lean_usize_to_nat(v___x_1913_);
v___x_1915_ = lean_array_get_borrowed(v___x_1911_, v_es_1910_, v_j_1914_);
lean_dec(v_j_1914_);
switch(lean_obj_tag(v___x_1915_))
{
case 0:
{
lean_object* v_key_1916_; uint8_t v___x_1917_; 
v_key_1916_ = lean_ctor_get(v___x_1915_, 0);
v___x_1917_ = l_Lean_instBEqExtraModUse_beq(v_x_1909_, v_key_1916_);
return v___x_1917_;
}
case 1:
{
lean_object* v_node_1918_; size_t v___x_1919_; size_t v___x_1920_; 
v_node_1918_ = lean_ctor_get(v___x_1915_, 0);
v___x_1919_ = ((size_t)5ULL);
v___x_1920_ = lean_usize_shift_right(v_x_1908_, v___x_1919_);
v_x_1907_ = v_node_1918_;
v_x_1908_ = v___x_1920_;
goto _start;
}
case 2:
{
uint8_t v___x_1922_; 
v___x_1922_ = 0;
return v___x_1922_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1923_; uint8_t v___x_1924_; size_t v_i_1925_; uint8_t v___x_1926_; 
v_ks_1923_ = lean_ctor_get(v_x_1907_, 0);
v___x_1924_ = 0;
v_i_1925_ = ((size_t)0ULL);
v___x_1926_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38___redArg(v_ks_1923_, v_x_1909_, v___x_1924_, v_i_1925_);
return v___x_1926_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31___redArg___boxed(lean_object* v_x_1927_, lean_object* v_x_1928_, lean_object* v_x_1929_){
_start:
{
size_t v_x_153409__boxed_1930_; uint8_t v_res_1931_; lean_object* v_r_1932_; 
v_x_153409__boxed_1930_ = lean_unbox_usize(v_x_1928_);
lean_dec(v_x_1928_);
v_res_1931_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31___redArg(v_x_1927_, v_x_153409__boxed_1930_, v_x_1929_);
lean_dec_ref(v_x_1929_);
lean_dec_ref(v_x_1927_);
v_r_1932_ = lean_box(v_res_1931_);
return v_r_1932_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22___redArg(lean_object* v_x_1933_, lean_object* v_x_1934_){
_start:
{
uint64_t v___x_1935_; size_t v___x_1936_; uint8_t v___x_1937_; 
v___x_1935_ = l_Lean_instHashableExtraModUse_hash(v_x_1934_);
v___x_1936_ = lean_uint64_to_usize(v___x_1935_);
v___x_1937_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31___redArg(v_x_1933_, v___x_1936_, v_x_1934_);
return v___x_1937_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22___redArg___boxed(lean_object* v_x_1938_, lean_object* v_x_1939_){
_start:
{
uint8_t v_res_1940_; lean_object* v_r_1941_; 
v_res_1940_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22___redArg(v_x_1938_, v_x_1939_);
lean_dec_ref(v_x_1939_);
lean_dec_ref(v_x_1938_);
v_r_1941_ = lean_box(v_res_1940_);
return v_r_1941_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(lean_object* v_cls_1942_, lean_object* v_msg_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_){
_start:
{
lean_object* v_ref_1949_; lean_object* v___y_1950_; uint8_t v___y_1951_; lean_object* v___x_1952_; lean_object* v_traceState_1953_; lean_object* v_env_1954_; lean_object* v_nextMacroScope_1955_; lean_object* v_ngen_1956_; lean_object* v_auxDeclNGen_1957_; lean_object* v_cache_1958_; lean_object* v_recordedDeps_1959_; lean_object* v_messages_1960_; lean_object* v_infoState_1961_; lean_object* v_snapshotTasks_1962_; lean_object* v___x_1964_; uint8_t v_isShared_1965_; uint8_t v_isSharedCheck_1990_; 
v_ref_1949_ = lean_ctor_get(v___y_1946_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1_spec__1(v_msg_1943_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_);
v___y_1950_ = _res.v0;
v___y_1951_ = _res.v1;
}
v___x_1952_ = lean_st_ref_take(v___y_1947_);
v_traceState_1953_ = lean_ctor_get(v___x_1952_, 4);
v_env_1954_ = lean_ctor_get(v___x_1952_, 0);
v_nextMacroScope_1955_ = lean_ctor_get(v___x_1952_, 1);
v_ngen_1956_ = lean_ctor_get(v___x_1952_, 2);
v_auxDeclNGen_1957_ = lean_ctor_get(v___x_1952_, 3);
v_cache_1958_ = lean_ctor_get(v___x_1952_, 5);
v_recordedDeps_1959_ = lean_ctor_get(v___x_1952_, 6);
v_messages_1960_ = lean_ctor_get(v___x_1952_, 7);
v_infoState_1961_ = lean_ctor_get(v___x_1952_, 8);
v_snapshotTasks_1962_ = lean_ctor_get(v___x_1952_, 9);
v_isSharedCheck_1990_ = !lean_is_exclusive(v___x_1952_);
if (v_isSharedCheck_1990_ == 0)
{
v___x_1964_ = v___x_1952_;
v_isShared_1965_ = v_isSharedCheck_1990_;
goto v_resetjp_1963_;
}
else
{
lean_inc(v_snapshotTasks_1962_);
lean_inc(v_infoState_1961_);
lean_inc(v_messages_1960_);
lean_inc(v_recordedDeps_1959_);
lean_inc(v_cache_1958_);
lean_inc(v_traceState_1953_);
lean_inc(v_auxDeclNGen_1957_);
lean_inc(v_ngen_1956_);
lean_inc(v_nextMacroScope_1955_);
lean_inc(v_env_1954_);
lean_dec(v___x_1952_);
v___x_1964_ = lean_box(0);
v_isShared_1965_ = v_isSharedCheck_1990_;
goto v_resetjp_1963_;
}
v_resetjp_1963_:
{
uint64_t v_tid_1966_; lean_object* v_traces_1967_; lean_object* v___x_1969_; uint8_t v_isShared_1970_; uint8_t v_isSharedCheck_1989_; 
v_tid_1966_ = lean_ctor_get_uint64(v_traceState_1953_, sizeof(void*)*1);
v_traces_1967_ = lean_ctor_get(v_traceState_1953_, 0);
v_isSharedCheck_1989_ = !lean_is_exclusive(v_traceState_1953_);
if (v_isSharedCheck_1989_ == 0)
{
v___x_1969_ = v_traceState_1953_;
v_isShared_1970_ = v_isSharedCheck_1989_;
goto v_resetjp_1968_;
}
else
{
lean_inc(v_traces_1967_);
lean_dec(v_traceState_1953_);
v___x_1969_ = lean_box(0);
v_isShared_1970_ = v_isSharedCheck_1989_;
goto v_resetjp_1968_;
}
v_resetjp_1968_:
{
lean_object* v___x_1971_; lean_object* v___x_1972_; double v___x_1973_; uint8_t v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; lean_object* v___x_1982_; 
v___x_1971_ = lean_box(0);
v___x_1972_ = lean_box(0);
v___x_1973_ = lean_float_of_bits(0ULL);
v___x_1974_ = 0;
v___x_1975_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__0));
v___x_1976_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1976_, 0, v_cls_1942_);
lean_ctor_set(v___x_1976_, 1, v___x_1972_);
lean_ctor_set(v___x_1976_, 2, v___x_1975_);
lean_ctor_set_float(v___x_1976_, sizeof(void*)*3, v___x_1973_);
lean_ctor_set_float(v___x_1976_, sizeof(void*)*3 + 8, v___x_1973_);
lean_ctor_set_uint8(v___x_1976_, sizeof(void*)*3 + 16, v___x_1974_);
v___x_1977_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__1));
v___x_1978_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1978_, 0, v___x_1976_);
lean_ctor_set(v___x_1978_, 1, v___y_1950_);
lean_ctor_set(v___x_1978_, 2, v___x_1977_);
lean_inc(v_ref_1949_);
v___x_1979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1979_, 0, v_ref_1949_);
lean_ctor_set(v___x_1979_, 1, v___x_1978_);
v___x_1980_ = l_Lean_PersistentArray_push___redArg(v_traces_1967_, v___x_1979_);
if (v_isShared_1970_ == 0)
{
lean_ctor_set(v___x_1969_, 0, v___x_1980_);
v___x_1982_ = v___x_1969_;
goto v_reusejp_1981_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v___x_1980_);
lean_ctor_set_uint64(v_reuseFailAlloc_1988_, sizeof(void*)*1, v_tid_1966_);
v___x_1982_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1981_;
}
v_reusejp_1981_:
{
lean_object* v___x_1984_; 
if (v_isShared_1965_ == 0)
{
lean_ctor_set(v___x_1964_, 4, v___x_1982_);
v___x_1984_ = v___x_1964_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v_env_1954_);
lean_ctor_set(v_reuseFailAlloc_1987_, 1, v_nextMacroScope_1955_);
lean_ctor_set(v_reuseFailAlloc_1987_, 2, v_ngen_1956_);
lean_ctor_set(v_reuseFailAlloc_1987_, 3, v_auxDeclNGen_1957_);
lean_ctor_set(v_reuseFailAlloc_1987_, 4, v___x_1982_);
lean_ctor_set(v_reuseFailAlloc_1987_, 5, v_cache_1958_);
lean_ctor_set(v_reuseFailAlloc_1987_, 6, v_recordedDeps_1959_);
lean_ctor_set(v_reuseFailAlloc_1987_, 7, v_messages_1960_);
lean_ctor_set(v_reuseFailAlloc_1987_, 8, v_infoState_1961_);
lean_ctor_set(v_reuseFailAlloc_1987_, 9, v_snapshotTasks_1962_);
v___x_1984_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
lean_object* v___x_1985_; uint8_t v_tag_1986_; 
v___x_1985_ = lean_st_ref_put(v___y_1947_, v___x_1984_);
v_tag_1986_ = 0;
struct lean_results_1 _res = {v___x_1971_, v_tag_1986_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6___boxed(lean_object* v_cls_1991_, lean_object* v_msg_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_){
_start:
{
lean_object* v_res_1998_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_1991_, v_msg_1992_, v___y_1993_, v___y_1994_, v___y_1995_, v___y_1996_);
v_res_1998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1998_, 0, _res.v0);
}
lean_dec(v___y_1996_);
lean_dec_ref(v___y_1995_);
lean_dec(v___y_1994_);
lean_dec_ref(v___y_1993_);
return v_res_1998_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___lam__0(lean_object* v_addEntryFn_1999_, lean_object* v_entry_2000_, lean_object* v_s_2001_){
_start:
{
lean_object* v_importedEntries_2002_; lean_object* v_state_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2011_; 
v_importedEntries_2002_ = lean_ctor_get(v_s_2001_, 0);
v_state_2003_ = lean_ctor_get(v_s_2001_, 1);
v_isSharedCheck_2011_ = !lean_is_exclusive(v_s_2001_);
if (v_isSharedCheck_2011_ == 0)
{
v___x_2005_ = v_s_2001_;
v_isShared_2006_ = v_isSharedCheck_2011_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_state_2003_);
lean_inc(v_importedEntries_2002_);
lean_dec(v_s_2001_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2011_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v_state_2007_; lean_object* v___x_2009_; 
v_state_2007_ = lean_apply_2(v_addEntryFn_1999_, v_state_2003_, v_entry_2000_);
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 1, v_state_2007_);
v___x_2009_ = v___x_2005_;
goto v_reusejp_2008_;
}
else
{
lean_object* v_reuseFailAlloc_2010_; 
v_reuseFailAlloc_2010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2010_, 0, v_importedEntries_2002_);
lean_ctor_set(v_reuseFailAlloc_2010_, 1, v_state_2007_);
v___x_2009_ = v_reuseFailAlloc_2010_;
goto v_reusejp_2008_;
}
v_reusejp_2008_:
{
return v___x_2009_;
}
}
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__0(void){
_start:
{
lean_object* v___x_2012_; 
v___x_2012_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_2012_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__1(void){
_start:
{
lean_object* v___x_2013_; lean_object* v___x_2014_; 
v___x_2013_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__0);
v___x_2014_ = lean_thunk_pure(v___x_2013_);
return v___x_2014_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__2(void){
_start:
{
lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
v___x_2015_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__1);
v___x_2016_ = lean_box(0);
v___x_2017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2017_, 0, v___x_2016_);
lean_ctor_set(v___x_2017_, 1, v___x_2015_);
return v___x_2017_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__3(void){
_start:
{
lean_object* v___x_2018_; lean_object* v___x_2019_; 
v___x_2018_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__2);
v___x_2019_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2018_);
return v___x_2019_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__7(void){
_start:
{
lean_object* v___x_2024_; lean_object* v___x_2025_; 
v___x_2024_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__6));
v___x_2025_ = l_Lean_stringToMessageData(v___x_2024_);
return v___x_2025_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__9(void){
_start:
{
lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2027_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__8));
v___x_2028_ = l_Lean_stringToMessageData(v___x_2027_);
return v___x_2028_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__10(void){
_start:
{
lean_object* v___x_2029_; lean_object* v___x_2030_; 
v___x_2029_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__0));
v___x_2030_ = l_Lean_stringToMessageData(v___x_2029_);
return v___x_2030_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__11(void){
_start:
{
lean_object* v_cls_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; 
v_cls_2031_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__5));
v___x_2032_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__2));
v___x_2033_ = l_Lean_Name_append(v___x_2032_, v_cls_2031_);
return v___x_2033_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__13(void){
_start:
{
lean_object* v___x_2035_; lean_object* v___x_2036_; 
v___x_2035_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__12));
v___x_2036_ = l_Lean_stringToMessageData(v___x_2035_);
return v___x_2036_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__15(void){
_start:
{
lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2038_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__14));
v___x_2039_ = l_Lean_stringToMessageData(v___x_2038_);
return v___x_2039_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18(lean_object* v_mod_2044_, uint8_t v_isMeta_2045_, lean_object* v_hint_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_){
_start:
{
lean_object* v___y_2053_; lean_object* v___y_2054_; lean_object* v___y_2055_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2058_; lean_object* v___y_2059_; lean_object* v___y_2060_; lean_object* v___y_2061_; lean_object* v___y_2062_; lean_object* v___y_2063_; lean_object* v___x_2084_; lean_object* v_env_2085_; uint8_t v_isExporting_2086_; lean_object* v_entry_2087_; lean_object* v___x_2088_; lean_object* v_env_2089_; lean_object* v___x_2090_; lean_object* v_toEnvExtension_2091_; lean_object* v_addEntryFn_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; uint8_t v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v_state_2098_; lean_object* v___x_2100_; uint8_t v_isShared_2101_; uint8_t v_isSharedCheck_2184_; 
v___x_2084_ = lean_st_ref_get(v___y_2050_);
v_env_2085_ = lean_ctor_get(v___x_2084_, 0);
lean_inc_ref(v_env_2085_);
lean_dec(v___x_2084_);
v_isExporting_2086_ = lean_ctor_get_uint8(v_env_2085_, sizeof(void*)*13);
lean_dec_ref(v_env_2085_);
lean_inc(v_mod_2044_);
v_entry_2087_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_2087_, 0, v_mod_2044_);
lean_ctor_set_uint8(v_entry_2087_, sizeof(void*)*1, v_isExporting_2086_);
lean_ctor_set_uint8(v_entry_2087_, sizeof(void*)*1 + 1, v_isMeta_2045_);
v___x_2088_ = lean_st_ref_get(v___y_2050_);
v_env_2089_ = lean_ctor_get(v___x_2088_, 0);
lean_inc_ref(v_env_2089_);
lean_dec(v___x_2088_);
v___x_2090_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_2091_ = lean_ctor_get(v___x_2090_, 0);
v_addEntryFn_2092_ = lean_ctor_get(v___x_2090_, 3);
v___x_2093_ = lean_box(1);
v___x_2094_ = lean_box(0);
v___x_2095_ = 0;
v___x_2096_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__3);
v___x_2097_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2096_, v_toEnvExtension_2091_, v_env_2089_, v___x_2093_, v___x_2094_, v___x_2095_);
lean_dec_ref(v_env_2089_);
v_state_2098_ = lean_ctor_get(v___x_2097_, 1);
v_isSharedCheck_2184_ = !lean_is_exclusive(v___x_2097_);
if (v_isSharedCheck_2184_ == 0)
{
lean_object* v_unused_2185_; 
v_unused_2185_ = lean_ctor_get(v___x_2097_, 0);
lean_dec(v_unused_2185_);
v___x_2100_ = v___x_2097_;
v_isShared_2101_ = v_isSharedCheck_2184_;
goto v_resetjp_2099_;
}
else
{
lean_inc(v_state_2098_);
lean_dec(v___x_2097_);
v___x_2100_ = lean_box(0);
v_isShared_2101_ = v_isSharedCheck_2184_;
goto v_resetjp_2099_;
}
v___jp_2052_:
{
lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; lean_object* v_mctx_2068_; lean_object* v_zetaDeltaFVarIds_2069_; lean_object* v_postponed_2070_; lean_object* v_diag_2071_; lean_object* v___x_2073_; uint8_t v_isShared_2074_; uint8_t v_isSharedCheck_2082_; 
v___x_2064_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1);
v___x_2065_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2065_, 0, v___y_2063_);
lean_ctor_set(v___x_2065_, 1, v___y_2061_);
lean_ctor_set(v___x_2065_, 2, v___y_2056_);
lean_ctor_set(v___x_2065_, 3, v___y_2055_);
lean_ctor_set(v___x_2065_, 4, v___y_2060_);
lean_ctor_set(v___x_2065_, 5, v___x_2064_);
lean_ctor_set(v___x_2065_, 6, v___y_2062_);
lean_ctor_set(v___x_2065_, 7, v___y_2054_);
lean_ctor_set(v___x_2065_, 8, v___y_2057_);
lean_ctor_set(v___x_2065_, 9, v___y_2059_);
v___x_2066_ = lean_st_ref_put(v___y_2053_, v___x_2065_);
v___x_2067_ = lean_st_ref_take(v___y_2058_);
v_mctx_2068_ = lean_ctor_get(v___x_2067_, 0);
v_zetaDeltaFVarIds_2069_ = lean_ctor_get(v___x_2067_, 2);
v_postponed_2070_ = lean_ctor_get(v___x_2067_, 3);
v_diag_2071_ = lean_ctor_get(v___x_2067_, 4);
v_isSharedCheck_2082_ = !lean_is_exclusive(v___x_2067_);
if (v_isSharedCheck_2082_ == 0)
{
lean_object* v_unused_2083_; 
v_unused_2083_ = lean_ctor_get(v___x_2067_, 1);
lean_dec(v_unused_2083_);
v___x_2073_ = v___x_2067_;
v_isShared_2074_ = v_isSharedCheck_2082_;
goto v_resetjp_2072_;
}
else
{
lean_inc(v_diag_2071_);
lean_inc(v_postponed_2070_);
lean_inc(v_zetaDeltaFVarIds_2069_);
lean_inc(v_mctx_2068_);
lean_dec(v___x_2067_);
v___x_2073_ = lean_box(0);
v_isShared_2074_ = v_isSharedCheck_2082_;
goto v_resetjp_2072_;
}
v_resetjp_2072_:
{
lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2078_; 
v___x_2075_ = lean_box(0);
v___x_2076_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6);
if (v_isShared_2074_ == 0)
{
lean_ctor_set(v___x_2073_, 1, v___x_2076_);
v___x_2078_ = v___x_2073_;
goto v_reusejp_2077_;
}
else
{
lean_object* v_reuseFailAlloc_2081_; 
v_reuseFailAlloc_2081_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2081_, 0, v_mctx_2068_);
lean_ctor_set(v_reuseFailAlloc_2081_, 1, v___x_2076_);
lean_ctor_set(v_reuseFailAlloc_2081_, 2, v_zetaDeltaFVarIds_2069_);
lean_ctor_set(v_reuseFailAlloc_2081_, 3, v_postponed_2070_);
lean_ctor_set(v_reuseFailAlloc_2081_, 4, v_diag_2071_);
v___x_2078_ = v_reuseFailAlloc_2081_;
goto v_reusejp_2077_;
}
v_reusejp_2077_:
{
lean_object* v___x_2079_; uint8_t v_tag_2080_; 
v___x_2079_ = lean_st_ref_put(v___y_2058_, v___x_2078_);
v_tag_2080_ = 0;
struct lean_results_1 _res = {v___x_2075_, v_tag_2080_};
return _res;
}
}
}
v_resetjp_2099_:
{
lean_object* v_snd_2102_; lean_object* v___x_2104_; uint8_t v_isShared_2105_; uint8_t v_isSharedCheck_2182_; 
v_snd_2102_ = lean_ctor_get(v_state_2098_, 1);
v_isSharedCheck_2182_ = !lean_is_exclusive(v_state_2098_);
if (v_isSharedCheck_2182_ == 0)
{
lean_object* v_unused_2183_; 
v_unused_2183_ = lean_ctor_get(v_state_2098_, 0);
lean_dec(v_unused_2183_);
v___x_2104_ = v_state_2098_;
v_isShared_2105_ = v_isSharedCheck_2182_;
goto v_resetjp_2103_;
}
else
{
lean_inc(v_snd_2102_);
lean_dec(v_state_2098_);
v___x_2104_ = lean_box(0);
v_isShared_2105_ = v_isSharedCheck_2182_;
goto v_resetjp_2103_;
}
v_resetjp_2103_:
{
lean_object* v___x_2106_; uint8_t v___x_2107_; 
v___x_2106_ = lean_thunk_get_own(v_snd_2102_);
lean_dec(v_snd_2102_);
v___x_2107_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22___redArg(v___x_2106_, v_entry_2087_);
lean_dec(v___x_2106_);
if (v___x_2107_ == 0)
{
lean_object* v_toCold_2108_; lean_object* v_options_2109_; lean_object* v_inheritedTraceOptions_2110_; uint8_t v_hasTrace_2111_; lean_object* v___f_2112_; uint8_t v___x_2113_; lean_object* v___y_2115_; lean_object* v___y_2116_; 
v_toCold_2108_ = lean_ctor_get(v___y_2049_, 0);
v_options_2109_ = lean_ctor_get(v_toCold_2108_, 2);
v_inheritedTraceOptions_2110_ = lean_ctor_get(v_toCold_2108_, 11);
v_hasTrace_2111_ = lean_ctor_get_uint8(v_options_2109_, sizeof(void*)*1);
lean_inc(v_addEntryFn_2092_);
v___f_2112_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___lam__0), 3, 2);
lean_closure_set(v___f_2112_, 0, v_addEntryFn_2092_);
lean_closure_set(v___f_2112_, 1, v_entry_2087_);
v___x_2113_ = 1;
if (v_hasTrace_2111_ == 0)
{
lean_del_object(v___x_2104_);
lean_del_object(v___x_2100_);
lean_dec(v_hint_2046_);
lean_dec(v_mod_2044_);
v___y_2115_ = v___y_2048_;
v___y_2116_ = v___y_2050_;
goto v___jp_2114_;
}
else
{
lean_object* v_cls_2142_; lean_object* v___y_2144_; lean_object* v___y_2145_; lean_object* v___y_2152_; lean_object* v___y_2153_; lean_object* v___x_2167_; uint8_t v___x_2168_; 
v_cls_2142_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__5));
v___x_2167_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__11);
v___x_2168_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2110_, v_options_2109_, v___x_2167_);
if (v___x_2168_ == 0)
{
lean_del_object(v___x_2104_);
lean_del_object(v___x_2100_);
lean_dec(v_hint_2046_);
lean_dec(v_mod_2044_);
v___y_2115_ = v___y_2048_;
v___y_2116_ = v___y_2050_;
goto v___jp_2114_;
}
else
{
lean_object* v___x_2169_; lean_object* v___y_2171_; 
v___x_2169_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__13);
if (v_isExporting_2086_ == 0)
{
lean_object* v___x_2178_; 
v___x_2178_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__18));
v___y_2171_ = v___x_2178_;
goto v___jp_2170_;
}
else
{
lean_object* v___x_2179_; 
v___x_2179_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__19));
v___y_2171_ = v___x_2179_;
goto v___jp_2170_;
}
v___jp_2170_:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; 
lean_inc_ref(v___y_2171_);
v___x_2172_ = l_Lean_stringToMessageData(v___y_2171_);
v___x_2173_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2173_, 0, v___x_2169_);
lean_ctor_set(v___x_2173_, 1, v___x_2172_);
v___x_2174_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__15);
v___x_2175_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2175_, 0, v___x_2173_);
lean_ctor_set(v___x_2175_, 1, v___x_2174_);
if (v_isMeta_2045_ == 0)
{
lean_object* v___x_2176_; 
v___x_2176_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__16));
v___y_2152_ = v___x_2175_;
v___y_2153_ = v___x_2176_;
goto v___jp_2151_;
}
else
{
lean_object* v___x_2177_; 
v___x_2177_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__17));
v___y_2152_ = v___x_2175_;
v___y_2153_ = v___x_2177_;
goto v___jp_2151_;
}
}
}
v___jp_2143_:
{
lean_object* v___x_2147_; 
if (v_isShared_2105_ == 0)
{
lean_ctor_set_tag(v___x_2104_, 8);
lean_ctor_set(v___x_2104_, 1, v___y_2145_);
lean_ctor_set(v___x_2104_, 0, v___y_2144_);
v___x_2147_ = v___x_2104_;
goto v_reusejp_2146_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v___y_2144_);
lean_ctor_set(v_reuseFailAlloc_2150_, 1, v___y_2145_);
v___x_2147_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2146_;
}
v_reusejp_2146_:
{
lean_object* v___y_2148_; uint8_t v___y_2149_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_2142_, v___x_2147_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_);
v___y_2148_ = _res.v0;
v___y_2149_ = _res.v1;
}
if (v___y_2149_ == 0)
{
lean_dec(v___y_2148_);
v___y_2115_ = v___y_2048_;
v___y_2116_ = v___y_2050_;
goto v___jp_2114_;
}
else
{
lean_dec_ref(v___f_2112_);
struct lean_results_1 _res = {v___y_2148_, v___y_2149_};
return _res;
}
}
}
v___jp_2151_:
{
lean_object* v___x_2154_; lean_object* v___x_2156_; 
lean_inc_ref(v___y_2153_);
v___x_2154_ = l_Lean_stringToMessageData(v___y_2153_);
if (v_isShared_2101_ == 0)
{
lean_ctor_set_tag(v___x_2100_, 8);
lean_ctor_set(v___x_2100_, 1, v___x_2154_);
lean_ctor_set(v___x_2100_, 0, v___y_2152_);
v___x_2156_ = v___x_2100_;
goto v_reusejp_2155_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v___y_2152_);
lean_ctor_set(v_reuseFailAlloc_2166_, 1, v___x_2154_);
v___x_2156_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2155_;
}
v_reusejp_2155_:
{
lean_object* v___x_2157_; lean_object* v___x_2158_; lean_object* v___x_2159_; lean_object* v___x_2160_; uint8_t v___x_2161_; 
v___x_2157_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__7);
v___x_2158_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2158_, 0, v___x_2156_);
lean_ctor_set(v___x_2158_, 1, v___x_2157_);
v___x_2159_ = l_Lean_MessageData_ofName(v_mod_2044_);
v___x_2160_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2160_, 0, v___x_2158_);
lean_ctor_set(v___x_2160_, 1, v___x_2159_);
v___x_2161_ = l_Lean_Name_isAnonymous(v_hint_2046_);
if (v___x_2161_ == 0)
{
lean_object* v___x_2162_; lean_object* v___x_2163_; lean_object* v___x_2164_; 
v___x_2162_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__9);
v___x_2163_ = l_Lean_MessageData_ofName(v_hint_2046_);
v___x_2164_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2164_, 0, v___x_2162_);
lean_ctor_set(v___x_2164_, 1, v___x_2163_);
v___y_2144_ = v___x_2160_;
v___y_2145_ = v___x_2164_;
goto v___jp_2143_;
}
else
{
lean_object* v___x_2165_; 
lean_dec(v_hint_2046_);
v___x_2165_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___closed__10);
v___y_2144_ = v___x_2160_;
v___y_2145_ = v___x_2165_;
goto v___jp_2143_;
}
}
}
}
v___jp_2114_:
{
lean_object* v___x_2117_; uint8_t v_logWrites_2118_; 
v___x_2117_ = lean_st_ref_take(v___y_2116_);
v_logWrites_2118_ = lean_ctor_get_uint8(v_toEnvExtension_2091_, sizeof(void*)*6);
if (v_logWrites_2118_ == 0)
{
lean_object* v_env_2119_; lean_object* v_nextMacroScope_2120_; lean_object* v_ngen_2121_; lean_object* v_auxDeclNGen_2122_; lean_object* v_traceState_2123_; lean_object* v_recordedDeps_2124_; lean_object* v_messages_2125_; lean_object* v_infoState_2126_; lean_object* v_snapshotTasks_2127_; lean_object* v_asyncMode_2128_; lean_object* v___x_2129_; 
v_env_2119_ = lean_ctor_get(v___x_2117_, 0);
lean_inc_ref(v_env_2119_);
v_nextMacroScope_2120_ = lean_ctor_get(v___x_2117_, 1);
lean_inc(v_nextMacroScope_2120_);
v_ngen_2121_ = lean_ctor_get(v___x_2117_, 2);
lean_inc_ref(v_ngen_2121_);
v_auxDeclNGen_2122_ = lean_ctor_get(v___x_2117_, 3);
lean_inc_ref(v_auxDeclNGen_2122_);
v_traceState_2123_ = lean_ctor_get(v___x_2117_, 4);
lean_inc_ref(v_traceState_2123_);
v_recordedDeps_2124_ = lean_ctor_get(v___x_2117_, 6);
lean_inc_ref(v_recordedDeps_2124_);
v_messages_2125_ = lean_ctor_get(v___x_2117_, 7);
lean_inc_ref(v_messages_2125_);
v_infoState_2126_ = lean_ctor_get(v___x_2117_, 8);
lean_inc_ref(v_infoState_2126_);
v_snapshotTasks_2127_ = lean_ctor_get(v___x_2117_, 9);
lean_inc_ref(v_snapshotTasks_2127_);
lean_dec(v___x_2117_);
v_asyncMode_2128_ = lean_ctor_get(v_toEnvExtension_2091_, 2);
lean_inc_ref(v_toEnvExtension_2091_);
v___x_2129_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2091_, v_env_2119_, v___f_2112_, v_asyncMode_2128_, v___x_2094_, v___x_2113_);
v___y_2053_ = v___y_2116_;
v___y_2054_ = v_messages_2125_;
v___y_2055_ = v_auxDeclNGen_2122_;
v___y_2056_ = v_ngen_2121_;
v___y_2057_ = v_infoState_2126_;
v___y_2058_ = v___y_2115_;
v___y_2059_ = v_snapshotTasks_2127_;
v___y_2060_ = v_traceState_2123_;
v___y_2061_ = v_nextMacroScope_2120_;
v___y_2062_ = v_recordedDeps_2124_;
v___y_2063_ = v___x_2129_;
goto v___jp_2052_;
}
else
{
lean_object* v_env_2130_; lean_object* v_nextMacroScope_2131_; lean_object* v_ngen_2132_; lean_object* v_auxDeclNGen_2133_; lean_object* v_traceState_2134_; lean_object* v_recordedDeps_2135_; lean_object* v_messages_2136_; lean_object* v_infoState_2137_; lean_object* v_snapshotTasks_2138_; lean_object* v_asyncMode_2139_; lean_object* v___x_2140_; lean_object* v___x_2141_; 
v_env_2130_ = lean_ctor_get(v___x_2117_, 0);
lean_inc_ref(v_env_2130_);
v_nextMacroScope_2131_ = lean_ctor_get(v___x_2117_, 1);
lean_inc(v_nextMacroScope_2131_);
v_ngen_2132_ = lean_ctor_get(v___x_2117_, 2);
lean_inc_ref(v_ngen_2132_);
v_auxDeclNGen_2133_ = lean_ctor_get(v___x_2117_, 3);
lean_inc_ref(v_auxDeclNGen_2133_);
v_traceState_2134_ = lean_ctor_get(v___x_2117_, 4);
lean_inc_ref(v_traceState_2134_);
v_recordedDeps_2135_ = lean_ctor_get(v___x_2117_, 6);
lean_inc_ref(v_recordedDeps_2135_);
v_messages_2136_ = lean_ctor_get(v___x_2117_, 7);
lean_inc_ref(v_messages_2136_);
v_infoState_2137_ = lean_ctor_get(v___x_2117_, 8);
lean_inc_ref(v_infoState_2137_);
v_snapshotTasks_2138_ = lean_ctor_get(v___x_2117_, 9);
lean_inc_ref(v_snapshotTasks_2138_);
lean_dec(v___x_2117_);
v_asyncMode_2139_ = lean_ctor_get(v_toEnvExtension_2091_, 2);
lean_inc_ref_n(v_toEnvExtension_2091_, 2);
v___x_2140_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2091_, v_env_2130_);
lean_dec_ref(v_env_2130_);
v___x_2141_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2091_, v___x_2140_, v___f_2112_, v_asyncMode_2139_, v___x_2094_, v___x_2113_);
v___y_2053_ = v___y_2116_;
v___y_2054_ = v_messages_2136_;
v___y_2055_ = v_auxDeclNGen_2133_;
v___y_2056_ = v_ngen_2132_;
v___y_2057_ = v_infoState_2137_;
v___y_2058_ = v___y_2115_;
v___y_2059_ = v_snapshotTasks_2138_;
v___y_2060_ = v_traceState_2134_;
v___y_2061_ = v_nextMacroScope_2131_;
v___y_2062_ = v_recordedDeps_2135_;
v___y_2063_ = v___x_2141_;
goto v___jp_2052_;
}
}
}
else
{
lean_object* v___x_2180_; uint8_t v_tag_2181_; 
lean_del_object(v___x_2104_);
lean_del_object(v___x_2100_);
lean_dec_ref_known(v_entry_2087_, 1);
lean_dec(v_hint_2046_);
lean_dec(v_mod_2044_);
v___x_2180_ = lean_box(0);
v_tag_2181_ = 0;
struct lean_results_1 _res = {v___x_2180_, v_tag_2181_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18___boxed(lean_object* v_mod_2186_, lean_object* v_isMeta_2187_, lean_object* v_hint_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_){
_start:
{
uint8_t v_isMeta_boxed_2194_; lean_object* v_res_2195_; 
v_isMeta_boxed_2194_ = lean_unbox(v_isMeta_2187_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18(v_mod_2186_, v_isMeta_boxed_2194_, v_hint_2188_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_);
v_res_2195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2195_, 0, _res.v0);
}
lean_dec(v___y_2192_);
lean_dec_ref(v___y_2191_);
lean_dec(v___y_2190_);
lean_dec_ref(v___y_2189_);
return v_res_2195_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__19(lean_object* v___x_2196_, lean_object* v_declName_2197_, lean_object* v_as_2198_, size_t v_sz_2199_, size_t v_i_2200_, lean_object* v_b_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_){
_start:
{
uint8_t v___x_2207_; 
v___x_2207_ = lean_usize_dec_lt(v_i_2200_, v_sz_2199_);
if (v___x_2207_ == 0)
{
uint8_t v_tag_2208_; 
lean_dec(v_declName_2197_);
v_tag_2208_ = 0;
struct lean_results_1 _res = {v_b_2201_, v_tag_2208_};
return _res;
}
else
{
lean_object* v___x_2209_; lean_object* v_modules_2210_; lean_object* v___x_2211_; lean_object* v_a_2212_; lean_object* v___x_2213_; lean_object* v_toImport_2214_; lean_object* v_module_2215_; lean_object* v___x_2216_; uint8_t v___x_2217_; lean_object* v___y_2218_; uint8_t v___y_2219_; 
v___x_2209_ = l_Lean_Environment_header(v___x_2196_);
v_modules_2210_ = lean_ctor_get(v___x_2209_, 3);
lean_inc_ref(v_modules_2210_);
lean_dec_ref(v___x_2209_);
v___x_2211_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_2212_ = lean_array_uget_borrowed(v_as_2198_, v_i_2200_);
v___x_2213_ = lean_array_get(v___x_2211_, v_modules_2210_, v_a_2212_);
lean_dec_ref(v_modules_2210_);
v_toImport_2214_ = lean_ctor_get(v___x_2213_, 0);
lean_inc_ref(v_toImport_2214_);
lean_dec(v___x_2213_);
v_module_2215_ = lean_ctor_get(v_toImport_2214_, 0);
lean_inc(v_module_2215_);
lean_dec_ref(v_toImport_2214_);
v___x_2216_ = lean_box(0);
v___x_2217_ = 0;
lean_inc(v_declName_2197_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18(v_module_2215_, v___x_2217_, v_declName_2197_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_);
v___y_2218_ = _res.v0;
v___y_2219_ = _res.v1;
}
if (v___y_2219_ == 0)
{
size_t v___x_2220_; size_t v___x_2221_; 
lean_dec(v___y_2218_);
v___x_2220_ = ((size_t)1ULL);
v___x_2221_ = lean_usize_add(v_i_2200_, v___x_2220_);
v_i_2200_ = v___x_2221_;
v_b_2201_ = v___x_2216_;
goto _start;
}
else
{
lean_dec(v_declName_2197_);
struct lean_results_1 _res = {v___y_2218_, v___y_2219_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__19___boxed(lean_object* v___x_2224_, lean_object* v_declName_2225_, lean_object* v_as_2226_, lean_object* v_sz_2227_, lean_object* v_i_2228_, lean_object* v_b_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_){
_start:
{
size_t v_sz_boxed_2235_; size_t v_i_boxed_2236_; lean_object* v_res_2237_; 
v_sz_boxed_2235_ = lean_unbox_usize(v_sz_2227_);
lean_dec(v_sz_2227_);
v_i_boxed_2236_ = lean_unbox_usize(v_i_2228_);
lean_dec(v_i_2228_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__19(v___x_2224_, v_declName_2225_, v_as_2226_, v_sz_boxed_2235_, v_i_boxed_2236_, v_b_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_);
v_res_2237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2237_, 0, _res.v0);
}
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec_ref(v_as_2226_);
lean_dec_ref(v___x_2224_);
return v_res_2237_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__0(void){
_start:
{
lean_object* v___x_2238_; 
v___x_2238_ = l_Std_HashMap_instInhabited___redArg();
return v___x_2238_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__1(void){
_start:
{
lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2239_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__0);
v___x_2240_ = lean_thunk_pure(v___x_2239_);
return v___x_2240_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__2(void){
_start:
{
lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2241_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__1);
v___x_2242_ = lean_box(0);
v___x_2243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2243_, 0, v___x_2242_);
lean_ctor_set(v___x_2243_, 1, v___x_2241_);
return v___x_2243_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__3(void){
_start:
{
lean_object* v___x_2244_; lean_object* v___x_2245_; 
v___x_2244_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__2);
v___x_2245_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_2244_);
return v___x_2245_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14(lean_object* v_declName_2248_, uint8_t v_isMeta_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_){
_start:
{
lean_object* v___x_2255_; lean_object* v_env_2259_; lean_object* v___y_2261_; lean_object* v___x_2268_; 
v___x_2255_ = lean_st_ref_get(v___y_2253_);
v_env_2259_ = lean_ctor_get(v___x_2255_, 0);
lean_inc_ref(v_env_2259_);
lean_dec(v___x_2255_);
v___x_2268_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2259_, v_declName_2248_);
if (!lean_is_scalar(v___x_2268_))
{
lean_object* v_val_2269_; lean_object* v___x_2270_; lean_object* v_modules_2271_; lean_object* v___x_2272_; uint8_t v___x_2273_; 
v_val_2269_ = lean_ctor_get(v___x_2268_, 0);
lean_inc(v_val_2269_);
lean_dec_ref_known(v___x_2268_, 1);
v___x_2270_ = l_Lean_Environment_header(v_env_2259_);
v_modules_2271_ = lean_ctor_get(v___x_2270_, 3);
lean_inc_ref(v_modules_2271_);
lean_dec_ref(v___x_2270_);
v___x_2272_ = lean_array_get_size(v_modules_2271_);
v___x_2273_ = lean_nat_dec_lt(v_val_2269_, v___x_2272_);
if (v___x_2273_ == 0)
{
lean_dec_ref(v_modules_2271_);
lean_dec(v_val_2269_);
lean_dec_ref(v_env_2259_);
lean_dec(v_declName_2248_);
goto v___jp_2256_;
}
else
{
lean_object* v___x_2274_; lean_object* v___x_2275_; uint8_t v___y_2277_; 
v___x_2274_ = lean_array_fget(v_modules_2271_, v_val_2269_);
lean_dec(v_val_2269_);
lean_dec_ref(v_modules_2271_);
v___x_2275_ = lean_st_ref_get(v___y_2253_);
if (v_isMeta_2249_ == 0)
{
lean_dec(v___x_2275_);
v___y_2277_ = v_isMeta_2249_;
goto v___jp_2276_;
}
else
{
lean_object* v_env_2295_; lean_object* v___x_2296_; uint8_t v___x_2297_; 
v_env_2295_ = lean_ctor_get(v___x_2275_, 0);
lean_inc_ref(v_env_2295_);
lean_dec(v___x_2275_);
v___x_2296_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2295_, v_declName_2248_);
lean_inc(v_declName_2248_);
v___x_2297_ = l_Lean_isMarkedMeta(v_env_2295_, v_declName_2248_, v___x_2296_);
lean_dec(v___x_2296_);
lean_dec_ref(v_env_2295_);
if (v___x_2297_ == 0)
{
v___y_2277_ = v_isMeta_2249_;
goto v___jp_2276_;
}
else
{
uint8_t v___x_2298_; 
v___x_2298_ = 0;
v___y_2277_ = v___x_2298_;
goto v___jp_2276_;
}
}
v___jp_2276_:
{
lean_object* v_toImport_2278_; lean_object* v_module_2279_; lean_object* v___y_2280_; uint8_t v___y_2281_; 
v_toImport_2278_ = lean_ctor_get(v___x_2274_, 0);
lean_inc_ref(v_toImport_2278_);
lean_dec(v___x_2274_);
v_module_2279_ = lean_ctor_get(v_toImport_2278_, 0);
lean_inc(v_module_2279_);
lean_dec_ref(v_toImport_2278_);
lean_inc(v_declName_2248_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18(v_module_2279_, v___y_2277_, v_declName_2248_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_);
v___y_2280_ = _res.v0;
v___y_2281_ = _res.v1;
}
if (v___y_2281_ == 0)
{
lean_object* v___x_2282_; lean_object* v_toEnvExtension_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; uint8_t v___x_2286_; lean_object* v___x_2287_; lean_object* v___x_2288_; lean_object* v_state_2289_; lean_object* v_snd_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; 
lean_dec(v___y_2280_);
v___x_2282_ = l_Lean_indirectModUseExt;
v_toEnvExtension_2283_ = lean_ctor_get(v___x_2282_, 0);
v___x_2284_ = lean_box(1);
v___x_2285_ = lean_box(0);
v___x_2286_ = 0;
v___x_2287_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__3);
v___x_2288_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2287_, v_toEnvExtension_2283_, v_env_2259_, v___x_2284_, v___x_2285_, v___x_2286_);
v_state_2289_ = lean_ctor_get(v___x_2288_, 1);
lean_inc(v_state_2289_);
lean_dec(v___x_2288_);
v_snd_2290_ = lean_ctor_get(v_state_2289_, 1);
lean_inc(v_snd_2290_);
lean_dec(v_state_2289_);
v___x_2291_ = lean_thunk_get_own(v_snd_2290_);
lean_dec(v_snd_2290_);
v___x_2292_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20___redArg(v___x_2291_, v_declName_2248_);
lean_dec(v___x_2291_);
if (!lean_is_scalar(v___x_2292_))
{
lean_object* v_val_2294_; 
v_val_2294_ = lean_ctor_get(v___x_2292_, 0);
lean_inc(v_val_2294_);
lean_dec_ref_known(v___x_2292_, 1);
v___y_2261_ = v_val_2294_;
goto v___jp_2260_;
}
else
{
lean_object* v___x_2293_; 
v___x_2293_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___closed__4));
v___y_2261_ = v___x_2293_;
goto v___jp_2260_;
}
}
else
{
lean_dec_ref(v_env_2259_);
lean_dec(v_declName_2248_);
struct lean_results_1 _res = {v___y_2280_, v___y_2281_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_2259_);
lean_dec(v_declName_2248_);
goto v___jp_2256_;
}
v___jp_2256_:
{
lean_object* v___x_2257_; uint8_t v_tag_2258_; 
v___x_2257_ = lean_box(0);
v_tag_2258_ = 0;
struct lean_results_1 _res = {v___x_2257_, v_tag_2258_};
return _res;
}
v___jp_2260_:
{
lean_object* v___x_2262_; size_t v_sz_2263_; size_t v___x_2264_; lean_object* v___y_2265_; uint8_t v___y_2266_; 
v___x_2262_ = lean_box(0);
v_sz_2263_ = lean_array_size(v___y_2261_);
v___x_2264_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__19(v_env_2259_, v_declName_2248_, v___y_2261_, v_sz_2263_, v___x_2264_, v___x_2262_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_);
v___y_2265_ = _res.v0;
v___y_2266_ = _res.v1;
}
lean_dec_ref(v___y_2261_);
lean_dec_ref(v_env_2259_);
if (v___y_2266_ == 0)
{
uint8_t v_tag_2267_; 
lean_dec(v___y_2265_);
v_tag_2267_ = 0;
struct lean_results_1 _res = {v___x_2262_, v_tag_2267_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2265_, v___y_2266_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14___boxed(lean_object* v_declName_2299_, lean_object* v_isMeta_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_){
_start:
{
uint8_t v_isMeta_boxed_2306_; lean_object* v_res_2307_; 
v_isMeta_boxed_2306_ = lean_unbox(v_isMeta_2300_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14(v_declName_2299_, v_isMeta_boxed_2306_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
v_res_2307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2307_, 0, _res.v0);
}
lean_dec(v___y_2304_);
lean_dec_ref(v___y_2303_);
lean_dec(v___y_2302_);
lean_dec_ref(v___y_2301_);
return v_res_2307_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__13(lean_object* v_a_2308_, lean_object* v_a_2309_){
_start:
{
if (!lean_is_scalar(v_a_2308_))
{
lean_object* v_head_2311_; lean_object* v_tail_2312_; lean_object* v___x_2314_; uint8_t v_isShared_2315_; uint8_t v_isSharedCheck_2321_; 
v_head_2311_ = lean_ctor_get(v_a_2308_, 0);
v_tail_2312_ = lean_ctor_get(v_a_2308_, 1);
v_isSharedCheck_2321_ = !lean_is_exclusive(v_a_2308_);
if (v_isSharedCheck_2321_ == 0)
{
v___x_2314_ = v_a_2308_;
v_isShared_2315_ = v_isSharedCheck_2321_;
goto v_resetjp_2313_;
}
else
{
lean_inc(v_tail_2312_);
lean_inc(v_head_2311_);
lean_dec(v_a_2308_);
v___x_2314_ = lean_box(0);
v_isShared_2315_ = v_isSharedCheck_2321_;
goto v_resetjp_2313_;
}
v_resetjp_2313_:
{
lean_object* v___x_2316_; lean_object* v___x_2318_; 
v___x_2316_ = l_Lean_MessageData_ofExpr(v_head_2311_);
if (v_isShared_2315_ == 0)
{
lean_ctor_set(v___x_2314_, 1, v_a_2309_);
lean_ctor_set(v___x_2314_, 0, v___x_2316_);
v___x_2318_ = v___x_2314_;
goto v_reusejp_2317_;
}
else
{
lean_object* v_reuseFailAlloc_2320_; 
v_reuseFailAlloc_2320_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2320_, 0, v___x_2316_);
lean_ctor_set(v_reuseFailAlloc_2320_, 1, v_a_2309_);
v___x_2318_ = v_reuseFailAlloc_2320_;
goto v_reusejp_2317_;
}
v_reusejp_2317_:
{
v_a_2308_ = v_tail_2312_;
v_a_2309_ = v___x_2318_;
goto _start;
}
}
}
else
{
lean_object* v___x_2310_; 
v___x_2310_ = l_List_reverse___redArg(v_a_2309_);
return v___x_2310_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27_spec__34___redArg(lean_object* v_x_2322_, lean_object* v_x_2323_, lean_object* v_x_2324_, lean_object* v_x_2325_){
_start:
{
lean_object* v_ks_2326_; lean_object* v_vs_2327_; lean_object* v___x_2329_; uint8_t v_isShared_2330_; uint8_t v_isSharedCheck_2351_; 
v_ks_2326_ = lean_ctor_get(v_x_2322_, 0);
v_vs_2327_ = lean_ctor_get(v_x_2322_, 1);
v_isSharedCheck_2351_ = !lean_is_exclusive(v_x_2322_);
if (v_isSharedCheck_2351_ == 0)
{
v___x_2329_ = v_x_2322_;
v_isShared_2330_ = v_isSharedCheck_2351_;
goto v_resetjp_2328_;
}
else
{
lean_inc(v_vs_2327_);
lean_inc(v_ks_2326_);
lean_dec(v_x_2322_);
v___x_2329_ = lean_box(0);
v_isShared_2330_ = v_isSharedCheck_2351_;
goto v_resetjp_2328_;
}
v_resetjp_2328_:
{
lean_object* v___x_2331_; uint8_t v___x_2332_; 
v___x_2331_ = lean_array_get_size(v_ks_2326_);
v___x_2332_ = lean_nat_dec_lt(v_x_2323_, v___x_2331_);
if (v___x_2332_ == 0)
{
lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2336_; 
lean_dec(v_x_2323_);
v___x_2333_ = lean_array_push(v_ks_2326_, v_x_2324_);
v___x_2334_ = lean_array_push(v_vs_2327_, v_x_2325_);
if (v_isShared_2330_ == 0)
{
lean_ctor_set(v___x_2329_, 1, v___x_2334_);
lean_ctor_set(v___x_2329_, 0, v___x_2333_);
v___x_2336_ = v___x_2329_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v___x_2333_);
lean_ctor_set(v_reuseFailAlloc_2337_, 1, v___x_2334_);
v___x_2336_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
return v___x_2336_;
}
}
else
{
lean_object* v_k_x27_2338_; uint8_t v___x_2339_; 
v_k_x27_2338_ = lean_array_fget_borrowed(v_ks_2326_, v_x_2323_);
v___x_2339_ = l_Lean_instBEqMVarId_beq(v_x_2324_, v_k_x27_2338_);
if (v___x_2339_ == 0)
{
lean_object* v___x_2341_; 
if (v_isShared_2330_ == 0)
{
v___x_2341_ = v___x_2329_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2345_; 
v_reuseFailAlloc_2345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2345_, 0, v_ks_2326_);
lean_ctor_set(v_reuseFailAlloc_2345_, 1, v_vs_2327_);
v___x_2341_ = v_reuseFailAlloc_2345_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
lean_object* v___x_2342_; lean_object* v___x_2343_; 
v___x_2342_ = lean_unsigned_to_nat(1u);
v___x_2343_ = lean_nat_add(v_x_2323_, v___x_2342_);
lean_dec(v_x_2323_);
v_x_2322_ = v___x_2341_;
v_x_2323_ = v___x_2343_;
goto _start;
}
}
else
{
lean_object* v___x_2346_; lean_object* v___x_2347_; lean_object* v___x_2349_; 
v___x_2346_ = lean_array_fset(v_ks_2326_, v_x_2323_, v_x_2324_);
v___x_2347_ = lean_array_fset(v_vs_2327_, v_x_2323_, v_x_2325_);
lean_dec(v_x_2323_);
if (v_isShared_2330_ == 0)
{
lean_ctor_set(v___x_2329_, 1, v___x_2347_);
lean_ctor_set(v___x_2329_, 0, v___x_2346_);
v___x_2349_ = v___x_2329_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v___x_2346_);
lean_ctor_set(v_reuseFailAlloc_2350_, 1, v___x_2347_);
v___x_2349_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
return v___x_2349_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27___redArg(lean_object* v_n_2352_, lean_object* v_k_2353_, lean_object* v_v_2354_){
_start:
{
lean_object* v___x_2355_; lean_object* v___x_2356_; 
v___x_2355_ = lean_unsigned_to_nat(0u);
v___x_2356_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27_spec__34___redArg(v_n_2352_, v___x_2355_, v_k_2353_, v_v_2354_);
return v___x_2356_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg___closed__0(void){
_start:
{
lean_object* v___x_2357_; 
v___x_2357_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2357_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg(lean_object* v_x_2358_, size_t v_x_2359_, size_t v_x_2360_, lean_object* v_x_2361_, lean_object* v_x_2362_){
_start:
{
if (lean_ptr_tag(v_x_2358_) == 0)
{
lean_object* v_es_2363_; size_t v___x_2364_; size_t v___x_2365_; lean_object* v_j_2366_; lean_object* v___x_2367_; uint8_t v___x_2368_; 
v_es_2363_ = lean_ctor_get(v_x_2358_, 0);
v___x_2364_ = ((size_t)31ULL);
v___x_2365_ = lean_usize_land(v_x_2359_, v___x_2364_);
v_j_2366_ = lean_usize_to_nat(v___x_2365_);
v___x_2367_ = lean_array_get_size(v_es_2363_);
v___x_2368_ = lean_nat_dec_lt(v_j_2366_, v___x_2367_);
if (v___x_2368_ == 0)
{
lean_dec(v_j_2366_);
lean_dec(v_x_2362_);
lean_dec(v_x_2361_);
return v_x_2358_;
}
else
{
lean_object* v___x_2370_; uint8_t v_isShared_2371_; uint8_t v_isSharedCheck_2408_; 
lean_inc_ref(v_es_2363_);
v_isSharedCheck_2408_ = !lean_is_exclusive(v_x_2358_);
if (v_isSharedCheck_2408_ == 0)
{
lean_object* v_unused_2409_; 
v_unused_2409_ = lean_ctor_get(v_x_2358_, 0);
lean_dec(v_unused_2409_);
v___x_2370_ = v_x_2358_;
v_isShared_2371_ = v_isSharedCheck_2408_;
goto v_resetjp_2369_;
}
else
{
lean_dec(v_x_2358_);
v___x_2370_ = lean_box(0);
v_isShared_2371_ = v_isSharedCheck_2408_;
goto v_resetjp_2369_;
}
v_resetjp_2369_:
{
lean_object* v_xs_2372_; lean_object* v_v_2373_; lean_object* v___x_2374_; lean_object* v_xs_x27_2375_; lean_object* v___y_2377_; 
v_xs_2372_ = lean_ensure_exclusive_array(v_es_2363_);
v_v_2373_ = lean_array_fget_borrowed(v_xs_2372_, v_j_2366_);
v___x_2374_ = lean_box(0);
v_xs_x27_2375_ = lean_array_fset_exclusive_no_dec(v_xs_2372_, v_j_2366_, v___x_2374_);
switch(lean_obj_tag(v_v_2373_))
{
case 0:
{
lean_object* v_key_2382_; lean_object* v_val_2383_; lean_object* v___x_2385_; uint8_t v_isShared_2386_; uint8_t v_isSharedCheck_2393_; 
v_key_2382_ = lean_ctor_get(v_v_2373_, 0);
v_val_2383_ = lean_ctor_get(v_v_2373_, 1);
v_isSharedCheck_2393_ = !lean_is_exclusive(v_v_2373_);
if (v_isSharedCheck_2393_ == 0)
{
v___x_2385_ = v_v_2373_;
v_isShared_2386_ = v_isSharedCheck_2393_;
goto v_resetjp_2384_;
}
else
{
lean_inc(v_val_2383_);
lean_inc(v_key_2382_);
lean_dec(v_v_2373_);
v___x_2385_ = lean_box(0);
v_isShared_2386_ = v_isSharedCheck_2393_;
goto v_resetjp_2384_;
}
v_resetjp_2384_:
{
uint8_t v___x_2387_; 
v___x_2387_ = l_Lean_instBEqMVarId_beq(v_x_2361_, v_key_2382_);
if (v___x_2387_ == 0)
{
lean_object* v___x_2388_; lean_object* v___x_2389_; 
lean_del_object(v___x_2385_);
v___x_2388_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2382_, v_val_2383_, v_x_2361_, v_x_2362_);
v___x_2389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2389_, 0, v___x_2388_);
v___y_2377_ = v___x_2389_;
goto v___jp_2376_;
}
else
{
lean_object* v___x_2391_; 
lean_dec(v_val_2383_);
lean_dec(v_key_2382_);
if (v_isShared_2386_ == 0)
{
lean_ctor_set(v___x_2385_, 1, v_x_2362_);
lean_ctor_set(v___x_2385_, 0, v_x_2361_);
v___x_2391_ = v___x_2385_;
goto v_reusejp_2390_;
}
else
{
lean_object* v_reuseFailAlloc_2392_; 
v_reuseFailAlloc_2392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2392_, 0, v_x_2361_);
lean_ctor_set(v_reuseFailAlloc_2392_, 1, v_x_2362_);
v___x_2391_ = v_reuseFailAlloc_2392_;
goto v_reusejp_2390_;
}
v_reusejp_2390_:
{
v___y_2377_ = v___x_2391_;
goto v___jp_2376_;
}
}
}
}
case 1:
{
lean_object* v_node_2394_; lean_object* v___x_2396_; uint8_t v_isShared_2397_; uint8_t v_isSharedCheck_2406_; 
v_node_2394_ = lean_ctor_get(v_v_2373_, 0);
v_isSharedCheck_2406_ = !lean_is_exclusive(v_v_2373_);
if (v_isSharedCheck_2406_ == 0)
{
v___x_2396_ = v_v_2373_;
v_isShared_2397_ = v_isSharedCheck_2406_;
goto v_resetjp_2395_;
}
else
{
lean_inc(v_node_2394_);
lean_dec(v_v_2373_);
v___x_2396_ = lean_box(0);
v_isShared_2397_ = v_isSharedCheck_2406_;
goto v_resetjp_2395_;
}
v_resetjp_2395_:
{
size_t v___x_2398_; size_t v___x_2399_; size_t v___x_2400_; size_t v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2404_; 
v___x_2398_ = ((size_t)5ULL);
v___x_2399_ = lean_usize_shift_right(v_x_2359_, v___x_2398_);
v___x_2400_ = ((size_t)1ULL);
v___x_2401_ = lean_usize_add(v_x_2360_, v___x_2400_);
v___x_2402_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg(v_node_2394_, v___x_2399_, v___x_2401_, v_x_2361_, v_x_2362_);
if (v_isShared_2397_ == 0)
{
lean_ctor_set(v___x_2396_, 0, v___x_2402_);
v___x_2404_ = v___x_2396_;
goto v_reusejp_2403_;
}
else
{
lean_object* v_reuseFailAlloc_2405_; 
v_reuseFailAlloc_2405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2405_, 0, v___x_2402_);
v___x_2404_ = v_reuseFailAlloc_2405_;
goto v_reusejp_2403_;
}
v_reusejp_2403_:
{
v___y_2377_ = v___x_2404_;
goto v___jp_2376_;
}
}
}
case 2:
{
lean_object* v___x_2407_; 
v___x_2407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2407_, 0, v_x_2361_);
lean_ctor_set(v___x_2407_, 1, v_x_2362_);
v___y_2377_ = v___x_2407_;
goto v___jp_2376_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2376_:
{
lean_object* v___x_2378_; lean_object* v___x_2380_; 
v___x_2378_ = lean_array_fset(v_xs_x27_2375_, v_j_2366_, v___y_2377_);
lean_dec(v_j_2366_);
if (v_isShared_2371_ == 0)
{
lean_ctor_set(v___x_2370_, 0, v___x_2378_);
v___x_2380_ = v___x_2370_;
goto v_reusejp_2379_;
}
else
{
lean_object* v_reuseFailAlloc_2381_; 
v_reuseFailAlloc_2381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2381_, 0, v___x_2378_);
v___x_2380_ = v_reuseFailAlloc_2381_;
goto v_reusejp_2379_;
}
v_reusejp_2379_:
{
return v___x_2380_;
}
}
}
}
}
else
{
lean_object* v_ks_2410_; lean_object* v_vs_2411_; lean_object* v___x_2413_; uint8_t v_isShared_2414_; uint8_t v_isSharedCheck_2429_; 
v_ks_2410_ = lean_ctor_get(v_x_2358_, 0);
v_vs_2411_ = lean_ctor_get(v_x_2358_, 1);
v_isSharedCheck_2429_ = !lean_is_exclusive(v_x_2358_);
if (v_isSharedCheck_2429_ == 0)
{
v___x_2413_ = v_x_2358_;
v_isShared_2414_ = v_isSharedCheck_2429_;
goto v_resetjp_2412_;
}
else
{
lean_inc(v_vs_2411_);
lean_inc(v_ks_2410_);
lean_dec(v_x_2358_);
v___x_2413_ = lean_box(0);
v_isShared_2414_ = v_isSharedCheck_2429_;
goto v_resetjp_2412_;
}
v_resetjp_2412_:
{
lean_object* v___x_2416_; 
if (v_isShared_2414_ == 0)
{
v___x_2416_ = v___x_2413_;
goto v_reusejp_2415_;
}
else
{
lean_object* v_reuseFailAlloc_2428_; 
v_reuseFailAlloc_2428_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2428_, 0, v_ks_2410_);
lean_ctor_set(v_reuseFailAlloc_2428_, 1, v_vs_2411_);
v___x_2416_ = v_reuseFailAlloc_2428_;
goto v_reusejp_2415_;
}
v_reusejp_2415_:
{
lean_object* v_newNode_2417_; size_t v___x_2418_; uint8_t v___x_2419_; 
v_newNode_2417_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27___redArg(v___x_2416_, v_x_2361_, v_x_2362_);
v___x_2418_ = ((size_t)7ULL);
v___x_2419_ = lean_usize_dec_le(v___x_2418_, v_x_2360_);
if (v___x_2419_ == 0)
{
lean_object* v___x_2420_; lean_object* v___x_2421_; uint8_t v___x_2422_; 
v___x_2420_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2417_);
v___x_2421_ = lean_unsigned_to_nat(4u);
v___x_2422_ = lean_nat_dec_lt(v___x_2420_, v___x_2421_);
lean_dec(v___x_2420_);
if (v___x_2422_ == 0)
{
lean_object* v_ks_2423_; lean_object* v_vs_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___x_2427_; 
v_ks_2423_ = lean_ctor_get(v_newNode_2417_, 0);
lean_inc_ref(v_ks_2423_);
v_vs_2424_ = lean_ctor_get(v_newNode_2417_, 1);
lean_inc_ref(v_vs_2424_);
lean_dec_ref(v_newNode_2417_);
v___x_2425_ = lean_unsigned_to_nat(0u);
v___x_2426_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg___closed__0);
v___x_2427_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28___redArg(v_x_2360_, v_ks_2423_, v_vs_2424_, v___x_2425_, v___x_2426_);
lean_dec_ref(v_vs_2424_);
lean_dec_ref(v_ks_2423_);
return v___x_2427_;
}
else
{
return v_newNode_2417_;
}
}
else
{
return v_newNode_2417_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28___redArg(size_t v_depth_2430_, lean_object* v_keys_2431_, lean_object* v_vals_2432_, lean_object* v_i_2433_, lean_object* v_entries_2434_){
_start:
{
lean_object* v___x_2435_; uint8_t v___x_2436_; 
v___x_2435_ = lean_array_get_size(v_keys_2431_);
v___x_2436_ = lean_nat_dec_lt(v_i_2433_, v___x_2435_);
if (v___x_2436_ == 0)
{
lean_dec(v_i_2433_);
return v_entries_2434_;
}
else
{
lean_object* v_k_2437_; lean_object* v_v_2438_; uint64_t v___x_2439_; size_t v_h_2440_; size_t v___x_2441_; lean_object* v___x_2442_; size_t v___x_2443_; size_t v___x_2444_; size_t v___x_2445_; size_t v_h_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; 
v_k_2437_ = lean_array_fget_borrowed(v_keys_2431_, v_i_2433_);
v_v_2438_ = lean_array_fget_borrowed(v_vals_2432_, v_i_2433_);
v___x_2439_ = l_Lean_instHashableMVarId_hash(v_k_2437_);
v_h_2440_ = lean_uint64_to_usize(v___x_2439_);
v___x_2441_ = ((size_t)5ULL);
v___x_2442_ = lean_unsigned_to_nat(1u);
v___x_2443_ = ((size_t)1ULL);
v___x_2444_ = lean_usize_sub(v_depth_2430_, v___x_2443_);
v___x_2445_ = lean_usize_mul(v___x_2441_, v___x_2444_);
v_h_2446_ = lean_usize_shift_right(v_h_2440_, v___x_2445_);
v___x_2447_ = lean_nat_add(v_i_2433_, v___x_2442_);
lean_dec(v_i_2433_);
lean_inc(v_v_2438_);
lean_inc(v_k_2437_);
v___x_2448_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg(v_entries_2434_, v_h_2446_, v_depth_2430_, v_k_2437_, v_v_2438_);
v_i_2433_ = v___x_2447_;
v_entries_2434_ = v___x_2448_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28___redArg___boxed(lean_object* v_depth_2450_, lean_object* v_keys_2451_, lean_object* v_vals_2452_, lean_object* v_i_2453_, lean_object* v_entries_2454_){
_start:
{
size_t v_depth_boxed_2455_; lean_object* v_res_2456_; 
v_depth_boxed_2455_ = lean_unbox_usize(v_depth_2450_);
lean_dec(v_depth_2450_);
v_res_2456_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28___redArg(v_depth_boxed_2455_, v_keys_2451_, v_vals_2452_, v_i_2453_, v_entries_2454_);
lean_dec_ref(v_vals_2452_);
lean_dec_ref(v_keys_2451_);
return v_res_2456_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg___boxed(lean_object* v_x_2457_, lean_object* v_x_2458_, lean_object* v_x_2459_, lean_object* v_x_2460_, lean_object* v_x_2461_){
_start:
{
size_t v_x_154171__boxed_2462_; size_t v_x_154172__boxed_2463_; lean_object* v_res_2464_; 
v_x_154171__boxed_2462_ = lean_unbox_usize(v_x_2458_);
lean_dec(v_x_2458_);
v_x_154172__boxed_2463_ = lean_unbox_usize(v_x_2459_);
lean_dec(v_x_2459_);
v_res_2464_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg(v_x_2457_, v_x_154171__boxed_2462_, v_x_154172__boxed_2463_, v_x_2460_, v_x_2461_);
return v_res_2464_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13___redArg(lean_object* v_x_2465_, lean_object* v_x_2466_, lean_object* v_x_2467_){
_start:
{
uint64_t v___x_2468_; size_t v___x_2469_; size_t v___x_2470_; lean_object* v___x_2471_; 
v___x_2468_ = l_Lean_instHashableMVarId_hash(v_x_2466_);
v___x_2469_ = lean_uint64_to_usize(v___x_2468_);
v___x_2470_ = ((size_t)1ULL);
v___x_2471_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg(v_x_2465_, v___x_2469_, v___x_2470_, v_x_2466_, v_x_2467_);
return v___x_2471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(lean_object* v_mvarId_2472_, lean_object* v_val_2473_, lean_object* v___y_2474_){
_start:
{
lean_object* v___x_2476_; lean_object* v_mctx_2477_; lean_object* v_cache_2478_; lean_object* v_zetaDeltaFVarIds_2479_; lean_object* v_postponed_2480_; lean_object* v_diag_2481_; lean_object* v___x_2483_; uint8_t v_isShared_2484_; uint8_t v_isSharedCheck_2510_; 
v___x_2476_ = lean_st_ref_take(v___y_2474_);
v_mctx_2477_ = lean_ctor_get(v___x_2476_, 0);
v_cache_2478_ = lean_ctor_get(v___x_2476_, 1);
v_zetaDeltaFVarIds_2479_ = lean_ctor_get(v___x_2476_, 2);
v_postponed_2480_ = lean_ctor_get(v___x_2476_, 3);
v_diag_2481_ = lean_ctor_get(v___x_2476_, 4);
v_isSharedCheck_2510_ = !lean_is_exclusive(v___x_2476_);
if (v_isSharedCheck_2510_ == 0)
{
v___x_2483_ = v___x_2476_;
v_isShared_2484_ = v_isSharedCheck_2510_;
goto v_resetjp_2482_;
}
else
{
lean_inc(v_diag_2481_);
lean_inc(v_postponed_2480_);
lean_inc(v_zetaDeltaFVarIds_2479_);
lean_inc(v_cache_2478_);
lean_inc(v_mctx_2477_);
lean_dec(v___x_2476_);
v___x_2483_ = lean_box(0);
v_isShared_2484_ = v_isSharedCheck_2510_;
goto v_resetjp_2482_;
}
v_resetjp_2482_:
{
lean_object* v_depth_2485_; lean_object* v_levelAssignDepth_2486_; lean_object* v_lmvarCounter_2487_; lean_object* v_mvarCounter_2488_; lean_object* v_lDecls_2489_; lean_object* v_decls_2490_; lean_object* v_userNames_2491_; lean_object* v_lAssignment_2492_; lean_object* v_eAssignment_2493_; lean_object* v_dAssignment_2494_; lean_object* v_instanceTypedMVars_2495_; lean_object* v___x_2497_; uint8_t v_isShared_2498_; uint8_t v_isSharedCheck_2509_; 
v_depth_2485_ = lean_ctor_get(v_mctx_2477_, 0);
v_levelAssignDepth_2486_ = lean_ctor_get(v_mctx_2477_, 1);
v_lmvarCounter_2487_ = lean_ctor_get(v_mctx_2477_, 2);
v_mvarCounter_2488_ = lean_ctor_get(v_mctx_2477_, 3);
v_lDecls_2489_ = lean_ctor_get(v_mctx_2477_, 4);
v_decls_2490_ = lean_ctor_get(v_mctx_2477_, 5);
v_userNames_2491_ = lean_ctor_get(v_mctx_2477_, 6);
v_lAssignment_2492_ = lean_ctor_get(v_mctx_2477_, 7);
v_eAssignment_2493_ = lean_ctor_get(v_mctx_2477_, 8);
v_dAssignment_2494_ = lean_ctor_get(v_mctx_2477_, 9);
v_instanceTypedMVars_2495_ = lean_ctor_get(v_mctx_2477_, 10);
v_isSharedCheck_2509_ = !lean_is_exclusive(v_mctx_2477_);
if (v_isSharedCheck_2509_ == 0)
{
v___x_2497_ = v_mctx_2477_;
v_isShared_2498_ = v_isSharedCheck_2509_;
goto v_resetjp_2496_;
}
else
{
lean_inc(v_instanceTypedMVars_2495_);
lean_inc(v_dAssignment_2494_);
lean_inc(v_eAssignment_2493_);
lean_inc(v_lAssignment_2492_);
lean_inc(v_userNames_2491_);
lean_inc(v_decls_2490_);
lean_inc(v_lDecls_2489_);
lean_inc(v_mvarCounter_2488_);
lean_inc(v_lmvarCounter_2487_);
lean_inc(v_levelAssignDepth_2486_);
lean_inc(v_depth_2485_);
lean_dec(v_mctx_2477_);
v___x_2497_ = lean_box(0);
v_isShared_2498_ = v_isSharedCheck_2509_;
goto v_resetjp_2496_;
}
v_resetjp_2496_:
{
lean_object* v___x_2499_; lean_object* v___x_2500_; lean_object* v___x_2502_; 
v___x_2499_ = lean_box(0);
v___x_2500_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13___redArg(v_eAssignment_2493_, v_mvarId_2472_, v_val_2473_);
if (v_isShared_2498_ == 0)
{
lean_ctor_set(v___x_2497_, 8, v___x_2500_);
v___x_2502_ = v___x_2497_;
goto v_reusejp_2501_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v_depth_2485_);
lean_ctor_set(v_reuseFailAlloc_2508_, 1, v_levelAssignDepth_2486_);
lean_ctor_set(v_reuseFailAlloc_2508_, 2, v_lmvarCounter_2487_);
lean_ctor_set(v_reuseFailAlloc_2508_, 3, v_mvarCounter_2488_);
lean_ctor_set(v_reuseFailAlloc_2508_, 4, v_lDecls_2489_);
lean_ctor_set(v_reuseFailAlloc_2508_, 5, v_decls_2490_);
lean_ctor_set(v_reuseFailAlloc_2508_, 6, v_userNames_2491_);
lean_ctor_set(v_reuseFailAlloc_2508_, 7, v_lAssignment_2492_);
lean_ctor_set(v_reuseFailAlloc_2508_, 8, v___x_2500_);
lean_ctor_set(v_reuseFailAlloc_2508_, 9, v_dAssignment_2494_);
lean_ctor_set(v_reuseFailAlloc_2508_, 10, v_instanceTypedMVars_2495_);
v___x_2502_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2501_;
}
v_reusejp_2501_:
{
lean_object* v___x_2504_; 
if (v_isShared_2484_ == 0)
{
lean_ctor_set(v___x_2483_, 0, v___x_2502_);
v___x_2504_ = v___x_2483_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2507_; 
v_reuseFailAlloc_2507_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2507_, 0, v___x_2502_);
lean_ctor_set(v_reuseFailAlloc_2507_, 1, v_cache_2478_);
lean_ctor_set(v_reuseFailAlloc_2507_, 2, v_zetaDeltaFVarIds_2479_);
lean_ctor_set(v_reuseFailAlloc_2507_, 3, v_postponed_2480_);
lean_ctor_set(v_reuseFailAlloc_2507_, 4, v_diag_2481_);
v___x_2504_ = v_reuseFailAlloc_2507_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
lean_object* v___x_2505_; uint8_t v_tag_2506_; 
v___x_2505_ = lean_st_ref_put(v___y_2474_, v___x_2504_);
v_tag_2506_ = 0;
struct lean_results_1 _res = {v___x_2499_, v_tag_2506_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg___boxed(lean_object* v_mvarId_2511_, lean_object* v_val_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_){
_start:
{
lean_object* v_res_2515_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v_mvarId_2511_, v_val_2512_, v___y_2513_);
v_res_2515_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2515_, 0, _res.v0);
}
lean_dec(v___y_2513_);
return v_res_2515_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__8(lean_object* v___x_2516_, lean_object* v_a_2517_, uint8_t v_a_2518_, lean_object* v_____r_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_){
_start:
{
lean_object* v___y_2525_; uint8_t v___y_2526_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_2516_, v_a_2517_, v___y_2521_);
v___y_2525_ = _res.v0;
v___y_2526_ = _res.v1;
}
if (v___y_2526_ == 0)
{
lean_object* v___x_2527_; lean_object* v___x_2528_; lean_object* v___x_2529_; uint8_t v_tag_2530_; 
lean_dec(v___y_2525_);
v___x_2527_ = lean_box(0);
v___x_2528_ = lean_box(v_a_2518_);
v___x_2529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2529_, 0, v___x_2527_);
lean_ctor_set(v___x_2529_, 1, v___x_2528_);
v_tag_2530_ = 0;
struct lean_results_1 _res = {v___x_2529_, v_tag_2530_};
return _res;
}
else
{
uint8_t v_tag_2531_; 
v_tag_2531_ = 1;
struct lean_results_1 _res = {v___y_2525_, v_tag_2531_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__8___boxed(lean_object* v___x_2532_, lean_object* v_a_2533_, lean_object* v_a_2534_, lean_object* v_____r_2535_, lean_object* v___y_2536_, lean_object* v___y_2537_, lean_object* v___y_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_){
_start:
{
uint8_t v_a_154389__boxed_2541_; lean_object* v_res_2542_; 
v_a_154389__boxed_2541_ = lean_unbox(v_a_2534_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__8(v___x_2532_, v_a_2533_, v_a_154389__boxed_2541_, v_____r_2535_, v___y_2536_, v___y_2537_, v___y_2538_, v___y_2539_);
v_res_2542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2542_, 0, _res.v0);
}
lean_dec(v___y_2539_);
lean_dec_ref(v___y_2538_);
lean_dec(v___y_2537_);
lean_dec_ref(v___y_2536_);
return v_res_2542_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0(lean_object* v___x_2546_, lean_object* v___x_2547_, lean_object* v___x_2548_, lean_object* v_snd_2549_, lean_object* v_a_2550_, uint8_t v_compile_2551_, uint8_t v_logCompileErrors_2552_, uint8_t v_isMeta_2553_, uint8_t v___x_2554_, uint8_t v_exposeAux_2555_, lean_object* v_____r_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_, lean_object* v___y_2560_){
_start:
{
lean_object* v___x_2562_; lean_object* v___x_2563_; uint8_t v___x_2564_; 
v___x_2562_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2559_);
v___x_2563_ = l_Lean_Meta_backward_inferInstanceAs_wrap_data;
v___x_2564_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_2562_, v___x_2563_);
lean_dec_ref(v___x_2562_);
if (v___x_2564_ == 0)
{
lean_object* v___y_2565_; uint8_t v___y_2566_; 
lean_dec_ref(v_a_2550_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_2546_, v___x_2547_, v___y_2558_);
v___y_2565_ = _res.v0;
v___y_2566_ = _res.v1;
}
if (v___y_2566_ == 0)
{
lean_object* v___x_2567_; lean_object* v___x_2568_; uint8_t v_tag_2569_; 
lean_dec(v___y_2565_);
v___x_2567_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2567_, 0, v___x_2548_);
lean_ctor_set(v___x_2567_, 1, v_snd_2549_);
v___x_2568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2568_, 0, v___x_2567_);
v_tag_2569_ = 0;
struct lean_results_1 _res = {v___x_2568_, v_tag_2569_};
return _res;
}
else
{
uint8_t v_tag_2570_; 
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
v_tag_2570_ = 1;
struct lean_results_1 _res = {v___y_2565_, v_tag_2570_};
return _res;
}
}
else
{
lean_object* v___x_2571_; 
lean_inc_ref(v___x_2547_);
v___x_2571_ = lean_infer_type(v___x_2547_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_);
if (lean_ptr_tag(v___x_2571_) == 0)
{
lean_object* v_a_2572_; lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2695_; 
v_a_2572_ = lean_ctor_get(v___x_2571_, 0);
v_isSharedCheck_2695_ = !lean_is_exclusive(v___x_2571_);
if (v_isSharedCheck_2695_ == 0)
{
v___x_2574_ = v___x_2571_;
v_isShared_2575_ = v_isSharedCheck_2695_;
goto v_resetjp_2573_;
}
else
{
lean_inc(v_a_2572_);
lean_dec(v___x_2571_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2695_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v___y_2576_; uint8_t v___y_2577_; 
lean_inc(v_a_2572_);
lean_inc_ref(v_a_2550_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_2550_, v_a_2572_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_);
v___y_2576_ = _res.v0;
v___y_2577_ = _res.v1;
}
if (v___y_2577_ == 0)
{
uint8_t v___x_2578_; 
v___x_2578_ = lean_unbox(v___y_2576_);
if (v___x_2578_ == 0)
{
lean_object* v___x_2579_; lean_object* v___y_2580_; uint8_t v___y_2581_; 
v___x_2579_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__1));
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg(v___x_2579_, v___y_2560_);
v___y_2580_ = _res.v0;
v___y_2581_ = _res.v1;
}
if (v___y_2581_ == 0)
{
lean_object* v___y_2583_; lean_object* v___y_2584_; lean_object* v___y_2594_; lean_object* v___y_2595_; uint8_t v___y_2603_; lean_object* v___y_2648_; lean_object* v___x_2655_; lean_object* v___x_2656_; uint8_t v___y_2658_; 
v___x_2655_ = lean_box(v___x_2554_);
lean_inc_n(v___y_2576_, 2);
lean_inc_ref(v_a_2550_);
lean_inc(v___y_2580_);
v___x_2656_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxDefinition___boxed), 11, 6);
lean_closure_set(v___x_2656_, 0, v___y_2580_);
lean_closure_set(v___x_2656_, 1, v_a_2550_);
lean_closure_set(v___x_2656_, 2, v___x_2547_);
lean_closure_set(v___x_2656_, 3, v___y_2576_);
lean_closure_set(v___x_2656_, 4, v___y_2576_);
lean_closure_set(v___x_2656_, 5, v___x_2655_);
if (v_exposeAux_2555_ == 0)
{
lean_dec(v___y_2576_);
v___y_2658_ = v___x_2564_;
goto v___jp_2657_;
}
else
{
uint8_t v___x_2684_; 
v___x_2684_ = lean_unbox(v___y_2576_);
lean_dec(v___y_2576_);
v___y_2658_ = v___x_2684_;
goto v___jp_2657_;
}
v___jp_2582_:
{
lean_object* v___y_2585_; uint8_t v___y_2586_; 
{
struct lean_results_1 _res = l_Lean_enableRealizationsForConst(v___y_2580_, v___y_2583_, v___y_2584_);
v___y_2585_ = _res.v0;
v___y_2586_ = _res.v1;
}
if (v___y_2586_ == 0)
{
lean_object* v___x_2587_; lean_object* v___x_2589_; 
lean_dec(v___y_2585_);
v___x_2587_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2587_, 0, v___x_2548_);
lean_ctor_set(v___x_2587_, 1, v_snd_2549_);
if (v_isShared_2575_ == 0)
{
lean_ctor_set_tag(v___x_2574_, 1);
lean_ctor_set(v___x_2574_, 0, v___x_2587_);
v___x_2589_ = v___x_2574_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v___x_2587_);
v___x_2589_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
uint8_t v_tag_2590_; 
v_tag_2590_ = 0;
struct lean_results_1 _res = {v___x_2589_, v_tag_2590_};
return _res;
}
}
else
{
uint8_t v_tag_2592_; 
lean_del_object(v___x_2574_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
v_tag_2592_ = 1;
struct lean_results_1 _res = {v___y_2585_, v_tag_2592_};
return _res;
}
}
v___jp_2593_:
{
if (v_compile_2551_ == 0)
{
v___y_2583_ = v___y_2594_;
v___y_2584_ = v___y_2595_;
goto v___jp_2582_;
}
else
{
lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2598_; lean_object* v___y_2599_; uint8_t v___y_2600_; 
v___x_2596_ = lean_unsigned_to_nat(1u);
v___x_2597_ = lean_mk_empty_array_with_capacity(v___x_2596_);
lean_inc(v___y_2580_);
v___x_2598_ = lean_array_push(v___x_2597_, v___y_2580_);
{
struct lean_results_1 _res = l_Lean_compileDecls(v___x_2598_, v_logCompileErrors_2552_, v___y_2594_, v___y_2595_);
v___y_2599_ = _res.v0;
v___y_2600_ = _res.v1;
}
if (v___y_2600_ == 0)
{
lean_dec(v___y_2599_);
v___y_2583_ = v___y_2594_;
v___y_2584_ = v___y_2595_;
goto v___jp_2582_;
}
else
{
uint8_t v_tag_2601_; 
lean_dec(v___y_2580_);
lean_del_object(v___x_2574_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
v_tag_2601_ = 1;
struct lean_results_1 _res = {v___y_2599_, v_tag_2601_};
return _res;
}
}
}
v___jp_2602_:
{
lean_object* v___y_2604_; uint8_t v___y_2605_; 
lean_inc(v___y_2580_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg(v___y_2580_, v___y_2603_, v___y_2558_, v___y_2560_);
v___y_2604_ = _res.v0;
v___y_2605_ = _res.v1;
}
if (v___y_2605_ == 0)
{
uint8_t v___x_2606_; lean_object* v___y_2607_; uint8_t v___y_2608_; 
lean_dec(v___y_2604_);
v___x_2606_ = 0;
lean_inc(v___y_2580_);
{
struct lean_results_1 _res = l_Lean_Meta_setInlineAttribute(v___y_2580_, v___x_2606_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_);
v___y_2607_ = _res.v0;
v___y_2608_ = _res.v1;
}
if (v___y_2608_ == 0)
{
lean_dec(v___y_2607_);
if (v_isMeta_2553_ == 0)
{
v___y_2594_ = v___y_2559_;
v___y_2595_ = v___y_2560_;
goto v___jp_2593_;
}
else
{
lean_object* v___x_2609_; lean_object* v_env_2610_; lean_object* v_nextMacroScope_2611_; lean_object* v_ngen_2612_; lean_object* v_auxDeclNGen_2613_; lean_object* v_traceState_2614_; lean_object* v_recordedDeps_2615_; lean_object* v_messages_2616_; lean_object* v_infoState_2617_; lean_object* v_snapshotTasks_2618_; lean_object* v___x_2620_; uint8_t v_isShared_2621_; uint8_t v_isSharedCheck_2643_; 
v___x_2609_ = lean_st_ref_take(v___y_2560_);
v_env_2610_ = lean_ctor_get(v___x_2609_, 0);
v_nextMacroScope_2611_ = lean_ctor_get(v___x_2609_, 1);
v_ngen_2612_ = lean_ctor_get(v___x_2609_, 2);
v_auxDeclNGen_2613_ = lean_ctor_get(v___x_2609_, 3);
v_traceState_2614_ = lean_ctor_get(v___x_2609_, 4);
v_recordedDeps_2615_ = lean_ctor_get(v___x_2609_, 6);
v_messages_2616_ = lean_ctor_get(v___x_2609_, 7);
v_infoState_2617_ = lean_ctor_get(v___x_2609_, 8);
v_snapshotTasks_2618_ = lean_ctor_get(v___x_2609_, 9);
v_isSharedCheck_2643_ = !lean_is_exclusive(v___x_2609_);
if (v_isSharedCheck_2643_ == 0)
{
lean_object* v_unused_2644_; 
v_unused_2644_ = lean_ctor_get(v___x_2609_, 5);
lean_dec(v_unused_2644_);
v___x_2620_ = v___x_2609_;
v_isShared_2621_ = v_isSharedCheck_2643_;
goto v_resetjp_2619_;
}
else
{
lean_inc(v_snapshotTasks_2618_);
lean_inc(v_infoState_2617_);
lean_inc(v_messages_2616_);
lean_inc(v_recordedDeps_2615_);
lean_inc(v_traceState_2614_);
lean_inc(v_auxDeclNGen_2613_);
lean_inc(v_ngen_2612_);
lean_inc(v_nextMacroScope_2611_);
lean_inc(v_env_2610_);
lean_dec(v___x_2609_);
v___x_2620_ = lean_box(0);
v_isShared_2621_ = v_isSharedCheck_2643_;
goto v_resetjp_2619_;
}
v_resetjp_2619_:
{
lean_object* v___x_2622_; lean_object* v___x_2623_; lean_object* v___x_2625_; 
lean_inc(v___y_2580_);
v___x_2622_ = l_Lean_markMeta(v_env_2610_, v___y_2580_);
v___x_2623_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1);
if (v_isShared_2621_ == 0)
{
lean_ctor_set(v___x_2620_, 5, v___x_2623_);
lean_ctor_set(v___x_2620_, 0, v___x_2622_);
v___x_2625_ = v___x_2620_;
goto v_reusejp_2624_;
}
else
{
lean_object* v_reuseFailAlloc_2642_; 
v_reuseFailAlloc_2642_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2642_, 0, v___x_2622_);
lean_ctor_set(v_reuseFailAlloc_2642_, 1, v_nextMacroScope_2611_);
lean_ctor_set(v_reuseFailAlloc_2642_, 2, v_ngen_2612_);
lean_ctor_set(v_reuseFailAlloc_2642_, 3, v_auxDeclNGen_2613_);
lean_ctor_set(v_reuseFailAlloc_2642_, 4, v_traceState_2614_);
lean_ctor_set(v_reuseFailAlloc_2642_, 5, v___x_2623_);
lean_ctor_set(v_reuseFailAlloc_2642_, 6, v_recordedDeps_2615_);
lean_ctor_set(v_reuseFailAlloc_2642_, 7, v_messages_2616_);
lean_ctor_set(v_reuseFailAlloc_2642_, 8, v_infoState_2617_);
lean_ctor_set(v_reuseFailAlloc_2642_, 9, v_snapshotTasks_2618_);
v___x_2625_ = v_reuseFailAlloc_2642_;
goto v_reusejp_2624_;
}
v_reusejp_2624_:
{
lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v_mctx_2628_; lean_object* v_zetaDeltaFVarIds_2629_; lean_object* v_postponed_2630_; lean_object* v_diag_2631_; lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2640_; 
v___x_2626_ = lean_st_ref_put(v___y_2560_, v___x_2625_);
v___x_2627_ = lean_st_ref_take(v___y_2558_);
v_mctx_2628_ = lean_ctor_get(v___x_2627_, 0);
v_zetaDeltaFVarIds_2629_ = lean_ctor_get(v___x_2627_, 2);
v_postponed_2630_ = lean_ctor_get(v___x_2627_, 3);
v_diag_2631_ = lean_ctor_get(v___x_2627_, 4);
v_isSharedCheck_2640_ = !lean_is_exclusive(v___x_2627_);
if (v_isSharedCheck_2640_ == 0)
{
lean_object* v_unused_2641_; 
v_unused_2641_ = lean_ctor_get(v___x_2627_, 1);
lean_dec(v_unused_2641_);
v___x_2633_ = v___x_2627_;
v_isShared_2634_ = v_isSharedCheck_2640_;
goto v_resetjp_2632_;
}
else
{
lean_inc(v_diag_2631_);
lean_inc(v_postponed_2630_);
lean_inc(v_zetaDeltaFVarIds_2629_);
lean_inc(v_mctx_2628_);
lean_dec(v___x_2627_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2640_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v___x_2635_; lean_object* v___x_2637_; 
v___x_2635_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6);
if (v_isShared_2634_ == 0)
{
lean_ctor_set(v___x_2633_, 1, v___x_2635_);
v___x_2637_ = v___x_2633_;
goto v_reusejp_2636_;
}
else
{
lean_object* v_reuseFailAlloc_2639_; 
v_reuseFailAlloc_2639_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2639_, 0, v_mctx_2628_);
lean_ctor_set(v_reuseFailAlloc_2639_, 1, v___x_2635_);
lean_ctor_set(v_reuseFailAlloc_2639_, 2, v_zetaDeltaFVarIds_2629_);
lean_ctor_set(v_reuseFailAlloc_2639_, 3, v_postponed_2630_);
lean_ctor_set(v_reuseFailAlloc_2639_, 4, v_diag_2631_);
v___x_2637_ = v_reuseFailAlloc_2639_;
goto v_reusejp_2636_;
}
v_reusejp_2636_:
{
lean_object* v___x_2638_; 
v___x_2638_ = lean_st_ref_put(v___y_2558_, v___x_2637_);
v___y_2594_ = v___y_2559_;
v___y_2595_ = v___y_2560_;
goto v___jp_2593_;
}
}
}
}
}
}
else
{
uint8_t v_tag_2645_; 
lean_dec(v___y_2580_);
lean_del_object(v___x_2574_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
v_tag_2645_ = 1;
struct lean_results_1 _res = {v___y_2607_, v_tag_2645_};
return _res;
}
}
else
{
uint8_t v_tag_2646_; 
lean_dec(v___y_2580_);
lean_del_object(v___x_2574_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
v_tag_2646_ = 1;
struct lean_results_1 _res = {v___y_2604_, v_tag_2646_};
return _res;
}
}
v___jp_2647_:
{
if (lean_ptr_tag(v___y_2648_) == 0)
{
lean_object* v_a_2649_; uint8_t v___x_2650_; 
v_a_2649_ = lean_ctor_get(v___y_2648_, 0);
lean_inc(v_a_2649_);
lean_dec_ref_known(v___y_2648_, 1);
v___x_2650_ = lean_unbox(v_a_2649_);
lean_dec(v_a_2649_);
if (v___x_2650_ == 0)
{
uint8_t v___x_2651_; 
v___x_2651_ = 1;
v___y_2603_ = v___x_2651_;
goto v___jp_2602_;
}
else
{
uint8_t v___x_2652_; 
v___x_2652_ = 3;
v___y_2603_ = v___x_2652_;
goto v___jp_2602_;
}
}
else
{
lean_object* v_a_2653_; uint8_t v_tag_2654_; 
lean_dec(v___y_2580_);
lean_del_object(v___x_2574_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
v_a_2653_ = lean_ctor_get(v___y_2648_, 0);
lean_inc(v_a_2653_);
lean_dec_ref_known(v___y_2648_, 1);
v_tag_2654_ = 1;
struct lean_results_1 _res = {v_a_2653_, v_tag_2654_};
return _res;
}
}
v___jp_2657_:
{
lean_object* v___y_2659_; uint8_t v___y_2660_; 
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(v___x_2656_, v___y_2658_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_);
v___y_2659_ = _res.v0;
v___y_2660_ = _res.v1;
}
if (v___y_2660_ == 0)
{
lean_object* v___y_2661_; uint8_t v___y_2662_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_2546_, v___y_2659_, v___y_2558_);
v___y_2661_ = _res.v0;
v___y_2662_ = _res.v1;
}
if (v___y_2662_ == 0)
{
lean_object* v___x_2663_; uint8_t v_transparency_2664_; uint8_t v___x_2665_; uint8_t v___x_2666_; 
lean_dec(v___y_2661_);
v___x_2663_ = l_Lean_Meta_Context_config(v___y_2557_);
v_transparency_2664_ = lean_ctor_get_uint8(v___x_2663_, 9);
lean_dec_ref(v___x_2663_);
v___x_2665_ = 5;
v___x_2666_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2664_, v___x_2665_);
if (v___x_2666_ == 0)
{
lean_object* v_keyedConfig_2667_; uint8_t v_trackZetaDelta_2668_; lean_object* v_zetaDeltaSet_2669_; lean_object* v_lctx_2670_; lean_object* v_localInstances_2671_; lean_object* v_defEqCtx_x3f_2672_; lean_object* v_synthPendingDepth_2673_; lean_object* v_customCanUnfoldPredicate_x3f_2674_; uint8_t v_univApprox_2675_; uint8_t v_inTypeClassResolution_2676_; uint8_t v_cacheInferType_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; 
v_keyedConfig_2667_ = lean_ctor_get(v___y_2557_, 0);
v_trackZetaDelta_2668_ = lean_ctor_get_uint8(v___y_2557_, sizeof(void*)*7);
v_zetaDeltaSet_2669_ = lean_ctor_get(v___y_2557_, 1);
v_lctx_2670_ = lean_ctor_get(v___y_2557_, 2);
v_localInstances_2671_ = lean_ctor_get(v___y_2557_, 3);
v_defEqCtx_x3f_2672_ = lean_ctor_get(v___y_2557_, 4);
v_synthPendingDepth_2673_ = lean_ctor_get(v___y_2557_, 5);
v_customCanUnfoldPredicate_x3f_2674_ = lean_ctor_get(v___y_2557_, 6);
v_univApprox_2675_ = lean_ctor_get_uint8(v___y_2557_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2676_ = lean_ctor_get_uint8(v___y_2557_, sizeof(void*)*7 + 2);
v_cacheInferType_2677_ = lean_ctor_get_uint8(v___y_2557_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2667_);
v___x_2678_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2665_, v_keyedConfig_2667_);
lean_inc(v_customCanUnfoldPredicate_x3f_2674_);
lean_inc(v_synthPendingDepth_2673_);
lean_inc(v_defEqCtx_x3f_2672_);
lean_inc_ref(v_localInstances_2671_);
lean_inc_ref(v_lctx_2670_);
lean_inc(v_zetaDeltaSet_2669_);
v___x_2679_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2679_, 0, v___x_2678_);
lean_ctor_set(v___x_2679_, 1, v_zetaDeltaSet_2669_);
lean_ctor_set(v___x_2679_, 2, v_lctx_2670_);
lean_ctor_set(v___x_2679_, 3, v_localInstances_2671_);
lean_ctor_set(v___x_2679_, 4, v_defEqCtx_x3f_2672_);
lean_ctor_set(v___x_2679_, 5, v_synthPendingDepth_2673_);
lean_ctor_set(v___x_2679_, 6, v_customCanUnfoldPredicate_x3f_2674_);
lean_ctor_set_uint8(v___x_2679_, sizeof(void*)*7, v_trackZetaDelta_2668_);
lean_ctor_set_uint8(v___x_2679_, sizeof(void*)*7 + 1, v_univApprox_2675_);
lean_ctor_set_uint8(v___x_2679_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2676_);
lean_ctor_set_uint8(v___x_2679_, sizeof(void*)*7 + 3, v_cacheInferType_2677_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_2550_, v_a_2572_, v___x_2679_, v___y_2558_, v___y_2559_, v___y_2560_);
v___x_2680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2680_, 0, _res.v0);
}
lean_dec_ref_known(v___x_2679_, 7);
v___y_2648_ = v___x_2680_;
goto v___jp_2647_;
}
else
{
lean_object* v___x_2681_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_2550_, v_a_2572_, v___y_2557_, v___y_2558_, v___y_2559_, v___y_2560_);
v___x_2681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2681_, 0, _res.v0);
}
v___y_2648_ = v___x_2681_;
goto v___jp_2647_;
}
}
else
{
uint8_t v_tag_2682_; 
lean_dec(v___y_2580_);
lean_del_object(v___x_2574_);
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2550_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
v_tag_2682_ = 1;
struct lean_results_1 _res = {v___y_2661_, v_tag_2682_};
return _res;
}
}
else
{
uint8_t v_tag_2683_; 
lean_dec(v___y_2580_);
lean_del_object(v___x_2574_);
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2550_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
lean_dec(v___x_2546_);
v_tag_2683_ = 1;
struct lean_results_1 _res = {v___y_2659_, v_tag_2683_};
return _res;
}
}
}
else
{
uint8_t v_tag_2685_; 
lean_dec(v___y_2576_);
lean_del_object(v___x_2574_);
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2550_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
lean_dec_ref(v___x_2547_);
lean_dec(v___x_2546_);
v_tag_2685_ = 1;
struct lean_results_1 _res = {v___y_2580_, v_tag_2685_};
return _res;
}
}
else
{
lean_object* v___y_2686_; uint8_t v___y_2687_; 
lean_dec(v___y_2576_);
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2550_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_2546_, v___x_2547_, v___y_2558_);
v___y_2686_ = _res.v0;
v___y_2687_ = _res.v1;
}
if (v___y_2687_ == 0)
{
lean_object* v___x_2688_; lean_object* v___x_2690_; 
lean_dec(v___y_2686_);
v___x_2688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2688_, 0, v___x_2548_);
lean_ctor_set(v___x_2688_, 1, v_snd_2549_);
if (v_isShared_2575_ == 0)
{
lean_ctor_set_tag(v___x_2574_, 1);
lean_ctor_set(v___x_2574_, 0, v___x_2688_);
v___x_2690_ = v___x_2574_;
goto v_reusejp_2689_;
}
else
{
lean_object* v_reuseFailAlloc_2692_; 
v_reuseFailAlloc_2692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2692_, 0, v___x_2688_);
v___x_2690_ = v_reuseFailAlloc_2692_;
goto v_reusejp_2689_;
}
v_reusejp_2689_:
{
uint8_t v_tag_2691_; 
v_tag_2691_ = 0;
struct lean_results_1 _res = {v___x_2690_, v_tag_2691_};
return _res;
}
}
else
{
uint8_t v_tag_2693_; 
lean_del_object(v___x_2574_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
v_tag_2693_ = 1;
struct lean_results_1 _res = {v___y_2686_, v_tag_2693_};
return _res;
}
}
}
else
{
uint8_t v_tag_2694_; 
lean_del_object(v___x_2574_);
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2550_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
lean_dec_ref(v___x_2547_);
lean_dec(v___x_2546_);
v_tag_2694_ = 1;
struct lean_results_1 _res = {v___y_2576_, v_tag_2694_};
return _res;
}
}
}
else
{
lean_object* v_a_2696_; uint8_t v_tag_2697_; 
lean_dec_ref(v_a_2550_);
lean_dec(v_snd_2549_);
lean_dec(v___x_2548_);
lean_dec_ref(v___x_2547_);
lean_dec(v___x_2546_);
v_a_2696_ = lean_ctor_get(v___x_2571_, 0);
lean_inc(v_a_2696_);
lean_dec_ref_known(v___x_2571_, 1);
v_tag_2697_ = 1;
struct lean_results_1 _res = {v_a_2696_, v_tag_2697_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___boxed(lean_object* v___x_2698_, lean_object* v___x_2699_, lean_object* v___x_2700_, lean_object* v_snd_2701_, lean_object* v_a_2702_, lean_object* v_compile_2703_, lean_object* v_logCompileErrors_2704_, lean_object* v_isMeta_2705_, lean_object* v___x_2706_, lean_object* v_exposeAux_2707_, lean_object* v_____r_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_){
_start:
{
uint8_t v_compile_boxed_2714_; uint8_t v_logCompileErrors_boxed_2715_; uint8_t v_isMeta_boxed_2716_; uint8_t v___x_154501__boxed_2717_; uint8_t v_exposeAux_boxed_2718_; lean_object* v_res_2719_; 
v_compile_boxed_2714_ = lean_unbox(v_compile_2703_);
v_logCompileErrors_boxed_2715_ = lean_unbox(v_logCompileErrors_2704_);
v_isMeta_boxed_2716_ = lean_unbox(v_isMeta_2705_);
v___x_154501__boxed_2717_ = lean_unbox(v___x_2706_);
v_exposeAux_boxed_2718_ = lean_unbox(v_exposeAux_2707_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0(v___x_2698_, v___x_2699_, v___x_2700_, v_snd_2701_, v_a_2702_, v_compile_boxed_2714_, v_logCompileErrors_boxed_2715_, v_isMeta_boxed_2716_, v___x_154501__boxed_2717_, v_exposeAux_boxed_2718_, v_____r_2708_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_);
v_res_2719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2719_, 0, _res.v0);
}
lean_dec(v___y_2712_);
lean_dec_ref(v___y_2711_);
lean_dec(v___y_2710_);
lean_dec_ref(v___y_2709_);
return v_res_2719_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__5(lean_object* v___x_2720_, lean_object* v_a_2721_, lean_object* v_____r_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_){
_start:
{
lean_object* v___y_2728_; uint8_t v___y_2729_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_2720_, v_a_2721_, v___y_2724_);
v___y_2728_ = _res.v0;
v___y_2729_ = _res.v1;
}
if (v___y_2729_ == 0)
{
lean_object* v___x_2730_; uint8_t v_tag_2731_; 
lean_dec(v___y_2728_);
v___x_2730_ = lean_box(0);
v_tag_2731_ = 0;
struct lean_results_1 _res = {v___x_2730_, v_tag_2731_};
return _res;
}
else
{
uint8_t v_tag_2732_; 
v_tag_2732_ = 1;
struct lean_results_1 _res = {v___y_2728_, v_tag_2732_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__5___boxed(lean_object* v___x_2733_, lean_object* v_a_2734_, lean_object* v_____r_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_){
_start:
{
lean_object* v_res_2741_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__5(v___x_2733_, v_a_2734_, v_____r_2735_, v___y_2736_, v___y_2737_, v___y_2738_, v___y_2739_);
v_res_2741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2741_, 0, _res.v0);
}
lean_dec(v___y_2739_);
lean_dec_ref(v___y_2738_);
lean_dec(v___y_2737_);
lean_dec_ref(v___y_2736_);
return v_res_2741_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__6(uint8_t v___x_2742_, lean_object* v_a_2743_, lean_object* v___x_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_){
_start:
{
lean_object* v___y_2751_; lean_object* v___x_2756_; uint8_t v_transparency_2757_; uint8_t v___x_2758_; 
v___x_2756_ = l_Lean_Meta_Context_config(v___y_2745_);
v_transparency_2757_ = lean_ctor_get_uint8(v___x_2756_, 9);
lean_dec_ref(v___x_2756_);
v___x_2758_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2757_, v___x_2742_);
if (v___x_2758_ == 0)
{
lean_object* v_keyedConfig_2759_; uint8_t v_trackZetaDelta_2760_; lean_object* v_zetaDeltaSet_2761_; lean_object* v_lctx_2762_; lean_object* v_localInstances_2763_; lean_object* v_defEqCtx_x3f_2764_; lean_object* v_synthPendingDepth_2765_; lean_object* v_customCanUnfoldPredicate_x3f_2766_; uint8_t v_univApprox_2767_; uint8_t v_inTypeClassResolution_2768_; uint8_t v_cacheInferType_2769_; lean_object* v___x_2771_; uint8_t v_isShared_2772_; uint8_t v_isSharedCheck_2778_; 
v_keyedConfig_2759_ = lean_ctor_get(v___y_2745_, 0);
v_trackZetaDelta_2760_ = lean_ctor_get_uint8(v___y_2745_, sizeof(void*)*7);
v_zetaDeltaSet_2761_ = lean_ctor_get(v___y_2745_, 1);
v_lctx_2762_ = lean_ctor_get(v___y_2745_, 2);
v_localInstances_2763_ = lean_ctor_get(v___y_2745_, 3);
v_defEqCtx_x3f_2764_ = lean_ctor_get(v___y_2745_, 4);
v_synthPendingDepth_2765_ = lean_ctor_get(v___y_2745_, 5);
v_customCanUnfoldPredicate_x3f_2766_ = lean_ctor_get(v___y_2745_, 6);
v_univApprox_2767_ = lean_ctor_get_uint8(v___y_2745_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2768_ = lean_ctor_get_uint8(v___y_2745_, sizeof(void*)*7 + 2);
v_cacheInferType_2769_ = lean_ctor_get_uint8(v___y_2745_, sizeof(void*)*7 + 3);
v_isSharedCheck_2778_ = !lean_is_exclusive(v___y_2745_);
if (v_isSharedCheck_2778_ == 0)
{
v___x_2771_ = v___y_2745_;
v_isShared_2772_ = v_isSharedCheck_2778_;
goto v_resetjp_2770_;
}
else
{
lean_inc(v_customCanUnfoldPredicate_x3f_2766_);
lean_inc(v_synthPendingDepth_2765_);
lean_inc(v_defEqCtx_x3f_2764_);
lean_inc(v_localInstances_2763_);
lean_inc(v_lctx_2762_);
lean_inc(v_zetaDeltaSet_2761_);
lean_inc(v_keyedConfig_2759_);
lean_dec(v___y_2745_);
v___x_2771_ = lean_box(0);
v_isShared_2772_ = v_isSharedCheck_2778_;
goto v_resetjp_2770_;
}
v_resetjp_2770_:
{
lean_object* v___x_2773_; lean_object* v___x_2775_; 
v___x_2773_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2742_, v_keyedConfig_2759_);
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 0, v___x_2773_);
v___x_2775_ = v___x_2771_;
goto v_reusejp_2774_;
}
else
{
lean_object* v_reuseFailAlloc_2777_; 
v_reuseFailAlloc_2777_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v_reuseFailAlloc_2777_, 0, v___x_2773_);
lean_ctor_set(v_reuseFailAlloc_2777_, 1, v_zetaDeltaSet_2761_);
lean_ctor_set(v_reuseFailAlloc_2777_, 2, v_lctx_2762_);
lean_ctor_set(v_reuseFailAlloc_2777_, 3, v_localInstances_2763_);
lean_ctor_set(v_reuseFailAlloc_2777_, 4, v_defEqCtx_x3f_2764_);
lean_ctor_set(v_reuseFailAlloc_2777_, 5, v_synthPendingDepth_2765_);
lean_ctor_set(v_reuseFailAlloc_2777_, 6, v_customCanUnfoldPredicate_x3f_2766_);
lean_ctor_set_uint8(v_reuseFailAlloc_2777_, sizeof(void*)*7, v_trackZetaDelta_2760_);
lean_ctor_set_uint8(v_reuseFailAlloc_2777_, sizeof(void*)*7 + 1, v_univApprox_2767_);
lean_ctor_set_uint8(v_reuseFailAlloc_2777_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2768_);
lean_ctor_set_uint8(v_reuseFailAlloc_2777_, sizeof(void*)*7 + 3, v_cacheInferType_2769_);
v___x_2775_ = v_reuseFailAlloc_2777_;
goto v_reusejp_2774_;
}
v_reusejp_2774_:
{
lean_object* v___x_2776_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_2743_, v___x_2744_, v___x_2775_, v___y_2746_, v___y_2747_, v___y_2748_);
v___x_2776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2776_, 0, _res.v0);
}
lean_dec_ref(v___x_2775_);
v___y_2751_ = v___x_2776_;
goto v___jp_2750_;
}
}
}
else
{
lean_object* v___x_2779_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_2743_, v___x_2744_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_);
v___x_2779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2779_, 0, _res.v0);
}
lean_dec_ref(v___y_2745_);
v___y_2751_ = v___x_2779_;
goto v___jp_2750_;
}
v___jp_2750_:
{
if (lean_ptr_tag(v___y_2751_) == 0)
{
lean_object* v_a_2752_; uint8_t v_tag_2753_; 
v_a_2752_ = lean_ctor_get(v___y_2751_, 0);
lean_inc(v_a_2752_);
lean_dec_ref_known(v___y_2751_, 1);
v_tag_2753_ = 0;
struct lean_results_1 _res = {v_a_2752_, v_tag_2753_};
return _res;
}
else
{
lean_object* v_a_2754_; uint8_t v_tag_2755_; 
v_a_2754_ = lean_ctor_get(v___y_2751_, 0);
lean_inc(v_a_2754_);
lean_dec_ref_known(v___y_2751_, 1);
v_tag_2755_ = 1;
struct lean_results_1 _res = {v_a_2754_, v_tag_2755_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__6___boxed(lean_object* v___x_2780_, lean_object* v_a_2781_, lean_object* v___x_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_){
_start:
{
uint8_t v___x_154795__boxed_2788_; lean_object* v_res_2789_; 
v___x_154795__boxed_2788_ = lean_unbox(v___x_2780_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__6(v___x_154795__boxed_2788_, v_a_2781_, v___x_2782_, v___y_2783_, v___y_2784_, v___y_2785_, v___y_2786_);
v_res_2789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2789_, 0, _res.v0);
}
lean_dec(v___y_2786_);
lean_dec_ref(v___y_2785_);
lean_dec(v___y_2784_);
return v_res_2789_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__1(void){
_start:
{
lean_object* v___x_2791_; lean_object* v___x_2792_; 
v___x_2791_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__0));
v___x_2792_ = l_Lean_stringToMessageData(v___x_2791_);
return v___x_2792_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3(void){
_start:
{
lean_object* v___x_2794_; lean_object* v___x_2795_; 
v___x_2794_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__2));
v___x_2795_ = l_Lean_stringToMessageData(v___x_2794_);
return v___x_2795_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__5(void){
_start:
{
lean_object* v___x_2797_; lean_object* v___x_2798_; 
v___x_2797_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__4));
v___x_2798_ = l_Lean_stringToMessageData(v___x_2797_);
return v___x_2798_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7(lean_object* v___f_2799_, lean_object* v___f_2800_, lean_object* v_fst_2801_, lean_object* v_cls_2802_, lean_object* v___x_2803_, lean_object* v_snd_2804_, lean_object* v_val_2805_, lean_object* v_expectedType_2806_, lean_object* v_snd_2807_, lean_object* v___x_2808_, lean_object* v___x_2809_, lean_object* v___f_2810_, uint8_t v_exposeAux_2811_, uint8_t v___x_2812_, lean_object* v_____r_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_){
_start:
{
lean_object* v_a_2820_; lean_object* v___y_2844_; lean_object* v___y_2858_; uint8_t v___y_2859_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f(v_val_2805_, v_fst_2801_, v_expectedType_2806_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_);
v___y_2858_ = _res.v0;
v___y_2859_ = _res.v1;
}
if (v___y_2859_ == 0)
{
if (lean_obj_tag(v___y_2858_) == 1)
{
lean_object* v_val_2860_; lean_object* v___x_2861_; lean_object* v___y_2862_; uint8_t v___y_2863_; 
v_val_2860_ = lean_ctor_get(v___y_2858_, 0);
lean_inc(v_val_2860_);
lean_dec_ref_known(v___y_2858_, 1);
v___x_2861_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v_val_2860_, v___x_2861_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_);
v___y_2862_ = _res.v0;
v___y_2863_ = _res.v1;
}
if (v___y_2863_ == 0)
{
if (lean_obj_tag(v___y_2862_) == 1)
{
lean_object* v_a_2864_; lean_object* v_fieldName_2865_; lean_object* v___y_2866_; uint8_t v___y_2867_; 
v_a_2864_ = lean_ctor_get(v___y_2862_, 0);
lean_inc_n(v_a_2864_, 2);
lean_dec_ref_known(v___y_2862_, 1);
v_fieldName_2865_ = lean_ctor_get(v_snd_2807_, 0);
lean_inc(v_fieldName_2865_);
lean_dec_ref(v_snd_2807_);
{
struct lean_results_1 _res = l_Lean_Meta_mkProjection(v_a_2864_, v_fieldName_2865_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_);
v___y_2866_ = _res.v0;
v___y_2867_ = _res.v1;
}
if (v___y_2867_ == 0)
{
uint8_t v___x_2868_; lean_object* v___x_2869_; lean_object* v___f_2870_; uint8_t v___y_2872_; 
v___x_2868_ = 1;
v___x_2869_ = lean_box(v___x_2868_);
lean_inc(v___y_2866_);
v___f_2870_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__6___boxed), 8, 3);
lean_closure_set(v___f_2870_, 0, v___x_2869_);
lean_closure_set(v___f_2870_, 1, v___y_2866_);
lean_closure_set(v___f_2870_, 2, v___x_2809_);
if (v_exposeAux_2811_ == 0)
{
v___y_2872_ = v___x_2812_;
goto v___jp_2871_;
}
else
{
uint8_t v___x_2892_; 
v___x_2892_ = lean_unbox(v_snd_2804_);
v___y_2872_ = v___x_2892_;
goto v___jp_2871_;
}
v___jp_2871_:
{
lean_object* v___y_2873_; uint8_t v___y_2874_; 
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(v___f_2870_, v___y_2872_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_);
v___y_2873_ = _res.v0;
v___y_2874_ = _res.v1;
}
if (v___y_2874_ == 0)
{
uint8_t v___x_2875_; 
v___x_2875_ = lean_unbox(v___y_2873_);
lean_dec(v___y_2873_);
if (v___x_2875_ == 0)
{
lean_object* v___x_2876_; lean_object* v___x_2877_; 
lean_dec(v___y_2866_);
lean_dec(v_a_2864_);
lean_dec(v___x_2808_);
v___x_2876_ = lean_box(0);
lean_inc(v___y_2817_);
lean_inc_ref(v___y_2816_);
lean_inc(v___y_2815_);
lean_inc_ref(v___y_2814_);
v___x_2877_ = lean_apply_6(v___f_2810_, v___x_2876_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, lean_box(0));
v___y_2844_ = v___x_2877_;
goto v___jp_2843_;
}
else
{
lean_object* v___x_2878_; 
lean_dec_ref(v___f_2810_);
lean_inc_ref(v___f_2799_);
lean_inc(v___y_2817_);
lean_inc_ref(v___y_2816_);
lean_inc(v___y_2815_);
lean_inc_ref(v___y_2814_);
v___x_2878_ = lean_apply_5(v___f_2799_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, lean_box(0));
if (lean_ptr_tag(v___x_2878_) == 0)
{
lean_object* v_a_2879_; uint8_t v___x_2880_; 
v_a_2879_ = lean_ctor_get(v___x_2878_, 0);
lean_inc(v_a_2879_);
lean_dec_ref_known(v___x_2878_, 1);
v___x_2880_ = lean_unbox(v_a_2879_);
lean_dec(v_a_2879_);
if (v___x_2880_ == 0)
{
lean_object* v___x_2881_; lean_object* v___x_2882_; 
lean_dec(v_a_2864_);
v___x_2881_ = lean_box(0);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__5(v___x_2808_, v___y_2866_, v___x_2881_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_);
v___x_2882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2882_, 0, _res.v0);
}
v___y_2844_ = v___x_2882_;
goto v___jp_2843_;
}
else
{
lean_object* v___x_2883_; lean_object* v___x_2884_; lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; lean_object* v___y_2888_; uint8_t v___y_2889_; 
v___x_2883_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__5, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__5_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__5);
v___x_2884_ = l_Lean_MessageData_ofExpr(v_a_2864_);
v___x_2885_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2885_, 0, v___x_2883_);
lean_ctor_set(v___x_2885_, 1, v___x_2884_);
v___x_2886_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_2887_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2887_, 0, v___x_2885_);
lean_ctor_set(v___x_2887_, 1, v___x_2886_);
lean_inc(v_cls_2802_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_2802_, v___x_2887_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_);
v___y_2888_ = _res.v0;
v___y_2889_ = _res.v1;
}
if (v___y_2889_ == 0)
{
lean_object* v___x_2890_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__5(v___x_2808_, v___y_2866_, v___y_2888_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_);
v___x_2890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2890_, 0, _res.v0);
}
v___y_2844_ = v___x_2890_;
goto v___jp_2843_;
}
else
{
lean_dec(v___y_2866_);
lean_dec(v___x_2808_);
lean_dec(v_snd_2804_);
lean_dec(v___x_2803_);
v_a_2820_ = v___y_2888_;
goto v___jp_2819_;
}
}
}
else
{
lean_object* v_a_2891_; 
lean_dec(v___y_2866_);
lean_dec(v_a_2864_);
lean_dec(v___x_2808_);
lean_dec(v_snd_2804_);
lean_dec(v___x_2803_);
v_a_2891_ = lean_ctor_get(v___x_2878_, 0);
lean_inc(v_a_2891_);
lean_dec_ref_known(v___x_2878_, 1);
v_a_2820_ = v_a_2891_;
goto v___jp_2819_;
}
}
}
else
{
lean_dec(v___y_2866_);
lean_dec(v_a_2864_);
lean_dec_ref(v___f_2810_);
lean_dec(v___x_2808_);
lean_dec(v_snd_2804_);
lean_dec(v___x_2803_);
v_a_2820_ = v___y_2873_;
goto v___jp_2819_;
}
}
}
else
{
lean_dec(v_a_2864_);
lean_dec_ref(v___f_2810_);
lean_dec_ref(v___x_2809_);
lean_dec(v___x_2808_);
lean_dec(v_snd_2804_);
lean_dec(v___x_2803_);
v_a_2820_ = v___y_2866_;
goto v___jp_2819_;
}
}
else
{
lean_object* v___x_2893_; lean_object* v___x_2894_; 
lean_dec(v___y_2862_);
lean_dec_ref(v___x_2809_);
lean_dec(v___x_2808_);
lean_dec_ref(v_snd_2807_);
v___x_2893_ = lean_box(0);
lean_inc(v___y_2817_);
lean_inc_ref(v___y_2816_);
lean_inc(v___y_2815_);
lean_inc_ref(v___y_2814_);
v___x_2894_ = lean_apply_6(v___f_2810_, v___x_2893_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, lean_box(0));
v___y_2844_ = v___x_2894_;
goto v___jp_2843_;
}
}
else
{
lean_dec_ref(v___f_2810_);
lean_dec_ref(v___x_2809_);
lean_dec(v___x_2808_);
lean_dec_ref(v_snd_2807_);
lean_dec(v_snd_2804_);
lean_dec(v___x_2803_);
v_a_2820_ = v___y_2862_;
goto v___jp_2819_;
}
}
else
{
lean_object* v___x_2895_; lean_object* v___x_2896_; 
lean_dec(v___y_2858_);
lean_dec_ref(v___f_2810_);
lean_dec_ref(v___x_2809_);
lean_dec(v___x_2808_);
lean_dec_ref(v_snd_2807_);
lean_dec(v_snd_2804_);
lean_dec(v___x_2803_);
lean_dec(v_cls_2802_);
lean_dec(v_fst_2801_);
lean_dec_ref(v___f_2799_);
v___x_2895_ = lean_box(0);
lean_inc(v___y_2817_);
lean_inc_ref(v___y_2816_);
lean_inc(v___y_2815_);
lean_inc_ref(v___y_2814_);
v___x_2896_ = lean_apply_6(v___f_2800_, v___x_2895_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2896_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2896_);
lean_dec_ref(v___x_2896_);
return _res;
}
}
else
{
uint8_t v_tag_2897_; 
lean_dec_ref(v___f_2810_);
lean_dec_ref(v___x_2809_);
lean_dec(v___x_2808_);
lean_dec_ref(v_snd_2807_);
lean_dec(v_snd_2804_);
lean_dec(v___x_2803_);
lean_dec(v_cls_2802_);
lean_dec(v_fst_2801_);
lean_dec_ref(v___f_2800_);
lean_dec_ref(v___f_2799_);
v_tag_2897_ = 1;
struct lean_results_1 _res = {v___y_2858_, v_tag_2897_};
return _res;
}
v___jp_2819_:
{
uint8_t v___x_2821_; 
v___x_2821_ = l_Lean_Exception_isInterrupt(v_a_2820_);
if (v___x_2821_ == 0)
{
uint8_t v___x_2822_; 
lean_inc_ref(v_a_2820_);
v___x_2822_ = l_Lean_Exception_isRuntime(v_a_2820_);
if (v___x_2822_ == 0)
{
lean_object* v___x_2823_; 
lean_inc(v___y_2817_);
lean_inc_ref(v___y_2816_);
lean_inc(v___y_2815_);
lean_inc_ref(v___y_2814_);
v___x_2823_ = lean_apply_5(v___f_2799_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, lean_box(0));
if (lean_ptr_tag(v___x_2823_) == 0)
{
lean_object* v_a_2824_; uint8_t v___x_2825_; 
v_a_2824_ = lean_ctor_get(v___x_2823_, 0);
lean_inc(v_a_2824_);
lean_dec_ref_known(v___x_2823_, 1);
v___x_2825_ = lean_unbox(v_a_2824_);
lean_dec(v_a_2824_);
if (v___x_2825_ == 0)
{
lean_object* v___x_2826_; lean_object* v___x_2827_; 
lean_dec_ref(v_a_2820_);
lean_dec(v_cls_2802_);
lean_dec(v_fst_2801_);
v___x_2826_ = lean_box(0);
lean_inc(v___y_2817_);
lean_inc_ref(v___y_2816_);
lean_inc(v___y_2815_);
lean_inc_ref(v___y_2814_);
v___x_2827_ = lean_apply_6(v___f_2800_, v___x_2826_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2827_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2827_);
lean_dec_ref(v___x_2827_);
return _res;
}
else
{
lean_object* v___x_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; lean_object* v___x_2831_; lean_object* v___x_2832_; lean_object* v___x_2833_; lean_object* v___x_2834_; lean_object* v___y_2835_; uint8_t v___y_2836_; 
v___x_2828_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__1);
v___x_2829_ = l_Lean_MessageData_ofName(v_fst_2801_);
v___x_2830_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2830_, 0, v___x_2828_);
lean_ctor_set(v___x_2830_, 1, v___x_2829_);
v___x_2831_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3);
v___x_2832_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2832_, 0, v___x_2830_);
lean_ctor_set(v___x_2832_, 1, v___x_2831_);
v___x_2833_ = l_Lean_Exception_toMessageData(v_a_2820_);
lean_dec_ref(v_a_2820_);
v___x_2834_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2834_, 0, v___x_2832_);
lean_ctor_set(v___x_2834_, 1, v___x_2833_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_2802_, v___x_2834_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_);
v___y_2835_ = _res.v0;
v___y_2836_ = _res.v1;
}
if (v___y_2836_ == 0)
{
lean_object* v___x_2837_; 
lean_inc(v___y_2817_);
lean_inc_ref(v___y_2816_);
lean_inc(v___y_2815_);
lean_inc_ref(v___y_2814_);
v___x_2837_ = lean_apply_6(v___f_2800_, v___y_2835_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2837_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2837_);
lean_dec_ref(v___x_2837_);
return _res;
}
else
{
uint8_t v_tag_2838_; 
lean_dec_ref(v___f_2800_);
v_tag_2838_ = 1;
struct lean_results_1 _res = {v___y_2835_, v_tag_2838_};
return _res;
}
}
}
else
{
lean_object* v_a_2839_; uint8_t v_tag_2840_; 
lean_dec_ref(v_a_2820_);
lean_dec(v_cls_2802_);
lean_dec(v_fst_2801_);
lean_dec_ref(v___f_2800_);
v_a_2839_ = lean_ctor_get(v___x_2823_, 0);
lean_inc(v_a_2839_);
lean_dec_ref_known(v___x_2823_, 1);
v_tag_2840_ = 1;
struct lean_results_1 _res = {v_a_2839_, v_tag_2840_};
return _res;
}
}
else
{
uint8_t v_tag_2841_; 
lean_dec(v_cls_2802_);
lean_dec(v_fst_2801_);
lean_dec_ref(v___f_2800_);
lean_dec_ref(v___f_2799_);
v_tag_2841_ = 1;
struct lean_results_1 _res = {v_a_2820_, v_tag_2841_};
return _res;
}
}
else
{
uint8_t v_tag_2842_; 
lean_dec(v_cls_2802_);
lean_dec(v_fst_2801_);
lean_dec_ref(v___f_2800_);
lean_dec_ref(v___f_2799_);
v_tag_2842_ = 1;
struct lean_results_1 _res = {v_a_2820_, v_tag_2842_};
return _res;
}
}
v___jp_2843_:
{
if (lean_ptr_tag(v___y_2844_) == 0)
{
lean_object* v_a_2845_; lean_object* v___x_2847_; uint8_t v_isShared_2848_; uint8_t v_isSharedCheck_2856_; 
lean_dec(v_cls_2802_);
lean_dec(v_fst_2801_);
lean_dec_ref(v___f_2799_);
v_a_2845_ = lean_ctor_get(v___y_2844_, 0);
v_isSharedCheck_2856_ = !lean_is_exclusive(v___y_2844_);
if (v_isSharedCheck_2856_ == 0)
{
v___x_2847_ = v___y_2844_;
v_isShared_2848_ = v_isSharedCheck_2856_;
goto v_resetjp_2846_;
}
else
{
lean_inc(v_a_2845_);
lean_dec(v___y_2844_);
v___x_2847_ = lean_box(0);
v_isShared_2848_ = v_isSharedCheck_2856_;
goto v_resetjp_2846_;
}
v_resetjp_2846_:
{
if (!lean_is_scalar(v_a_2845_))
{
lean_object* v_a_2854_; lean_object* v___x_2855_; 
lean_del_object(v___x_2847_);
lean_dec(v_snd_2804_);
lean_dec(v___x_2803_);
v_a_2854_ = lean_ctor_get(v_a_2845_, 0);
lean_inc(v_a_2854_);
lean_dec_ref_known(v_a_2845_, 1);
lean_inc(v___y_2817_);
lean_inc_ref(v___y_2816_);
lean_inc(v___y_2815_);
lean_inc_ref(v___y_2814_);
v___x_2855_ = lean_apply_6(v___f_2800_, v_a_2854_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2855_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2855_);
lean_dec_ref(v___x_2855_);
return _res;
}
else
{
lean_object* v___x_2849_; lean_object* v___x_2851_; 
lean_dec_ref(v___f_2800_);
v___x_2849_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2849_, 0, v___x_2803_);
lean_ctor_set(v___x_2849_, 1, v_snd_2804_);
if (v_isShared_2848_ == 0)
{
lean_ctor_set_tag(v___x_2847_, 1);
lean_ctor_set(v___x_2847_, 0, v___x_2849_);
v___x_2851_ = v___x_2847_;
goto v_reusejp_2850_;
}
else
{
lean_object* v_reuseFailAlloc_2853_; 
v_reuseFailAlloc_2853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2853_, 0, v___x_2849_);
v___x_2851_ = v_reuseFailAlloc_2853_;
goto v_reusejp_2850_;
}
v_reusejp_2850_:
{
uint8_t v_tag_2852_; 
v_tag_2852_ = 0;
struct lean_results_1 _res = {v___x_2851_, v_tag_2852_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2857_; 
lean_dec(v_snd_2804_);
lean_dec(v___x_2803_);
v_a_2857_ = lean_ctor_get(v___y_2844_, 0);
lean_inc(v_a_2857_);
lean_dec_ref_known(v___y_2844_, 1);
v_a_2820_ = v_a_2857_;
goto v___jp_2819_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___boxed(lean_object** _args){
lean_object* v___f_2898_ = _args[0];
lean_object* v___f_2899_ = _args[1];
lean_object* v_fst_2900_ = _args[2];
lean_object* v_cls_2901_ = _args[3];
lean_object* v___x_2902_ = _args[4];
lean_object* v_snd_2903_ = _args[5];
lean_object* v_val_2904_ = _args[6];
lean_object* v_expectedType_2905_ = _args[7];
lean_object* v_snd_2906_ = _args[8];
lean_object* v___x_2907_ = _args[9];
lean_object* v___x_2908_ = _args[10];
lean_object* v___f_2909_ = _args[11];
lean_object* v_exposeAux_2910_ = _args[12];
lean_object* v___x_2911_ = _args[13];
lean_object* v_____r_2912_ = _args[14];
lean_object* v___y_2913_ = _args[15];
lean_object* v___y_2914_ = _args[16];
lean_object* v___y_2915_ = _args[17];
lean_object* v___y_2916_ = _args[18];
lean_object* v___y_2917_ = _args[19];
_start:
{
uint8_t v_exposeAux_boxed_2918_; uint8_t v___x_154904__boxed_2919_; lean_object* v_res_2920_; 
v_exposeAux_boxed_2918_ = lean_unbox(v_exposeAux_2910_);
v___x_154904__boxed_2919_ = lean_unbox(v___x_2911_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7(v___f_2898_, v___f_2899_, v_fst_2900_, v_cls_2901_, v___x_2902_, v_snd_2903_, v_val_2904_, v_expectedType_2905_, v_snd_2906_, v___x_2907_, v___x_2908_, v___f_2909_, v_exposeAux_boxed_2918_, v___x_154904__boxed_2919_, v_____r_2912_, v___y_2913_, v___y_2914_, v___y_2915_, v___y_2916_);
v_res_2920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2920_, 0, _res.v0);
}
lean_dec(v___y_2916_);
lean_dec_ref(v___y_2915_);
lean_dec(v___y_2914_);
lean_dec_ref(v___y_2913_);
return v_res_2920_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__1(lean_object* v___x_2921_, lean_object* v_snd_2922_, lean_object* v_____r_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_, lean_object* v___y_2927_){
_start:
{
lean_object* v___x_2929_; lean_object* v___x_2930_; uint8_t v_tag_2931_; 
v___x_2929_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2929_, 0, v___x_2921_);
lean_ctor_set(v___x_2929_, 1, v_snd_2922_);
v___x_2930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2930_, 0, v___x_2929_);
v_tag_2931_ = 0;
struct lean_results_1 _res = {v___x_2930_, v_tag_2931_};
return _res;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__1___boxed(lean_object* v___x_2932_, lean_object* v_snd_2933_, lean_object* v_____r_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_){
_start:
{
lean_object* v_res_2940_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__1(v___x_2932_, v_snd_2933_, v_____r_2934_, v___y_2935_, v___y_2936_, v___y_2937_, v___y_2938_);
v_res_2940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2940_, 0, _res.v0);
}
lean_dec(v___y_2938_);
lean_dec_ref(v___y_2937_);
lean_dec(v___y_2936_);
lean_dec_ref(v___y_2935_);
return v_res_2940_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___closed__1(void){
_start:
{
lean_object* v___x_2942_; lean_object* v___x_2943_; 
v___x_2942_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___closed__0));
v___x_2943_ = l_Lean_stringToMessageData(v___x_2942_);
return v___x_2943_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4(lean_object* v_cls_2944_, lean_object* v_fst_2945_, lean_object* v_____r_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_){
_start:
{
lean_object* v_toCold_2955_; lean_object* v_options_2956_; uint8_t v_hasTrace_2957_; 
v_toCold_2955_ = lean_ctor_get(v___y_2949_, 0);
v_options_2956_ = lean_ctor_get(v_toCold_2955_, 2);
v_hasTrace_2957_ = lean_ctor_get_uint8(v_options_2956_, sizeof(void*)*1);
if (v_hasTrace_2957_ == 0)
{
lean_dec(v_fst_2945_);
lean_dec(v_cls_2944_);
goto v___jp_2952_;
}
else
{
lean_object* v_inheritedTraceOptions_2958_; lean_object* v___x_2959_; lean_object* v___x_2960_; uint8_t v___x_2961_; 
v_inheritedTraceOptions_2958_ = lean_ctor_get(v_toCold_2955_, 11);
v___x_2959_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__2));
lean_inc(v_cls_2944_);
v___x_2960_ = l_Lean_Name_append(v___x_2959_, v_cls_2944_);
v___x_2961_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2958_, v_options_2956_, v___x_2960_);
lean_dec(v___x_2960_);
if (v___x_2961_ == 0)
{
lean_dec(v_fst_2945_);
lean_dec(v_cls_2944_);
goto v___jp_2952_;
}
else
{
lean_object* v___x_2962_; lean_object* v___x_2963_; lean_object* v___x_2964_; lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v___y_2967_; uint8_t v___y_2968_; 
v___x_2962_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___closed__1, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___closed__1_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___closed__1);
v___x_2963_ = l_Lean_MessageData_ofName(v_fst_2945_);
v___x_2964_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2964_, 0, v___x_2962_);
lean_ctor_set(v___x_2964_, 1, v___x_2963_);
v___x_2965_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_2966_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2966_, 0, v___x_2964_);
lean_ctor_set(v___x_2966_, 1, v___x_2965_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_2944_, v___x_2966_, v___y_2947_, v___y_2948_, v___y_2949_, v___y_2950_);
v___y_2967_ = _res.v0;
v___y_2968_ = _res.v1;
}
if (v___y_2968_ == 0)
{
lean_object* v___x_2969_; uint8_t v_tag_2970_; 
v___x_2969_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2969_, 0, v___y_2967_);
v_tag_2970_ = 0;
struct lean_results_1 _res = {v___x_2969_, v_tag_2970_};
return _res;
}
else
{
uint8_t v_tag_2971_; 
v_tag_2971_ = 1;
struct lean_results_1 _res = {v___y_2967_, v_tag_2971_};
return _res;
}
}
}
v___jp_2952_:
{
lean_object* v___x_2953_; uint8_t v_tag_2954_; 
v___x_2953_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__2));
v_tag_2954_ = 0;
struct lean_results_1 _res = {v___x_2953_, v_tag_2954_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___boxed(lean_object* v_cls_2972_, lean_object* v_fst_2973_, lean_object* v_____r_2974_, lean_object* v___y_2975_, lean_object* v___y_2976_, lean_object* v___y_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_){
_start:
{
lean_object* v_res_2980_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4(v_cls_2972_, v_fst_2973_, v_____r_2974_, v___y_2975_, v___y_2976_, v___y_2977_, v___y_2978_);
v_res_2980_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2980_, 0, _res.v0);
}
lean_dec(v___y_2978_);
lean_dec_ref(v___y_2977_);
lean_dec(v___y_2976_);
lean_dec_ref(v___y_2975_);
return v_res_2980_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__2(lean_object* v_a_2981_, lean_object* v___x_2982_, uint8_t v___x_2983_, lean_object* v___x_2984_, lean_object* v___f_2985_, lean_object* v_____r_2986_, lean_object* v___y_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_){
_start:
{
lean_object* v___x_2992_; lean_object* v___y_2993_; uint8_t v___y_2994_; 
v___x_2992_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxTheorem(v_a_2981_, v___x_2982_, v___x_2983_, v___x_2992_, v___x_2983_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_);
v___y_2993_ = _res.v0;
v___y_2994_ = _res.v1;
}
if (v___y_2994_ == 0)
{
lean_object* v___y_2995_; uint8_t v___y_2996_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_2984_, v___y_2993_, v___y_2988_);
v___y_2995_ = _res.v0;
v___y_2996_ = _res.v1;
}
if (v___y_2996_ == 0)
{
lean_object* v___x_2997_; 
lean_inc(v___y_2990_);
lean_inc_ref(v___y_2989_);
lean_inc(v___y_2988_);
lean_inc_ref(v___y_2987_);
v___x_2997_ = lean_apply_6(v___f_2985_, v___y_2995_, v___y_2987_, v___y_2988_, v___y_2989_, v___y_2990_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2997_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2997_);
lean_dec_ref(v___x_2997_);
return _res;
}
else
{
uint8_t v_tag_2998_; 
lean_dec_ref(v___f_2985_);
v_tag_2998_ = 1;
struct lean_results_1 _res = {v___y_2995_, v_tag_2998_};
return _res;
}
}
else
{
uint8_t v_tag_2999_; 
lean_dec_ref(v___f_2985_);
lean_dec(v___x_2984_);
v_tag_2999_ = 1;
struct lean_results_1 _res = {v___y_2993_, v_tag_2999_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__2___boxed(lean_object* v_a_3000_, lean_object* v___x_3001_, lean_object* v___x_3002_, lean_object* v___x_3003_, lean_object* v___f_3004_, lean_object* v_____r_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_){
_start:
{
uint8_t v___x_155222__boxed_3011_; lean_object* v_res_3012_; 
v___x_155222__boxed_3011_ = lean_unbox(v___x_3002_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__2(v_a_3000_, v___x_3001_, v___x_155222__boxed_3011_, v___x_3003_, v___f_3004_, v_____r_3005_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_);
v_res_3012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3012_, 0, _res.v0);
}
lean_dec(v___y_3009_);
lean_dec_ref(v___y_3008_);
lean_dec(v___y_3007_);
lean_dec_ref(v___y_3006_);
return v_res_3012_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24___redArg(lean_object* v_x_3013_){
_start:
{
if (lean_ptr_tag(v_x_3013_) == 0)
{
lean_object* v_a_3015_; uint8_t v_tag_3016_; 
v_a_3015_ = lean_ctor_get(v_x_3013_, 0);
v_tag_3016_ = 1;
lean_inc(v_a_3015_);
struct lean_results_1 _res = {v_a_3015_, v_tag_3016_};
return _res;
}
else
{
lean_object* v_a_3017_; uint8_t v_tag_3018_; 
v_a_3017_ = lean_ctor_get(v_x_3013_, 0);
v_tag_3018_ = 0;
lean_inc(v_a_3017_);
struct lean_results_1 _res = {v_a_3017_, v_tag_3018_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24___redArg___boxed(lean_object* v_x_3019_, lean_object* v___y_3020_){
_start:
{
lean_object* v_res_3021_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24___redArg(v_x_3019_);
v_res_3021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3021_, 0, _res.v0);
}
lean_dec_ref(v_x_3019_);
return v_res_3021_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__25(lean_object* v_e_3022_){
_start:
{
if (lean_ptr_tag(v_e_3022_) == 0)
{
uint8_t v___x_3023_; 
v___x_3023_ = 2;
return v___x_3023_;
}
else
{
lean_object* v_a_3024_; 
v_a_3024_ = lean_ctor_get(v_e_3022_, 0);
if (!lean_is_scalar(v_a_3024_))
{
uint8_t v___x_3026_; 
v___x_3026_ = 0;
return v___x_3026_;
}
else
{
uint8_t v___x_3025_; 
v___x_3025_ = 1;
return v___x_3025_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__25___boxed(lean_object* v_e_3027_){
_start:
{
uint8_t v_res_3028_; lean_object* v_r_3029_; 
v_res_3028_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__25(v_e_3027_);
lean_dec_ref(v_e_3027_);
v_r_3029_ = lean_box(v_res_3028_);
return v_r_3029_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23_spec__28(size_t v_sz_3030_, size_t v_i_3031_, lean_object* v_bs_3032_){
_start:
{
uint8_t v___x_3033_; 
v___x_3033_ = lean_usize_dec_lt(v_i_3031_, v_sz_3030_);
if (v___x_3033_ == 0)
{
return v_bs_3032_;
}
else
{
lean_object* v_v_3034_; lean_object* v_msg_3035_; lean_object* v___x_3036_; lean_object* v_bs_x27_3037_; size_t v___x_3038_; size_t v___x_3039_; lean_object* v___x_3040_; 
v_v_3034_ = lean_array_uget_borrowed(v_bs_3032_, v_i_3031_);
v_msg_3035_ = lean_ctor_get(v_v_3034_, 1);
lean_inc_ref(v_msg_3035_);
v___x_3036_ = lean_unsigned_to_nat(0u);
v_bs_x27_3037_ = lean_array_uset(v_bs_3032_, v_i_3031_, v___x_3036_);
v___x_3038_ = ((size_t)1ULL);
v___x_3039_ = lean_usize_add(v_i_3031_, v___x_3038_);
v___x_3040_ = lean_array_uset(v_bs_x27_3037_, v_i_3031_, v_msg_3035_);
v_i_3031_ = v___x_3039_;
v_bs_3032_ = v___x_3040_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23_spec__28___boxed(lean_object* v_sz_3042_, lean_object* v_i_3043_, lean_object* v_bs_3044_){
_start:
{
size_t v_sz_boxed_3045_; size_t v_i_boxed_3046_; lean_object* v_res_3047_; 
v_sz_boxed_3045_ = lean_unbox_usize(v_sz_3042_);
lean_dec(v_sz_3042_);
v_i_boxed_3046_ = lean_unbox_usize(v_i_3043_);
lean_dec(v_i_3043_);
v_res_3047_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23_spec__28(v_sz_boxed_3045_, v_i_boxed_3046_, v_bs_3044_);
return v_res_3047_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23(lean_object* v_oldTraces_3048_, lean_object* v_data_3049_, lean_object* v_ref_3050_, lean_object* v_msg_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_){
_start:
{
lean_object* v_toCold_3057_; lean_object* v_currRecDepth_3058_; lean_object* v_ref_3059_; uint16_t v_optionFlags_3060_; uint8_t v_suppressElabErrors_3061_; uint8_t v_checkDeprecated_3062_; uint8_t v_isRecordingDeps_3063_; lean_object* v_ref_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v_traceState_3067_; lean_object* v_traces_3068_; lean_object* v___x_3069_; size_t v_sz_3070_; size_t v___x_3071_; lean_object* v___x_3072_; lean_object* v_msg_3073_; lean_object* v___y_3074_; uint8_t v___y_3075_; lean_object* v___x_3076_; lean_object* v_traceState_3077_; lean_object* v_env_3078_; lean_object* v_nextMacroScope_3079_; lean_object* v_ngen_3080_; lean_object* v_auxDeclNGen_3081_; lean_object* v_cache_3082_; lean_object* v_recordedDeps_3083_; lean_object* v_messages_3084_; lean_object* v_infoState_3085_; lean_object* v_snapshotTasks_3086_; lean_object* v___x_3088_; uint8_t v_isShared_3089_; uint8_t v_isSharedCheck_3107_; 
v_toCold_3057_ = lean_ctor_get(v___y_3054_, 0);
v_currRecDepth_3058_ = lean_ctor_get(v___y_3054_, 1);
v_ref_3059_ = lean_ctor_get(v___y_3054_, 2);
v_optionFlags_3060_ = lean_ctor_get_uint16(v___y_3054_, sizeof(void*)*3);
v_suppressElabErrors_3061_ = lean_ctor_get_uint8(v___y_3054_, sizeof(void*)*3 + 2);
v_checkDeprecated_3062_ = lean_ctor_get_uint8(v___y_3054_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3063_ = lean_ctor_get_uint8(v___y_3054_, sizeof(void*)*3 + 4);
v_ref_3064_ = l_Lean_replaceRef(v_ref_3050_, v_ref_3059_);
lean_inc(v_currRecDepth_3058_);
lean_inc_ref(v_toCold_3057_);
v___x_3065_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3065_, 0, v_toCold_3057_);
lean_ctor_set(v___x_3065_, 1, v_currRecDepth_3058_);
lean_ctor_set(v___x_3065_, 2, v_ref_3064_);
lean_ctor_set_uint16(v___x_3065_, sizeof(void*)*3, v_optionFlags_3060_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*3 + 2, v_suppressElabErrors_3061_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*3 + 3, v_checkDeprecated_3062_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*3 + 4, v_isRecordingDeps_3063_);
v___x_3066_ = lean_st_ref_get(v___y_3055_);
v_traceState_3067_ = lean_ctor_get(v___x_3066_, 4);
lean_inc_ref(v_traceState_3067_);
lean_dec(v___x_3066_);
v_traces_3068_ = lean_ctor_get(v_traceState_3067_, 0);
lean_inc_ref(v_traces_3068_);
lean_dec_ref(v_traceState_3067_);
v___x_3069_ = l_Lean_PersistentArray_toArray___redArg(v_traces_3068_);
lean_dec_ref(v_traces_3068_);
v_sz_3070_ = lean_array_size(v___x_3069_);
v___x_3071_ = ((size_t)0ULL);
v___x_3072_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23_spec__28(v_sz_3070_, v___x_3071_, v___x_3069_);
v_msg_3073_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_3073_, 0, v_data_3049_);
lean_ctor_set(v_msg_3073_, 1, v_msg_3051_);
lean_ctor_set(v_msg_3073_, 2, v___x_3072_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1_spec__1(v_msg_3073_, v___y_3052_, v___y_3053_, v___x_3065_, v___y_3055_);
v___y_3074_ = _res.v0;
v___y_3075_ = _res.v1;
}
lean_dec_ref_known(v___x_3065_, 3);
v___x_3076_ = lean_st_ref_take(v___y_3055_);
v_traceState_3077_ = lean_ctor_get(v___x_3076_, 4);
v_env_3078_ = lean_ctor_get(v___x_3076_, 0);
v_nextMacroScope_3079_ = lean_ctor_get(v___x_3076_, 1);
v_ngen_3080_ = lean_ctor_get(v___x_3076_, 2);
v_auxDeclNGen_3081_ = lean_ctor_get(v___x_3076_, 3);
v_cache_3082_ = lean_ctor_get(v___x_3076_, 5);
v_recordedDeps_3083_ = lean_ctor_get(v___x_3076_, 6);
v_messages_3084_ = lean_ctor_get(v___x_3076_, 7);
v_infoState_3085_ = lean_ctor_get(v___x_3076_, 8);
v_snapshotTasks_3086_ = lean_ctor_get(v___x_3076_, 9);
v_isSharedCheck_3107_ = !lean_is_exclusive(v___x_3076_);
if (v_isSharedCheck_3107_ == 0)
{
v___x_3088_ = v___x_3076_;
v_isShared_3089_ = v_isSharedCheck_3107_;
goto v_resetjp_3087_;
}
else
{
lean_inc(v_snapshotTasks_3086_);
lean_inc(v_infoState_3085_);
lean_inc(v_messages_3084_);
lean_inc(v_recordedDeps_3083_);
lean_inc(v_cache_3082_);
lean_inc(v_traceState_3077_);
lean_inc(v_auxDeclNGen_3081_);
lean_inc(v_ngen_3080_);
lean_inc(v_nextMacroScope_3079_);
lean_inc(v_env_3078_);
lean_dec(v___x_3076_);
v___x_3088_ = lean_box(0);
v_isShared_3089_ = v_isSharedCheck_3107_;
goto v_resetjp_3087_;
}
v_resetjp_3087_:
{
uint64_t v_tid_3090_; lean_object* v___x_3092_; uint8_t v_isShared_3093_; uint8_t v_isSharedCheck_3105_; 
v_tid_3090_ = lean_ctor_get_uint64(v_traceState_3077_, sizeof(void*)*1);
v_isSharedCheck_3105_ = !lean_is_exclusive(v_traceState_3077_);
if (v_isSharedCheck_3105_ == 0)
{
lean_object* v_unused_3106_; 
v_unused_3106_ = lean_ctor_get(v_traceState_3077_, 0);
lean_dec(v_unused_3106_);
v___x_3092_ = v_traceState_3077_;
v_isShared_3093_ = v_isSharedCheck_3105_;
goto v_resetjp_3091_;
}
else
{
lean_dec(v_traceState_3077_);
v___x_3092_ = lean_box(0);
v_isShared_3093_ = v_isSharedCheck_3105_;
goto v_resetjp_3091_;
}
v_resetjp_3091_:
{
lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3098_; 
v___x_3094_ = lean_box(0);
v___x_3095_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3095_, 0, v_ref_3050_);
lean_ctor_set(v___x_3095_, 1, v___y_3074_);
v___x_3096_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_3048_, v___x_3095_);
if (v_isShared_3093_ == 0)
{
lean_ctor_set(v___x_3092_, 0, v___x_3096_);
v___x_3098_ = v___x_3092_;
goto v_reusejp_3097_;
}
else
{
lean_object* v_reuseFailAlloc_3104_; 
v_reuseFailAlloc_3104_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3104_, 0, v___x_3096_);
lean_ctor_set_uint64(v_reuseFailAlloc_3104_, sizeof(void*)*1, v_tid_3090_);
v___x_3098_ = v_reuseFailAlloc_3104_;
goto v_reusejp_3097_;
}
v_reusejp_3097_:
{
lean_object* v___x_3100_; 
if (v_isShared_3089_ == 0)
{
lean_ctor_set(v___x_3088_, 4, v___x_3098_);
v___x_3100_ = v___x_3088_;
goto v_reusejp_3099_;
}
else
{
lean_object* v_reuseFailAlloc_3103_; 
v_reuseFailAlloc_3103_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3103_, 0, v_env_3078_);
lean_ctor_set(v_reuseFailAlloc_3103_, 1, v_nextMacroScope_3079_);
lean_ctor_set(v_reuseFailAlloc_3103_, 2, v_ngen_3080_);
lean_ctor_set(v_reuseFailAlloc_3103_, 3, v_auxDeclNGen_3081_);
lean_ctor_set(v_reuseFailAlloc_3103_, 4, v___x_3098_);
lean_ctor_set(v_reuseFailAlloc_3103_, 5, v_cache_3082_);
lean_ctor_set(v_reuseFailAlloc_3103_, 6, v_recordedDeps_3083_);
lean_ctor_set(v_reuseFailAlloc_3103_, 7, v_messages_3084_);
lean_ctor_set(v_reuseFailAlloc_3103_, 8, v_infoState_3085_);
lean_ctor_set(v_reuseFailAlloc_3103_, 9, v_snapshotTasks_3086_);
v___x_3100_ = v_reuseFailAlloc_3103_;
goto v_reusejp_3099_;
}
v_reusejp_3099_:
{
lean_object* v___x_3101_; uint8_t v_tag_3102_; 
v___x_3101_ = lean_st_ref_put(v___y_3055_, v___x_3100_);
v_tag_3102_ = 0;
struct lean_results_1 _res = {v___x_3094_, v_tag_3102_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23___boxed(lean_object* v_oldTraces_3108_, lean_object* v_data_3109_, lean_object* v_ref_3110_, lean_object* v_msg_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_, lean_object* v___y_3116_){
_start:
{
lean_object* v_res_3117_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23(v_oldTraces_3108_, v_data_3109_, v_ref_3110_, v_msg_3111_, v___y_3112_, v___y_3113_, v___y_3114_, v___y_3115_);
v_res_3117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3117_, 0, _res.v0);
}
lean_dec(v___y_3115_);
lean_dec_ref(v___y_3114_);
lean_dec(v___y_3113_);
lean_dec_ref(v___y_3112_);
return v_res_3117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__26(lean_object* v_opts_3118_, lean_object* v_opt_3119_){
_start:
{
lean_object* v_name_3120_; lean_object* v_defValue_3121_; lean_object* v_map_3122_; lean_object* v___x_3123_; 
v_name_3120_ = lean_ctor_get(v_opt_3119_, 0);
v_defValue_3121_ = lean_ctor_get(v_opt_3119_, 1);
v_map_3122_ = lean_ctor_get(v_opts_3118_, 0);
v___x_3123_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_3122_, v_name_3120_);
if (!lean_is_scalar(v___x_3123_))
{
lean_object* v_val_3124_; 
v_val_3124_ = lean_ctor_get(v___x_3123_, 0);
lean_inc(v_val_3124_);
lean_dec_ref_known(v___x_3123_, 1);
if (lean_obj_tag(v_val_3124_) == 3)
{
lean_object* v_v_3125_; 
v_v_3125_ = lean_ctor_get(v_val_3124_, 0);
lean_inc(v_v_3125_);
lean_dec_ref_known(v_val_3124_, 1);
return v_v_3125_;
}
else
{
lean_dec(v_val_3124_);
lean_inc(v_defValue_3121_);
return v_defValue_3121_;
}
}
else
{
lean_inc(v_defValue_3121_);
return v_defValue_3121_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__26___boxed(lean_object* v_opts_3126_, lean_object* v_opt_3127_){
_start:
{
lean_object* v_res_3128_; 
v_res_3128_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__26(v_opts_3126_, v_opt_3127_);
lean_dec_ref(v_opt_3127_);
lean_dec_ref(v_opts_3126_);
return v_res_3128_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___closed__1(void){
_start:
{
lean_object* v___x_3130_; lean_object* v___x_3131_; 
v___x_3130_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___closed__0));
v___x_3131_ = l_Lean_stringToMessageData(v___x_3130_);
return v___x_3131_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16(lean_object* v_cls_3132_, uint8_t v_collapsed_3133_, lean_object* v_tag_3134_, lean_object* v_opts_3135_, uint8_t v_clsEnabled_3136_, lean_object* v_oldTraces_3137_, lean_object* v_msg_3138_, lean_object* v_resStartStop_3139_, lean_object* v___y_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_){
_start:
{
lean_object* v_fst_3145_; lean_object* v_snd_3146_; lean_object* v___y_3148_; lean_object* v___y_3149_; lean_object* v_data_3150_; lean_object* v_fst_3156_; lean_object* v_snd_3157_; lean_object* v___x_3158_; uint8_t v___x_3159_; lean_object* v___y_3161_; lean_object* v_a_3162_; uint8_t v___y_3177_; double v___y_3210_; 
v_fst_3145_ = lean_ctor_get(v_resStartStop_3139_, 0);
lean_inc(v_fst_3145_);
v_snd_3146_ = lean_ctor_get(v_resStartStop_3139_, 1);
lean_inc(v_snd_3146_);
lean_dec_ref(v_resStartStop_3139_);
v_fst_3156_ = lean_ctor_get(v_snd_3146_, 0);
lean_inc(v_fst_3156_);
v_snd_3157_ = lean_ctor_get(v_snd_3146_, 1);
lean_inc(v_snd_3157_);
lean_dec(v_snd_3146_);
v___x_3158_ = l_Lean_trace_profiler;
v___x_3159_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v_opts_3135_, v___x_3158_);
if (v___x_3159_ == 0)
{
v___y_3177_ = v___x_3159_;
goto v___jp_3176_;
}
else
{
lean_object* v___x_3215_; uint8_t v___x_3216_; 
v___x_3215_ = l_Lean_trace_profiler_useHeartbeats;
v___x_3216_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v_opts_3135_, v___x_3215_);
if (v___x_3216_ == 0)
{
lean_object* v___x_3217_; lean_object* v___x_3218_; double v___x_3219_; double v___x_3220_; double v___x_3221_; 
v___x_3217_ = l_Lean_trace_profiler_threshold;
v___x_3218_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__26(v_opts_3135_, v___x_3217_);
v___x_3219_ = lean_float_of_nat(v___x_3218_);
lean_dec(v___x_3218_);
v___x_3220_ = lean_float_of_bits(4652007308841189376ULL);
v___x_3221_ = lean_float_div(v___x_3219_, v___x_3220_);
v___y_3210_ = v___x_3221_;
goto v___jp_3209_;
}
else
{
lean_object* v___x_3222_; lean_object* v___x_3223_; double v___x_3224_; 
v___x_3222_ = l_Lean_trace_profiler_threshold;
v___x_3223_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__26(v_opts_3135_, v___x_3222_);
v___x_3224_ = lean_float_of_nat(v___x_3223_);
lean_dec(v___x_3223_);
v___y_3210_ = v___x_3224_;
goto v___jp_3209_;
}
}
v___jp_3147_:
{
lean_object* v___y_3151_; uint8_t v___y_3152_; 
lean_inc(v___y_3148_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__23(v_oldTraces_3137_, v_data_3150_, v___y_3148_, v___y_3149_, v___y_3140_, v___y_3141_, v___y_3142_, v___y_3143_);
v___y_3151_ = _res.v0;
v___y_3152_ = _res.v1;
}
if (v___y_3152_ == 0)
{
lean_object* v___y_3153_; uint8_t v___y_3154_; 
lean_dec(v___y_3151_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24___redArg(v_fst_3145_);
v___y_3153_ = _res.v0;
v___y_3154_ = _res.v1;
}
lean_dec(v_fst_3145_);
struct lean_results_1 _res = {v___y_3153_, v___y_3154_};
return _res;
}
else
{
uint8_t v_tag_3155_; 
lean_dec(v_fst_3145_);
v_tag_3155_ = 1;
struct lean_results_1 _res = {v___y_3151_, v_tag_3155_};
return _res;
}
}
v___jp_3160_:
{
uint8_t v_result_3163_; lean_object* v___x_3164_; lean_object* v___x_3165_; double v___x_3166_; lean_object* v_data_3167_; 
v_result_3163_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__25(v_fst_3145_);
v___x_3164_ = lean_box(v_result_3163_);
v___x_3165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3165_, 0, v___x_3164_);
v___x_3166_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_3134_);
lean_inc_ref(v___x_3165_);
lean_inc(v_cls_3132_);
v_data_3167_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3167_, 0, v_cls_3132_);
lean_ctor_set(v_data_3167_, 1, v___x_3165_);
lean_ctor_set(v_data_3167_, 2, v_tag_3134_);
lean_ctor_set_float(v_data_3167_, sizeof(void*)*3, v___x_3166_);
lean_ctor_set_float(v_data_3167_, sizeof(void*)*3 + 8, v___x_3166_);
lean_ctor_set_uint8(v_data_3167_, sizeof(void*)*3 + 16, v_collapsed_3133_);
if (v___x_3159_ == 0)
{
lean_dec_ref_known(v___x_3165_, 1);
lean_dec(v_snd_3157_);
lean_dec(v_fst_3156_);
lean_dec_ref(v_tag_3134_);
lean_dec(v_cls_3132_);
v___y_3148_ = v___y_3161_;
v___y_3149_ = v_a_3162_;
v_data_3150_ = v_data_3167_;
goto v___jp_3147_;
}
else
{
lean_object* v_data_3168_; double v___x_3169_; double v___x_3170_; 
lean_dec_ref_known(v_data_3167_, 3);
v_data_3168_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_3168_, 0, v_cls_3132_);
lean_ctor_set(v_data_3168_, 1, v___x_3165_);
lean_ctor_set(v_data_3168_, 2, v_tag_3134_);
v___x_3169_ = lean_unbox_float(v_fst_3156_);
lean_dec(v_fst_3156_);
lean_ctor_set_float(v_data_3168_, sizeof(void*)*3, v___x_3169_);
v___x_3170_ = lean_unbox_float(v_snd_3157_);
lean_dec(v_snd_3157_);
lean_ctor_set_float(v_data_3168_, sizeof(void*)*3 + 8, v___x_3170_);
lean_ctor_set_uint8(v_data_3168_, sizeof(void*)*3 + 16, v_collapsed_3133_);
v___y_3148_ = v___y_3161_;
v___y_3149_ = v_a_3162_;
v_data_3150_ = v_data_3168_;
goto v___jp_3147_;
}
}
v___jp_3171_:
{
lean_object* v_ref_3172_; lean_object* v___x_3173_; 
v_ref_3172_ = lean_ctor_get(v___y_3142_, 2);
lean_inc(v___y_3143_);
lean_inc_ref(v___y_3142_);
lean_inc(v___y_3141_);
lean_inc_ref(v___y_3140_);
lean_inc(v_fst_3145_);
v___x_3173_ = lean_apply_6(v_msg_3138_, v_fst_3145_, v___y_3140_, v___y_3141_, v___y_3142_, v___y_3143_, lean_box(0));
if (lean_ptr_tag(v___x_3173_) == 0)
{
lean_object* v_a_3174_; 
v_a_3174_ = lean_ctor_get(v___x_3173_, 0);
lean_inc(v_a_3174_);
lean_dec_ref_known(v___x_3173_, 1);
v___y_3161_ = v_ref_3172_;
v_a_3162_ = v_a_3174_;
goto v___jp_3160_;
}
else
{
lean_object* v___x_3175_; 
lean_dec_ref_known(v___x_3173_, 1);
v___x_3175_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___closed__1);
v___y_3161_ = v_ref_3172_;
v_a_3162_ = v___x_3175_;
goto v___jp_3160_;
}
}
v___jp_3176_:
{
if (v_clsEnabled_3136_ == 0)
{
if (v___y_3177_ == 0)
{
lean_object* v___x_3178_; lean_object* v_traceState_3179_; lean_object* v_env_3180_; lean_object* v_nextMacroScope_3181_; lean_object* v_ngen_3182_; lean_object* v_auxDeclNGen_3183_; lean_object* v_cache_3184_; lean_object* v_recordedDeps_3185_; lean_object* v_messages_3186_; lean_object* v_infoState_3187_; lean_object* v_snapshotTasks_3188_; lean_object* v___x_3190_; uint8_t v_isShared_3191_; uint8_t v_isSharedCheck_3208_; 
lean_dec(v_snd_3157_);
lean_dec(v_fst_3156_);
lean_dec_ref(v_msg_3138_);
lean_dec_ref(v_tag_3134_);
lean_dec(v_cls_3132_);
v___x_3178_ = lean_st_ref_take(v___y_3143_);
v_traceState_3179_ = lean_ctor_get(v___x_3178_, 4);
v_env_3180_ = lean_ctor_get(v___x_3178_, 0);
v_nextMacroScope_3181_ = lean_ctor_get(v___x_3178_, 1);
v_ngen_3182_ = lean_ctor_get(v___x_3178_, 2);
v_auxDeclNGen_3183_ = lean_ctor_get(v___x_3178_, 3);
v_cache_3184_ = lean_ctor_get(v___x_3178_, 5);
v_recordedDeps_3185_ = lean_ctor_get(v___x_3178_, 6);
v_messages_3186_ = lean_ctor_get(v___x_3178_, 7);
v_infoState_3187_ = lean_ctor_get(v___x_3178_, 8);
v_snapshotTasks_3188_ = lean_ctor_get(v___x_3178_, 9);
v_isSharedCheck_3208_ = !lean_is_exclusive(v___x_3178_);
if (v_isSharedCheck_3208_ == 0)
{
v___x_3190_ = v___x_3178_;
v_isShared_3191_ = v_isSharedCheck_3208_;
goto v_resetjp_3189_;
}
else
{
lean_inc(v_snapshotTasks_3188_);
lean_inc(v_infoState_3187_);
lean_inc(v_messages_3186_);
lean_inc(v_recordedDeps_3185_);
lean_inc(v_cache_3184_);
lean_inc(v_traceState_3179_);
lean_inc(v_auxDeclNGen_3183_);
lean_inc(v_ngen_3182_);
lean_inc(v_nextMacroScope_3181_);
lean_inc(v_env_3180_);
lean_dec(v___x_3178_);
v___x_3190_ = lean_box(0);
v_isShared_3191_ = v_isSharedCheck_3208_;
goto v_resetjp_3189_;
}
v_resetjp_3189_:
{
uint64_t v_tid_3192_; lean_object* v_traces_3193_; lean_object* v___x_3195_; uint8_t v_isShared_3196_; uint8_t v_isSharedCheck_3207_; 
v_tid_3192_ = lean_ctor_get_uint64(v_traceState_3179_, sizeof(void*)*1);
v_traces_3193_ = lean_ctor_get(v_traceState_3179_, 0);
v_isSharedCheck_3207_ = !lean_is_exclusive(v_traceState_3179_);
if (v_isSharedCheck_3207_ == 0)
{
v___x_3195_ = v_traceState_3179_;
v_isShared_3196_ = v_isSharedCheck_3207_;
goto v_resetjp_3194_;
}
else
{
lean_inc(v_traces_3193_);
lean_dec(v_traceState_3179_);
v___x_3195_ = lean_box(0);
v_isShared_3196_ = v_isSharedCheck_3207_;
goto v_resetjp_3194_;
}
v_resetjp_3194_:
{
lean_object* v___x_3197_; lean_object* v___x_3199_; 
v___x_3197_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_3137_, v_traces_3193_);
lean_dec_ref(v_traces_3193_);
if (v_isShared_3196_ == 0)
{
lean_ctor_set(v___x_3195_, 0, v___x_3197_);
v___x_3199_ = v___x_3195_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3206_; 
v_reuseFailAlloc_3206_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_3206_, 0, v___x_3197_);
lean_ctor_set_uint64(v_reuseFailAlloc_3206_, sizeof(void*)*1, v_tid_3192_);
v___x_3199_ = v_reuseFailAlloc_3206_;
goto v_reusejp_3198_;
}
v_reusejp_3198_:
{
lean_object* v___x_3201_; 
if (v_isShared_3191_ == 0)
{
lean_ctor_set(v___x_3190_, 4, v___x_3199_);
v___x_3201_ = v___x_3190_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3205_; 
v_reuseFailAlloc_3205_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3205_, 0, v_env_3180_);
lean_ctor_set(v_reuseFailAlloc_3205_, 1, v_nextMacroScope_3181_);
lean_ctor_set(v_reuseFailAlloc_3205_, 2, v_ngen_3182_);
lean_ctor_set(v_reuseFailAlloc_3205_, 3, v_auxDeclNGen_3183_);
lean_ctor_set(v_reuseFailAlloc_3205_, 4, v___x_3199_);
lean_ctor_set(v_reuseFailAlloc_3205_, 5, v_cache_3184_);
lean_ctor_set(v_reuseFailAlloc_3205_, 6, v_recordedDeps_3185_);
lean_ctor_set(v_reuseFailAlloc_3205_, 7, v_messages_3186_);
lean_ctor_set(v_reuseFailAlloc_3205_, 8, v_infoState_3187_);
lean_ctor_set(v_reuseFailAlloc_3205_, 9, v_snapshotTasks_3188_);
v___x_3201_ = v_reuseFailAlloc_3205_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
lean_object* v___x_3202_; lean_object* v___y_3203_; uint8_t v___y_3204_; 
v___x_3202_ = lean_st_ref_put(v___y_3143_, v___x_3201_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24___redArg(v_fst_3145_);
v___y_3203_ = _res.v0;
v___y_3204_ = _res.v1;
}
lean_dec(v_fst_3145_);
struct lean_results_1 _res = {v___y_3203_, v___y_3204_};
return _res;
}
}
}
}
}
else
{
goto v___jp_3171_;
}
}
else
{
goto v___jp_3171_;
}
}
v___jp_3209_:
{
double v___x_3211_; double v___x_3212_; double v___x_3213_; uint8_t v___x_3214_; 
v___x_3211_ = lean_unbox_float(v_snd_3157_);
v___x_3212_ = lean_unbox_float(v_fst_3156_);
v___x_3213_ = lean_float_sub(v___x_3211_, v___x_3212_);
v___x_3214_ = lean_float_decLt(v___y_3210_, v___x_3213_);
v___y_3177_ = v___x_3214_;
goto v___jp_3176_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16___boxed(lean_object* v_cls_3225_, lean_object* v_collapsed_3226_, lean_object* v_tag_3227_, lean_object* v_opts_3228_, lean_object* v_clsEnabled_3229_, lean_object* v_oldTraces_3230_, lean_object* v_msg_3231_, lean_object* v_resStartStop_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_){
_start:
{
uint8_t v_collapsed_boxed_3238_; uint8_t v_clsEnabled_boxed_3239_; lean_object* v_res_3240_; 
v_collapsed_boxed_3238_ = lean_unbox(v_collapsed_3226_);
v_clsEnabled_boxed_3239_ = lean_unbox(v_clsEnabled_3229_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16(v_cls_3225_, v_collapsed_boxed_3238_, v_tag_3227_, v_opts_3228_, v_clsEnabled_boxed_3239_, v_oldTraces_3230_, v_msg_3231_, v_resStartStop_3232_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_);
v_res_3240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3240_, 0, _res.v0);
}
lean_dec(v___y_3236_);
lean_dec_ref(v___y_3235_);
lean_dec(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v_opts_3228_);
return v_res_3240_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3(void){
_start:
{
lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; 
v___x_3244_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__2));
v___x_3245_ = lean_unsigned_to_nat(14u);
v___x_3246_ = lean_unsigned_to_nat(22u);
v___x_3247_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__1));
v___x_3248_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__0));
v___x_3249_ = l_mkPanicMessageWithDecl(v___x_3248_, v___x_3247_, v___x_3246_, v___x_3245_, v___x_3244_);
return v___x_3249_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1(void){
_start:
{
lean_object* v___x_3251_; lean_object* v___x_3252_; 
v___x_3251_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__0));
v___x_3252_ = l_Lean_stringToMessageData(v___x_3251_);
return v___x_3252_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_3256_; lean_object* v___x_3257_; 
v___x_3256_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__1));
v___x_3257_ = l_Lean_stringToMessageData(v___x_3256_);
return v___x_3257_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__4(void){
_start:
{
lean_object* v___x_3259_; lean_object* v___x_3260_; 
v___x_3259_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__3));
v___x_3260_ = l_Lean_stringToMessageData(v___x_3259_);
return v___x_3260_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__7(void){
_start:
{
lean_object* v___x_3264_; lean_object* v___x_3265_; 
v___x_3264_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__6));
v___x_3265_ = l_Lean_stringToMessageData(v___x_3264_);
return v___x_3265_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__9(void){
_start:
{
lean_object* v___x_3267_; lean_object* v___x_3268_; 
v___x_3267_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__8));
v___x_3268_ = l_Lean_stringToMessageData(v___x_3267_);
return v___x_3268_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__11(void){
_start:
{
lean_object* v___x_3270_; lean_object* v___x_3271_; 
v___x_3270_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__10));
v___x_3271_ = l_Lean_stringToMessageData(v___x_3270_);
return v___x_3271_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__13(void){
_start:
{
lean_object* v___x_3273_; lean_object* v___x_3274_; 
v___x_3273_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__12));
v___x_3274_ = l_Lean_stringToMessageData(v___x_3273_);
return v___x_3274_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__15(void){
_start:
{
lean_object* v___x_3276_; lean_object* v___x_3277_; 
v___x_3276_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__14));
v___x_3277_ = l_Lean_stringToMessageData(v___x_3276_);
return v___x_3277_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg(lean_object* v_upperBound_3278_, lean_object* v_fst_3279_, lean_object* v_args_3280_, uint8_t v_compile_3281_, uint8_t v_logCompileErrors_3282_, uint8_t v_isMeta_3283_, uint8_t v_exposeAux_3284_, lean_object* v_val_3285_, lean_object* v_expectedType_3286_, lean_object* v_a_3287_, lean_object* v_b_3288_, lean_object* v___y_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_){
_start:
{
lean_object* v_a_3295_; lean_object* v___y_3301_; uint8_t v___x_3308_; 
v___x_3308_ = lean_nat_dec_lt(v_a_3287_, v_upperBound_3278_);
if (v___x_3308_ == 0)
{
uint8_t v_tag_3309_; 
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3309_ = 0;
struct lean_results_1 _res = {v_b_3288_, v_tag_3309_};
return _res;
}
else
{
lean_object* v_snd_3310_; lean_object* v___x_3312_; uint8_t v_isShared_3313_; uint8_t v_isSharedCheck_3495_; 
v_snd_3310_ = lean_ctor_get(v_b_3288_, 1);
v_isSharedCheck_3495_ = !lean_is_exclusive(v_b_3288_);
if (v_isSharedCheck_3495_ == 0)
{
lean_object* v_unused_3496_; 
v_unused_3496_ = lean_ctor_get(v_b_3288_, 0);
lean_dec(v_unused_3496_);
v___x_3312_ = v_b_3288_;
v_isShared_3313_ = v_isSharedCheck_3495_;
goto v_resetjp_3311_;
}
else
{
lean_inc(v_snd_3310_);
lean_dec(v_b_3288_);
v___x_3312_ = lean_box(0);
v_isShared_3313_ = v_isSharedCheck_3495_;
goto v_resetjp_3311_;
}
v_resetjp_3311_:
{
lean_object* v___x_3314_; lean_object* v_cls_3315_; lean_object* v___f_3316_; lean_object* v___f_3317_; lean_object* v___x_3318_; lean_object* v___x_3319_; lean_object* v___y_3320_; uint8_t v___y_3321_; 
v___x_3314_ = lean_box(0);
v_cls_3315_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_));
v___f_3316_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__0));
lean_inc(v_snd_3310_);
v___f_3317_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__1___boxed), 8, 2);
lean_closure_set(v___f_3317_, 0, v___x_3314_);
lean_closure_set(v___f_3317_, 1, v_snd_3310_);
v___x_3318_ = lean_array_fget_borrowed(v_fst_3279_, v_a_3287_);
v___x_3319_ = l_Lean_Expr_mvarId_x21(v___x_3318_);
lean_inc(v___x_3319_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v___x_3319_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3320_ = _res.v0;
v___y_3321_ = _res.v1;
}
if (v___y_3321_ == 0)
{
lean_object* v_userName_3322_; lean_object* v_type_3323_; lean_object* v___y_3324_; uint8_t v___y_3325_; 
v_userName_3322_ = lean_ctor_get(v___y_3320_, 0);
lean_inc(v_userName_3322_);
v_type_3323_ = lean_ctor_get(v___y_3320_, 2);
lean_inc_ref(v_type_3323_);
lean_dec(v___y_3320_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___redArg(v_type_3323_, v___y_3290_);
v___y_3324_ = _res.v0;
v___y_3325_ = _res.v1;
}
if (v___y_3325_ == 0)
{
lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; lean_object* v___x_3330_; lean_object* v___x_3331_; lean_object* v___f_3332_; lean_object* v___y_3333_; uint8_t v___y_3334_; 
v___x_3326_ = lean_array_fget_borrowed(v_args_3280_, v_a_3287_);
v___x_3327_ = lean_box(v_compile_3281_);
v___x_3328_ = lean_box(v_logCompileErrors_3282_);
v___x_3329_ = lean_box(v_isMeta_3283_);
v___x_3330_ = lean_box(v___x_3308_);
v___x_3331_ = lean_box(v_exposeAux_3284_);
lean_inc_n(v___y_3324_, 2);
lean_inc(v_snd_3310_);
lean_inc(v___x_3326_);
lean_inc(v___x_3319_);
v___f_3332_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___boxed), 16, 10);
lean_closure_set(v___f_3332_, 0, v___x_3319_);
lean_closure_set(v___f_3332_, 1, v___x_3326_);
lean_closure_set(v___f_3332_, 2, v___x_3314_);
lean_closure_set(v___f_3332_, 3, v_snd_3310_);
lean_closure_set(v___f_3332_, 4, v___y_3324_);
lean_closure_set(v___f_3332_, 5, v___x_3327_);
lean_closure_set(v___f_3332_, 6, v___x_3328_);
lean_closure_set(v___f_3332_, 7, v___x_3329_);
lean_closure_set(v___f_3332_, 8, v___x_3330_);
lean_closure_set(v___f_3332_, 9, v___x_3331_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_3324_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3333_ = _res.v0;
v___y_3334_ = _res.v1;
}
if (v___y_3334_ == 0)
{
uint8_t v___x_3335_; 
v___x_3335_ = lean_unbox(v___y_3333_);
if (v___x_3335_ == 0)
{
lean_object* v_a_3337_; lean_object* v_snd_3338_; lean_object* v_a_3343_; lean_object* v___y_3350_; lean_object* v___y_3365_; uint8_t v___y_3366_; 
lean_dec_ref(v___f_3317_);
lean_inc(v___y_3324_);
{
struct lean_results_1 _res = l_Lean_Meta_isClass_x3f(v___y_3324_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3365_ = _res.v0;
v___y_3366_ = _res.v1;
}
if (v___y_3366_ == 0)
{
if (!lean_is_scalar(v___y_3365_))
{
lean_object* v___x_3412_; lean_object* v___x_3413_; uint8_t v___x_3414_; 
lean_dec_ref_known(v___y_3365_, 1);
lean_dec_ref(v___f_3332_);
lean_dec(v_userName_3322_);
lean_del_object(v___x_3312_);
v___x_3412_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3291_);
v___x_3413_ = l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances;
v___x_3414_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_3412_, v___x_3413_);
lean_dec_ref(v___x_3412_);
if (v___x_3414_ == 0)
{
lean_object* v___x_3415_; uint8_t v___x_3416_; uint8_t v___x_3417_; lean_object* v___x_3418_; 
v___x_3415_ = lean_box(0);
v___x_3416_ = lean_unbox(v___y_3333_);
lean_dec(v___y_3333_);
v___x_3417_ = lean_unbox(v_snd_3310_);
lean_dec(v_snd_3310_);
lean_inc(v___x_3326_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3(v___x_3319_, v___x_3314_, v_compile_3281_, v_logCompileErrors_3282_, v_isMeta_3283_, v_exposeAux_3284_, v___x_3326_, v___y_3324_, v___x_3416_, v___x_3308_, v___x_3415_, v___x_3417_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3418_, 0, _res.v0);
}
v___y_3301_ = v___x_3418_;
goto v___jp_3300_;
}
else
{
lean_object* v___y_3419_; uint8_t v___y_3420_; 
lean_inc(v___y_3324_);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___y_3324_, v___x_3314_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3419_ = _res.v0;
v___y_3420_ = _res.v1;
}
if (v___y_3420_ == 0)
{
if (lean_obj_tag(v___y_3419_) == 1)
{
lean_object* v_a_3421_; uint8_t v___x_3422_; lean_object* v___x_3423_; lean_object* v___f_3424_; uint8_t v___y_3426_; 
v_a_3421_ = lean_ctor_get(v___y_3419_, 0);
lean_inc_n(v_a_3421_, 2);
lean_dec_ref_known(v___y_3419_, 1);
v___x_3422_ = 1;
v___x_3423_ = lean_box(v___x_3422_);
lean_inc(v___x_3326_);
v___f_3424_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__6___boxed), 8, 3);
lean_closure_set(v___f_3424_, 0, v___x_3423_);
lean_closure_set(v___f_3424_, 1, v_a_3421_);
lean_closure_set(v___f_3424_, 2, v___x_3326_);
if (v_exposeAux_3284_ == 0)
{
v___y_3426_ = v___x_3414_;
goto v___jp_3425_;
}
else
{
uint8_t v___x_3444_; 
v___x_3444_ = lean_unbox(v___y_3333_);
v___y_3426_ = v___x_3444_;
goto v___jp_3425_;
}
v___jp_3425_:
{
lean_object* v___y_3427_; uint8_t v___y_3428_; 
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(v___f_3424_, v___y_3426_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3427_ = _res.v0;
v___y_3428_ = _res.v1;
}
if (v___y_3428_ == 0)
{
uint8_t v___x_3429_; 
v___x_3429_ = lean_unbox(v___y_3427_);
lean_dec(v___y_3427_);
if (v___x_3429_ == 0)
{
lean_object* v___x_3430_; 
lean_dec(v_a_3421_);
v___x_3430_ = lean_box(0);
v_a_3337_ = v___x_3430_;
v_snd_3338_ = v_snd_3310_;
goto v___jp_3336_;
}
else
{
lean_object* v___y_3431_; uint8_t v___y_3432_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_3315_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3431_ = _res.v0;
v___y_3432_ = _res.v1;
}
if (v___y_3432_ == 0)
{
uint8_t v___x_3433_; 
v___x_3433_ = lean_unbox(v___y_3431_);
lean_dec(v___y_3431_);
if (v___x_3433_ == 0)
{
lean_object* v___x_3434_; uint8_t v___x_3435_; lean_object* v___x_3436_; 
v___x_3434_ = lean_box(0);
v___x_3435_ = lean_unbox(v___y_3333_);
lean_inc(v___x_3319_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__8(v___x_3319_, v_a_3421_, v___x_3435_, v___x_3434_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3436_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3436_, 0, _res.v0);
}
v___y_3350_ = v___x_3436_;
goto v___jp_3349_;
}
else
{
lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___y_3440_; uint8_t v___y_3441_; 
v___x_3437_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__7);
lean_inc(v_a_3421_);
v___x_3438_ = l_Lean_MessageData_ofExpr(v_a_3421_);
v___x_3439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3439_, 0, v___x_3437_);
lean_ctor_set(v___x_3439_, 1, v___x_3438_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_3315_, v___x_3439_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3440_ = _res.v0;
v___y_3441_ = _res.v1;
}
if (v___y_3441_ == 0)
{
uint8_t v___x_3442_; lean_object* v___x_3443_; 
v___x_3442_ = lean_unbox(v___y_3333_);
lean_inc(v___x_3319_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__8(v___x_3319_, v_a_3421_, v___x_3442_, v___y_3440_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3443_, 0, _res.v0);
}
v___y_3350_ = v___x_3443_;
goto v___jp_3349_;
}
else
{
lean_dec(v_a_3421_);
v_a_3343_ = v___y_3440_;
goto v___jp_3342_;
}
}
}
else
{
lean_dec(v_a_3421_);
v_a_3343_ = v___y_3431_;
goto v___jp_3342_;
}
}
}
else
{
lean_dec(v_a_3421_);
v_a_3343_ = v___y_3427_;
goto v___jp_3342_;
}
}
}
else
{
lean_object* v___x_3445_; 
lean_dec(v___y_3419_);
v___x_3445_ = lean_box(0);
v_a_3337_ = v___x_3445_;
v_snd_3338_ = v_snd_3310_;
goto v___jp_3336_;
}
}
else
{
v_a_3343_ = v___y_3419_;
goto v___jp_3342_;
}
}
}
else
{
uint8_t v___x_3367_; 
lean_dec(v___y_3333_);
v___x_3367_ = lean_unbox(v_snd_3310_);
if (v___x_3367_ == 0)
{
lean_object* v___x_3368_; lean_object* v___x_3369_; uint8_t v___x_3370_; 
lean_del_object(v___x_3312_);
v___x_3368_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3291_);
v___x_3369_ = l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances;
v___x_3370_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_3368_, v___x_3369_);
lean_dec_ref(v___x_3368_);
if (v___x_3370_ == 0)
{
lean_object* v___x_3371_; lean_object* v___x_3372_; 
lean_dec_ref(v___f_3332_);
lean_dec(v_userName_3322_);
v___x_3371_ = lean_box(0);
lean_inc(v___x_3326_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0(v___x_3319_, v___x_3326_, v___x_3314_, v_snd_3310_, v___y_3324_, v_compile_3281_, v_logCompileErrors_3282_, v_isMeta_3283_, v___x_3308_, v_exposeAux_3284_, v___x_3371_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3372_, 0, _res.v0);
}
v___y_3301_ = v___x_3372_;
goto v___jp_3300_;
}
else
{
lean_object* v___y_3373_; uint8_t v___y_3374_; 
lean_inc(v_userName_3322_);
lean_inc(v_val_3285_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin(v_val_3285_, v_userName_3322_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3373_ = _res.v0;
v___y_3374_ = _res.v1;
}
if (v___y_3374_ == 0)
{
lean_object* v_fst_3375_; lean_object* v_snd_3376_; lean_object* v___x_3378_; uint8_t v_isShared_3379_; uint8_t v_isSharedCheck_3405_; 
v_fst_3375_ = lean_ctor_get(v___y_3373_, 0);
v_snd_3376_ = lean_ctor_get(v___y_3373_, 1);
v_isSharedCheck_3405_ = !lean_is_exclusive(v___y_3373_);
if (v_isSharedCheck_3405_ == 0)
{
v___x_3378_ = v___y_3373_;
v_isShared_3379_ = v_isSharedCheck_3405_;
goto v_resetjp_3377_;
}
else
{
lean_inc(v_snd_3376_);
lean_inc(v_fst_3375_);
lean_dec(v___y_3373_);
v___x_3378_ = lean_box(0);
v_isShared_3379_ = v_isSharedCheck_3405_;
goto v_resetjp_3377_;
}
v_resetjp_3377_:
{
uint8_t v___x_3380_; 
v___x_3380_ = lean_name_eq(v_fst_3375_, v_val_3285_);
if (v___x_3380_ == 0)
{
lean_object* v___f_3381_; lean_object* v___y_3382_; uint8_t v___y_3383_; 
lean_dec(v___y_3324_);
lean_inc(v_fst_3375_);
v___f_3381_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___boxed), 8, 2);
lean_closure_set(v___f_3381_, 0, v_cls_3315_);
lean_closure_set(v___f_3381_, 1, v_fst_3375_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_3315_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3382_ = _res.v0;
v___y_3383_ = _res.v1;
}
if (v___y_3383_ == 0)
{
uint8_t v___x_3384_; 
v___x_3384_ = lean_unbox(v___y_3382_);
lean_dec(v___y_3382_);
if (v___x_3384_ == 0)
{
lean_object* v___x_3385_; lean_object* v___x_3386_; 
lean_del_object(v___x_3378_);
lean_dec(v_userName_3322_);
v___x_3385_ = lean_box(0);
lean_inc(v___x_3326_);
lean_inc_ref(v_expectedType_3286_);
lean_inc(v_val_3285_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7(v___f_3316_, v___f_3332_, v_fst_3375_, v_cls_3315_, v___x_3314_, v_snd_3310_, v_val_3285_, v_expectedType_3286_, v_snd_3376_, v___x_3319_, v___x_3326_, v___f_3381_, v_exposeAux_3284_, v___x_3370_, v___x_3385_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3386_, 0, _res.v0);
}
v___y_3301_ = v___x_3386_;
goto v___jp_3300_;
}
else
{
lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3390_; 
v___x_3387_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__2);
v___x_3388_ = l_Lean_MessageData_ofName(v_userName_3322_);
if (v_isShared_3379_ == 0)
{
lean_ctor_set_tag(v___x_3378_, 8);
lean_ctor_set(v___x_3378_, 1, v___x_3388_);
lean_ctor_set(v___x_3378_, 0, v___x_3387_);
v___x_3390_ = v___x_3378_;
goto v_reusejp_3389_;
}
else
{
lean_object* v_reuseFailAlloc_3401_; 
v_reuseFailAlloc_3401_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3401_, 0, v___x_3387_);
lean_ctor_set(v_reuseFailAlloc_3401_, 1, v___x_3388_);
v___x_3390_ = v_reuseFailAlloc_3401_;
goto v_reusejp_3389_;
}
v_reusejp_3389_:
{
lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___y_3397_; uint8_t v___y_3398_; 
v___x_3391_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__4);
v___x_3392_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3392_, 0, v___x_3390_);
lean_ctor_set(v___x_3392_, 1, v___x_3391_);
lean_inc(v_fst_3375_);
v___x_3393_ = l_Lean_MessageData_ofName(v_fst_3375_);
v___x_3394_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3394_, 0, v___x_3392_);
lean_ctor_set(v___x_3394_, 1, v___x_3393_);
v___x_3395_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_3396_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3396_, 0, v___x_3394_);
lean_ctor_set(v___x_3396_, 1, v___x_3395_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_3315_, v___x_3396_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3397_ = _res.v0;
v___y_3398_ = _res.v1;
}
if (v___y_3398_ == 0)
{
lean_object* v___x_3399_; 
lean_inc(v___x_3326_);
lean_inc_ref(v_expectedType_3286_);
lean_inc(v_val_3285_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7(v___f_3316_, v___f_3332_, v_fst_3375_, v_cls_3315_, v___x_3314_, v_snd_3310_, v_val_3285_, v_expectedType_3286_, v_snd_3376_, v___x_3319_, v___x_3326_, v___f_3381_, v_exposeAux_3284_, v___x_3370_, v___y_3397_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3399_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3399_, 0, _res.v0);
}
v___y_3301_ = v___x_3399_;
goto v___jp_3300_;
}
else
{
uint8_t v_tag_3400_; 
lean_dec_ref(v___f_3381_);
lean_dec(v_snd_3376_);
lean_dec(v_fst_3375_);
lean_dec_ref(v___f_3332_);
lean_dec(v___x_3319_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3400_ = 1;
struct lean_results_1 _res = {v___y_3397_, v_tag_3400_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3402_; 
lean_dec_ref(v___f_3381_);
lean_del_object(v___x_3378_);
lean_dec(v_snd_3376_);
lean_dec(v_fst_3375_);
lean_dec_ref(v___f_3332_);
lean_dec(v_userName_3322_);
lean_dec(v___x_3319_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3402_ = 1;
struct lean_results_1 _res = {v___y_3382_, v_tag_3402_};
return _res;
}
}
else
{
lean_object* v___x_3403_; lean_object* v___x_3404_; 
lean_del_object(v___x_3378_);
lean_dec(v_snd_3376_);
lean_dec(v_fst_3375_);
lean_dec_ref(v___f_3332_);
lean_dec(v_userName_3322_);
v___x_3403_ = lean_box(0);
lean_inc(v___x_3326_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0(v___x_3319_, v___x_3326_, v___x_3314_, v_snd_3310_, v___y_3324_, v_compile_3281_, v_logCompileErrors_3282_, v_isMeta_3283_, v___x_3308_, v_exposeAux_3284_, v___x_3403_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3404_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3404_, 0, _res.v0);
}
v___y_3301_ = v___x_3404_;
goto v___jp_3300_;
}
}
}
else
{
uint8_t v_tag_3406_; 
lean_dec_ref(v___f_3332_);
lean_dec(v___y_3324_);
lean_dec(v_userName_3322_);
lean_dec(v___x_3319_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3406_ = 1;
struct lean_results_1 _res = {v___y_3373_, v_tag_3406_};
return _res;
}
}
}
else
{
lean_object* v___x_3407_; lean_object* v___x_3409_; 
lean_dec_ref(v___f_3332_);
lean_dec(v___y_3324_);
lean_dec(v_userName_3322_);
lean_dec(v___x_3319_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v___x_3407_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__5));
if (v_isShared_3313_ == 0)
{
lean_ctor_set(v___x_3312_, 0, v___x_3407_);
v___x_3409_ = v___x_3312_;
goto v_reusejp_3408_;
}
else
{
lean_object* v_reuseFailAlloc_3411_; 
v_reuseFailAlloc_3411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3411_, 0, v___x_3407_);
lean_ctor_set(v_reuseFailAlloc_3411_, 1, v_snd_3310_);
v___x_3409_ = v_reuseFailAlloc_3411_;
goto v_reusejp_3408_;
}
v_reusejp_3408_:
{
uint8_t v_tag_3410_; 
v_tag_3410_ = 0;
struct lean_results_1 _res = {v___x_3409_, v_tag_3410_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3446_; 
lean_dec(v___y_3333_);
lean_dec_ref(v___f_3332_);
lean_dec(v___y_3324_);
lean_dec(v_userName_3322_);
lean_dec(v___x_3319_);
lean_del_object(v___x_3312_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3446_ = 1;
struct lean_results_1 _res = {v___y_3365_, v_tag_3446_};
return _res;
}
v___jp_3336_:
{
uint8_t v___x_3339_; uint8_t v___x_3340_; lean_object* v___x_3341_; 
v___x_3339_ = lean_unbox(v___y_3333_);
lean_dec(v___y_3333_);
v___x_3340_ = lean_unbox(v_snd_3338_);
lean_dec(v_snd_3338_);
lean_inc(v___x_3326_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3(v___x_3319_, v___x_3314_, v_compile_3281_, v_logCompileErrors_3282_, v_isMeta_3283_, v_exposeAux_3284_, v___x_3326_, v___y_3324_, v___x_3339_, v___x_3308_, v_a_3337_, v___x_3340_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3341_, 0, _res.v0);
}
v___y_3301_ = v___x_3341_;
goto v___jp_3300_;
}
v___jp_3342_:
{
uint8_t v___x_3344_; 
v___x_3344_ = l_Lean_Exception_isInterrupt(v_a_3343_);
if (v___x_3344_ == 0)
{
uint8_t v___x_3345_; 
lean_inc_ref(v_a_3343_);
v___x_3345_ = l_Lean_Exception_isRuntime(v_a_3343_);
if (v___x_3345_ == 0)
{
lean_object* v___x_3346_; 
lean_dec_ref(v_a_3343_);
v___x_3346_ = lean_box(0);
v_a_3337_ = v___x_3346_;
v_snd_3338_ = v_snd_3310_;
goto v___jp_3336_;
}
else
{
uint8_t v_tag_3347_; 
lean_dec(v___y_3333_);
lean_dec(v___y_3324_);
lean_dec(v___x_3319_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3347_ = 1;
struct lean_results_1 _res = {v_a_3343_, v_tag_3347_};
return _res;
}
}
else
{
uint8_t v_tag_3348_; 
lean_dec(v___y_3333_);
lean_dec(v___y_3324_);
lean_dec(v___x_3319_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3348_ = 1;
struct lean_results_1 _res = {v_a_3343_, v_tag_3348_};
return _res;
}
}
v___jp_3349_:
{
if (lean_ptr_tag(v___y_3350_) == 0)
{
lean_object* v_a_3351_; lean_object* v_fst_3352_; 
lean_dec(v_snd_3310_);
v_a_3351_ = lean_ctor_get(v___y_3350_, 0);
lean_inc(v_a_3351_);
lean_dec_ref_known(v___y_3350_, 1);
v_fst_3352_ = lean_ctor_get(v_a_3351_, 0);
if (!lean_is_scalar(v_fst_3352_))
{
lean_object* v_snd_3362_; lean_object* v_a_3363_; 
lean_inc_ref(v_fst_3352_);
v_snd_3362_ = lean_ctor_get(v_a_3351_, 1);
lean_inc(v_snd_3362_);
lean_dec(v_a_3351_);
v_a_3363_ = lean_ctor_get(v_fst_3352_, 0);
lean_inc(v_a_3363_);
lean_dec_ref_known(v_fst_3352_, 1);
v_a_3337_ = v_a_3363_;
v_snd_3338_ = v_snd_3362_;
goto v___jp_3336_;
}
else
{
lean_object* v_snd_3353_; lean_object* v___x_3355_; uint8_t v_isShared_3356_; uint8_t v_isSharedCheck_3360_; 
lean_dec(v___y_3333_);
lean_dec(v___y_3324_);
lean_dec(v___x_3319_);
v_snd_3353_ = lean_ctor_get(v_a_3351_, 1);
v_isSharedCheck_3360_ = !lean_is_exclusive(v_a_3351_);
if (v_isSharedCheck_3360_ == 0)
{
lean_object* v_unused_3361_; 
v_unused_3361_ = lean_ctor_get(v_a_3351_, 0);
lean_dec(v_unused_3361_);
v___x_3355_ = v_a_3351_;
v_isShared_3356_ = v_isSharedCheck_3360_;
goto v_resetjp_3354_;
}
else
{
lean_inc(v_snd_3353_);
lean_dec(v_a_3351_);
v___x_3355_ = lean_box(0);
v_isShared_3356_ = v_isSharedCheck_3360_;
goto v_resetjp_3354_;
}
v_resetjp_3354_:
{
lean_object* v___x_3358_; 
if (v_isShared_3356_ == 0)
{
lean_ctor_set(v___x_3355_, 0, v___x_3314_);
v___x_3358_ = v___x_3355_;
goto v_reusejp_3357_;
}
else
{
lean_object* v_reuseFailAlloc_3359_; 
v_reuseFailAlloc_3359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3359_, 0, v___x_3314_);
lean_ctor_set(v_reuseFailAlloc_3359_, 1, v_snd_3353_);
v___x_3358_ = v_reuseFailAlloc_3359_;
goto v_reusejp_3357_;
}
v_reusejp_3357_:
{
v_a_3295_ = v___x_3358_;
goto v___jp_3294_;
}
}
}
}
else
{
lean_object* v_a_3364_; 
v_a_3364_ = lean_ctor_get(v___y_3350_, 0);
lean_inc(v_a_3364_);
lean_dec_ref_known(v___y_3350_, 1);
v_a_3343_ = v_a_3364_;
goto v___jp_3342_;
}
}
}
else
{
lean_object* v___x_3447_; 
lean_dec(v___y_3333_);
lean_dec_ref(v___f_3332_);
lean_dec(v_userName_3322_);
lean_del_object(v___x_3312_);
lean_inc(v___x_3326_);
v___x_3447_ = lean_infer_type(v___x_3326_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
if (lean_ptr_tag(v___x_3447_) == 0)
{
lean_object* v_a_3448_; lean_object* v___x_3450_; uint8_t v_isShared_3451_; uint8_t v_isSharedCheck_3489_; 
v_a_3448_ = lean_ctor_get(v___x_3447_, 0);
v_isSharedCheck_3489_ = !lean_is_exclusive(v___x_3447_);
if (v_isSharedCheck_3489_ == 0)
{
v___x_3450_ = v___x_3447_;
v_isShared_3451_ = v_isSharedCheck_3489_;
goto v_resetjp_3449_;
}
else
{
lean_inc(v_a_3448_);
lean_dec(v___x_3447_);
v___x_3450_ = lean_box(0);
v_isShared_3451_ = v_isSharedCheck_3489_;
goto v_resetjp_3449_;
}
v_resetjp_3449_:
{
lean_object* v___y_3452_; uint8_t v___y_3453_; 
lean_inc(v_a_3448_);
lean_inc(v___y_3324_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_3324_, v_a_3448_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3452_ = _res.v0;
v___y_3453_ = _res.v1;
}
if (v___y_3453_ == 0)
{
uint8_t v___x_3454_; 
v___x_3454_ = lean_unbox(v___y_3452_);
lean_dec(v___y_3452_);
if (v___x_3454_ == 0)
{
lean_object* v___y_3455_; uint8_t v___y_3456_; 
lean_dec(v_snd_3310_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_3315_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3455_ = _res.v0;
v___y_3456_ = _res.v1;
}
if (v___y_3456_ == 0)
{
uint8_t v___x_3457_; 
v___x_3457_ = lean_unbox(v___y_3455_);
lean_dec(v___y_3455_);
if (v___x_3457_ == 0)
{
lean_object* v___x_3458_; lean_object* v___x_3459_; 
lean_del_object(v___x_3450_);
lean_dec(v_a_3448_);
v___x_3458_ = lean_box(0);
lean_inc(v___x_3326_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__2(v___y_3324_, v___x_3326_, v___x_3308_, v___x_3319_, v___f_3317_, v___x_3458_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3459_, 0, _res.v0);
}
v___y_3301_ = v___x_3459_;
goto v___jp_3300_;
}
else
{
lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___x_3463_; 
v___x_3460_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__9);
v___x_3461_ = l_Nat_reprFast(v_a_3287_);
if (v_isShared_3451_ == 0)
{
lean_ctor_set_tag(v___x_3450_, 3);
lean_ctor_set(v___x_3450_, 0, v___x_3461_);
v___x_3463_ = v___x_3450_;
goto v_reusejp_3462_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v___x_3461_);
v___x_3463_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3462_;
}
v_reusejp_3462_:
{
lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___y_3478_; uint8_t v___y_3479_; 
v___x_3464_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3464_, 0, v___x_3463_);
v___x_3465_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3465_, 0, v___x_3460_);
lean_ctor_set(v___x_3465_, 1, v___x_3464_);
v___x_3466_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__11);
v___x_3467_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3467_, 0, v___x_3465_);
lean_ctor_set(v___x_3467_, 1, v___x_3466_);
lean_inc(v___y_3324_);
v___x_3468_ = l_Lean_MessageData_ofExpr(v___y_3324_);
v___x_3469_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3469_, 0, v___x_3467_);
lean_ctor_set(v___x_3469_, 1, v___x_3468_);
v___x_3470_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__13, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__13_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__13);
v___x_3471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3471_, 0, v___x_3469_);
lean_ctor_set(v___x_3471_, 1, v___x_3470_);
v___x_3472_ = l_Lean_MessageData_ofExpr(v_a_3448_);
v___x_3473_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3473_, 0, v___x_3471_);
lean_ctor_set(v___x_3473_, 1, v___x_3472_);
v___x_3474_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__15, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__15_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__15);
v___x_3475_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3475_, 0, v___x_3473_);
lean_ctor_set(v___x_3475_, 1, v___x_3474_);
lean_inc(v___x_3326_);
v___x_3476_ = l_Lean_MessageData_ofExpr(v___x_3326_);
v___x_3477_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3477_, 0, v___x_3475_);
lean_ctor_set(v___x_3477_, 1, v___x_3476_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_3315_, v___x_3477_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3478_ = _res.v0;
v___y_3479_ = _res.v1;
}
if (v___y_3479_ == 0)
{
lean_object* v___x_3480_; 
lean_inc(v___x_3326_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__2(v___y_3324_, v___x_3326_, v___x_3308_, v___x_3319_, v___f_3317_, v___y_3478_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3480_, 0, _res.v0);
}
v___y_3301_ = v___x_3480_;
goto v___jp_3300_;
}
else
{
uint8_t v_tag_3481_; 
lean_dec(v___y_3324_);
lean_dec(v___x_3319_);
lean_dec_ref(v___f_3317_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3481_ = 1;
struct lean_results_1 _res = {v___y_3478_, v_tag_3481_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3483_; 
lean_del_object(v___x_3450_);
lean_dec(v_a_3448_);
lean_dec(v___y_3324_);
lean_dec(v___x_3319_);
lean_dec_ref(v___f_3317_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3483_ = 1;
struct lean_results_1 _res = {v___y_3455_, v_tag_3483_};
return _res;
}
}
else
{
lean_object* v___y_3484_; uint8_t v___y_3485_; 
lean_del_object(v___x_3450_);
lean_dec(v_a_3448_);
lean_dec(v___y_3324_);
lean_dec_ref(v___f_3317_);
lean_inc(v___x_3326_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_3319_, v___x_3326_, v___y_3290_);
v___y_3484_ = _res.v0;
v___y_3485_ = _res.v1;
}
if (v___y_3485_ == 0)
{
lean_object* v___x_3486_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__1(v___x_3314_, v_snd_3310_, v___y_3484_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___x_3486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3486_, 0, _res.v0);
}
v___y_3301_ = v___x_3486_;
goto v___jp_3300_;
}
else
{
uint8_t v_tag_3487_; 
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3487_ = 1;
struct lean_results_1 _res = {v___y_3484_, v_tag_3487_};
return _res;
}
}
}
else
{
uint8_t v_tag_3488_; 
lean_del_object(v___x_3450_);
lean_dec(v_a_3448_);
lean_dec(v___y_3324_);
lean_dec(v___x_3319_);
lean_dec_ref(v___f_3317_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3488_ = 1;
struct lean_results_1 _res = {v___y_3452_, v_tag_3488_};
return _res;
}
}
}
else
{
lean_object* v_a_3490_; uint8_t v_tag_3491_; 
lean_dec(v___y_3324_);
lean_dec(v___x_3319_);
lean_dec_ref(v___f_3317_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_a_3490_ = lean_ctor_get(v___x_3447_, 0);
lean_inc(v_a_3490_);
lean_dec_ref_known(v___x_3447_, 1);
v_tag_3491_ = 1;
struct lean_results_1 _res = {v_a_3490_, v_tag_3491_};
return _res;
}
}
}
else
{
uint8_t v_tag_3492_; 
lean_dec_ref(v___f_3332_);
lean_dec(v___y_3324_);
lean_dec(v_userName_3322_);
lean_dec(v___x_3319_);
lean_dec_ref(v___f_3317_);
lean_del_object(v___x_3312_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3492_ = 1;
struct lean_results_1 _res = {v___y_3333_, v_tag_3492_};
return _res;
}
}
else
{
uint8_t v_tag_3493_; 
lean_dec(v_userName_3322_);
lean_dec(v___x_3319_);
lean_dec_ref(v___f_3317_);
lean_del_object(v___x_3312_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3493_ = 1;
struct lean_results_1 _res = {v___y_3324_, v_tag_3493_};
return _res;
}
}
else
{
uint8_t v_tag_3494_; 
lean_dec(v___x_3319_);
lean_dec_ref(v___f_3317_);
lean_del_object(v___x_3312_);
lean_dec(v_snd_3310_);
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_tag_3494_ = 1;
struct lean_results_1 _res = {v___y_3320_, v_tag_3494_};
return _res;
}
}
}
v___jp_3294_:
{
lean_object* v___x_3296_; lean_object* v___x_3297_; 
v___x_3296_ = lean_unsigned_to_nat(1u);
v___x_3297_ = lean_nat_add(v_a_3287_, v___x_3296_);
lean_dec(v_a_3287_);
v_a_3287_ = v___x_3297_;
v_b_3288_ = v_a_3295_;
goto _start;
}
v___jp_3300_:
{
if (lean_ptr_tag(v___y_3301_) == 0)
{
lean_object* v_a_3302_; 
v_a_3302_ = lean_ctor_get(v___y_3301_, 0);
lean_inc(v_a_3302_);
lean_dec_ref_known(v___y_3301_, 1);
if (lean_obj_tag(v_a_3302_) == 0)
{
lean_object* v_a_3303_; uint8_t v_tag_3304_; 
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_a_3303_ = lean_ctor_get(v_a_3302_, 0);
lean_inc(v_a_3303_);
lean_dec_ref_known(v_a_3302_, 1);
v_tag_3304_ = 0;
struct lean_results_1 _res = {v_a_3303_, v_tag_3304_};
return _res;
}
else
{
lean_object* v_a_3305_; 
v_a_3305_ = lean_ctor_get(v_a_3302_, 0);
lean_inc(v_a_3305_);
lean_dec_ref_known(v_a_3302_, 1);
v_a_3295_ = v_a_3305_;
goto v___jp_3294_;
}
}
else
{
lean_object* v_a_3306_; uint8_t v_tag_3307_; 
lean_dec(v_a_3287_);
lean_dec_ref(v_expectedType_3286_);
lean_dec(v_val_3285_);
v_a_3306_ = lean_ctor_get(v___y_3301_, 0);
lean_inc(v_a_3306_);
lean_dec_ref_known(v___y_3301_, 1);
v_tag_3307_ = 1;
struct lean_results_1 _res = {v_a_3306_, v_tag_3307_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3(void){
_start:
{
lean_object* v___x_3498_; lean_object* v___x_3499_; 
v___x_3498_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__2));
v___x_3499_ = l_Lean_stringToMessageData(v___x_3498_);
return v___x_3499_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5(void){
_start:
{
lean_object* v___x_3501_; lean_object* v___x_3502_; 
v___x_3501_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__4));
v___x_3502_ = l_Lean_stringToMessageData(v___x_3501_);
return v___x_3502_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7(void){
_start:
{
lean_object* v___x_3504_; lean_object* v___x_3505_; 
v___x_3504_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__6));
v___x_3505_ = l_Lean_stringToMessageData(v___x_3504_);
return v___x_3505_;
}
}
static lean_object* _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1(void){
_start:
{
lean_object* v___x_3507_; lean_object* v___x_3508_; 
v___x_3507_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__0));
v___x_3508_ = l_Lean_stringToMessageData(v___x_3507_);
return v___x_3508_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg___lam__4(lean_object* v___x_3509_, lean_object* v___x_3510_, uint8_t v_compile_3511_, uint8_t v_logCompileErrors_3512_, uint8_t v_isMeta_3513_, uint8_t v_exposeAux_3514_, lean_object* v___x_3515_, lean_object* v_a_3516_, uint8_t v_a_3517_, uint8_t v___x_3518_, lean_object* v_____r_3519_, uint8_t v_isEta_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_, lean_object* v___y_3524_){
_start:
{
uint8_t v___y_3527_; lean_object* v___y_3528_; lean_object* v___y_3529_; 
if (v_isEta_3520_ == 0)
{
goto v___jp_3537_;
}
else
{
lean_object* v___y_3544_; uint8_t v___y_3545_; 
lean_inc_ref(v___x_3515_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f(v___x_3515_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_);
v___y_3544_ = _res.v0;
v___y_3545_ = _res.v1;
}
if (v___y_3545_ == 0)
{
if (lean_obj_tag(v___y_3544_) == 1)
{
lean_object* v_val_3546_; lean_object* v___y_3547_; uint8_t v___y_3548_; 
v_val_3546_ = lean_ctor_get(v___y_3544_, 0);
lean_inc(v_val_3546_);
lean_dec_ref_known(v___y_3544_, 1);
lean_inc_ref(v_a_3516_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(v_compile_3511_, v_logCompileErrors_3512_, v_isMeta_3513_, v_exposeAux_3514_, v_val_3546_, v_a_3516_, v___x_3518_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_);
v___y_3547_ = _res.v0;
v___y_3548_ = _res.v1;
}
if (v___y_3548_ == 0)
{
if (lean_obj_tag(v___y_3547_) == 1)
{
lean_object* v_val_3549_; lean_object* v___x_3551_; uint8_t v_isShared_3552_; uint8_t v_isSharedCheck_3562_; 
lean_dec_ref(v_a_3516_);
lean_dec_ref(v___x_3515_);
v_val_3549_ = lean_ctor_get(v___y_3547_, 0);
v_isSharedCheck_3562_ = !lean_is_exclusive(v___y_3547_);
if (v_isSharedCheck_3562_ == 0)
{
v___x_3551_ = v___y_3547_;
v_isShared_3552_ = v_isSharedCheck_3562_;
goto v_resetjp_3550_;
}
else
{
lean_inc(v_val_3549_);
lean_dec(v___y_3547_);
v___x_3551_ = lean_box(0);
v_isShared_3552_ = v_isSharedCheck_3562_;
goto v_resetjp_3550_;
}
v_resetjp_3550_:
{
lean_object* v___y_3553_; uint8_t v___y_3554_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_3509_, v_val_3549_, v___y_3522_);
v___y_3553_ = _res.v0;
v___y_3554_ = _res.v1;
}
if (v___y_3554_ == 0)
{
lean_object* v___x_3555_; lean_object* v___x_3556_; lean_object* v___x_3558_; 
lean_dec(v___y_3553_);
v___x_3555_ = lean_box(v_a_3517_);
v___x_3556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3556_, 0, v___x_3510_);
lean_ctor_set(v___x_3556_, 1, v___x_3555_);
if (v_isShared_3552_ == 0)
{
lean_ctor_set(v___x_3551_, 0, v___x_3556_);
v___x_3558_ = v___x_3551_;
goto v_reusejp_3557_;
}
else
{
lean_object* v_reuseFailAlloc_3560_; 
v_reuseFailAlloc_3560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3560_, 0, v___x_3556_);
v___x_3558_ = v_reuseFailAlloc_3560_;
goto v_reusejp_3557_;
}
v_reusejp_3557_:
{
uint8_t v_tag_3559_; 
v_tag_3559_ = 0;
struct lean_results_1 _res = {v___x_3558_, v_tag_3559_};
return _res;
}
}
else
{
uint8_t v_tag_3561_; 
lean_del_object(v___x_3551_);
lean_dec(v___x_3510_);
v_tag_3561_ = 1;
struct lean_results_1 _res = {v___y_3553_, v_tag_3561_};
return _res;
}
}
}
else
{
lean_dec(v___y_3547_);
goto v___jp_3537_;
}
}
else
{
uint8_t v_tag_3563_; 
lean_dec_ref(v_a_3516_);
lean_dec_ref(v___x_3515_);
lean_dec(v___x_3510_);
lean_dec(v___x_3509_);
v_tag_3563_ = 1;
struct lean_results_1 _res = {v___y_3547_, v_tag_3563_};
return _res;
}
}
else
{
lean_dec(v___y_3544_);
goto v___jp_3537_;
}
}
else
{
uint8_t v_tag_3564_; 
lean_dec_ref(v_a_3516_);
lean_dec_ref(v___x_3515_);
lean_dec(v___x_3510_);
lean_dec(v___x_3509_);
v_tag_3564_ = 1;
struct lean_results_1 _res = {v___y_3544_, v_tag_3564_};
return _res;
}
}
v___jp_3526_:
{
lean_object* v___y_3530_; uint8_t v___y_3531_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_3509_, v___y_3529_, v___y_3528_);
v___y_3530_ = _res.v0;
v___y_3531_ = _res.v1;
}
if (v___y_3531_ == 0)
{
lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; uint8_t v_tag_3535_; 
lean_dec(v___y_3530_);
v___x_3532_ = lean_box(v___y_3527_);
v___x_3533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3533_, 0, v___x_3510_);
lean_ctor_set(v___x_3533_, 1, v___x_3532_);
v___x_3534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3534_, 0, v___x_3533_);
v_tag_3535_ = 0;
struct lean_results_1 _res = {v___x_3534_, v_tag_3535_};
return _res;
}
else
{
uint8_t v_tag_3536_; 
lean_dec(v___x_3510_);
v_tag_3536_ = 1;
struct lean_results_1 _res = {v___y_3530_, v_tag_3536_};
return _res;
}
}
v___jp_3537_:
{
lean_object* v___y_3538_; uint8_t v___y_3539_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(v_compile_3511_, v_logCompileErrors_3512_, v_isMeta_3513_, v_exposeAux_3514_, v___x_3515_, v_a_3516_, v_a_3517_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_);
v___y_3538_ = _res.v0;
v___y_3539_ = _res.v1;
}
if (v___y_3539_ == 0)
{
if (!lean_is_scalar(v___y_3538_))
{
lean_object* v_val_3542_; 
v_val_3542_ = lean_ctor_get(v___y_3538_, 0);
lean_inc(v_val_3542_);
lean_dec_ref_known(v___y_3538_, 1);
v___y_3527_ = v_isEta_3520_;
v___y_3528_ = v___y_3522_;
v___y_3529_ = v_val_3542_;
goto v___jp_3526_;
}
else
{
lean_object* v___x_3540_; lean_object* v___x_3541_; 
v___x_3540_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3);
v___x_3541_ = l_panic___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__11(v___x_3540_);
v___y_3527_ = v_isEta_3520_;
v___y_3528_ = v___y_3522_;
v___y_3529_ = v___x_3541_;
goto v___jp_3526_;
}
}
else
{
uint8_t v_tag_3543_; 
lean_dec(v___x_3510_);
lean_dec(v___x_3509_);
v_tag_3543_ = 1;
struct lean_results_1 _res = {v___y_3538_, v_tag_3543_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg(lean_object* v_upperBound_3565_, lean_object* v_fst_3566_, lean_object* v_args_3567_, uint8_t v_compile_3568_, uint8_t v_logCompileErrors_3569_, uint8_t v_isMeta_3570_, uint8_t v___x_3571_, uint8_t v_exposeAux_3572_, lean_object* v_val_3573_, lean_object* v_expectedType_3574_, lean_object* v_a_3575_, lean_object* v_b_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_){
_start:
{
lean_object* v_a_3583_; lean_object* v___y_3589_; uint8_t v___x_3596_; 
v___x_3596_ = lean_nat_dec_lt(v_a_3575_, v_upperBound_3565_);
if (v___x_3596_ == 0)
{
uint8_t v_tag_3597_; 
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3597_ = 0;
struct lean_results_1 _res = {v_b_3576_, v_tag_3597_};
return _res;
}
else
{
lean_object* v_snd_3598_; lean_object* v___x_3600_; uint8_t v_isShared_3601_; uint8_t v_isSharedCheck_3783_; 
v_snd_3598_ = lean_ctor_get(v_b_3576_, 1);
v_isSharedCheck_3783_ = !lean_is_exclusive(v_b_3576_);
if (v_isSharedCheck_3783_ == 0)
{
lean_object* v_unused_3784_; 
v_unused_3784_ = lean_ctor_get(v_b_3576_, 0);
lean_dec(v_unused_3784_);
v___x_3600_ = v_b_3576_;
v_isShared_3601_ = v_isSharedCheck_3783_;
goto v_resetjp_3599_;
}
else
{
lean_inc(v_snd_3598_);
lean_dec(v_b_3576_);
v___x_3600_ = lean_box(0);
v_isShared_3601_ = v_isSharedCheck_3783_;
goto v_resetjp_3599_;
}
v_resetjp_3599_:
{
lean_object* v___x_3602_; lean_object* v_cls_3603_; lean_object* v___f_3604_; lean_object* v___f_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___y_3608_; uint8_t v___y_3609_; 
v___x_3602_ = lean_box(0);
v_cls_3603_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_));
v___f_3604_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__0));
lean_inc(v_snd_3598_);
v___f_3605_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__1___boxed), 8, 2);
lean_closure_set(v___f_3605_, 0, v___x_3602_);
lean_closure_set(v___f_3605_, 1, v_snd_3598_);
v___x_3606_ = lean_array_fget_borrowed(v_fst_3566_, v_a_3575_);
v___x_3607_ = l_Lean_Expr_mvarId_x21(v___x_3606_);
lean_inc(v___x_3607_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v___x_3607_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3608_ = _res.v0;
v___y_3609_ = _res.v1;
}
if (v___y_3609_ == 0)
{
lean_object* v_userName_3610_; lean_object* v_type_3611_; lean_object* v___y_3612_; uint8_t v___y_3613_; 
v_userName_3610_ = lean_ctor_get(v___y_3608_, 0);
lean_inc(v_userName_3610_);
v_type_3611_ = lean_ctor_get(v___y_3608_, 2);
lean_inc_ref(v_type_3611_);
lean_dec(v___y_3608_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__8___redArg(v_type_3611_, v___y_3578_);
v___y_3612_ = _res.v0;
v___y_3613_ = _res.v1;
}
if (v___y_3613_ == 0)
{
lean_object* v___x_3614_; lean_object* v___x_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___f_3620_; lean_object* v___y_3621_; uint8_t v___y_3622_; 
v___x_3614_ = lean_array_fget_borrowed(v_args_3567_, v_a_3575_);
v___x_3615_ = lean_box(v_compile_3568_);
v___x_3616_ = lean_box(v_logCompileErrors_3569_);
v___x_3617_ = lean_box(v_isMeta_3570_);
v___x_3618_ = lean_box(v___x_3571_);
v___x_3619_ = lean_box(v_exposeAux_3572_);
lean_inc_n(v___y_3612_, 2);
lean_inc(v_snd_3598_);
lean_inc(v___x_3614_);
lean_inc(v___x_3607_);
v___f_3620_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___boxed), 16, 10);
lean_closure_set(v___f_3620_, 0, v___x_3607_);
lean_closure_set(v___f_3620_, 1, v___x_3614_);
lean_closure_set(v___f_3620_, 2, v___x_3602_);
lean_closure_set(v___f_3620_, 3, v_snd_3598_);
lean_closure_set(v___f_3620_, 4, v___y_3612_);
lean_closure_set(v___f_3620_, 5, v___x_3615_);
lean_closure_set(v___f_3620_, 6, v___x_3616_);
lean_closure_set(v___f_3620_, 7, v___x_3617_);
lean_closure_set(v___f_3620_, 8, v___x_3618_);
lean_closure_set(v___f_3620_, 9, v___x_3619_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_3612_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3621_ = _res.v0;
v___y_3622_ = _res.v1;
}
if (v___y_3622_ == 0)
{
uint8_t v___x_3623_; 
v___x_3623_ = lean_unbox(v___y_3621_);
if (v___x_3623_ == 0)
{
lean_object* v_a_3625_; lean_object* v_snd_3626_; lean_object* v_a_3631_; lean_object* v___y_3638_; lean_object* v___y_3653_; uint8_t v___y_3654_; 
lean_dec_ref(v___f_3605_);
lean_inc(v___y_3612_);
{
struct lean_results_1 _res = l_Lean_Meta_isClass_x3f(v___y_3612_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3653_ = _res.v0;
v___y_3654_ = _res.v1;
}
if (v___y_3654_ == 0)
{
if (!lean_is_scalar(v___y_3653_))
{
lean_object* v___x_3700_; lean_object* v___x_3701_; uint8_t v___x_3702_; 
lean_dec_ref_known(v___y_3653_, 1);
lean_dec_ref(v___f_3620_);
lean_dec(v_userName_3610_);
lean_del_object(v___x_3600_);
v___x_3700_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3579_);
v___x_3701_ = l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances;
v___x_3702_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_3700_, v___x_3701_);
lean_dec_ref(v___x_3700_);
if (v___x_3702_ == 0)
{
lean_object* v___x_3703_; uint8_t v___x_3704_; uint8_t v___x_3705_; lean_object* v___x_3706_; 
v___x_3703_ = lean_box(0);
v___x_3704_ = lean_unbox(v___y_3621_);
lean_dec(v___y_3621_);
v___x_3705_ = lean_unbox(v_snd_3598_);
lean_dec(v_snd_3598_);
lean_inc(v___x_3614_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg___lam__4(v___x_3607_, v___x_3602_, v_compile_3568_, v_logCompileErrors_3569_, v_isMeta_3570_, v_exposeAux_3572_, v___x_3614_, v___y_3612_, v___x_3704_, v___x_3571_, v___x_3703_, v___x_3705_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3706_, 0, _res.v0);
}
v___y_3589_ = v___x_3706_;
goto v___jp_3588_;
}
else
{
lean_object* v___y_3707_; uint8_t v___y_3708_; 
lean_inc(v___y_3612_);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___y_3612_, v___x_3602_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3707_ = _res.v0;
v___y_3708_ = _res.v1;
}
if (v___y_3708_ == 0)
{
if (lean_obj_tag(v___y_3707_) == 1)
{
lean_object* v_a_3709_; uint8_t v___x_3710_; lean_object* v___x_3711_; lean_object* v___f_3712_; uint8_t v___y_3714_; 
v_a_3709_ = lean_ctor_get(v___y_3707_, 0);
lean_inc_n(v_a_3709_, 2);
lean_dec_ref_known(v___y_3707_, 1);
v___x_3710_ = 1;
v___x_3711_ = lean_box(v___x_3710_);
lean_inc(v___x_3614_);
v___f_3712_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__6___boxed), 8, 3);
lean_closure_set(v___f_3712_, 0, v___x_3711_);
lean_closure_set(v___f_3712_, 1, v_a_3709_);
lean_closure_set(v___f_3712_, 2, v___x_3614_);
if (v_exposeAux_3572_ == 0)
{
v___y_3714_ = v___x_3702_;
goto v___jp_3713_;
}
else
{
uint8_t v___x_3732_; 
v___x_3732_ = lean_unbox(v___y_3621_);
v___y_3714_ = v___x_3732_;
goto v___jp_3713_;
}
v___jp_3713_:
{
lean_object* v___y_3715_; uint8_t v___y_3716_; 
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(v___f_3712_, v___y_3714_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3715_ = _res.v0;
v___y_3716_ = _res.v1;
}
if (v___y_3716_ == 0)
{
uint8_t v___x_3717_; 
v___x_3717_ = lean_unbox(v___y_3715_);
lean_dec(v___y_3715_);
if (v___x_3717_ == 0)
{
lean_object* v___x_3718_; 
lean_dec(v_a_3709_);
v___x_3718_ = lean_box(0);
v_a_3625_ = v___x_3718_;
v_snd_3626_ = v_snd_3598_;
goto v___jp_3624_;
}
else
{
lean_object* v___y_3719_; uint8_t v___y_3720_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_3603_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3719_ = _res.v0;
v___y_3720_ = _res.v1;
}
if (v___y_3720_ == 0)
{
uint8_t v___x_3721_; 
v___x_3721_ = lean_unbox(v___y_3719_);
lean_dec(v___y_3719_);
if (v___x_3721_ == 0)
{
lean_object* v___x_3722_; uint8_t v___x_3723_; lean_object* v___x_3724_; 
v___x_3722_ = lean_box(0);
v___x_3723_ = lean_unbox(v___y_3621_);
lean_inc(v___x_3607_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__8(v___x_3607_, v_a_3709_, v___x_3723_, v___x_3722_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3724_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3724_, 0, _res.v0);
}
v___y_3638_ = v___x_3724_;
goto v___jp_3637_;
}
else
{
lean_object* v___x_3725_; lean_object* v___x_3726_; lean_object* v___x_3727_; lean_object* v___y_3728_; uint8_t v___y_3729_; 
v___x_3725_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__7, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__7_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__7);
lean_inc(v_a_3709_);
v___x_3726_ = l_Lean_MessageData_ofExpr(v_a_3709_);
v___x_3727_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3727_, 0, v___x_3725_);
lean_ctor_set(v___x_3727_, 1, v___x_3726_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_3603_, v___x_3727_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3728_ = _res.v0;
v___y_3729_ = _res.v1;
}
if (v___y_3729_ == 0)
{
uint8_t v___x_3730_; lean_object* v___x_3731_; 
v___x_3730_ = lean_unbox(v___y_3621_);
lean_inc(v___x_3607_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__8(v___x_3607_, v_a_3709_, v___x_3730_, v___y_3728_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3731_, 0, _res.v0);
}
v___y_3638_ = v___x_3731_;
goto v___jp_3637_;
}
else
{
lean_dec(v_a_3709_);
v_a_3631_ = v___y_3728_;
goto v___jp_3630_;
}
}
}
else
{
lean_dec(v_a_3709_);
v_a_3631_ = v___y_3719_;
goto v___jp_3630_;
}
}
}
else
{
lean_dec(v_a_3709_);
v_a_3631_ = v___y_3715_;
goto v___jp_3630_;
}
}
}
else
{
lean_object* v___x_3733_; 
lean_dec(v___y_3707_);
v___x_3733_ = lean_box(0);
v_a_3625_ = v___x_3733_;
v_snd_3626_ = v_snd_3598_;
goto v___jp_3624_;
}
}
else
{
v_a_3631_ = v___y_3707_;
goto v___jp_3630_;
}
}
}
else
{
uint8_t v___x_3655_; 
lean_dec(v___y_3621_);
v___x_3655_ = lean_unbox(v_snd_3598_);
if (v___x_3655_ == 0)
{
lean_object* v___x_3656_; lean_object* v___x_3657_; uint8_t v___x_3658_; 
lean_del_object(v___x_3600_);
v___x_3656_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3579_);
v___x_3657_ = l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances;
v___x_3658_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_3656_, v___x_3657_);
lean_dec_ref(v___x_3656_);
if (v___x_3658_ == 0)
{
lean_object* v___x_3659_; lean_object* v___x_3660_; 
lean_dec_ref(v___f_3620_);
lean_dec(v_userName_3610_);
v___x_3659_ = lean_box(0);
lean_inc(v___x_3614_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0(v___x_3607_, v___x_3614_, v___x_3602_, v_snd_3598_, v___y_3612_, v_compile_3568_, v_logCompileErrors_3569_, v_isMeta_3570_, v___x_3571_, v_exposeAux_3572_, v___x_3659_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3660_, 0, _res.v0);
}
v___y_3589_ = v___x_3660_;
goto v___jp_3588_;
}
else
{
lean_object* v___y_3661_; uint8_t v___y_3662_; 
lean_inc(v_userName_3610_);
lean_inc(v_val_3573_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin(v_val_3573_, v_userName_3610_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3661_ = _res.v0;
v___y_3662_ = _res.v1;
}
if (v___y_3662_ == 0)
{
lean_object* v_fst_3663_; lean_object* v_snd_3664_; lean_object* v___x_3666_; uint8_t v_isShared_3667_; uint8_t v_isSharedCheck_3693_; 
v_fst_3663_ = lean_ctor_get(v___y_3661_, 0);
v_snd_3664_ = lean_ctor_get(v___y_3661_, 1);
v_isSharedCheck_3693_ = !lean_is_exclusive(v___y_3661_);
if (v_isSharedCheck_3693_ == 0)
{
v___x_3666_ = v___y_3661_;
v_isShared_3667_ = v_isSharedCheck_3693_;
goto v_resetjp_3665_;
}
else
{
lean_inc(v_snd_3664_);
lean_inc(v_fst_3663_);
lean_dec(v___y_3661_);
v___x_3666_ = lean_box(0);
v_isShared_3667_ = v_isSharedCheck_3693_;
goto v_resetjp_3665_;
}
v_resetjp_3665_:
{
uint8_t v___x_3668_; 
v___x_3668_ = lean_name_eq(v_fst_3663_, v_val_3573_);
if (v___x_3668_ == 0)
{
lean_object* v___f_3669_; lean_object* v___y_3670_; uint8_t v___y_3671_; 
lean_dec(v___y_3612_);
lean_inc(v_fst_3663_);
v___f_3669_ = lean_alloc_closure((void*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__4___boxed), 8, 2);
lean_closure_set(v___f_3669_, 0, v_cls_3603_);
lean_closure_set(v___f_3669_, 1, v_fst_3663_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_3603_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3670_ = _res.v0;
v___y_3671_ = _res.v1;
}
if (v___y_3671_ == 0)
{
uint8_t v___x_3672_; 
v___x_3672_ = lean_unbox(v___y_3670_);
lean_dec(v___y_3670_);
if (v___x_3672_ == 0)
{
lean_object* v___x_3673_; lean_object* v___x_3674_; 
lean_del_object(v___x_3666_);
lean_dec(v_userName_3610_);
v___x_3673_ = lean_box(0);
lean_inc(v___x_3614_);
lean_inc_ref(v_expectedType_3574_);
lean_inc(v_val_3573_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7(v___f_3604_, v___f_3620_, v_fst_3663_, v_cls_3603_, v___x_3602_, v_snd_3598_, v_val_3573_, v_expectedType_3574_, v_snd_3664_, v___x_3607_, v___x_3614_, v___f_3669_, v_exposeAux_3572_, v___x_3658_, v___x_3673_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3674_, 0, _res.v0);
}
v___y_3589_ = v___x_3674_;
goto v___jp_3588_;
}
else
{
lean_object* v___x_3675_; lean_object* v___x_3676_; lean_object* v___x_3678_; 
v___x_3675_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__2, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__2_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__2);
v___x_3676_ = l_Lean_MessageData_ofName(v_userName_3610_);
if (v_isShared_3667_ == 0)
{
lean_ctor_set_tag(v___x_3666_, 8);
lean_ctor_set(v___x_3666_, 1, v___x_3676_);
lean_ctor_set(v___x_3666_, 0, v___x_3675_);
v___x_3678_ = v___x_3666_;
goto v_reusejp_3677_;
}
else
{
lean_object* v_reuseFailAlloc_3689_; 
v_reuseFailAlloc_3689_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3689_, 0, v___x_3675_);
lean_ctor_set(v_reuseFailAlloc_3689_, 1, v___x_3676_);
v___x_3678_ = v_reuseFailAlloc_3689_;
goto v_reusejp_3677_;
}
v_reusejp_3677_:
{
lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___x_3684_; lean_object* v___y_3685_; uint8_t v___y_3686_; 
v___x_3679_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__4, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__4_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__4);
v___x_3680_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3680_, 0, v___x_3678_);
lean_ctor_set(v___x_3680_, 1, v___x_3679_);
lean_inc(v_fst_3663_);
v___x_3681_ = l_Lean_MessageData_ofName(v_fst_3663_);
v___x_3682_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3682_, 0, v___x_3680_);
lean_ctor_set(v___x_3682_, 1, v___x_3681_);
v___x_3683_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_3684_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3684_, 0, v___x_3682_);
lean_ctor_set(v___x_3684_, 1, v___x_3683_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_3603_, v___x_3684_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3685_ = _res.v0;
v___y_3686_ = _res.v1;
}
if (v___y_3686_ == 0)
{
lean_object* v___x_3687_; 
lean_inc(v___x_3614_);
lean_inc_ref(v_expectedType_3574_);
lean_inc(v_val_3573_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7(v___f_3604_, v___f_3620_, v_fst_3663_, v_cls_3603_, v___x_3602_, v_snd_3598_, v_val_3573_, v_expectedType_3574_, v_snd_3664_, v___x_3607_, v___x_3614_, v___f_3669_, v_exposeAux_3572_, v___x_3658_, v___y_3685_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3687_, 0, _res.v0);
}
v___y_3589_ = v___x_3687_;
goto v___jp_3588_;
}
else
{
uint8_t v_tag_3688_; 
lean_dec_ref(v___f_3669_);
lean_dec(v_snd_3664_);
lean_dec(v_fst_3663_);
lean_dec_ref(v___f_3620_);
lean_dec(v___x_3607_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3688_ = 1;
struct lean_results_1 _res = {v___y_3685_, v_tag_3688_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3690_; 
lean_dec_ref(v___f_3669_);
lean_del_object(v___x_3666_);
lean_dec(v_snd_3664_);
lean_dec(v_fst_3663_);
lean_dec_ref(v___f_3620_);
lean_dec(v_userName_3610_);
lean_dec(v___x_3607_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3690_ = 1;
struct lean_results_1 _res = {v___y_3670_, v_tag_3690_};
return _res;
}
}
else
{
lean_object* v___x_3691_; lean_object* v___x_3692_; 
lean_del_object(v___x_3666_);
lean_dec(v_snd_3664_);
lean_dec(v_fst_3663_);
lean_dec_ref(v___f_3620_);
lean_dec(v_userName_3610_);
v___x_3691_ = lean_box(0);
lean_inc(v___x_3614_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0(v___x_3607_, v___x_3614_, v___x_3602_, v_snd_3598_, v___y_3612_, v_compile_3568_, v_logCompileErrors_3569_, v_isMeta_3570_, v___x_3571_, v_exposeAux_3572_, v___x_3691_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3692_, 0, _res.v0);
}
v___y_3589_ = v___x_3692_;
goto v___jp_3588_;
}
}
}
else
{
uint8_t v_tag_3694_; 
lean_dec_ref(v___f_3620_);
lean_dec(v___y_3612_);
lean_dec(v_userName_3610_);
lean_dec(v___x_3607_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3694_ = 1;
struct lean_results_1 _res = {v___y_3661_, v_tag_3694_};
return _res;
}
}
}
else
{
lean_object* v___x_3695_; lean_object* v___x_3697_; 
lean_dec_ref(v___f_3620_);
lean_dec(v___y_3612_);
lean_dec(v_userName_3610_);
lean_dec(v___x_3607_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v___x_3695_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__5));
if (v_isShared_3601_ == 0)
{
lean_ctor_set(v___x_3600_, 0, v___x_3695_);
v___x_3697_ = v___x_3600_;
goto v_reusejp_3696_;
}
else
{
lean_object* v_reuseFailAlloc_3699_; 
v_reuseFailAlloc_3699_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3699_, 0, v___x_3695_);
lean_ctor_set(v_reuseFailAlloc_3699_, 1, v_snd_3598_);
v___x_3697_ = v_reuseFailAlloc_3699_;
goto v_reusejp_3696_;
}
v_reusejp_3696_:
{
uint8_t v_tag_3698_; 
v_tag_3698_ = 0;
struct lean_results_1 _res = {v___x_3697_, v_tag_3698_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3734_; 
lean_dec(v___y_3621_);
lean_dec_ref(v___f_3620_);
lean_dec(v___y_3612_);
lean_dec(v_userName_3610_);
lean_dec(v___x_3607_);
lean_del_object(v___x_3600_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3734_ = 1;
struct lean_results_1 _res = {v___y_3653_, v_tag_3734_};
return _res;
}
v___jp_3624_:
{
uint8_t v___x_3627_; uint8_t v___x_3628_; lean_object* v___x_3629_; 
v___x_3627_ = lean_unbox(v___y_3621_);
lean_dec(v___y_3621_);
v___x_3628_ = lean_unbox(v_snd_3626_);
lean_dec(v_snd_3626_);
lean_inc(v___x_3614_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg___lam__4(v___x_3607_, v___x_3602_, v_compile_3568_, v_logCompileErrors_3569_, v_isMeta_3570_, v_exposeAux_3572_, v___x_3614_, v___y_3612_, v___x_3627_, v___x_3571_, v_a_3625_, v___x_3628_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3629_, 0, _res.v0);
}
v___y_3589_ = v___x_3629_;
goto v___jp_3588_;
}
v___jp_3630_:
{
uint8_t v___x_3632_; 
v___x_3632_ = l_Lean_Exception_isInterrupt(v_a_3631_);
if (v___x_3632_ == 0)
{
uint8_t v___x_3633_; 
lean_inc_ref(v_a_3631_);
v___x_3633_ = l_Lean_Exception_isRuntime(v_a_3631_);
if (v___x_3633_ == 0)
{
lean_object* v___x_3634_; 
lean_dec_ref(v_a_3631_);
v___x_3634_ = lean_box(0);
v_a_3625_ = v___x_3634_;
v_snd_3626_ = v_snd_3598_;
goto v___jp_3624_;
}
else
{
uint8_t v_tag_3635_; 
lean_dec(v___y_3621_);
lean_dec(v___y_3612_);
lean_dec(v___x_3607_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3635_ = 1;
struct lean_results_1 _res = {v_a_3631_, v_tag_3635_};
return _res;
}
}
else
{
uint8_t v_tag_3636_; 
lean_dec(v___y_3621_);
lean_dec(v___y_3612_);
lean_dec(v___x_3607_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3636_ = 1;
struct lean_results_1 _res = {v_a_3631_, v_tag_3636_};
return _res;
}
}
v___jp_3637_:
{
if (lean_ptr_tag(v___y_3638_) == 0)
{
lean_object* v_a_3639_; lean_object* v_fst_3640_; 
lean_dec(v_snd_3598_);
v_a_3639_ = lean_ctor_get(v___y_3638_, 0);
lean_inc(v_a_3639_);
lean_dec_ref_known(v___y_3638_, 1);
v_fst_3640_ = lean_ctor_get(v_a_3639_, 0);
if (!lean_is_scalar(v_fst_3640_))
{
lean_object* v_snd_3650_; lean_object* v_a_3651_; 
lean_inc_ref(v_fst_3640_);
v_snd_3650_ = lean_ctor_get(v_a_3639_, 1);
lean_inc(v_snd_3650_);
lean_dec(v_a_3639_);
v_a_3651_ = lean_ctor_get(v_fst_3640_, 0);
lean_inc(v_a_3651_);
lean_dec_ref_known(v_fst_3640_, 1);
v_a_3625_ = v_a_3651_;
v_snd_3626_ = v_snd_3650_;
goto v___jp_3624_;
}
else
{
lean_object* v_snd_3641_; lean_object* v___x_3643_; uint8_t v_isShared_3644_; uint8_t v_isSharedCheck_3648_; 
lean_dec(v___y_3621_);
lean_dec(v___y_3612_);
lean_dec(v___x_3607_);
v_snd_3641_ = lean_ctor_get(v_a_3639_, 1);
v_isSharedCheck_3648_ = !lean_is_exclusive(v_a_3639_);
if (v_isSharedCheck_3648_ == 0)
{
lean_object* v_unused_3649_; 
v_unused_3649_ = lean_ctor_get(v_a_3639_, 0);
lean_dec(v_unused_3649_);
v___x_3643_ = v_a_3639_;
v_isShared_3644_ = v_isSharedCheck_3648_;
goto v_resetjp_3642_;
}
else
{
lean_inc(v_snd_3641_);
lean_dec(v_a_3639_);
v___x_3643_ = lean_box(0);
v_isShared_3644_ = v_isSharedCheck_3648_;
goto v_resetjp_3642_;
}
v_resetjp_3642_:
{
lean_object* v___x_3646_; 
if (v_isShared_3644_ == 0)
{
lean_ctor_set(v___x_3643_, 0, v___x_3602_);
v___x_3646_ = v___x_3643_;
goto v_reusejp_3645_;
}
else
{
lean_object* v_reuseFailAlloc_3647_; 
v_reuseFailAlloc_3647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3647_, 0, v___x_3602_);
lean_ctor_set(v_reuseFailAlloc_3647_, 1, v_snd_3641_);
v___x_3646_ = v_reuseFailAlloc_3647_;
goto v_reusejp_3645_;
}
v_reusejp_3645_:
{
v_a_3583_ = v___x_3646_;
goto v___jp_3582_;
}
}
}
}
else
{
lean_object* v_a_3652_; 
v_a_3652_ = lean_ctor_get(v___y_3638_, 0);
lean_inc(v_a_3652_);
lean_dec_ref_known(v___y_3638_, 1);
v_a_3631_ = v_a_3652_;
goto v___jp_3630_;
}
}
}
else
{
lean_object* v___x_3735_; 
lean_dec(v___y_3621_);
lean_dec_ref(v___f_3620_);
lean_dec(v_userName_3610_);
lean_del_object(v___x_3600_);
lean_inc(v___x_3614_);
v___x_3735_ = lean_infer_type(v___x_3614_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
if (lean_ptr_tag(v___x_3735_) == 0)
{
lean_object* v_a_3736_; lean_object* v___x_3738_; uint8_t v_isShared_3739_; uint8_t v_isSharedCheck_3777_; 
v_a_3736_ = lean_ctor_get(v___x_3735_, 0);
v_isSharedCheck_3777_ = !lean_is_exclusive(v___x_3735_);
if (v_isSharedCheck_3777_ == 0)
{
v___x_3738_ = v___x_3735_;
v_isShared_3739_ = v_isSharedCheck_3777_;
goto v_resetjp_3737_;
}
else
{
lean_inc(v_a_3736_);
lean_dec(v___x_3735_);
v___x_3738_ = lean_box(0);
v_isShared_3739_ = v_isSharedCheck_3777_;
goto v_resetjp_3737_;
}
v_resetjp_3737_:
{
lean_object* v___y_3740_; uint8_t v___y_3741_; 
lean_inc(v_a_3736_);
lean_inc(v___y_3612_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___y_3612_, v_a_3736_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3740_ = _res.v0;
v___y_3741_ = _res.v1;
}
if (v___y_3741_ == 0)
{
uint8_t v___x_3742_; 
v___x_3742_ = lean_unbox(v___y_3740_);
lean_dec(v___y_3740_);
if (v___x_3742_ == 0)
{
lean_object* v___y_3743_; uint8_t v___y_3744_; 
lean_dec(v_snd_3598_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_3603_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3743_ = _res.v0;
v___y_3744_ = _res.v1;
}
if (v___y_3744_ == 0)
{
uint8_t v___x_3745_; 
v___x_3745_ = lean_unbox(v___y_3743_);
lean_dec(v___y_3743_);
if (v___x_3745_ == 0)
{
lean_object* v___x_3746_; lean_object* v___x_3747_; 
lean_del_object(v___x_3738_);
lean_dec(v_a_3736_);
v___x_3746_ = lean_box(0);
lean_inc(v___x_3614_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__2(v___y_3612_, v___x_3614_, v___x_3571_, v___x_3607_, v___f_3605_, v___x_3746_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3747_, 0, _res.v0);
}
v___y_3589_ = v___x_3747_;
goto v___jp_3588_;
}
else
{
lean_object* v___x_3748_; lean_object* v___x_3749_; lean_object* v___x_3751_; 
v___x_3748_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__9, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__9_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__9);
v___x_3749_ = l_Nat_reprFast(v_a_3575_);
if (v_isShared_3739_ == 0)
{
lean_ctor_set_tag(v___x_3738_, 3);
lean_ctor_set(v___x_3738_, 0, v___x_3749_);
v___x_3751_ = v___x_3738_;
goto v_reusejp_3750_;
}
else
{
lean_object* v_reuseFailAlloc_3770_; 
v_reuseFailAlloc_3770_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3770_, 0, v___x_3749_);
v___x_3751_ = v_reuseFailAlloc_3770_;
goto v_reusejp_3750_;
}
v_reusejp_3750_:
{
lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___y_3766_; uint8_t v___y_3767_; 
v___x_3752_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3752_, 0, v___x_3751_);
v___x_3753_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3753_, 0, v___x_3748_);
lean_ctor_set(v___x_3753_, 1, v___x_3752_);
v___x_3754_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__11, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__11_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__11);
v___x_3755_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3755_, 0, v___x_3753_);
lean_ctor_set(v___x_3755_, 1, v___x_3754_);
lean_inc(v___y_3612_);
v___x_3756_ = l_Lean_MessageData_ofExpr(v___y_3612_);
v___x_3757_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3757_, 0, v___x_3755_);
lean_ctor_set(v___x_3757_, 1, v___x_3756_);
v___x_3758_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__13, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__13_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__13);
v___x_3759_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3759_, 0, v___x_3757_);
lean_ctor_set(v___x_3759_, 1, v___x_3758_);
v___x_3760_ = l_Lean_MessageData_ofExpr(v_a_3736_);
v___x_3761_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3761_, 0, v___x_3759_);
lean_ctor_set(v___x_3761_, 1, v___x_3760_);
v___x_3762_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__15, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__15_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__15);
v___x_3763_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3763_, 0, v___x_3761_);
lean_ctor_set(v___x_3763_, 1, v___x_3762_);
lean_inc(v___x_3614_);
v___x_3764_ = l_Lean_MessageData_ofExpr(v___x_3614_);
v___x_3765_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3765_, 0, v___x_3763_);
lean_ctor_set(v___x_3765_, 1, v___x_3764_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_3603_, v___x_3765_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___y_3766_ = _res.v0;
v___y_3767_ = _res.v1;
}
if (v___y_3767_ == 0)
{
lean_object* v___x_3768_; 
lean_inc(v___x_3614_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__2(v___y_3612_, v___x_3614_, v___x_3571_, v___x_3607_, v___f_3605_, v___y_3766_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3768_, 0, _res.v0);
}
v___y_3589_ = v___x_3768_;
goto v___jp_3588_;
}
else
{
uint8_t v_tag_3769_; 
lean_dec(v___y_3612_);
lean_dec(v___x_3607_);
lean_dec_ref(v___f_3605_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3769_ = 1;
struct lean_results_1 _res = {v___y_3766_, v_tag_3769_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3771_; 
lean_del_object(v___x_3738_);
lean_dec(v_a_3736_);
lean_dec(v___y_3612_);
lean_dec(v___x_3607_);
lean_dec_ref(v___f_3605_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3771_ = 1;
struct lean_results_1 _res = {v___y_3743_, v_tag_3771_};
return _res;
}
}
else
{
lean_object* v___y_3772_; uint8_t v___y_3773_; 
lean_del_object(v___x_3738_);
lean_dec(v_a_3736_);
lean_dec(v___y_3612_);
lean_dec_ref(v___f_3605_);
lean_inc(v___x_3614_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_3607_, v___x_3614_, v___y_3578_);
v___y_3772_ = _res.v0;
v___y_3773_ = _res.v1;
}
if (v___y_3773_ == 0)
{
lean_object* v___x_3774_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__1(v___x_3602_, v_snd_3598_, v___y_3772_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v___x_3774_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3774_, 0, _res.v0);
}
v___y_3589_ = v___x_3774_;
goto v___jp_3588_;
}
else
{
uint8_t v_tag_3775_; 
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3775_ = 1;
struct lean_results_1 _res = {v___y_3772_, v_tag_3775_};
return _res;
}
}
}
else
{
uint8_t v_tag_3776_; 
lean_del_object(v___x_3738_);
lean_dec(v_a_3736_);
lean_dec(v___y_3612_);
lean_dec(v___x_3607_);
lean_dec_ref(v___f_3605_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3776_ = 1;
struct lean_results_1 _res = {v___y_3740_, v_tag_3776_};
return _res;
}
}
}
else
{
lean_object* v_a_3778_; uint8_t v_tag_3779_; 
lean_dec(v___y_3612_);
lean_dec(v___x_3607_);
lean_dec_ref(v___f_3605_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_a_3778_ = lean_ctor_get(v___x_3735_, 0);
lean_inc(v_a_3778_);
lean_dec_ref_known(v___x_3735_, 1);
v_tag_3779_ = 1;
struct lean_results_1 _res = {v_a_3778_, v_tag_3779_};
return _res;
}
}
}
else
{
uint8_t v_tag_3780_; 
lean_dec_ref(v___f_3620_);
lean_dec(v___y_3612_);
lean_dec(v_userName_3610_);
lean_dec(v___x_3607_);
lean_dec_ref(v___f_3605_);
lean_del_object(v___x_3600_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3780_ = 1;
struct lean_results_1 _res = {v___y_3621_, v_tag_3780_};
return _res;
}
}
else
{
uint8_t v_tag_3781_; 
lean_dec(v_userName_3610_);
lean_dec(v___x_3607_);
lean_dec_ref(v___f_3605_);
lean_del_object(v___x_3600_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3781_ = 1;
struct lean_results_1 _res = {v___y_3612_, v_tag_3781_};
return _res;
}
}
else
{
uint8_t v_tag_3782_; 
lean_dec(v___x_3607_);
lean_dec_ref(v___f_3605_);
lean_del_object(v___x_3600_);
lean_dec(v_snd_3598_);
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_tag_3782_ = 1;
struct lean_results_1 _res = {v___y_3608_, v_tag_3782_};
return _res;
}
}
}
v___jp_3582_:
{
lean_object* v___x_3584_; lean_object* v___x_3585_; 
v___x_3584_ = lean_unsigned_to_nat(1u);
v___x_3585_ = lean_nat_add(v_a_3575_, v___x_3584_);
lean_dec(v_a_3575_);
v_a_3575_ = v___x_3585_;
v_b_3576_ = v_a_3583_;
goto _start;
}
v___jp_3588_:
{
if (lean_ptr_tag(v___y_3589_) == 0)
{
lean_object* v_a_3590_; 
v_a_3590_ = lean_ctor_get(v___y_3589_, 0);
lean_inc(v_a_3590_);
lean_dec_ref_known(v___y_3589_, 1);
if (lean_obj_tag(v_a_3590_) == 0)
{
lean_object* v_a_3591_; uint8_t v_tag_3592_; 
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_a_3591_ = lean_ctor_get(v_a_3590_, 0);
lean_inc(v_a_3591_);
lean_dec_ref_known(v_a_3590_, 1);
v_tag_3592_ = 0;
struct lean_results_1 _res = {v_a_3591_, v_tag_3592_};
return _res;
}
else
{
lean_object* v_a_3593_; 
v_a_3593_ = lean_ctor_get(v_a_3590_, 0);
lean_inc(v_a_3593_);
lean_dec_ref_known(v_a_3590_, 1);
v_a_3583_ = v_a_3593_;
goto v___jp_3582_;
}
}
else
{
lean_object* v_a_3594_; uint8_t v_tag_3595_; 
lean_dec(v_a_3575_);
lean_dec_ref(v_expectedType_3574_);
lean_dec(v_val_3573_);
v_a_3594_ = lean_ctor_get(v___y_3589_, 0);
lean_inc(v_a_3594_);
lean_dec_ref_known(v___y_3589_, 1);
v_tag_3595_ = 1;
struct lean_results_1 _res = {v_a_3594_, v_tag_3595_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__4(uint8_t v_compile_3785_, uint8_t v_logCompileErrors_3786_, uint8_t v_isMeta_3787_, lean_object* v_expectedType_3788_, lean_object* v_inst_3789_, uint8_t v_hasTrace_3790_, uint8_t v_exposeAux_3791_, lean_object* v___f_3792_, lean_object* v_cls_3793_, uint8_t v_isEta_3794_, lean_object* v_val_3795_, lean_object* v_____r_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_){
_start:
{
lean_object* v___y_3803_; lean_object* v___y_3804_; lean_object* v___y_3805_; lean_object* v___y_3806_; lean_object* v___y_3813_; lean_object* v___y_3814_; lean_object* v___y_3815_; lean_object* v___y_3816_; lean_object* v___y_3824_; lean_object* v___y_3825_; lean_object* v___y_3826_; lean_object* v___y_3827_; lean_object* v___y_3828_; uint8_t v___y_3829_; lean_object* v___y_3870_; lean_object* v___y_3871_; lean_object* v___y_3872_; lean_object* v___y_3873_; lean_object* v___y_3874_; lean_object* v___y_3875_; lean_object* v___y_3883_; lean_object* v___y_3884_; lean_object* v___y_3885_; lean_object* v___y_3886_; lean_object* v___y_3887_; lean_object* v___y_3888_; lean_object* v___y_3889_; uint8_t v___y_3890_; lean_object* v___y_3914_; uint8_t v___y_3915_; lean_object* v___y_3916_; lean_object* v___y_3917_; lean_object* v___y_3918_; lean_object* v___y_3919_; lean_object* v___y_3934_; lean_object* v___y_3935_; lean_object* v___y_3936_; lean_object* v___y_3937_; lean_object* v___y_3966_; lean_object* v___y_3967_; lean_object* v___y_3968_; lean_object* v___y_3969_; lean_object* v_numParams_3982_; lean_object* v___y_3983_; lean_object* v___y_3984_; lean_object* v___y_3985_; lean_object* v___y_3986_; lean_object* v___y_3987_; lean_object* v___y_3988_; lean_object* v___y_3989_; lean_object* v___y_3990_; lean_object* v_f_4009_; lean_object* v_args_4010_; lean_object* v___y_4011_; lean_object* v___y_4012_; lean_object* v___y_4013_; lean_object* v___y_4014_; lean_object* v___y_4095_; uint8_t v___y_4096_; 
lean_inc_ref(v_expectedType_3788_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_expectedType_3788_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_);
v___y_4095_ = _res.v0;
v___y_4096_ = _res.v1;
}
if (v___y_4096_ == 0)
{
uint8_t v___x_4097_; 
v___x_4097_ = lean_unbox(v___y_4095_);
lean_dec(v___y_4095_);
if (v___x_4097_ == 0)
{
lean_object* v___x_4098_; 
v___x_4098_ = l_Lean_Expr_getAppFn(v_inst_3789_);
if (lean_ptr_tag(v___x_4098_) == 4)
{
lean_object* v_declName_4099_; lean_object* v___y_4100_; uint8_t v___y_4101_; 
v_declName_4099_ = lean_ctor_get(v___x_4098_, 0);
lean_inc(v_declName_4099_);
lean_dec_ref_known(v___x_4098_, 2);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14(v_declName_4099_, v_isMeta_3787_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_);
v___y_4100_ = _res.v0;
v___y_4101_ = _res.v1;
}
if (v___y_4101_ == 0)
{
lean_dec(v___y_4100_);
goto v___jp_4085_;
}
else
{
uint8_t v_tag_4102_; 
lean_dec(v_val_3795_);
lean_dec(v_cls_3793_);
lean_dec_ref(v___f_3792_);
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
v_tag_4102_ = 1;
struct lean_results_1 _res = {v___y_4100_, v_tag_4102_};
return _res;
}
}
else
{
lean_dec_ref(v___x_4098_);
goto v___jp_4085_;
}
}
else
{
lean_object* v___x_4103_; lean_object* v___x_4104_; uint8_t v___x_4105_; 
lean_dec(v_val_3795_);
lean_dec(v_cls_3793_);
lean_dec_ref(v___f_3792_);
v___x_4103_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3799_);
v___x_4104_ = l_Lean_Meta_backward_inferInstanceAs_wrap_instances;
v___x_4105_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_4103_, v___x_4104_);
lean_dec_ref(v___x_4103_);
if (v___x_4105_ == 0)
{
lean_object* v___x_4106_; uint8_t v_tag_4107_; 
lean_dec_ref(v_expectedType_3788_);
v___x_4106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4106_, 0, v_inst_3789_);
v_tag_4107_ = 0;
struct lean_results_1 _res = {v___x_4106_, v_tag_4107_};
return _res;
}
else
{
lean_object* v___x_4108_; lean_object* v___y_4109_; uint8_t v___y_4110_; 
v___x_4108_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxTheorem(v_expectedType_3788_, v_inst_3789_, v_hasTrace_3790_, v___x_4108_, v_hasTrace_3790_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_);
v___y_4109_ = _res.v0;
v___y_4110_ = _res.v1;
}
if (v___y_4110_ == 0)
{
lean_object* v___x_4111_; uint8_t v_tag_4112_; 
v___x_4111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4111_, 0, v___y_4109_);
v_tag_4112_ = 0;
struct lean_results_1 _res = {v___x_4111_, v_tag_4112_};
return _res;
}
else
{
uint8_t v_tag_4113_; 
v_tag_4113_ = 1;
struct lean_results_1 _res = {v___y_4109_, v_tag_4113_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4114_; 
lean_dec(v_val_3795_);
lean_dec(v_cls_3793_);
lean_dec_ref(v___f_3792_);
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
v_tag_4114_ = 1;
struct lean_results_1 _res = {v___y_4095_, v_tag_4114_};
return _res;
}
v___jp_3802_:
{
lean_object* v___y_3807_; uint8_t v___y_3808_; 
{
struct lean_results_1 _res = l_Lean_enableRealizationsForConst(v___y_3804_, v___y_3805_, v___y_3806_);
v___y_3807_ = _res.v0;
v___y_3808_ = _res.v1;
}
if (v___y_3808_ == 0)
{
lean_object* v___x_3809_; uint8_t v_tag_3810_; 
lean_dec(v___y_3807_);
v___x_3809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3809_, 0, v___y_3803_);
v_tag_3810_ = 0;
struct lean_results_1 _res = {v___x_3809_, v_tag_3810_};
return _res;
}
else
{
uint8_t v_tag_3811_; 
lean_dec_ref(v___y_3803_);
v_tag_3811_ = 1;
struct lean_results_1 _res = {v___y_3807_, v_tag_3811_};
return _res;
}
}
v___jp_3812_:
{
if (v_compile_3785_ == 0)
{
v___y_3803_ = v___y_3813_;
v___y_3804_ = v___y_3814_;
v___y_3805_ = v___y_3815_;
v___y_3806_ = v___y_3816_;
goto v___jp_3802_;
}
else
{
lean_object* v___x_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___y_3820_; uint8_t v___y_3821_; 
v___x_3817_ = lean_unsigned_to_nat(1u);
v___x_3818_ = lean_mk_empty_array_with_capacity(v___x_3817_);
lean_inc(v___y_3814_);
v___x_3819_ = lean_array_push(v___x_3818_, v___y_3814_);
{
struct lean_results_1 _res = l_Lean_compileDecls(v___x_3819_, v_logCompileErrors_3786_, v___y_3815_, v___y_3816_);
v___y_3820_ = _res.v0;
v___y_3821_ = _res.v1;
}
if (v___y_3821_ == 0)
{
lean_dec(v___y_3820_);
v___y_3803_ = v___y_3813_;
v___y_3804_ = v___y_3814_;
v___y_3805_ = v___y_3815_;
v___y_3806_ = v___y_3816_;
goto v___jp_3802_;
}
else
{
uint8_t v_tag_3822_; 
lean_dec(v___y_3814_);
lean_dec_ref(v___y_3813_);
v_tag_3822_ = 1;
struct lean_results_1 _res = {v___y_3820_, v_tag_3822_};
return _res;
}
}
}
v___jp_3823_:
{
lean_object* v___y_3830_; uint8_t v___y_3831_; 
lean_inc(v___y_3826_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg(v___y_3826_, v___y_3829_, v___y_3828_, v___y_3827_);
v___y_3830_ = _res.v0;
v___y_3831_ = _res.v1;
}
if (v___y_3831_ == 0)
{
lean_dec(v___y_3830_);
if (v_isMeta_3787_ == 0)
{
v___y_3813_ = v___y_3824_;
v___y_3814_ = v___y_3826_;
v___y_3815_ = v___y_3825_;
v___y_3816_ = v___y_3827_;
goto v___jp_3812_;
}
else
{
lean_object* v___x_3832_; lean_object* v_env_3833_; lean_object* v_nextMacroScope_3834_; lean_object* v_ngen_3835_; lean_object* v_auxDeclNGen_3836_; lean_object* v_traceState_3837_; lean_object* v_recordedDeps_3838_; lean_object* v_messages_3839_; lean_object* v_infoState_3840_; lean_object* v_snapshotTasks_3841_; lean_object* v___x_3843_; uint8_t v_isShared_3844_; uint8_t v_isSharedCheck_3866_; 
v___x_3832_ = lean_st_ref_take(v___y_3827_);
v_env_3833_ = lean_ctor_get(v___x_3832_, 0);
v_nextMacroScope_3834_ = lean_ctor_get(v___x_3832_, 1);
v_ngen_3835_ = lean_ctor_get(v___x_3832_, 2);
v_auxDeclNGen_3836_ = lean_ctor_get(v___x_3832_, 3);
v_traceState_3837_ = lean_ctor_get(v___x_3832_, 4);
v_recordedDeps_3838_ = lean_ctor_get(v___x_3832_, 6);
v_messages_3839_ = lean_ctor_get(v___x_3832_, 7);
v_infoState_3840_ = lean_ctor_get(v___x_3832_, 8);
v_snapshotTasks_3841_ = lean_ctor_get(v___x_3832_, 9);
v_isSharedCheck_3866_ = !lean_is_exclusive(v___x_3832_);
if (v_isSharedCheck_3866_ == 0)
{
lean_object* v_unused_3867_; 
v_unused_3867_ = lean_ctor_get(v___x_3832_, 5);
lean_dec(v_unused_3867_);
v___x_3843_ = v___x_3832_;
v_isShared_3844_ = v_isSharedCheck_3866_;
goto v_resetjp_3842_;
}
else
{
lean_inc(v_snapshotTasks_3841_);
lean_inc(v_infoState_3840_);
lean_inc(v_messages_3839_);
lean_inc(v_recordedDeps_3838_);
lean_inc(v_traceState_3837_);
lean_inc(v_auxDeclNGen_3836_);
lean_inc(v_ngen_3835_);
lean_inc(v_nextMacroScope_3834_);
lean_inc(v_env_3833_);
lean_dec(v___x_3832_);
v___x_3843_ = lean_box(0);
v_isShared_3844_ = v_isSharedCheck_3866_;
goto v_resetjp_3842_;
}
v_resetjp_3842_:
{
lean_object* v___x_3845_; lean_object* v___x_3846_; lean_object* v___x_3848_; 
lean_inc(v___y_3826_);
v___x_3845_ = l_Lean_markMeta(v_env_3833_, v___y_3826_);
v___x_3846_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1);
if (v_isShared_3844_ == 0)
{
lean_ctor_set(v___x_3843_, 5, v___x_3846_);
lean_ctor_set(v___x_3843_, 0, v___x_3845_);
v___x_3848_ = v___x_3843_;
goto v_reusejp_3847_;
}
else
{
lean_object* v_reuseFailAlloc_3865_; 
v_reuseFailAlloc_3865_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3865_, 0, v___x_3845_);
lean_ctor_set(v_reuseFailAlloc_3865_, 1, v_nextMacroScope_3834_);
lean_ctor_set(v_reuseFailAlloc_3865_, 2, v_ngen_3835_);
lean_ctor_set(v_reuseFailAlloc_3865_, 3, v_auxDeclNGen_3836_);
lean_ctor_set(v_reuseFailAlloc_3865_, 4, v_traceState_3837_);
lean_ctor_set(v_reuseFailAlloc_3865_, 5, v___x_3846_);
lean_ctor_set(v_reuseFailAlloc_3865_, 6, v_recordedDeps_3838_);
lean_ctor_set(v_reuseFailAlloc_3865_, 7, v_messages_3839_);
lean_ctor_set(v_reuseFailAlloc_3865_, 8, v_infoState_3840_);
lean_ctor_set(v_reuseFailAlloc_3865_, 9, v_snapshotTasks_3841_);
v___x_3848_ = v_reuseFailAlloc_3865_;
goto v_reusejp_3847_;
}
v_reusejp_3847_:
{
lean_object* v___x_3849_; lean_object* v___x_3850_; lean_object* v_mctx_3851_; lean_object* v_zetaDeltaFVarIds_3852_; lean_object* v_postponed_3853_; lean_object* v_diag_3854_; lean_object* v___x_3856_; uint8_t v_isShared_3857_; uint8_t v_isSharedCheck_3863_; 
v___x_3849_ = lean_st_ref_put(v___y_3827_, v___x_3848_);
v___x_3850_ = lean_st_ref_take(v___y_3828_);
v_mctx_3851_ = lean_ctor_get(v___x_3850_, 0);
v_zetaDeltaFVarIds_3852_ = lean_ctor_get(v___x_3850_, 2);
v_postponed_3853_ = lean_ctor_get(v___x_3850_, 3);
v_diag_3854_ = lean_ctor_get(v___x_3850_, 4);
v_isSharedCheck_3863_ = !lean_is_exclusive(v___x_3850_);
if (v_isSharedCheck_3863_ == 0)
{
lean_object* v_unused_3864_; 
v_unused_3864_ = lean_ctor_get(v___x_3850_, 1);
lean_dec(v_unused_3864_);
v___x_3856_ = v___x_3850_;
v_isShared_3857_ = v_isSharedCheck_3863_;
goto v_resetjp_3855_;
}
else
{
lean_inc(v_diag_3854_);
lean_inc(v_postponed_3853_);
lean_inc(v_zetaDeltaFVarIds_3852_);
lean_inc(v_mctx_3851_);
lean_dec(v___x_3850_);
v___x_3856_ = lean_box(0);
v_isShared_3857_ = v_isSharedCheck_3863_;
goto v_resetjp_3855_;
}
v_resetjp_3855_:
{
lean_object* v___x_3858_; lean_object* v___x_3860_; 
v___x_3858_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6);
if (v_isShared_3857_ == 0)
{
lean_ctor_set(v___x_3856_, 1, v___x_3858_);
v___x_3860_ = v___x_3856_;
goto v_reusejp_3859_;
}
else
{
lean_object* v_reuseFailAlloc_3862_; 
v_reuseFailAlloc_3862_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3862_, 0, v_mctx_3851_);
lean_ctor_set(v_reuseFailAlloc_3862_, 1, v___x_3858_);
lean_ctor_set(v_reuseFailAlloc_3862_, 2, v_zetaDeltaFVarIds_3852_);
lean_ctor_set(v_reuseFailAlloc_3862_, 3, v_postponed_3853_);
lean_ctor_set(v_reuseFailAlloc_3862_, 4, v_diag_3854_);
v___x_3860_ = v_reuseFailAlloc_3862_;
goto v_reusejp_3859_;
}
v_reusejp_3859_:
{
lean_object* v___x_3861_; 
v___x_3861_ = lean_st_ref_put(v___y_3828_, v___x_3860_);
v___y_3813_ = v___y_3824_;
v___y_3814_ = v___y_3826_;
v___y_3815_ = v___y_3825_;
v___y_3816_ = v___y_3827_;
goto v___jp_3812_;
}
}
}
}
}
}
else
{
uint8_t v_tag_3868_; 
lean_dec(v___y_3826_);
lean_dec_ref(v___y_3824_);
v_tag_3868_ = 1;
struct lean_results_1 _res = {v___y_3830_, v_tag_3868_};
return _res;
}
}
v___jp_3869_:
{
if (lean_ptr_tag(v___y_3875_) == 0)
{
lean_object* v_a_3876_; uint8_t v___x_3877_; 
v_a_3876_ = lean_ctor_get(v___y_3875_, 0);
lean_inc(v_a_3876_);
lean_dec_ref_known(v___y_3875_, 1);
v___x_3877_ = lean_unbox(v_a_3876_);
lean_dec(v_a_3876_);
if (v___x_3877_ == 0)
{
uint8_t v___x_3878_; 
v___x_3878_ = 1;
v___y_3824_ = v___y_3870_;
v___y_3825_ = v___y_3872_;
v___y_3826_ = v___y_3871_;
v___y_3827_ = v___y_3874_;
v___y_3828_ = v___y_3873_;
v___y_3829_ = v___x_3878_;
goto v___jp_3823_;
}
else
{
uint8_t v___x_3879_; 
v___x_3879_ = 3;
v___y_3824_ = v___y_3870_;
v___y_3825_ = v___y_3872_;
v___y_3826_ = v___y_3871_;
v___y_3827_ = v___y_3874_;
v___y_3828_ = v___y_3873_;
v___y_3829_ = v___x_3879_;
goto v___jp_3823_;
}
}
else
{
lean_object* v_a_3880_; uint8_t v_tag_3881_; 
lean_dec(v___y_3871_);
lean_dec_ref(v___y_3870_);
v_a_3880_ = lean_ctor_get(v___y_3875_, 0);
lean_inc(v_a_3880_);
lean_dec_ref_known(v___y_3875_, 1);
v_tag_3881_ = 1;
struct lean_results_1 _res = {v_a_3880_, v_tag_3881_};
return _res;
}
}
v___jp_3882_:
{
lean_object* v___y_3891_; uint8_t v___y_3892_; 
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(v___y_3885_, v___y_3890_, v___y_3887_, v___y_3889_, v___y_3884_, v___y_3888_);
v___y_3891_ = _res.v0;
v___y_3892_ = _res.v1;
}
if (v___y_3892_ == 0)
{
lean_object* v___x_3893_; uint8_t v_transparency_3894_; uint8_t v___x_3895_; uint8_t v___x_3896_; 
v___x_3893_ = l_Lean_Meta_Context_config(v___y_3887_);
v_transparency_3894_ = lean_ctor_get_uint8(v___x_3893_, 9);
lean_dec_ref(v___x_3893_);
v___x_3895_ = 5;
v___x_3896_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3894_, v___x_3895_);
if (v___x_3896_ == 0)
{
lean_object* v_keyedConfig_3897_; uint8_t v_trackZetaDelta_3898_; lean_object* v_zetaDeltaSet_3899_; lean_object* v_lctx_3900_; lean_object* v_localInstances_3901_; lean_object* v_defEqCtx_x3f_3902_; lean_object* v_synthPendingDepth_3903_; lean_object* v_customCanUnfoldPredicate_x3f_3904_; uint8_t v_univApprox_3905_; uint8_t v_inTypeClassResolution_3906_; uint8_t v_cacheInferType_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; 
v_keyedConfig_3897_ = lean_ctor_get(v___y_3887_, 0);
v_trackZetaDelta_3898_ = lean_ctor_get_uint8(v___y_3887_, sizeof(void*)*7);
v_zetaDeltaSet_3899_ = lean_ctor_get(v___y_3887_, 1);
v_lctx_3900_ = lean_ctor_get(v___y_3887_, 2);
v_localInstances_3901_ = lean_ctor_get(v___y_3887_, 3);
v_defEqCtx_x3f_3902_ = lean_ctor_get(v___y_3887_, 4);
v_synthPendingDepth_3903_ = lean_ctor_get(v___y_3887_, 5);
v_customCanUnfoldPredicate_x3f_3904_ = lean_ctor_get(v___y_3887_, 6);
v_univApprox_3905_ = lean_ctor_get_uint8(v___y_3887_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3906_ = lean_ctor_get_uint8(v___y_3887_, sizeof(void*)*7 + 2);
v_cacheInferType_3907_ = lean_ctor_get_uint8(v___y_3887_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3897_);
v___x_3908_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3895_, v_keyedConfig_3897_);
lean_inc(v_customCanUnfoldPredicate_x3f_3904_);
lean_inc(v_synthPendingDepth_3903_);
lean_inc(v_defEqCtx_x3f_3902_);
lean_inc_ref(v_localInstances_3901_);
lean_inc_ref(v_lctx_3900_);
lean_inc(v_zetaDeltaSet_3899_);
v___x_3909_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3909_, 0, v___x_3908_);
lean_ctor_set(v___x_3909_, 1, v_zetaDeltaSet_3899_);
lean_ctor_set(v___x_3909_, 2, v_lctx_3900_);
lean_ctor_set(v___x_3909_, 3, v_localInstances_3901_);
lean_ctor_set(v___x_3909_, 4, v_defEqCtx_x3f_3902_);
lean_ctor_set(v___x_3909_, 5, v_synthPendingDepth_3903_);
lean_ctor_set(v___x_3909_, 6, v_customCanUnfoldPredicate_x3f_3904_);
lean_ctor_set_uint8(v___x_3909_, sizeof(void*)*7, v_trackZetaDelta_3898_);
lean_ctor_set_uint8(v___x_3909_, sizeof(void*)*7 + 1, v_univApprox_3905_);
lean_ctor_set_uint8(v___x_3909_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3906_);
lean_ctor_set_uint8(v___x_3909_, sizeof(void*)*7 + 3, v_cacheInferType_3907_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_3788_, v___y_3886_, v___x_3909_, v___y_3889_, v___y_3884_, v___y_3888_);
v___x_3910_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3910_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3909_, 7);
v___y_3870_ = v___y_3891_;
v___y_3871_ = v___y_3883_;
v___y_3872_ = v___y_3884_;
v___y_3873_ = v___y_3889_;
v___y_3874_ = v___y_3888_;
v___y_3875_ = v___x_3910_;
goto v___jp_3869_;
}
else
{
lean_object* v___x_3911_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_3788_, v___y_3886_, v___y_3887_, v___y_3889_, v___y_3884_, v___y_3888_);
v___x_3911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3911_, 0, _res.v0);
}
v___y_3870_ = v___y_3891_;
v___y_3871_ = v___y_3883_;
v___y_3872_ = v___y_3884_;
v___y_3873_ = v___y_3889_;
v___y_3874_ = v___y_3888_;
v___y_3875_ = v___x_3911_;
goto v___jp_3869_;
}
}
else
{
uint8_t v_tag_3912_; 
lean_dec_ref(v___y_3886_);
lean_dec(v___y_3883_);
lean_dec_ref(v_expectedType_3788_);
v_tag_3912_ = 1;
struct lean_results_1 _res = {v___y_3891_, v_tag_3912_};
return _res;
}
}
v___jp_3913_:
{
lean_object* v___x_3920_; lean_object* v___x_3921_; uint8_t v___x_3922_; 
v___x_3920_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3918_);
v___x_3921_ = l_Lean_Meta_backward_inferInstanceAs_wrap_instances;
v___x_3922_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_3920_, v___x_3921_);
lean_dec_ref(v___x_3920_);
if (v___x_3922_ == 0)
{
lean_object* v___x_3923_; uint8_t v_tag_3924_; 
lean_dec_ref(v___y_3914_);
lean_dec_ref(v_expectedType_3788_);
v___x_3923_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3923_, 0, v_inst_3789_);
v_tag_3924_ = 0;
struct lean_results_1 _res = {v___x_3923_, v_tag_3924_};
return _res;
}
else
{
lean_object* v___x_3925_; lean_object* v___y_3926_; uint8_t v___y_3927_; 
v___x_3925_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__1));
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg(v___x_3925_, v___y_3919_);
v___y_3926_ = _res.v0;
v___y_3927_ = _res.v1;
}
if (v___y_3927_ == 0)
{
lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; 
v___x_3928_ = lean_box(v___y_3915_);
v___x_3929_ = lean_box(v___y_3915_);
v___x_3930_ = lean_box(v_hasTrace_3790_);
lean_inc_ref(v_expectedType_3788_);
lean_inc(v___y_3926_);
v___x_3931_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxDefinition___boxed), 11, 6);
lean_closure_set(v___x_3931_, 0, v___y_3926_);
lean_closure_set(v___x_3931_, 1, v_expectedType_3788_);
lean_closure_set(v___x_3931_, 2, v_inst_3789_);
lean_closure_set(v___x_3931_, 3, v___x_3928_);
lean_closure_set(v___x_3931_, 4, v___x_3929_);
lean_closure_set(v___x_3931_, 5, v___x_3930_);
if (v_exposeAux_3791_ == 0)
{
v___y_3883_ = v___y_3926_;
v___y_3884_ = v___y_3918_;
v___y_3885_ = v___x_3931_;
v___y_3886_ = v___y_3914_;
v___y_3887_ = v___y_3916_;
v___y_3888_ = v___y_3919_;
v___y_3889_ = v___y_3917_;
v___y_3890_ = v___x_3922_;
goto v___jp_3882_;
}
else
{
v___y_3883_ = v___y_3926_;
v___y_3884_ = v___y_3918_;
v___y_3885_ = v___x_3931_;
v___y_3886_ = v___y_3914_;
v___y_3887_ = v___y_3916_;
v___y_3888_ = v___y_3919_;
v___y_3889_ = v___y_3917_;
v___y_3890_ = v___y_3915_;
goto v___jp_3882_;
}
}
else
{
uint8_t v_tag_3932_; 
lean_dec_ref(v___y_3914_);
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
v_tag_3932_ = 1;
struct lean_results_1 _res = {v___y_3926_, v_tag_3932_};
return _res;
}
}
}
v___jp_3933_:
{
lean_object* v___x_3938_; 
lean_inc_ref(v_inst_3789_);
v___x_3938_ = lean_infer_type(v_inst_3789_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
if (lean_ptr_tag(v___x_3938_) == 0)
{
lean_object* v_a_3939_; lean_object* v___x_3941_; uint8_t v_isShared_3942_; uint8_t v_isSharedCheck_3962_; 
v_a_3939_ = lean_ctor_get(v___x_3938_, 0);
v_isSharedCheck_3962_ = !lean_is_exclusive(v___x_3938_);
if (v_isSharedCheck_3962_ == 0)
{
v___x_3941_ = v___x_3938_;
v_isShared_3942_ = v_isSharedCheck_3962_;
goto v_resetjp_3940_;
}
else
{
lean_inc(v_a_3939_);
lean_dec(v___x_3938_);
v___x_3941_ = lean_box(0);
v_isShared_3942_ = v_isSharedCheck_3962_;
goto v_resetjp_3940_;
}
v_resetjp_3940_:
{
lean_object* v___y_3943_; uint8_t v___y_3944_; 
lean_inc(v_a_3939_);
lean_inc_ref(v_expectedType_3788_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_3788_, v_a_3939_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
v___y_3943_ = _res.v0;
v___y_3944_ = _res.v1;
}
if (v___y_3944_ == 0)
{
uint8_t v___x_3945_; 
v___x_3945_ = lean_unbox(v___y_3943_);
if (v___x_3945_ == 0)
{
lean_object* v___x_3946_; lean_object* v___x_3947_; uint8_t v___x_3948_; 
lean_del_object(v___x_3941_);
v___x_3946_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_3936_);
v___x_3947_ = l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances;
v___x_3948_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_3946_, v___x_3947_);
lean_dec_ref(v___x_3946_);
if (v___x_3948_ == 0)
{
uint8_t v___x_3949_; 
v___x_3949_ = lean_unbox(v___y_3943_);
lean_dec(v___y_3943_);
v___y_3914_ = v_a_3939_;
v___y_3915_ = v___x_3949_;
v___y_3916_ = v___y_3934_;
v___y_3917_ = v___y_3935_;
v___y_3918_ = v___y_3936_;
v___y_3919_ = v___y_3937_;
goto v___jp_3913_;
}
else
{
lean_object* v___y_3950_; uint8_t v___y_3951_; 
lean_inc_ref(v_inst_3789_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f(v_inst_3789_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
v___y_3950_ = _res.v0;
v___y_3951_ = _res.v1;
}
if (v___y_3951_ == 0)
{
if (lean_obj_tag(v___y_3950_) == 1)
{
lean_object* v_val_3952_; lean_object* v___y_3953_; uint8_t v___y_3954_; 
v_val_3952_ = lean_ctor_get(v___y_3950_, 0);
lean_inc(v_val_3952_);
lean_dec_ref_known(v___y_3950_, 1);
lean_inc_ref(v_expectedType_3788_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(v_compile_3785_, v_logCompileErrors_3786_, v_isMeta_3787_, v_exposeAux_3791_, v_val_3952_, v_expectedType_3788_, v_hasTrace_3790_, v___y_3934_, v___y_3935_, v___y_3936_, v___y_3937_);
v___y_3953_ = _res.v0;
v___y_3954_ = _res.v1;
}
if (v___y_3954_ == 0)
{
if (lean_obj_tag(v___y_3953_) == 1)
{
lean_dec(v___y_3943_);
lean_dec(v_a_3939_);
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
struct lean_results_1 _res = {v___y_3953_, v___y_3954_};
return _res;
}
else
{
uint8_t v___x_3955_; 
lean_dec(v___y_3953_);
v___x_3955_ = lean_unbox(v___y_3943_);
lean_dec(v___y_3943_);
v___y_3914_ = v_a_3939_;
v___y_3915_ = v___x_3955_;
v___y_3916_ = v___y_3934_;
v___y_3917_ = v___y_3935_;
v___y_3918_ = v___y_3936_;
v___y_3919_ = v___y_3937_;
goto v___jp_3913_;
}
}
else
{
lean_dec(v___y_3943_);
lean_dec(v_a_3939_);
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
struct lean_results_1 _res = {v___y_3953_, v___y_3954_};
return _res;
}
}
else
{
uint8_t v___x_3956_; 
lean_dec(v___y_3950_);
v___x_3956_ = lean_unbox(v___y_3943_);
lean_dec(v___y_3943_);
v___y_3914_ = v_a_3939_;
v___y_3915_ = v___x_3956_;
v___y_3916_ = v___y_3934_;
v___y_3917_ = v___y_3935_;
v___y_3918_ = v___y_3936_;
v___y_3919_ = v___y_3937_;
goto v___jp_3913_;
}
}
else
{
lean_dec(v___y_3943_);
lean_dec(v_a_3939_);
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
struct lean_results_1 _res = {v___y_3950_, v___y_3951_};
return _res;
}
}
}
else
{
lean_object* v___x_3958_; 
lean_dec(v___y_3943_);
lean_dec(v_a_3939_);
lean_dec_ref(v_expectedType_3788_);
if (v_isShared_3942_ == 0)
{
lean_ctor_set_tag(v___x_3941_, 1);
lean_ctor_set(v___x_3941_, 0, v_inst_3789_);
v___x_3958_ = v___x_3941_;
goto v_reusejp_3957_;
}
else
{
lean_object* v_reuseFailAlloc_3960_; 
v_reuseFailAlloc_3960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3960_, 0, v_inst_3789_);
v___x_3958_ = v_reuseFailAlloc_3960_;
goto v_reusejp_3957_;
}
v_reusejp_3957_:
{
uint8_t v_tag_3959_; 
v_tag_3959_ = 0;
struct lean_results_1 _res = {v___x_3958_, v_tag_3959_};
return _res;
}
}
}
else
{
uint8_t v_tag_3961_; 
lean_del_object(v___x_3941_);
lean_dec(v_a_3939_);
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
v_tag_3961_ = 1;
struct lean_results_1 _res = {v___y_3943_, v_tag_3961_};
return _res;
}
}
}
else
{
lean_object* v_a_3963_; uint8_t v_tag_3964_; 
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
v_a_3963_ = lean_ctor_get(v___x_3938_, 0);
lean_inc(v_a_3963_);
lean_dec_ref_known(v___x_3938_, 1);
v_tag_3964_ = 1;
struct lean_results_1 _res = {v_a_3963_, v_tag_3964_};
return _res;
}
}
v___jp_3965_:
{
lean_object* v___x_3970_; 
lean_inc(v___y_3969_);
lean_inc_ref(v___y_3968_);
lean_inc(v___y_3967_);
lean_inc_ref(v___y_3966_);
v___x_3970_ = lean_apply_5(v___f_3792_, v___y_3966_, v___y_3967_, v___y_3968_, v___y_3969_, lean_box(0));
if (lean_ptr_tag(v___x_3970_) == 0)
{
lean_object* v_a_3971_; uint8_t v___x_3972_; 
v_a_3971_ = lean_ctor_get(v___x_3970_, 0);
lean_inc(v_a_3971_);
lean_dec_ref_known(v___x_3970_, 1);
v___x_3972_ = lean_unbox(v_a_3971_);
lean_dec(v_a_3971_);
if (v___x_3972_ == 0)
{
lean_dec(v_cls_3793_);
v___y_3934_ = v___y_3966_;
v___y_3935_ = v___y_3967_;
v___y_3936_ = v___y_3968_;
v___y_3937_ = v___y_3969_;
goto v___jp_3933_;
}
else
{
lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___y_3976_; uint8_t v___y_3977_; 
v___x_3973_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1);
lean_inc_ref(v_inst_3789_);
v___x_3974_ = l_Lean_MessageData_ofExpr(v_inst_3789_);
v___x_3975_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3975_, 0, v___x_3973_);
lean_ctor_set(v___x_3975_, 1, v___x_3974_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_3793_, v___x_3975_, v___y_3966_, v___y_3967_, v___y_3968_, v___y_3969_);
v___y_3976_ = _res.v0;
v___y_3977_ = _res.v1;
}
if (v___y_3977_ == 0)
{
lean_dec(v___y_3976_);
v___y_3934_ = v___y_3966_;
v___y_3935_ = v___y_3967_;
v___y_3936_ = v___y_3968_;
v___y_3937_ = v___y_3969_;
goto v___jp_3933_;
}
else
{
uint8_t v_tag_3978_; 
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
v_tag_3978_ = 1;
struct lean_results_1 _res = {v___y_3976_, v_tag_3978_};
return _res;
}
}
}
else
{
lean_object* v_a_3979_; uint8_t v_tag_3980_; 
lean_dec(v_cls_3793_);
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
v_a_3979_ = lean_ctor_get(v___x_3970_, 0);
lean_inc(v_a_3979_);
lean_dec_ref_known(v___x_3970_, 1);
v_tag_3980_ = 1;
struct lean_results_1 _res = {v_a_3979_, v_tag_3980_};
return _res;
}
}
v___jp_3981_:
{
lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___y_3994_; uint8_t v___y_3995_; 
v___x_3991_ = lean_box(0);
v___x_3992_ = lean_box(v_isEta_3794_);
v___x_3993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3993_, 0, v___x_3991_);
lean_ctor_set(v___x_3993_, 1, v___x_3992_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg(v___y_3986_, v___y_3983_, v___y_3984_, v_compile_3785_, v_logCompileErrors_3786_, v_isMeta_3787_, v_hasTrace_3790_, v_exposeAux_3791_, v_val_3795_, v_expectedType_3788_, v_numParams_3982_, v___x_3993_, v___y_3987_, v___y_3988_, v___y_3989_, v___y_3990_);
v___y_3994_ = _res.v0;
v___y_3995_ = _res.v1;
}
lean_dec_ref(v___y_3984_);
lean_dec(v___y_3986_);
if (v___y_3995_ == 0)
{
lean_object* v_fst_3996_; 
v_fst_3996_ = lean_ctor_get(v___y_3994_, 0);
lean_inc(v_fst_3996_);
lean_dec(v___y_3994_);
if (!lean_is_scalar(v_fst_3996_))
{
lean_object* v_val_4005_; uint8_t v_tag_4006_; 
lean_dec_ref(v___y_3985_);
lean_dec_ref(v___y_3983_);
v_val_4005_ = lean_ctor_get(v_fst_3996_, 0);
lean_inc(v_val_4005_);
lean_dec_ref_known(v_fst_3996_, 1);
v_tag_4006_ = 0;
struct lean_results_1 _res = {v_val_4005_, v_tag_4006_};
return _res;
}
else
{
size_t v_sz_3997_; size_t v___x_3998_; lean_object* v___y_3999_; uint8_t v___y_4000_; 
v_sz_3997_ = lean_array_size(v___y_3983_);
v___x_3998_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__9(v_sz_3997_, v___x_3998_, v___y_3983_, v___y_3987_, v___y_3988_, v___y_3989_, v___y_3990_);
v___y_3999_ = _res.v0;
v___y_4000_ = _res.v1;
}
if (v___y_4000_ == 0)
{
lean_object* v___x_4001_; lean_object* v___x_4002_; uint8_t v_tag_4003_; 
v___x_4001_ = l_Lean_mkAppN(v___y_3985_, v___y_3999_);
lean_dec(v___y_3999_);
v___x_4002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4002_, 0, v___x_4001_);
v_tag_4003_ = 0;
struct lean_results_1 _res = {v___x_4002_, v_tag_4003_};
return _res;
}
else
{
uint8_t v_tag_4004_; 
lean_dec_ref(v___y_3985_);
v_tag_4004_ = 1;
struct lean_results_1 _res = {v___y_3999_, v_tag_4004_};
return _res;
}
}
}
else
{
uint8_t v_tag_4007_; 
lean_dec_ref(v___y_3985_);
lean_dec_ref(v___y_3983_);
v_tag_4007_ = 1;
struct lean_results_1 _res = {v___y_3994_, v_tag_4007_};
return _res;
}
}
v___jp_4008_:
{
lean_object* v___x_4015_; 
v___x_4015_ = l_Lean_Expr_constName_x3f(v_f_4009_);
if (!lean_is_scalar(v___x_4015_))
{
lean_object* v_val_4016_; lean_object* v___y_4017_; uint8_t v___y_4018_; 
v_val_4016_ = lean_ctor_get(v___x_4015_, 0);
lean_inc(v_val_4016_);
lean_dec_ref_known(v___x_4015_, 1);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7(v_val_4016_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_);
v___y_4017_ = _res.v0;
v___y_4018_ = _res.v1;
}
if (v___y_4018_ == 0)
{
if (lean_obj_tag(v___y_4017_) == 6)
{
lean_object* v_val_4019_; lean_object* v___x_4020_; 
lean_dec(v_cls_3793_);
lean_dec_ref(v___f_3792_);
lean_dec_ref(v_inst_3789_);
v_val_4019_ = lean_ctor_get(v___y_4017_, 0);
lean_inc_ref(v_val_4019_);
lean_dec_ref_known(v___y_4017_, 1);
lean_inc_ref(v_f_4009_);
v___x_4020_ = lean_infer_type(v_f_4009_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_);
if (lean_ptr_tag(v___x_4020_) == 0)
{
lean_object* v_a_4021_; uint8_t v___x_4022_; lean_object* v___y_4023_; uint8_t v___y_4024_; 
v_a_4021_ = lean_ctor_get(v___x_4020_, 0);
lean_inc(v_a_4021_);
lean_dec_ref_known(v___x_4020_, 1);
v___x_4022_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_4021_, v___x_4022_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_);
v___y_4023_ = _res.v0;
v___y_4024_ = _res.v1;
}
if (v___y_4024_ == 0)
{
lean_object* v_snd_4025_; lean_object* v_fst_4026_; lean_object* v___x_4028_; uint8_t v_isShared_4029_; uint8_t v_isSharedCheck_4080_; 
v_snd_4025_ = lean_ctor_get(v___y_4023_, 1);
v_fst_4026_ = lean_ctor_get(v___y_4023_, 0);
v_isSharedCheck_4080_ = !lean_is_exclusive(v___y_4023_);
if (v_isSharedCheck_4080_ == 0)
{
v___x_4028_ = v___y_4023_;
v_isShared_4029_ = v_isSharedCheck_4080_;
goto v_resetjp_4027_;
}
else
{
lean_inc(v_snd_4025_);
lean_inc(v_fst_4026_);
lean_dec(v___y_4023_);
v___x_4028_ = lean_box(0);
v_isShared_4029_ = v_isSharedCheck_4080_;
goto v_resetjp_4027_;
}
v_resetjp_4027_:
{
lean_object* v_snd_4030_; lean_object* v___x_4032_; uint8_t v_isShared_4033_; uint8_t v_isSharedCheck_4078_; 
v_snd_4030_ = lean_ctor_get(v_snd_4025_, 1);
v_isSharedCheck_4078_ = !lean_is_exclusive(v_snd_4025_);
if (v_isSharedCheck_4078_ == 0)
{
lean_object* v_unused_4079_; 
v_unused_4079_ = lean_ctor_get(v_snd_4025_, 0);
lean_dec(v_unused_4079_);
v___x_4032_ = v_snd_4025_;
v_isShared_4033_ = v_isSharedCheck_4078_;
goto v_resetjp_4031_;
}
else
{
lean_inc(v_snd_4030_);
lean_dec(v_snd_4025_);
v___x_4032_ = lean_box(0);
v_isShared_4033_ = v_isSharedCheck_4078_;
goto v_resetjp_4031_;
}
v_resetjp_4031_:
{
lean_object* v___x_4034_; lean_object* v___x_4035_; uint8_t v___x_4036_; 
v___x_4034_ = lean_array_get_size(v_args_4010_);
v___x_4035_ = lean_array_get_size(v_fst_4026_);
v___x_4036_ = lean_nat_dec_eq(v___x_4034_, v___x_4035_);
if (v___x_4036_ == 0)
{
lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4040_; 
lean_dec(v_snd_4030_);
lean_dec(v_fst_4026_);
lean_dec_ref(v_val_4019_);
lean_dec(v_val_3795_);
lean_dec_ref(v_expectedType_3788_);
v___x_4037_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3);
v___x_4038_ = l_Lean_MessageData_ofExpr(v_f_4009_);
if (v_isShared_4033_ == 0)
{
lean_ctor_set_tag(v___x_4032_, 8);
lean_ctor_set(v___x_4032_, 1, v___x_4038_);
lean_ctor_set(v___x_4032_, 0, v___x_4037_);
v___x_4040_ = v___x_4032_;
goto v_reusejp_4039_;
}
else
{
lean_object* v_reuseFailAlloc_4052_; 
v_reuseFailAlloc_4052_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4052_, 0, v___x_4037_);
lean_ctor_set(v_reuseFailAlloc_4052_, 1, v___x_4038_);
v___x_4040_ = v_reuseFailAlloc_4052_;
goto v_reusejp_4039_;
}
v_reusejp_4039_:
{
lean_object* v___x_4041_; lean_object* v___x_4043_; 
v___x_4041_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3);
if (v_isShared_4029_ == 0)
{
lean_ctor_set_tag(v___x_4028_, 8);
lean_ctor_set(v___x_4028_, 1, v___x_4041_);
lean_ctor_set(v___x_4028_, 0, v___x_4040_);
v___x_4043_ = v___x_4028_;
goto v_reusejp_4042_;
}
else
{
lean_object* v_reuseFailAlloc_4051_; 
v_reuseFailAlloc_4051_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4051_, 0, v___x_4040_);
lean_ctor_set(v_reuseFailAlloc_4051_, 1, v___x_4041_);
v___x_4043_ = v_reuseFailAlloc_4051_;
goto v_reusejp_4042_;
}
v_reusejp_4042_:
{
lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; 
v___x_4044_ = lean_array_to_list(v_args_4010_);
v___x_4045_ = lean_box(0);
v___x_4046_ = l_List_mapTR_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__13(v___x_4044_, v___x_4045_);
v___x_4047_ = l_Lean_MessageData_ofList(v___x_4046_);
v___x_4048_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4048_, 0, v___x_4043_);
lean_ctor_set(v___x_4048_, 1, v___x_4047_);
return l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v___x_4048_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_);
}
}
}
else
{
lean_object* v___y_4053_; uint8_t v___y_4054_; 
lean_inc_ref(v_expectedType_3788_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_3788_, v_snd_4030_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_);
v___y_4053_ = _res.v0;
v___y_4054_ = _res.v1;
}
if (v___y_4054_ == 0)
{
uint8_t v___x_4055_; 
v___x_4055_ = lean_unbox(v___y_4053_);
if (v___x_4055_ == 0)
{
lean_object* v_toConstantVal_4056_; lean_object* v_numParams_4057_; lean_object* v_name_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4062_; 
v_toConstantVal_4056_ = lean_ctor_get(v_val_4019_, 0);
lean_inc_ref(v_toConstantVal_4056_);
v_numParams_4057_ = lean_ctor_get(v_val_4019_, 3);
lean_inc(v_numParams_4057_);
lean_dec_ref(v_val_4019_);
v_name_4058_ = lean_ctor_get(v_toConstantVal_4056_, 0);
lean_inc(v_name_4058_);
lean_dec_ref(v_toConstantVal_4056_);
v___x_4059_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5);
lean_inc_ref(v_expectedType_3788_);
v___x_4060_ = l_Lean_MessageData_ofExpr(v_expectedType_3788_);
if (v_isShared_4033_ == 0)
{
lean_ctor_set_tag(v___x_4032_, 8);
lean_ctor_set(v___x_4032_, 1, v___x_4060_);
lean_ctor_set(v___x_4032_, 0, v___x_4059_);
v___x_4062_ = v___x_4032_;
goto v_reusejp_4061_;
}
else
{
lean_object* v_reuseFailAlloc_4075_; 
v_reuseFailAlloc_4075_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4075_, 0, v___x_4059_);
lean_ctor_set(v_reuseFailAlloc_4075_, 1, v___x_4060_);
v___x_4062_ = v_reuseFailAlloc_4075_;
goto v_reusejp_4061_;
}
v_reusejp_4061_:
{
lean_object* v___x_4063_; lean_object* v___x_4065_; 
v___x_4063_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7);
if (v_isShared_4029_ == 0)
{
lean_ctor_set_tag(v___x_4028_, 8);
lean_ctor_set(v___x_4028_, 1, v___x_4063_);
lean_ctor_set(v___x_4028_, 0, v___x_4062_);
v___x_4065_ = v___x_4028_;
goto v_reusejp_4064_;
}
else
{
lean_object* v_reuseFailAlloc_4074_; 
v_reuseFailAlloc_4074_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4074_, 0, v___x_4062_);
lean_ctor_set(v_reuseFailAlloc_4074_, 1, v___x_4063_);
v___x_4065_ = v_reuseFailAlloc_4074_;
goto v_reusejp_4064_;
}
v_reusejp_4064_:
{
uint8_t v___x_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v___y_4071_; uint8_t v___y_4072_; 
v___x_4066_ = lean_unbox(v___y_4053_);
lean_dec(v___y_4053_);
v___x_4067_ = l_Lean_MessageData_ofConstName(v_name_4058_, v___x_4066_);
v___x_4068_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4068_, 0, v___x_4065_);
lean_ctor_set(v___x_4068_, 1, v___x_4067_);
v___x_4069_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_4070_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4070_, 0, v___x_4068_);
lean_ctor_set(v___x_4070_, 1, v___x_4069_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v___x_4070_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_);
v___y_4071_ = _res.v0;
v___y_4072_ = _res.v1;
}
if (v___y_4072_ == 0)
{
lean_dec(v___y_4071_);
v_numParams_3982_ = v_numParams_4057_;
v___y_3983_ = v_fst_4026_;
v___y_3984_ = v_args_4010_;
v___y_3985_ = v_f_4009_;
v___y_3986_ = v___x_4034_;
v___y_3987_ = v___y_4011_;
v___y_3988_ = v___y_4012_;
v___y_3989_ = v___y_4013_;
v___y_3990_ = v___y_4014_;
goto v___jp_3981_;
}
else
{
uint8_t v_tag_4073_; 
lean_dec(v_numParams_4057_);
lean_dec(v_fst_4026_);
lean_dec_ref(v_args_4010_);
lean_dec_ref(v_f_4009_);
lean_dec(v_val_3795_);
lean_dec_ref(v_expectedType_3788_);
v_tag_4073_ = 1;
struct lean_results_1 _res = {v___y_4071_, v_tag_4073_};
return _res;
}
}
}
}
else
{
lean_object* v_numParams_4076_; 
lean_dec(v___y_4053_);
lean_del_object(v___x_4032_);
lean_del_object(v___x_4028_);
v_numParams_4076_ = lean_ctor_get(v_val_4019_, 3);
lean_inc(v_numParams_4076_);
lean_dec_ref(v_val_4019_);
v_numParams_3982_ = v_numParams_4076_;
v___y_3983_ = v_fst_4026_;
v___y_3984_ = v_args_4010_;
v___y_3985_ = v_f_4009_;
v___y_3986_ = v___x_4034_;
v___y_3987_ = v___y_4011_;
v___y_3988_ = v___y_4012_;
v___y_3989_ = v___y_4013_;
v___y_3990_ = v___y_4014_;
goto v___jp_3981_;
}
}
else
{
uint8_t v_tag_4077_; 
lean_del_object(v___x_4032_);
lean_del_object(v___x_4028_);
lean_dec(v_fst_4026_);
lean_dec_ref(v_val_4019_);
lean_dec_ref(v_args_4010_);
lean_dec_ref(v_f_4009_);
lean_dec(v_val_3795_);
lean_dec_ref(v_expectedType_3788_);
v_tag_4077_ = 1;
struct lean_results_1 _res = {v___y_4053_, v_tag_4077_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_4081_; 
lean_dec_ref(v_val_4019_);
lean_dec_ref(v_args_4010_);
lean_dec_ref(v_f_4009_);
lean_dec(v_val_3795_);
lean_dec_ref(v_expectedType_3788_);
v_tag_4081_ = 1;
struct lean_results_1 _res = {v___y_4023_, v_tag_4081_};
return _res;
}
}
else
{
lean_object* v_a_4082_; uint8_t v_tag_4083_; 
lean_dec_ref(v_val_4019_);
lean_dec_ref(v_args_4010_);
lean_dec_ref(v_f_4009_);
lean_dec(v_val_3795_);
lean_dec_ref(v_expectedType_3788_);
v_a_4082_ = lean_ctor_get(v___x_4020_, 0);
lean_inc(v_a_4082_);
lean_dec_ref_known(v___x_4020_, 1);
v_tag_4083_ = 1;
struct lean_results_1 _res = {v_a_4082_, v_tag_4083_};
return _res;
}
}
else
{
lean_dec(v___y_4017_);
lean_dec_ref(v_args_4010_);
lean_dec_ref(v_f_4009_);
lean_dec(v_val_3795_);
v___y_3966_ = v___y_4011_;
v___y_3967_ = v___y_4012_;
v___y_3968_ = v___y_4013_;
v___y_3969_ = v___y_4014_;
goto v___jp_3965_;
}
}
else
{
uint8_t v_tag_4084_; 
lean_dec_ref(v_args_4010_);
lean_dec_ref(v_f_4009_);
lean_dec(v_val_3795_);
lean_dec(v_cls_3793_);
lean_dec_ref(v___f_3792_);
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
v_tag_4084_ = 1;
struct lean_results_1 _res = {v___y_4017_, v_tag_4084_};
return _res;
}
}
else
{
lean_dec_ref(v_args_4010_);
lean_dec_ref(v_f_4009_);
lean_dec(v_val_3795_);
v___y_3966_ = v___y_4011_;
v___y_3967_ = v___y_4012_;
v___y_3968_ = v___y_4013_;
v___y_3969_ = v___y_4014_;
goto v___jp_3965_;
}
}
v___jp_4085_:
{
lean_object* v___x_4086_; 
lean_inc_ref(v_inst_3789_);
v___x_4086_ = lean_whnf(v_inst_3789_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_);
if (lean_ptr_tag(v___x_4086_) == 0)
{
lean_object* v_a_4087_; lean_object* v___x_4088_; uint8_t v___x_4089_; 
v_a_4087_ = lean_ctor_get(v___x_4086_, 0);
lean_inc(v_a_4087_);
lean_dec_ref_known(v___x_4086_, 1);
v___x_4088_ = l_Lean_Expr_getAppFn(v_a_4087_);
v___x_4089_ = l_Lean_Expr_isApp(v_a_4087_);
if (v___x_4089_ == 0)
{
lean_object* v___x_4090_; 
lean_dec(v_a_4087_);
v___x_4090_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__0));
v_f_4009_ = v___x_4088_;
v_args_4010_ = v___x_4090_;
v___y_4011_ = v___y_3797_;
v___y_4012_ = v___y_3798_;
v___y_4013_ = v___y_3799_;
v___y_4014_ = v___y_3800_;
goto v___jp_4008_;
}
else
{
lean_object* v___x_4091_; lean_object* v___x_4092_; 
v___x_4091_ = l_Lean_Expr_getAppNumArgs(v_a_4087_);
v___x_4092_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4091_, v_a_4087_);
lean_dec(v_a_4087_);
lean_dec(v___x_4091_);
v_f_4009_ = v___x_4088_;
v_args_4010_ = v___x_4092_;
v___y_4011_ = v___y_3797_;
v___y_4012_ = v___y_3798_;
v___y_4013_ = v___y_3799_;
v___y_4014_ = v___y_3800_;
goto v___jp_4008_;
}
}
else
{
lean_object* v_a_4093_; uint8_t v_tag_4094_; 
lean_dec(v_val_3795_);
lean_dec(v_cls_3793_);
lean_dec_ref(v___f_3792_);
lean_dec_ref(v_inst_3789_);
lean_dec_ref(v_expectedType_3788_);
v_a_4093_ = lean_ctor_get(v___x_4086_, 0);
lean_inc(v_a_4093_);
lean_dec_ref_known(v___x_4086_, 1);
v_tag_4094_ = 1;
struct lean_results_1 _res = {v_a_4093_, v_tag_4094_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2(uint8_t v_compile_4115_, uint8_t v_logCompileErrors_4116_, uint8_t v_isMeta_4117_, lean_object* v_expectedType_4118_, lean_object* v_inst_4119_, uint8_t v___x_4120_, uint8_t v_exposeAux_4121_, lean_object* v___f_4122_, lean_object* v_cls_4123_, uint8_t v_isEta_4124_, lean_object* v_val_4125_, lean_object* v_____r_4126_, lean_object* v___y_4127_, lean_object* v___y_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_){
_start:
{
lean_object* v___y_4133_; lean_object* v___y_4134_; lean_object* v___y_4135_; lean_object* v___y_4136_; lean_object* v___y_4143_; lean_object* v___y_4144_; lean_object* v___y_4145_; lean_object* v___y_4146_; lean_object* v___y_4154_; lean_object* v___y_4155_; lean_object* v___y_4156_; lean_object* v___y_4157_; lean_object* v___y_4158_; uint8_t v___y_4159_; lean_object* v___y_4200_; lean_object* v___y_4201_; lean_object* v___y_4202_; lean_object* v___y_4203_; lean_object* v___y_4204_; lean_object* v___y_4205_; lean_object* v___y_4213_; lean_object* v___y_4214_; lean_object* v___y_4215_; lean_object* v___y_4216_; lean_object* v___y_4217_; lean_object* v___y_4218_; lean_object* v___y_4219_; uint8_t v___y_4220_; uint8_t v___y_4244_; lean_object* v___y_4245_; lean_object* v___y_4246_; lean_object* v___y_4247_; lean_object* v___y_4248_; lean_object* v___y_4249_; lean_object* v___y_4264_; lean_object* v___y_4265_; lean_object* v___y_4266_; lean_object* v___y_4267_; lean_object* v___y_4296_; lean_object* v___y_4297_; lean_object* v___y_4298_; lean_object* v___y_4299_; lean_object* v___y_4312_; lean_object* v___y_4313_; lean_object* v___y_4314_; lean_object* v___y_4315_; lean_object* v_numParams_4316_; lean_object* v___y_4317_; lean_object* v___y_4318_; lean_object* v___y_4319_; lean_object* v___y_4320_; lean_object* v_f_4339_; lean_object* v_args_4340_; lean_object* v___y_4341_; lean_object* v___y_4342_; lean_object* v___y_4343_; lean_object* v___y_4344_; lean_object* v___y_4425_; uint8_t v___y_4426_; 
lean_inc_ref(v_expectedType_4118_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_expectedType_4118_, v___y_4127_, v___y_4128_, v___y_4129_, v___y_4130_);
v___y_4425_ = _res.v0;
v___y_4426_ = _res.v1;
}
if (v___y_4426_ == 0)
{
uint8_t v___x_4427_; 
v___x_4427_ = lean_unbox(v___y_4425_);
lean_dec(v___y_4425_);
if (v___x_4427_ == 0)
{
lean_object* v___x_4428_; 
v___x_4428_ = l_Lean_Expr_getAppFn(v_inst_4119_);
if (lean_ptr_tag(v___x_4428_) == 4)
{
lean_object* v_declName_4429_; lean_object* v___y_4430_; uint8_t v___y_4431_; 
v_declName_4429_ = lean_ctor_get(v___x_4428_, 0);
lean_inc(v_declName_4429_);
lean_dec_ref_known(v___x_4428_, 2);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14(v_declName_4429_, v_isMeta_4117_, v___y_4127_, v___y_4128_, v___y_4129_, v___y_4130_);
v___y_4430_ = _res.v0;
v___y_4431_ = _res.v1;
}
if (v___y_4431_ == 0)
{
lean_dec(v___y_4430_);
goto v___jp_4415_;
}
else
{
uint8_t v_tag_4432_; 
lean_dec(v_val_4125_);
lean_dec(v_cls_4123_);
lean_dec_ref(v___f_4122_);
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
v_tag_4432_ = 1;
struct lean_results_1 _res = {v___y_4430_, v_tag_4432_};
return _res;
}
}
else
{
lean_dec_ref(v___x_4428_);
goto v___jp_4415_;
}
}
else
{
lean_object* v___x_4433_; lean_object* v___x_4434_; uint8_t v___x_4435_; 
lean_dec(v_val_4125_);
lean_dec(v_cls_4123_);
lean_dec_ref(v___f_4122_);
v___x_4433_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4129_);
v___x_4434_ = l_Lean_Meta_backward_inferInstanceAs_wrap_instances;
v___x_4435_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_4433_, v___x_4434_);
lean_dec_ref(v___x_4433_);
if (v___x_4435_ == 0)
{
lean_object* v___x_4436_; uint8_t v_tag_4437_; 
lean_dec_ref(v_expectedType_4118_);
v___x_4436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4436_, 0, v_inst_4119_);
v_tag_4437_ = 0;
struct lean_results_1 _res = {v___x_4436_, v_tag_4437_};
return _res;
}
else
{
lean_object* v___x_4438_; lean_object* v___y_4439_; uint8_t v___y_4440_; 
v___x_4438_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxTheorem(v_expectedType_4118_, v_inst_4119_, v___x_4120_, v___x_4438_, v___x_4120_, v___y_4127_, v___y_4128_, v___y_4129_, v___y_4130_);
v___y_4439_ = _res.v0;
v___y_4440_ = _res.v1;
}
if (v___y_4440_ == 0)
{
lean_object* v___x_4441_; uint8_t v_tag_4442_; 
v___x_4441_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4441_, 0, v___y_4439_);
v_tag_4442_ = 0;
struct lean_results_1 _res = {v___x_4441_, v_tag_4442_};
return _res;
}
else
{
uint8_t v_tag_4443_; 
v_tag_4443_ = 1;
struct lean_results_1 _res = {v___y_4439_, v_tag_4443_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4444_; 
lean_dec(v_val_4125_);
lean_dec(v_cls_4123_);
lean_dec_ref(v___f_4122_);
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
v_tag_4444_ = 1;
struct lean_results_1 _res = {v___y_4425_, v_tag_4444_};
return _res;
}
v___jp_4132_:
{
lean_object* v___y_4137_; uint8_t v___y_4138_; 
{
struct lean_results_1 _res = l_Lean_enableRealizationsForConst(v___y_4134_, v___y_4135_, v___y_4136_);
v___y_4137_ = _res.v0;
v___y_4138_ = _res.v1;
}
if (v___y_4138_ == 0)
{
lean_object* v___x_4139_; uint8_t v_tag_4140_; 
lean_dec(v___y_4137_);
v___x_4139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4139_, 0, v___y_4133_);
v_tag_4140_ = 0;
struct lean_results_1 _res = {v___x_4139_, v_tag_4140_};
return _res;
}
else
{
uint8_t v_tag_4141_; 
lean_dec_ref(v___y_4133_);
v_tag_4141_ = 1;
struct lean_results_1 _res = {v___y_4137_, v_tag_4141_};
return _res;
}
}
v___jp_4142_:
{
if (v_compile_4115_ == 0)
{
v___y_4133_ = v___y_4143_;
v___y_4134_ = v___y_4144_;
v___y_4135_ = v___y_4145_;
v___y_4136_ = v___y_4146_;
goto v___jp_4132_;
}
else
{
lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___y_4150_; uint8_t v___y_4151_; 
v___x_4147_ = lean_unsigned_to_nat(1u);
v___x_4148_ = lean_mk_empty_array_with_capacity(v___x_4147_);
lean_inc(v___y_4144_);
v___x_4149_ = lean_array_push(v___x_4148_, v___y_4144_);
{
struct lean_results_1 _res = l_Lean_compileDecls(v___x_4149_, v_logCompileErrors_4116_, v___y_4145_, v___y_4146_);
v___y_4150_ = _res.v0;
v___y_4151_ = _res.v1;
}
if (v___y_4151_ == 0)
{
lean_dec(v___y_4150_);
v___y_4133_ = v___y_4143_;
v___y_4134_ = v___y_4144_;
v___y_4135_ = v___y_4145_;
v___y_4136_ = v___y_4146_;
goto v___jp_4132_;
}
else
{
uint8_t v_tag_4152_; 
lean_dec(v___y_4144_);
lean_dec_ref(v___y_4143_);
v_tag_4152_ = 1;
struct lean_results_1 _res = {v___y_4150_, v_tag_4152_};
return _res;
}
}
}
v___jp_4153_:
{
lean_object* v___y_4160_; uint8_t v___y_4161_; 
lean_inc(v___y_4158_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg(v___y_4158_, v___y_4159_, v___y_4157_, v___y_4156_);
v___y_4160_ = _res.v0;
v___y_4161_ = _res.v1;
}
if (v___y_4161_ == 0)
{
lean_dec(v___y_4160_);
if (v_isMeta_4117_ == 0)
{
v___y_4143_ = v___y_4155_;
v___y_4144_ = v___y_4158_;
v___y_4145_ = v___y_4154_;
v___y_4146_ = v___y_4156_;
goto v___jp_4142_;
}
else
{
lean_object* v___x_4162_; lean_object* v_env_4163_; lean_object* v_nextMacroScope_4164_; lean_object* v_ngen_4165_; lean_object* v_auxDeclNGen_4166_; lean_object* v_traceState_4167_; lean_object* v_recordedDeps_4168_; lean_object* v_messages_4169_; lean_object* v_infoState_4170_; lean_object* v_snapshotTasks_4171_; lean_object* v___x_4173_; uint8_t v_isShared_4174_; uint8_t v_isSharedCheck_4196_; 
v___x_4162_ = lean_st_ref_take(v___y_4156_);
v_env_4163_ = lean_ctor_get(v___x_4162_, 0);
v_nextMacroScope_4164_ = lean_ctor_get(v___x_4162_, 1);
v_ngen_4165_ = lean_ctor_get(v___x_4162_, 2);
v_auxDeclNGen_4166_ = lean_ctor_get(v___x_4162_, 3);
v_traceState_4167_ = lean_ctor_get(v___x_4162_, 4);
v_recordedDeps_4168_ = lean_ctor_get(v___x_4162_, 6);
v_messages_4169_ = lean_ctor_get(v___x_4162_, 7);
v_infoState_4170_ = lean_ctor_get(v___x_4162_, 8);
v_snapshotTasks_4171_ = lean_ctor_get(v___x_4162_, 9);
v_isSharedCheck_4196_ = !lean_is_exclusive(v___x_4162_);
if (v_isSharedCheck_4196_ == 0)
{
lean_object* v_unused_4197_; 
v_unused_4197_ = lean_ctor_get(v___x_4162_, 5);
lean_dec(v_unused_4197_);
v___x_4173_ = v___x_4162_;
v_isShared_4174_ = v_isSharedCheck_4196_;
goto v_resetjp_4172_;
}
else
{
lean_inc(v_snapshotTasks_4171_);
lean_inc(v_infoState_4170_);
lean_inc(v_messages_4169_);
lean_inc(v_recordedDeps_4168_);
lean_inc(v_traceState_4167_);
lean_inc(v_auxDeclNGen_4166_);
lean_inc(v_ngen_4165_);
lean_inc(v_nextMacroScope_4164_);
lean_inc(v_env_4163_);
lean_dec(v___x_4162_);
v___x_4173_ = lean_box(0);
v_isShared_4174_ = v_isSharedCheck_4196_;
goto v_resetjp_4172_;
}
v_resetjp_4172_:
{
lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4178_; 
lean_inc(v___y_4158_);
v___x_4175_ = l_Lean_markMeta(v_env_4163_, v___y_4158_);
v___x_4176_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1);
if (v_isShared_4174_ == 0)
{
lean_ctor_set(v___x_4173_, 5, v___x_4176_);
lean_ctor_set(v___x_4173_, 0, v___x_4175_);
v___x_4178_ = v___x_4173_;
goto v_reusejp_4177_;
}
else
{
lean_object* v_reuseFailAlloc_4195_; 
v_reuseFailAlloc_4195_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4195_, 0, v___x_4175_);
lean_ctor_set(v_reuseFailAlloc_4195_, 1, v_nextMacroScope_4164_);
lean_ctor_set(v_reuseFailAlloc_4195_, 2, v_ngen_4165_);
lean_ctor_set(v_reuseFailAlloc_4195_, 3, v_auxDeclNGen_4166_);
lean_ctor_set(v_reuseFailAlloc_4195_, 4, v_traceState_4167_);
lean_ctor_set(v_reuseFailAlloc_4195_, 5, v___x_4176_);
lean_ctor_set(v_reuseFailAlloc_4195_, 6, v_recordedDeps_4168_);
lean_ctor_set(v_reuseFailAlloc_4195_, 7, v_messages_4169_);
lean_ctor_set(v_reuseFailAlloc_4195_, 8, v_infoState_4170_);
lean_ctor_set(v_reuseFailAlloc_4195_, 9, v_snapshotTasks_4171_);
v___x_4178_ = v_reuseFailAlloc_4195_;
goto v_reusejp_4177_;
}
v_reusejp_4177_:
{
lean_object* v___x_4179_; lean_object* v___x_4180_; lean_object* v_mctx_4181_; lean_object* v_zetaDeltaFVarIds_4182_; lean_object* v_postponed_4183_; lean_object* v_diag_4184_; lean_object* v___x_4186_; uint8_t v_isShared_4187_; uint8_t v_isSharedCheck_4193_; 
v___x_4179_ = lean_st_ref_put(v___y_4156_, v___x_4178_);
v___x_4180_ = lean_st_ref_take(v___y_4157_);
v_mctx_4181_ = lean_ctor_get(v___x_4180_, 0);
v_zetaDeltaFVarIds_4182_ = lean_ctor_get(v___x_4180_, 2);
v_postponed_4183_ = lean_ctor_get(v___x_4180_, 3);
v_diag_4184_ = lean_ctor_get(v___x_4180_, 4);
v_isSharedCheck_4193_ = !lean_is_exclusive(v___x_4180_);
if (v_isSharedCheck_4193_ == 0)
{
lean_object* v_unused_4194_; 
v_unused_4194_ = lean_ctor_get(v___x_4180_, 1);
lean_dec(v_unused_4194_);
v___x_4186_ = v___x_4180_;
v_isShared_4187_ = v_isSharedCheck_4193_;
goto v_resetjp_4185_;
}
else
{
lean_inc(v_diag_4184_);
lean_inc(v_postponed_4183_);
lean_inc(v_zetaDeltaFVarIds_4182_);
lean_inc(v_mctx_4181_);
lean_dec(v___x_4180_);
v___x_4186_ = lean_box(0);
v_isShared_4187_ = v_isSharedCheck_4193_;
goto v_resetjp_4185_;
}
v_resetjp_4185_:
{
lean_object* v___x_4188_; lean_object* v___x_4190_; 
v___x_4188_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6);
if (v_isShared_4187_ == 0)
{
lean_ctor_set(v___x_4186_, 1, v___x_4188_);
v___x_4190_ = v___x_4186_;
goto v_reusejp_4189_;
}
else
{
lean_object* v_reuseFailAlloc_4192_; 
v_reuseFailAlloc_4192_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4192_, 0, v_mctx_4181_);
lean_ctor_set(v_reuseFailAlloc_4192_, 1, v___x_4188_);
lean_ctor_set(v_reuseFailAlloc_4192_, 2, v_zetaDeltaFVarIds_4182_);
lean_ctor_set(v_reuseFailAlloc_4192_, 3, v_postponed_4183_);
lean_ctor_set(v_reuseFailAlloc_4192_, 4, v_diag_4184_);
v___x_4190_ = v_reuseFailAlloc_4192_;
goto v_reusejp_4189_;
}
v_reusejp_4189_:
{
lean_object* v___x_4191_; 
v___x_4191_ = lean_st_ref_put(v___y_4157_, v___x_4190_);
v___y_4143_ = v___y_4155_;
v___y_4144_ = v___y_4158_;
v___y_4145_ = v___y_4154_;
v___y_4146_ = v___y_4156_;
goto v___jp_4142_;
}
}
}
}
}
}
else
{
uint8_t v_tag_4198_; 
lean_dec(v___y_4158_);
lean_dec_ref(v___y_4155_);
v_tag_4198_ = 1;
struct lean_results_1 _res = {v___y_4160_, v_tag_4198_};
return _res;
}
}
v___jp_4199_:
{
if (lean_ptr_tag(v___y_4205_) == 0)
{
lean_object* v_a_4206_; uint8_t v___x_4207_; 
v_a_4206_ = lean_ctor_get(v___y_4205_, 0);
lean_inc(v_a_4206_);
lean_dec_ref_known(v___y_4205_, 1);
v___x_4207_ = lean_unbox(v_a_4206_);
lean_dec(v_a_4206_);
if (v___x_4207_ == 0)
{
uint8_t v___x_4208_; 
v___x_4208_ = 1;
v___y_4154_ = v___y_4200_;
v___y_4155_ = v___y_4201_;
v___y_4156_ = v___y_4203_;
v___y_4157_ = v___y_4202_;
v___y_4158_ = v___y_4204_;
v___y_4159_ = v___x_4208_;
goto v___jp_4153_;
}
else
{
uint8_t v___x_4209_; 
v___x_4209_ = 3;
v___y_4154_ = v___y_4200_;
v___y_4155_ = v___y_4201_;
v___y_4156_ = v___y_4203_;
v___y_4157_ = v___y_4202_;
v___y_4158_ = v___y_4204_;
v___y_4159_ = v___x_4209_;
goto v___jp_4153_;
}
}
else
{
lean_object* v_a_4210_; uint8_t v_tag_4211_; 
lean_dec(v___y_4204_);
lean_dec_ref(v___y_4201_);
v_a_4210_ = lean_ctor_get(v___y_4205_, 0);
lean_inc(v_a_4210_);
lean_dec_ref_known(v___y_4205_, 1);
v_tag_4211_ = 1;
struct lean_results_1 _res = {v_a_4210_, v_tag_4211_};
return _res;
}
}
v___jp_4212_:
{
lean_object* v___y_4221_; uint8_t v___y_4222_; 
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(v___y_4217_, v___y_4220_, v___y_4216_, v___y_4215_, v___y_4213_, v___y_4214_);
v___y_4221_ = _res.v0;
v___y_4222_ = _res.v1;
}
if (v___y_4222_ == 0)
{
lean_object* v___x_4223_; uint8_t v_transparency_4224_; uint8_t v___x_4225_; uint8_t v___x_4226_; 
v___x_4223_ = l_Lean_Meta_Context_config(v___y_4216_);
v_transparency_4224_ = lean_ctor_get_uint8(v___x_4223_, 9);
lean_dec_ref(v___x_4223_);
v___x_4225_ = 5;
v___x_4226_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4224_, v___x_4225_);
if (v___x_4226_ == 0)
{
lean_object* v_keyedConfig_4227_; uint8_t v_trackZetaDelta_4228_; lean_object* v_zetaDeltaSet_4229_; lean_object* v_lctx_4230_; lean_object* v_localInstances_4231_; lean_object* v_defEqCtx_x3f_4232_; lean_object* v_synthPendingDepth_4233_; lean_object* v_customCanUnfoldPredicate_x3f_4234_; uint8_t v_univApprox_4235_; uint8_t v_inTypeClassResolution_4236_; uint8_t v_cacheInferType_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; 
v_keyedConfig_4227_ = lean_ctor_get(v___y_4216_, 0);
v_trackZetaDelta_4228_ = lean_ctor_get_uint8(v___y_4216_, sizeof(void*)*7);
v_zetaDeltaSet_4229_ = lean_ctor_get(v___y_4216_, 1);
v_lctx_4230_ = lean_ctor_get(v___y_4216_, 2);
v_localInstances_4231_ = lean_ctor_get(v___y_4216_, 3);
v_defEqCtx_x3f_4232_ = lean_ctor_get(v___y_4216_, 4);
v_synthPendingDepth_4233_ = lean_ctor_get(v___y_4216_, 5);
v_customCanUnfoldPredicate_x3f_4234_ = lean_ctor_get(v___y_4216_, 6);
v_univApprox_4235_ = lean_ctor_get_uint8(v___y_4216_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4236_ = lean_ctor_get_uint8(v___y_4216_, sizeof(void*)*7 + 2);
v_cacheInferType_4237_ = lean_ctor_get_uint8(v___y_4216_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_4227_);
v___x_4238_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4225_, v_keyedConfig_4227_);
lean_inc(v_customCanUnfoldPredicate_x3f_4234_);
lean_inc(v_synthPendingDepth_4233_);
lean_inc(v_defEqCtx_x3f_4232_);
lean_inc_ref(v_localInstances_4231_);
lean_inc_ref(v_lctx_4230_);
lean_inc(v_zetaDeltaSet_4229_);
v___x_4239_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4239_, 0, v___x_4238_);
lean_ctor_set(v___x_4239_, 1, v_zetaDeltaSet_4229_);
lean_ctor_set(v___x_4239_, 2, v_lctx_4230_);
lean_ctor_set(v___x_4239_, 3, v_localInstances_4231_);
lean_ctor_set(v___x_4239_, 4, v_defEqCtx_x3f_4232_);
lean_ctor_set(v___x_4239_, 5, v_synthPendingDepth_4233_);
lean_ctor_set(v___x_4239_, 6, v_customCanUnfoldPredicate_x3f_4234_);
lean_ctor_set_uint8(v___x_4239_, sizeof(void*)*7, v_trackZetaDelta_4228_);
lean_ctor_set_uint8(v___x_4239_, sizeof(void*)*7 + 1, v_univApprox_4235_);
lean_ctor_set_uint8(v___x_4239_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4236_);
lean_ctor_set_uint8(v___x_4239_, sizeof(void*)*7 + 3, v_cacheInferType_4237_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4118_, v___y_4219_, v___x_4239_, v___y_4215_, v___y_4213_, v___y_4214_);
v___x_4240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4240_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4239_, 7);
v___y_4200_ = v___y_4213_;
v___y_4201_ = v___y_4221_;
v___y_4202_ = v___y_4215_;
v___y_4203_ = v___y_4214_;
v___y_4204_ = v___y_4218_;
v___y_4205_ = v___x_4240_;
goto v___jp_4199_;
}
else
{
lean_object* v___x_4241_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4118_, v___y_4219_, v___y_4216_, v___y_4215_, v___y_4213_, v___y_4214_);
v___x_4241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4241_, 0, _res.v0);
}
v___y_4200_ = v___y_4213_;
v___y_4201_ = v___y_4221_;
v___y_4202_ = v___y_4215_;
v___y_4203_ = v___y_4214_;
v___y_4204_ = v___y_4218_;
v___y_4205_ = v___x_4241_;
goto v___jp_4199_;
}
}
else
{
uint8_t v_tag_4242_; 
lean_dec_ref(v___y_4219_);
lean_dec(v___y_4218_);
lean_dec_ref(v_expectedType_4118_);
v_tag_4242_ = 1;
struct lean_results_1 _res = {v___y_4221_, v_tag_4242_};
return _res;
}
}
v___jp_4243_:
{
lean_object* v___x_4250_; lean_object* v___x_4251_; uint8_t v___x_4252_; 
v___x_4250_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4248_);
v___x_4251_ = l_Lean_Meta_backward_inferInstanceAs_wrap_instances;
v___x_4252_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_4250_, v___x_4251_);
lean_dec_ref(v___x_4250_);
if (v___x_4252_ == 0)
{
lean_object* v___x_4253_; uint8_t v_tag_4254_; 
lean_dec_ref(v___y_4245_);
lean_dec_ref(v_expectedType_4118_);
v___x_4253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4253_, 0, v_inst_4119_);
v_tag_4254_ = 0;
struct lean_results_1 _res = {v___x_4253_, v_tag_4254_};
return _res;
}
else
{
lean_object* v___x_4255_; lean_object* v___y_4256_; uint8_t v___y_4257_; 
v___x_4255_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__1));
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg(v___x_4255_, v___y_4249_);
v___y_4256_ = _res.v0;
v___y_4257_ = _res.v1;
}
if (v___y_4257_ == 0)
{
lean_object* v___x_4258_; lean_object* v___x_4259_; lean_object* v___x_4260_; lean_object* v___x_4261_; 
v___x_4258_ = lean_box(v___y_4244_);
v___x_4259_ = lean_box(v___y_4244_);
v___x_4260_ = lean_box(v___x_4120_);
lean_inc_ref(v_expectedType_4118_);
lean_inc(v___y_4256_);
v___x_4261_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxDefinition___boxed), 11, 6);
lean_closure_set(v___x_4261_, 0, v___y_4256_);
lean_closure_set(v___x_4261_, 1, v_expectedType_4118_);
lean_closure_set(v___x_4261_, 2, v_inst_4119_);
lean_closure_set(v___x_4261_, 3, v___x_4258_);
lean_closure_set(v___x_4261_, 4, v___x_4259_);
lean_closure_set(v___x_4261_, 5, v___x_4260_);
if (v_exposeAux_4121_ == 0)
{
v___y_4213_ = v___y_4248_;
v___y_4214_ = v___y_4249_;
v___y_4215_ = v___y_4247_;
v___y_4216_ = v___y_4246_;
v___y_4217_ = v___x_4261_;
v___y_4218_ = v___y_4256_;
v___y_4219_ = v___y_4245_;
v___y_4220_ = v___x_4252_;
goto v___jp_4212_;
}
else
{
v___y_4213_ = v___y_4248_;
v___y_4214_ = v___y_4249_;
v___y_4215_ = v___y_4247_;
v___y_4216_ = v___y_4246_;
v___y_4217_ = v___x_4261_;
v___y_4218_ = v___y_4256_;
v___y_4219_ = v___y_4245_;
v___y_4220_ = v___y_4244_;
goto v___jp_4212_;
}
}
else
{
uint8_t v_tag_4262_; 
lean_dec_ref(v___y_4245_);
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
v_tag_4262_ = 1;
struct lean_results_1 _res = {v___y_4256_, v_tag_4262_};
return _res;
}
}
}
v___jp_4263_:
{
lean_object* v___x_4268_; 
lean_inc_ref(v_inst_4119_);
v___x_4268_ = lean_infer_type(v_inst_4119_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_);
if (lean_ptr_tag(v___x_4268_) == 0)
{
lean_object* v_a_4269_; lean_object* v___x_4271_; uint8_t v_isShared_4272_; uint8_t v_isSharedCheck_4292_; 
v_a_4269_ = lean_ctor_get(v___x_4268_, 0);
v_isSharedCheck_4292_ = !lean_is_exclusive(v___x_4268_);
if (v_isSharedCheck_4292_ == 0)
{
v___x_4271_ = v___x_4268_;
v_isShared_4272_ = v_isSharedCheck_4292_;
goto v_resetjp_4270_;
}
else
{
lean_inc(v_a_4269_);
lean_dec(v___x_4268_);
v___x_4271_ = lean_box(0);
v_isShared_4272_ = v_isSharedCheck_4292_;
goto v_resetjp_4270_;
}
v_resetjp_4270_:
{
lean_object* v___y_4273_; uint8_t v___y_4274_; 
lean_inc(v_a_4269_);
lean_inc_ref(v_expectedType_4118_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4118_, v_a_4269_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_);
v___y_4273_ = _res.v0;
v___y_4274_ = _res.v1;
}
if (v___y_4274_ == 0)
{
uint8_t v___x_4275_; 
v___x_4275_ = lean_unbox(v___y_4273_);
if (v___x_4275_ == 0)
{
lean_object* v___x_4276_; lean_object* v___x_4277_; uint8_t v___x_4278_; 
lean_del_object(v___x_4271_);
v___x_4276_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4266_);
v___x_4277_ = l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances;
v___x_4278_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_4276_, v___x_4277_);
lean_dec_ref(v___x_4276_);
if (v___x_4278_ == 0)
{
uint8_t v___x_4279_; 
v___x_4279_ = lean_unbox(v___y_4273_);
lean_dec(v___y_4273_);
v___y_4244_ = v___x_4279_;
v___y_4245_ = v_a_4269_;
v___y_4246_ = v___y_4264_;
v___y_4247_ = v___y_4265_;
v___y_4248_ = v___y_4266_;
v___y_4249_ = v___y_4267_;
goto v___jp_4243_;
}
else
{
lean_object* v___y_4280_; uint8_t v___y_4281_; 
lean_inc_ref(v_inst_4119_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f(v_inst_4119_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_);
v___y_4280_ = _res.v0;
v___y_4281_ = _res.v1;
}
if (v___y_4281_ == 0)
{
if (lean_obj_tag(v___y_4280_) == 1)
{
lean_object* v_val_4282_; lean_object* v___y_4283_; uint8_t v___y_4284_; 
v_val_4282_ = lean_ctor_get(v___y_4280_, 0);
lean_inc(v_val_4282_);
lean_dec_ref_known(v___y_4280_, 1);
lean_inc_ref(v_expectedType_4118_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(v_compile_4115_, v_logCompileErrors_4116_, v_isMeta_4117_, v_exposeAux_4121_, v_val_4282_, v_expectedType_4118_, v___x_4120_, v___y_4264_, v___y_4265_, v___y_4266_, v___y_4267_);
v___y_4283_ = _res.v0;
v___y_4284_ = _res.v1;
}
if (v___y_4284_ == 0)
{
if (lean_obj_tag(v___y_4283_) == 1)
{
lean_dec(v___y_4273_);
lean_dec(v_a_4269_);
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
struct lean_results_1 _res = {v___y_4283_, v___y_4284_};
return _res;
}
else
{
uint8_t v___x_4285_; 
lean_dec(v___y_4283_);
v___x_4285_ = lean_unbox(v___y_4273_);
lean_dec(v___y_4273_);
v___y_4244_ = v___x_4285_;
v___y_4245_ = v_a_4269_;
v___y_4246_ = v___y_4264_;
v___y_4247_ = v___y_4265_;
v___y_4248_ = v___y_4266_;
v___y_4249_ = v___y_4267_;
goto v___jp_4243_;
}
}
else
{
lean_dec(v___y_4273_);
lean_dec(v_a_4269_);
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
struct lean_results_1 _res = {v___y_4283_, v___y_4284_};
return _res;
}
}
else
{
uint8_t v___x_4286_; 
lean_dec(v___y_4280_);
v___x_4286_ = lean_unbox(v___y_4273_);
lean_dec(v___y_4273_);
v___y_4244_ = v___x_4286_;
v___y_4245_ = v_a_4269_;
v___y_4246_ = v___y_4264_;
v___y_4247_ = v___y_4265_;
v___y_4248_ = v___y_4266_;
v___y_4249_ = v___y_4267_;
goto v___jp_4243_;
}
}
else
{
lean_dec(v___y_4273_);
lean_dec(v_a_4269_);
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
struct lean_results_1 _res = {v___y_4280_, v___y_4281_};
return _res;
}
}
}
else
{
lean_object* v___x_4288_; 
lean_dec(v___y_4273_);
lean_dec(v_a_4269_);
lean_dec_ref(v_expectedType_4118_);
if (v_isShared_4272_ == 0)
{
lean_ctor_set_tag(v___x_4271_, 1);
lean_ctor_set(v___x_4271_, 0, v_inst_4119_);
v___x_4288_ = v___x_4271_;
goto v_reusejp_4287_;
}
else
{
lean_object* v_reuseFailAlloc_4290_; 
v_reuseFailAlloc_4290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4290_, 0, v_inst_4119_);
v___x_4288_ = v_reuseFailAlloc_4290_;
goto v_reusejp_4287_;
}
v_reusejp_4287_:
{
uint8_t v_tag_4289_; 
v_tag_4289_ = 0;
struct lean_results_1 _res = {v___x_4288_, v_tag_4289_};
return _res;
}
}
}
else
{
uint8_t v_tag_4291_; 
lean_del_object(v___x_4271_);
lean_dec(v_a_4269_);
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
v_tag_4291_ = 1;
struct lean_results_1 _res = {v___y_4273_, v_tag_4291_};
return _res;
}
}
}
else
{
lean_object* v_a_4293_; uint8_t v_tag_4294_; 
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
v_a_4293_ = lean_ctor_get(v___x_4268_, 0);
lean_inc(v_a_4293_);
lean_dec_ref_known(v___x_4268_, 1);
v_tag_4294_ = 1;
struct lean_results_1 _res = {v_a_4293_, v_tag_4294_};
return _res;
}
}
v___jp_4295_:
{
lean_object* v___x_4300_; 
lean_inc(v___y_4299_);
lean_inc_ref(v___y_4298_);
lean_inc(v___y_4297_);
lean_inc_ref(v___y_4296_);
v___x_4300_ = lean_apply_5(v___f_4122_, v___y_4296_, v___y_4297_, v___y_4298_, v___y_4299_, lean_box(0));
if (lean_ptr_tag(v___x_4300_) == 0)
{
lean_object* v_a_4301_; uint8_t v___x_4302_; 
v_a_4301_ = lean_ctor_get(v___x_4300_, 0);
lean_inc(v_a_4301_);
lean_dec_ref_known(v___x_4300_, 1);
v___x_4302_ = lean_unbox(v_a_4301_);
lean_dec(v_a_4301_);
if (v___x_4302_ == 0)
{
lean_dec(v_cls_4123_);
v___y_4264_ = v___y_4296_;
v___y_4265_ = v___y_4297_;
v___y_4266_ = v___y_4298_;
v___y_4267_ = v___y_4299_;
goto v___jp_4263_;
}
else
{
lean_object* v___x_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; lean_object* v___y_4306_; uint8_t v___y_4307_; 
v___x_4303_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1);
lean_inc_ref(v_inst_4119_);
v___x_4304_ = l_Lean_MessageData_ofExpr(v_inst_4119_);
v___x_4305_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4305_, 0, v___x_4303_);
lean_ctor_set(v___x_4305_, 1, v___x_4304_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_4123_, v___x_4305_, v___y_4296_, v___y_4297_, v___y_4298_, v___y_4299_);
v___y_4306_ = _res.v0;
v___y_4307_ = _res.v1;
}
if (v___y_4307_ == 0)
{
lean_dec(v___y_4306_);
v___y_4264_ = v___y_4296_;
v___y_4265_ = v___y_4297_;
v___y_4266_ = v___y_4298_;
v___y_4267_ = v___y_4299_;
goto v___jp_4263_;
}
else
{
uint8_t v_tag_4308_; 
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
v_tag_4308_ = 1;
struct lean_results_1 _res = {v___y_4306_, v_tag_4308_};
return _res;
}
}
}
else
{
lean_object* v_a_4309_; uint8_t v_tag_4310_; 
lean_dec(v_cls_4123_);
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
v_a_4309_ = lean_ctor_get(v___x_4300_, 0);
lean_inc(v_a_4309_);
lean_dec_ref_known(v___x_4300_, 1);
v_tag_4310_ = 1;
struct lean_results_1 _res = {v_a_4309_, v_tag_4310_};
return _res;
}
}
v___jp_4311_:
{
lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___y_4324_; uint8_t v___y_4325_; 
v___x_4321_ = lean_box(0);
v___x_4322_ = lean_box(v_isEta_4124_);
v___x_4323_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4323_, 0, v___x_4321_);
lean_ctor_set(v___x_4323_, 1, v___x_4322_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg(v___y_4314_, v___y_4313_, v___y_4315_, v_compile_4115_, v_logCompileErrors_4116_, v_isMeta_4117_, v___x_4120_, v_exposeAux_4121_, v_val_4125_, v_expectedType_4118_, v_numParams_4316_, v___x_4323_, v___y_4317_, v___y_4318_, v___y_4319_, v___y_4320_);
v___y_4324_ = _res.v0;
v___y_4325_ = _res.v1;
}
lean_dec_ref(v___y_4315_);
lean_dec(v___y_4314_);
if (v___y_4325_ == 0)
{
lean_object* v_fst_4326_; 
v_fst_4326_ = lean_ctor_get(v___y_4324_, 0);
lean_inc(v_fst_4326_);
lean_dec(v___y_4324_);
if (!lean_is_scalar(v_fst_4326_))
{
lean_object* v_val_4335_; uint8_t v_tag_4336_; 
lean_dec_ref(v___y_4313_);
lean_dec_ref(v___y_4312_);
v_val_4335_ = lean_ctor_get(v_fst_4326_, 0);
lean_inc(v_val_4335_);
lean_dec_ref_known(v_fst_4326_, 1);
v_tag_4336_ = 0;
struct lean_results_1 _res = {v_val_4335_, v_tag_4336_};
return _res;
}
else
{
size_t v_sz_4327_; size_t v___x_4328_; lean_object* v___y_4329_; uint8_t v___y_4330_; 
v_sz_4327_ = lean_array_size(v___y_4313_);
v___x_4328_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__9(v_sz_4327_, v___x_4328_, v___y_4313_, v___y_4317_, v___y_4318_, v___y_4319_, v___y_4320_);
v___y_4329_ = _res.v0;
v___y_4330_ = _res.v1;
}
if (v___y_4330_ == 0)
{
lean_object* v___x_4331_; lean_object* v___x_4332_; uint8_t v_tag_4333_; 
v___x_4331_ = l_Lean_mkAppN(v___y_4312_, v___y_4329_);
lean_dec(v___y_4329_);
v___x_4332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4332_, 0, v___x_4331_);
v_tag_4333_ = 0;
struct lean_results_1 _res = {v___x_4332_, v_tag_4333_};
return _res;
}
else
{
uint8_t v_tag_4334_; 
lean_dec_ref(v___y_4312_);
v_tag_4334_ = 1;
struct lean_results_1 _res = {v___y_4329_, v_tag_4334_};
return _res;
}
}
}
else
{
uint8_t v_tag_4337_; 
lean_dec_ref(v___y_4313_);
lean_dec_ref(v___y_4312_);
v_tag_4337_ = 1;
struct lean_results_1 _res = {v___y_4324_, v_tag_4337_};
return _res;
}
}
v___jp_4338_:
{
lean_object* v___x_4345_; 
v___x_4345_ = l_Lean_Expr_constName_x3f(v_f_4339_);
if (!lean_is_scalar(v___x_4345_))
{
lean_object* v_val_4346_; lean_object* v___y_4347_; uint8_t v___y_4348_; 
v_val_4346_ = lean_ctor_get(v___x_4345_, 0);
lean_inc(v_val_4346_);
lean_dec_ref_known(v___x_4345_, 1);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7(v_val_4346_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_);
v___y_4347_ = _res.v0;
v___y_4348_ = _res.v1;
}
if (v___y_4348_ == 0)
{
if (lean_obj_tag(v___y_4347_) == 6)
{
lean_object* v_val_4349_; lean_object* v___x_4350_; 
lean_dec(v_cls_4123_);
lean_dec_ref(v___f_4122_);
lean_dec_ref(v_inst_4119_);
v_val_4349_ = lean_ctor_get(v___y_4347_, 0);
lean_inc_ref(v_val_4349_);
lean_dec_ref_known(v___y_4347_, 1);
lean_inc_ref(v_f_4339_);
v___x_4350_ = lean_infer_type(v_f_4339_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_);
if (lean_ptr_tag(v___x_4350_) == 0)
{
lean_object* v_a_4351_; uint8_t v___x_4352_; lean_object* v___y_4353_; uint8_t v___y_4354_; 
v_a_4351_ = lean_ctor_get(v___x_4350_, 0);
lean_inc(v_a_4351_);
lean_dec_ref_known(v___x_4350_, 1);
v___x_4352_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_4351_, v___x_4352_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_);
v___y_4353_ = _res.v0;
v___y_4354_ = _res.v1;
}
if (v___y_4354_ == 0)
{
lean_object* v_snd_4355_; lean_object* v_fst_4356_; lean_object* v___x_4358_; uint8_t v_isShared_4359_; uint8_t v_isSharedCheck_4410_; 
v_snd_4355_ = lean_ctor_get(v___y_4353_, 1);
v_fst_4356_ = lean_ctor_get(v___y_4353_, 0);
v_isSharedCheck_4410_ = !lean_is_exclusive(v___y_4353_);
if (v_isSharedCheck_4410_ == 0)
{
v___x_4358_ = v___y_4353_;
v_isShared_4359_ = v_isSharedCheck_4410_;
goto v_resetjp_4357_;
}
else
{
lean_inc(v_snd_4355_);
lean_inc(v_fst_4356_);
lean_dec(v___y_4353_);
v___x_4358_ = lean_box(0);
v_isShared_4359_ = v_isSharedCheck_4410_;
goto v_resetjp_4357_;
}
v_resetjp_4357_:
{
lean_object* v_snd_4360_; lean_object* v___x_4362_; uint8_t v_isShared_4363_; uint8_t v_isSharedCheck_4408_; 
v_snd_4360_ = lean_ctor_get(v_snd_4355_, 1);
v_isSharedCheck_4408_ = !lean_is_exclusive(v_snd_4355_);
if (v_isSharedCheck_4408_ == 0)
{
lean_object* v_unused_4409_; 
v_unused_4409_ = lean_ctor_get(v_snd_4355_, 0);
lean_dec(v_unused_4409_);
v___x_4362_ = v_snd_4355_;
v_isShared_4363_ = v_isSharedCheck_4408_;
goto v_resetjp_4361_;
}
else
{
lean_inc(v_snd_4360_);
lean_dec(v_snd_4355_);
v___x_4362_ = lean_box(0);
v_isShared_4363_ = v_isSharedCheck_4408_;
goto v_resetjp_4361_;
}
v_resetjp_4361_:
{
lean_object* v___x_4364_; lean_object* v___x_4365_; uint8_t v___x_4366_; 
v___x_4364_ = lean_array_get_size(v_args_4340_);
v___x_4365_ = lean_array_get_size(v_fst_4356_);
v___x_4366_ = lean_nat_dec_eq(v___x_4364_, v___x_4365_);
if (v___x_4366_ == 0)
{
lean_object* v___x_4367_; lean_object* v___x_4368_; lean_object* v___x_4370_; 
lean_dec(v_snd_4360_);
lean_dec(v_fst_4356_);
lean_dec_ref(v_val_4349_);
lean_dec(v_val_4125_);
lean_dec_ref(v_expectedType_4118_);
v___x_4367_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3);
v___x_4368_ = l_Lean_MessageData_ofExpr(v_f_4339_);
if (v_isShared_4363_ == 0)
{
lean_ctor_set_tag(v___x_4362_, 8);
lean_ctor_set(v___x_4362_, 1, v___x_4368_);
lean_ctor_set(v___x_4362_, 0, v___x_4367_);
v___x_4370_ = v___x_4362_;
goto v_reusejp_4369_;
}
else
{
lean_object* v_reuseFailAlloc_4382_; 
v_reuseFailAlloc_4382_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4382_, 0, v___x_4367_);
lean_ctor_set(v_reuseFailAlloc_4382_, 1, v___x_4368_);
v___x_4370_ = v_reuseFailAlloc_4382_;
goto v_reusejp_4369_;
}
v_reusejp_4369_:
{
lean_object* v___x_4371_; lean_object* v___x_4373_; 
v___x_4371_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3);
if (v_isShared_4359_ == 0)
{
lean_ctor_set_tag(v___x_4358_, 8);
lean_ctor_set(v___x_4358_, 1, v___x_4371_);
lean_ctor_set(v___x_4358_, 0, v___x_4370_);
v___x_4373_ = v___x_4358_;
goto v_reusejp_4372_;
}
else
{
lean_object* v_reuseFailAlloc_4381_; 
v_reuseFailAlloc_4381_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4381_, 0, v___x_4370_);
lean_ctor_set(v_reuseFailAlloc_4381_, 1, v___x_4371_);
v___x_4373_ = v_reuseFailAlloc_4381_;
goto v_reusejp_4372_;
}
v_reusejp_4372_:
{
lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v___x_4376_; lean_object* v___x_4377_; lean_object* v___x_4378_; 
v___x_4374_ = lean_array_to_list(v_args_4340_);
v___x_4375_ = lean_box(0);
v___x_4376_ = l_List_mapTR_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__13(v___x_4374_, v___x_4375_);
v___x_4377_ = l_Lean_MessageData_ofList(v___x_4376_);
v___x_4378_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4378_, 0, v___x_4373_);
lean_ctor_set(v___x_4378_, 1, v___x_4377_);
return l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v___x_4378_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_);
}
}
}
else
{
lean_object* v___y_4383_; uint8_t v___y_4384_; 
lean_inc_ref(v_expectedType_4118_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4118_, v_snd_4360_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_);
v___y_4383_ = _res.v0;
v___y_4384_ = _res.v1;
}
if (v___y_4384_ == 0)
{
uint8_t v___x_4385_; 
v___x_4385_ = lean_unbox(v___y_4383_);
if (v___x_4385_ == 0)
{
lean_object* v_toConstantVal_4386_; lean_object* v_numParams_4387_; lean_object* v_name_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; lean_object* v___x_4392_; 
v_toConstantVal_4386_ = lean_ctor_get(v_val_4349_, 0);
lean_inc_ref(v_toConstantVal_4386_);
v_numParams_4387_ = lean_ctor_get(v_val_4349_, 3);
lean_inc(v_numParams_4387_);
lean_dec_ref(v_val_4349_);
v_name_4388_ = lean_ctor_get(v_toConstantVal_4386_, 0);
lean_inc(v_name_4388_);
lean_dec_ref(v_toConstantVal_4386_);
v___x_4389_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5);
lean_inc_ref(v_expectedType_4118_);
v___x_4390_ = l_Lean_MessageData_ofExpr(v_expectedType_4118_);
if (v_isShared_4363_ == 0)
{
lean_ctor_set_tag(v___x_4362_, 8);
lean_ctor_set(v___x_4362_, 1, v___x_4390_);
lean_ctor_set(v___x_4362_, 0, v___x_4389_);
v___x_4392_ = v___x_4362_;
goto v_reusejp_4391_;
}
else
{
lean_object* v_reuseFailAlloc_4405_; 
v_reuseFailAlloc_4405_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4405_, 0, v___x_4389_);
lean_ctor_set(v_reuseFailAlloc_4405_, 1, v___x_4390_);
v___x_4392_ = v_reuseFailAlloc_4405_;
goto v_reusejp_4391_;
}
v_reusejp_4391_:
{
lean_object* v___x_4393_; lean_object* v___x_4395_; 
v___x_4393_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7);
if (v_isShared_4359_ == 0)
{
lean_ctor_set_tag(v___x_4358_, 8);
lean_ctor_set(v___x_4358_, 1, v___x_4393_);
lean_ctor_set(v___x_4358_, 0, v___x_4392_);
v___x_4395_ = v___x_4358_;
goto v_reusejp_4394_;
}
else
{
lean_object* v_reuseFailAlloc_4404_; 
v_reuseFailAlloc_4404_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4404_, 0, v___x_4392_);
lean_ctor_set(v_reuseFailAlloc_4404_, 1, v___x_4393_);
v___x_4395_ = v_reuseFailAlloc_4404_;
goto v_reusejp_4394_;
}
v_reusejp_4394_:
{
uint8_t v___x_4396_; lean_object* v___x_4397_; lean_object* v___x_4398_; lean_object* v___x_4399_; lean_object* v___x_4400_; lean_object* v___y_4401_; uint8_t v___y_4402_; 
v___x_4396_ = lean_unbox(v___y_4383_);
lean_dec(v___y_4383_);
v___x_4397_ = l_Lean_MessageData_ofConstName(v_name_4388_, v___x_4396_);
v___x_4398_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4398_, 0, v___x_4395_);
lean_ctor_set(v___x_4398_, 1, v___x_4397_);
v___x_4399_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_4400_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4400_, 0, v___x_4398_);
lean_ctor_set(v___x_4400_, 1, v___x_4399_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v___x_4400_, v___y_4341_, v___y_4342_, v___y_4343_, v___y_4344_);
v___y_4401_ = _res.v0;
v___y_4402_ = _res.v1;
}
if (v___y_4402_ == 0)
{
lean_dec(v___y_4401_);
v___y_4312_ = v_f_4339_;
v___y_4313_ = v_fst_4356_;
v___y_4314_ = v___x_4364_;
v___y_4315_ = v_args_4340_;
v_numParams_4316_ = v_numParams_4387_;
v___y_4317_ = v___y_4341_;
v___y_4318_ = v___y_4342_;
v___y_4319_ = v___y_4343_;
v___y_4320_ = v___y_4344_;
goto v___jp_4311_;
}
else
{
uint8_t v_tag_4403_; 
lean_dec(v_numParams_4387_);
lean_dec(v_fst_4356_);
lean_dec_ref(v_args_4340_);
lean_dec_ref(v_f_4339_);
lean_dec(v_val_4125_);
lean_dec_ref(v_expectedType_4118_);
v_tag_4403_ = 1;
struct lean_results_1 _res = {v___y_4401_, v_tag_4403_};
return _res;
}
}
}
}
else
{
lean_object* v_numParams_4406_; 
lean_dec(v___y_4383_);
lean_del_object(v___x_4362_);
lean_del_object(v___x_4358_);
v_numParams_4406_ = lean_ctor_get(v_val_4349_, 3);
lean_inc(v_numParams_4406_);
lean_dec_ref(v_val_4349_);
v___y_4312_ = v_f_4339_;
v___y_4313_ = v_fst_4356_;
v___y_4314_ = v___x_4364_;
v___y_4315_ = v_args_4340_;
v_numParams_4316_ = v_numParams_4406_;
v___y_4317_ = v___y_4341_;
v___y_4318_ = v___y_4342_;
v___y_4319_ = v___y_4343_;
v___y_4320_ = v___y_4344_;
goto v___jp_4311_;
}
}
else
{
uint8_t v_tag_4407_; 
lean_del_object(v___x_4362_);
lean_del_object(v___x_4358_);
lean_dec(v_fst_4356_);
lean_dec_ref(v_val_4349_);
lean_dec_ref(v_args_4340_);
lean_dec_ref(v_f_4339_);
lean_dec(v_val_4125_);
lean_dec_ref(v_expectedType_4118_);
v_tag_4407_ = 1;
struct lean_results_1 _res = {v___y_4383_, v_tag_4407_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_4411_; 
lean_dec_ref(v_val_4349_);
lean_dec_ref(v_args_4340_);
lean_dec_ref(v_f_4339_);
lean_dec(v_val_4125_);
lean_dec_ref(v_expectedType_4118_);
v_tag_4411_ = 1;
struct lean_results_1 _res = {v___y_4353_, v_tag_4411_};
return _res;
}
}
else
{
lean_object* v_a_4412_; uint8_t v_tag_4413_; 
lean_dec_ref(v_val_4349_);
lean_dec_ref(v_args_4340_);
lean_dec_ref(v_f_4339_);
lean_dec(v_val_4125_);
lean_dec_ref(v_expectedType_4118_);
v_a_4412_ = lean_ctor_get(v___x_4350_, 0);
lean_inc(v_a_4412_);
lean_dec_ref_known(v___x_4350_, 1);
v_tag_4413_ = 1;
struct lean_results_1 _res = {v_a_4412_, v_tag_4413_};
return _res;
}
}
else
{
lean_dec(v___y_4347_);
lean_dec_ref(v_args_4340_);
lean_dec_ref(v_f_4339_);
lean_dec(v_val_4125_);
v___y_4296_ = v___y_4341_;
v___y_4297_ = v___y_4342_;
v___y_4298_ = v___y_4343_;
v___y_4299_ = v___y_4344_;
goto v___jp_4295_;
}
}
else
{
uint8_t v_tag_4414_; 
lean_dec_ref(v_args_4340_);
lean_dec_ref(v_f_4339_);
lean_dec(v_val_4125_);
lean_dec(v_cls_4123_);
lean_dec_ref(v___f_4122_);
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
v_tag_4414_ = 1;
struct lean_results_1 _res = {v___y_4347_, v_tag_4414_};
return _res;
}
}
else
{
lean_dec_ref(v_args_4340_);
lean_dec_ref(v_f_4339_);
lean_dec(v_val_4125_);
v___y_4296_ = v___y_4341_;
v___y_4297_ = v___y_4342_;
v___y_4298_ = v___y_4343_;
v___y_4299_ = v___y_4344_;
goto v___jp_4295_;
}
}
v___jp_4415_:
{
lean_object* v___x_4416_; 
lean_inc_ref(v_inst_4119_);
v___x_4416_ = lean_whnf(v_inst_4119_, v___y_4127_, v___y_4128_, v___y_4129_, v___y_4130_);
if (lean_ptr_tag(v___x_4416_) == 0)
{
lean_object* v_a_4417_; lean_object* v___x_4418_; uint8_t v___x_4419_; 
v_a_4417_ = lean_ctor_get(v___x_4416_, 0);
lean_inc(v_a_4417_);
lean_dec_ref_known(v___x_4416_, 1);
v___x_4418_ = l_Lean_Expr_getAppFn(v_a_4417_);
v___x_4419_ = l_Lean_Expr_isApp(v_a_4417_);
if (v___x_4419_ == 0)
{
lean_object* v___x_4420_; 
lean_dec(v_a_4417_);
v___x_4420_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__0));
v_f_4339_ = v___x_4418_;
v_args_4340_ = v___x_4420_;
v___y_4341_ = v___y_4127_;
v___y_4342_ = v___y_4128_;
v___y_4343_ = v___y_4129_;
v___y_4344_ = v___y_4130_;
goto v___jp_4338_;
}
else
{
lean_object* v___x_4421_; lean_object* v___x_4422_; 
v___x_4421_ = l_Lean_Expr_getAppNumArgs(v_a_4417_);
v___x_4422_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4421_, v_a_4417_);
lean_dec(v_a_4417_);
lean_dec(v___x_4421_);
v_f_4339_ = v___x_4418_;
v_args_4340_ = v___x_4422_;
v___y_4341_ = v___y_4127_;
v___y_4342_ = v___y_4128_;
v___y_4343_ = v___y_4129_;
v___y_4344_ = v___y_4130_;
goto v___jp_4338_;
}
}
else
{
lean_object* v_a_4423_; uint8_t v_tag_4424_; 
lean_dec(v_val_4125_);
lean_dec(v_cls_4123_);
lean_dec_ref(v___f_4122_);
lean_dec_ref(v_inst_4119_);
lean_dec_ref(v_expectedType_4118_);
v_a_4423_ = lean_ctor_get(v___x_4416_, 0);
lean_inc(v_a_4423_);
lean_dec_ref_known(v___x_4416_, 1);
v_tag_4424_ = 1;
struct lean_results_1 _res = {v_a_4423_, v_tag_4424_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(uint8_t v_compile_4445_, uint8_t v_logCompileErrors_4446_, uint8_t v_isMeta_4447_, uint8_t v_exposeAux_4448_, lean_object* v_inst_4449_, lean_object* v_expectedType_4450_, uint8_t v_isEta_4451_, lean_object* v_a_4452_, lean_object* v_a_4453_, lean_object* v_a_4454_, lean_object* v_a_4455_){
_start:
{
lean_object* v___y_4458_; lean_object* v___y_4459_; lean_object* v___y_4460_; lean_object* v___y_4461_; lean_object* v___y_4468_; lean_object* v___y_4469_; lean_object* v___y_4470_; lean_object* v___y_4471_; lean_object* v___y_4479_; lean_object* v___y_4480_; lean_object* v___y_4481_; lean_object* v___y_4482_; lean_object* v___y_4483_; uint8_t v___y_4484_; lean_object* v___y_4525_; lean_object* v___y_4526_; lean_object* v___y_4527_; lean_object* v___y_4528_; lean_object* v___y_4529_; lean_object* v___y_4530_; lean_object* v___y_4538_; lean_object* v___y_4539_; lean_object* v___y_4540_; lean_object* v___y_4541_; lean_object* v___y_4542_; lean_object* v___y_4543_; lean_object* v___y_4544_; uint8_t v___y_4545_; lean_object* v___y_4569_; lean_object* v___y_4570_; lean_object* v___y_4571_; lean_object* v___y_4572_; lean_object* v___y_4579_; lean_object* v___y_4580_; lean_object* v___y_4581_; lean_object* v___y_4582_; lean_object* v___y_4590_; lean_object* v___y_4591_; lean_object* v___y_4592_; lean_object* v___y_4593_; lean_object* v___y_4594_; uint8_t v___y_4595_; lean_object* v___y_4636_; lean_object* v___y_4637_; lean_object* v___y_4638_; lean_object* v___y_4639_; lean_object* v___y_4640_; lean_object* v___y_4641_; lean_object* v___y_4649_; lean_object* v___y_4650_; lean_object* v___y_4651_; lean_object* v___y_4652_; lean_object* v___y_4653_; lean_object* v___y_4654_; lean_object* v___y_4655_; uint8_t v___y_4656_; uint8_t v___y_4680_; uint8_t v___y_4681_; lean_object* v___y_4682_; lean_object* v___y_4683_; lean_object* v___y_4684_; lean_object* v___y_4685_; lean_object* v___y_4686_; uint8_t v___y_4701_; lean_object* v___y_4702_; lean_object* v___y_4703_; lean_object* v___y_4704_; lean_object* v___y_4705_; lean_object* v_toCold_4733_; lean_object* v_options_4734_; lean_object* v_inheritedTraceOptions_4735_; uint8_t v_hasTrace_4736_; uint8_t v___y_4738_; lean_object* v___y_4739_; lean_object* v___y_4740_; lean_object* v___y_4741_; lean_object* v___y_4742_; lean_object* v___y_4743_; lean_object* v___y_4758_; lean_object* v___y_4759_; lean_object* v___y_4760_; lean_object* v___y_4761_; lean_object* v_cls_4789_; 
v_toCold_4733_ = lean_ctor_get(v_a_4454_, 0);
v_options_4734_ = lean_ctor_get(v_toCold_4733_, 2);
v_inheritedTraceOptions_4735_ = lean_ctor_get(v_toCold_4733_, 11);
v_hasTrace_4736_ = lean_ctor_get_uint8(v_options_4734_, sizeof(void*)*1);
v_cls_4789_ = ((lean_object*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2_));
if (v_hasTrace_4736_ == 0)
{
uint8_t v___y_4791_; lean_object* v___y_4792_; lean_object* v___y_4793_; lean_object* v___y_4794_; lean_object* v___y_4795_; lean_object* v___y_4806_; uint8_t v___y_4807_; 
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_isClass_x3f(v_expectedType_4450_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_4806_ = _res.v0;
v___y_4807_ = _res.v1;
}
if (v___y_4807_ == 0)
{
if (lean_obj_tag(v___y_4806_) == 1)
{
lean_object* v_val_4808_; lean_object* v___x_4810_; uint8_t v_isShared_4811_; uint8_t v_isSharedCheck_4970_; 
v_val_4808_ = lean_ctor_get(v___y_4806_, 0);
v_isSharedCheck_4970_ = !lean_is_exclusive(v___y_4806_);
if (v_isSharedCheck_4970_ == 0)
{
v___x_4810_ = v___y_4806_;
v_isShared_4811_ = v_isSharedCheck_4970_;
goto v_resetjp_4809_;
}
else
{
lean_inc(v_val_4808_);
lean_dec(v___y_4806_);
v___x_4810_ = lean_box(0);
v_isShared_4811_ = v_isSharedCheck_4970_;
goto v_resetjp_4809_;
}
v_resetjp_4809_:
{
lean_object* v___y_4813_; lean_object* v___y_4814_; lean_object* v___y_4815_; lean_object* v___y_4816_; lean_object* v_numParams_4817_; lean_object* v___y_4818_; lean_object* v___y_4819_; lean_object* v___y_4820_; lean_object* v___y_4821_; uint8_t v___y_4842_; lean_object* v_f_4843_; lean_object* v_args_4844_; lean_object* v___y_4845_; lean_object* v___y_4846_; lean_object* v___y_4847_; lean_object* v___y_4848_; uint8_t v___y_4920_; lean_object* v___y_4921_; lean_object* v___y_4922_; lean_object* v___y_4923_; lean_object* v___y_4924_; lean_object* v___y_4935_; lean_object* v___y_4936_; lean_object* v___y_4937_; lean_object* v___y_4938_; lean_object* v___y_4960_; uint8_t v___y_4961_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_4789_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_4960_ = _res.v0;
v___y_4961_ = _res.v1;
}
if (v___y_4961_ == 0)
{
uint8_t v___x_4962_; 
v___x_4962_ = lean_unbox(v___y_4960_);
lean_dec(v___y_4960_);
if (v___x_4962_ == 0)
{
v___y_4935_ = v_a_4452_;
v___y_4936_ = v_a_4453_;
v___y_4937_ = v_a_4454_;
v___y_4938_ = v_a_4455_;
goto v___jp_4934_;
}
else
{
lean_object* v___x_4963_; lean_object* v___x_4964_; lean_object* v___x_4965_; lean_object* v___y_4966_; uint8_t v___y_4967_; 
v___x_4963_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1);
lean_inc(v_val_4808_);
v___x_4964_ = l_Lean_MessageData_ofName(v_val_4808_);
v___x_4965_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4965_, 0, v___x_4963_);
lean_ctor_set(v___x_4965_, 1, v___x_4964_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_4789_, v___x_4965_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_4966_ = _res.v0;
v___y_4967_ = _res.v1;
}
if (v___y_4967_ == 0)
{
lean_dec(v___y_4966_);
v___y_4935_ = v_a_4452_;
v___y_4936_ = v_a_4453_;
v___y_4937_ = v_a_4454_;
v___y_4938_ = v_a_4455_;
goto v___jp_4934_;
}
else
{
uint8_t v_tag_4968_; 
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4968_ = 1;
struct lean_results_1 _res = {v___y_4966_, v_tag_4968_};
return _res;
}
}
}
else
{
uint8_t v_tag_4969_; 
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4969_ = 1;
struct lean_results_1 _res = {v___y_4960_, v_tag_4969_};
return _res;
}
v___jp_4812_:
{
lean_object* v___x_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; lean_object* v___y_4825_; uint8_t v___y_4826_; 
v___x_4822_ = lean_box(0);
v___x_4823_ = lean_box(v_isEta_4451_);
v___x_4824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4824_, 0, v___x_4822_);
lean_ctor_set(v___x_4824_, 1, v___x_4823_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg(v___y_4815_, v___y_4814_, v___y_4816_, v_compile_4445_, v_logCompileErrors_4446_, v_isMeta_4447_, v_exposeAux_4448_, v_val_4808_, v_expectedType_4450_, v_numParams_4817_, v___x_4824_, v___y_4818_, v___y_4819_, v___y_4820_, v___y_4821_);
v___y_4825_ = _res.v0;
v___y_4826_ = _res.v1;
}
lean_dec_ref(v___y_4816_);
lean_dec(v___y_4815_);
if (v___y_4826_ == 0)
{
lean_object* v_fst_4827_; 
v_fst_4827_ = lean_ctor_get(v___y_4825_, 0);
lean_inc(v_fst_4827_);
lean_dec(v___y_4825_);
if (!lean_is_scalar(v_fst_4827_))
{
lean_object* v_val_4838_; uint8_t v_tag_4839_; 
lean_dec_ref(v___y_4814_);
lean_dec_ref(v___y_4813_);
lean_del_object(v___x_4810_);
v_val_4838_ = lean_ctor_get(v_fst_4827_, 0);
lean_inc(v_val_4838_);
lean_dec_ref_known(v_fst_4827_, 1);
v_tag_4839_ = 0;
struct lean_results_1 _res = {v_val_4838_, v_tag_4839_};
return _res;
}
else
{
size_t v_sz_4828_; size_t v___x_4829_; lean_object* v___y_4830_; uint8_t v___y_4831_; 
v_sz_4828_ = lean_array_size(v___y_4814_);
v___x_4829_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__9(v_sz_4828_, v___x_4829_, v___y_4814_, v___y_4818_, v___y_4819_, v___y_4820_, v___y_4821_);
v___y_4830_ = _res.v0;
v___y_4831_ = _res.v1;
}
if (v___y_4831_ == 0)
{
lean_object* v___x_4832_; lean_object* v___x_4834_; 
v___x_4832_ = l_Lean_mkAppN(v___y_4813_, v___y_4830_);
lean_dec(v___y_4830_);
if (v_isShared_4811_ == 0)
{
lean_ctor_set(v___x_4810_, 0, v___x_4832_);
v___x_4834_ = v___x_4810_;
goto v_reusejp_4833_;
}
else
{
lean_object* v_reuseFailAlloc_4836_; 
v_reuseFailAlloc_4836_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4836_, 0, v___x_4832_);
v___x_4834_ = v_reuseFailAlloc_4836_;
goto v_reusejp_4833_;
}
v_reusejp_4833_:
{
uint8_t v_tag_4835_; 
v_tag_4835_ = 0;
struct lean_results_1 _res = {v___x_4834_, v_tag_4835_};
return _res;
}
}
else
{
uint8_t v_tag_4837_; 
lean_dec_ref(v___y_4813_);
lean_del_object(v___x_4810_);
v_tag_4837_ = 1;
struct lean_results_1 _res = {v___y_4830_, v_tag_4837_};
return _res;
}
}
}
else
{
uint8_t v_tag_4840_; 
lean_dec_ref(v___y_4814_);
lean_dec_ref(v___y_4813_);
lean_del_object(v___x_4810_);
v_tag_4840_ = 1;
struct lean_results_1 _res = {v___y_4825_, v_tag_4840_};
return _res;
}
}
v___jp_4841_:
{
lean_object* v___x_4849_; 
v___x_4849_ = l_Lean_Expr_constName_x3f(v_f_4843_);
if (!lean_is_scalar(v___x_4849_))
{
lean_object* v_val_4850_; lean_object* v___y_4851_; uint8_t v___y_4852_; 
v_val_4850_ = lean_ctor_get(v___x_4849_, 0);
lean_inc(v_val_4850_);
lean_dec_ref_known(v___x_4849_, 1);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7(v_val_4850_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_);
v___y_4851_ = _res.v0;
v___y_4852_ = _res.v1;
}
if (v___y_4852_ == 0)
{
if (lean_obj_tag(v___y_4851_) == 6)
{
lean_object* v_val_4853_; lean_object* v___x_4854_; 
lean_dec_ref(v_inst_4449_);
v_val_4853_ = lean_ctor_get(v___y_4851_, 0);
lean_inc_ref(v_val_4853_);
lean_dec_ref_known(v___y_4851_, 1);
lean_inc_ref(v_f_4843_);
v___x_4854_ = lean_infer_type(v_f_4843_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_);
if (lean_ptr_tag(v___x_4854_) == 0)
{
lean_object* v_a_4855_; uint8_t v___x_4856_; lean_object* v___y_4857_; uint8_t v___y_4858_; 
v_a_4855_ = lean_ctor_get(v___x_4854_, 0);
lean_inc(v_a_4855_);
lean_dec_ref_known(v___x_4854_, 1);
v___x_4856_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_4855_, v___x_4856_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_);
v___y_4857_ = _res.v0;
v___y_4858_ = _res.v1;
}
if (v___y_4858_ == 0)
{
lean_object* v_snd_4859_; lean_object* v_fst_4860_; lean_object* v___x_4862_; uint8_t v_isShared_4863_; uint8_t v_isSharedCheck_4914_; 
v_snd_4859_ = lean_ctor_get(v___y_4857_, 1);
v_fst_4860_ = lean_ctor_get(v___y_4857_, 0);
v_isSharedCheck_4914_ = !lean_is_exclusive(v___y_4857_);
if (v_isSharedCheck_4914_ == 0)
{
v___x_4862_ = v___y_4857_;
v_isShared_4863_ = v_isSharedCheck_4914_;
goto v_resetjp_4861_;
}
else
{
lean_inc(v_snd_4859_);
lean_inc(v_fst_4860_);
lean_dec(v___y_4857_);
v___x_4862_ = lean_box(0);
v_isShared_4863_ = v_isSharedCheck_4914_;
goto v_resetjp_4861_;
}
v_resetjp_4861_:
{
lean_object* v_snd_4864_; lean_object* v___x_4866_; uint8_t v_isShared_4867_; uint8_t v_isSharedCheck_4912_; 
v_snd_4864_ = lean_ctor_get(v_snd_4859_, 1);
v_isSharedCheck_4912_ = !lean_is_exclusive(v_snd_4859_);
if (v_isSharedCheck_4912_ == 0)
{
lean_object* v_unused_4913_; 
v_unused_4913_ = lean_ctor_get(v_snd_4859_, 0);
lean_dec(v_unused_4913_);
v___x_4866_ = v_snd_4859_;
v_isShared_4867_ = v_isSharedCheck_4912_;
goto v_resetjp_4865_;
}
else
{
lean_inc(v_snd_4864_);
lean_dec(v_snd_4859_);
v___x_4866_ = lean_box(0);
v_isShared_4867_ = v_isSharedCheck_4912_;
goto v_resetjp_4865_;
}
v_resetjp_4865_:
{
lean_object* v___x_4868_; lean_object* v___x_4869_; uint8_t v___x_4870_; 
v___x_4868_ = lean_array_get_size(v_args_4844_);
v___x_4869_ = lean_array_get_size(v_fst_4860_);
v___x_4870_ = lean_nat_dec_eq(v___x_4868_, v___x_4869_);
if (v___x_4870_ == 0)
{
lean_object* v___x_4871_; lean_object* v___x_4872_; lean_object* v___x_4874_; 
lean_dec(v_snd_4864_);
lean_dec(v_fst_4860_);
lean_dec_ref(v_val_4853_);
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
v___x_4871_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3);
v___x_4872_ = l_Lean_MessageData_ofExpr(v_f_4843_);
if (v_isShared_4867_ == 0)
{
lean_ctor_set_tag(v___x_4866_, 8);
lean_ctor_set(v___x_4866_, 1, v___x_4872_);
lean_ctor_set(v___x_4866_, 0, v___x_4871_);
v___x_4874_ = v___x_4866_;
goto v_reusejp_4873_;
}
else
{
lean_object* v_reuseFailAlloc_4886_; 
v_reuseFailAlloc_4886_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4886_, 0, v___x_4871_);
lean_ctor_set(v_reuseFailAlloc_4886_, 1, v___x_4872_);
v___x_4874_ = v_reuseFailAlloc_4886_;
goto v_reusejp_4873_;
}
v_reusejp_4873_:
{
lean_object* v___x_4875_; lean_object* v___x_4877_; 
v___x_4875_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3);
if (v_isShared_4863_ == 0)
{
lean_ctor_set_tag(v___x_4862_, 8);
lean_ctor_set(v___x_4862_, 1, v___x_4875_);
lean_ctor_set(v___x_4862_, 0, v___x_4874_);
v___x_4877_ = v___x_4862_;
goto v_reusejp_4876_;
}
else
{
lean_object* v_reuseFailAlloc_4885_; 
v_reuseFailAlloc_4885_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4885_, 0, v___x_4874_);
lean_ctor_set(v_reuseFailAlloc_4885_, 1, v___x_4875_);
v___x_4877_ = v_reuseFailAlloc_4885_;
goto v_reusejp_4876_;
}
v_reusejp_4876_:
{
lean_object* v___x_4878_; lean_object* v___x_4879_; lean_object* v___x_4880_; lean_object* v___x_4881_; lean_object* v___x_4882_; 
v___x_4878_ = lean_array_to_list(v_args_4844_);
v___x_4879_ = lean_box(0);
v___x_4880_ = l_List_mapTR_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__13(v___x_4878_, v___x_4879_);
v___x_4881_ = l_Lean_MessageData_ofList(v___x_4880_);
v___x_4882_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4882_, 0, v___x_4877_);
lean_ctor_set(v___x_4882_, 1, v___x_4881_);
return l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v___x_4882_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_);
}
}
}
else
{
lean_object* v___y_4887_; uint8_t v___y_4888_; 
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4450_, v_snd_4864_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_);
v___y_4887_ = _res.v0;
v___y_4888_ = _res.v1;
}
if (v___y_4888_ == 0)
{
uint8_t v___x_4889_; 
v___x_4889_ = lean_unbox(v___y_4887_);
if (v___x_4889_ == 0)
{
lean_object* v_toConstantVal_4890_; lean_object* v_numParams_4891_; lean_object* v_name_4892_; lean_object* v___x_4893_; lean_object* v___x_4894_; lean_object* v___x_4896_; 
v_toConstantVal_4890_ = lean_ctor_get(v_val_4853_, 0);
lean_inc_ref(v_toConstantVal_4890_);
v_numParams_4891_ = lean_ctor_get(v_val_4853_, 3);
lean_inc(v_numParams_4891_);
lean_dec_ref(v_val_4853_);
v_name_4892_ = lean_ctor_get(v_toConstantVal_4890_, 0);
lean_inc(v_name_4892_);
lean_dec_ref(v_toConstantVal_4890_);
v___x_4893_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5);
lean_inc_ref(v_expectedType_4450_);
v___x_4894_ = l_Lean_MessageData_ofExpr(v_expectedType_4450_);
if (v_isShared_4867_ == 0)
{
lean_ctor_set_tag(v___x_4866_, 8);
lean_ctor_set(v___x_4866_, 1, v___x_4894_);
lean_ctor_set(v___x_4866_, 0, v___x_4893_);
v___x_4896_ = v___x_4866_;
goto v_reusejp_4895_;
}
else
{
lean_object* v_reuseFailAlloc_4909_; 
v_reuseFailAlloc_4909_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4909_, 0, v___x_4893_);
lean_ctor_set(v_reuseFailAlloc_4909_, 1, v___x_4894_);
v___x_4896_ = v_reuseFailAlloc_4909_;
goto v_reusejp_4895_;
}
v_reusejp_4895_:
{
lean_object* v___x_4897_; lean_object* v___x_4899_; 
v___x_4897_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7);
if (v_isShared_4863_ == 0)
{
lean_ctor_set_tag(v___x_4862_, 8);
lean_ctor_set(v___x_4862_, 1, v___x_4897_);
lean_ctor_set(v___x_4862_, 0, v___x_4896_);
v___x_4899_ = v___x_4862_;
goto v_reusejp_4898_;
}
else
{
lean_object* v_reuseFailAlloc_4908_; 
v_reuseFailAlloc_4908_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4908_, 0, v___x_4896_);
lean_ctor_set(v_reuseFailAlloc_4908_, 1, v___x_4897_);
v___x_4899_ = v_reuseFailAlloc_4908_;
goto v_reusejp_4898_;
}
v_reusejp_4898_:
{
uint8_t v___x_4900_; lean_object* v___x_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; lean_object* v___y_4905_; uint8_t v___y_4906_; 
v___x_4900_ = lean_unbox(v___y_4887_);
lean_dec(v___y_4887_);
v___x_4901_ = l_Lean_MessageData_ofConstName(v_name_4892_, v___x_4900_);
v___x_4902_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4902_, 0, v___x_4899_);
lean_ctor_set(v___x_4902_, 1, v___x_4901_);
v___x_4903_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_4904_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4904_, 0, v___x_4902_);
lean_ctor_set(v___x_4904_, 1, v___x_4903_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v___x_4904_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_);
v___y_4905_ = _res.v0;
v___y_4906_ = _res.v1;
}
if (v___y_4906_ == 0)
{
lean_dec(v___y_4905_);
v___y_4813_ = v_f_4843_;
v___y_4814_ = v_fst_4860_;
v___y_4815_ = v___x_4868_;
v___y_4816_ = v_args_4844_;
v_numParams_4817_ = v_numParams_4891_;
v___y_4818_ = v___y_4845_;
v___y_4819_ = v___y_4846_;
v___y_4820_ = v___y_4847_;
v___y_4821_ = v___y_4848_;
goto v___jp_4812_;
}
else
{
uint8_t v_tag_4907_; 
lean_dec(v_numParams_4891_);
lean_dec(v_fst_4860_);
lean_dec_ref(v_args_4844_);
lean_dec_ref(v_f_4843_);
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
v_tag_4907_ = 1;
struct lean_results_1 _res = {v___y_4905_, v_tag_4907_};
return _res;
}
}
}
}
else
{
lean_object* v_numParams_4910_; 
lean_dec(v___y_4887_);
lean_del_object(v___x_4866_);
lean_del_object(v___x_4862_);
v_numParams_4910_ = lean_ctor_get(v_val_4853_, 3);
lean_inc(v_numParams_4910_);
lean_dec_ref(v_val_4853_);
v___y_4813_ = v_f_4843_;
v___y_4814_ = v_fst_4860_;
v___y_4815_ = v___x_4868_;
v___y_4816_ = v_args_4844_;
v_numParams_4817_ = v_numParams_4910_;
v___y_4818_ = v___y_4845_;
v___y_4819_ = v___y_4846_;
v___y_4820_ = v___y_4847_;
v___y_4821_ = v___y_4848_;
goto v___jp_4812_;
}
}
else
{
uint8_t v_tag_4911_; 
lean_del_object(v___x_4866_);
lean_del_object(v___x_4862_);
lean_dec(v_fst_4860_);
lean_dec_ref(v_val_4853_);
lean_dec_ref(v_args_4844_);
lean_dec_ref(v_f_4843_);
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
v_tag_4911_ = 1;
struct lean_results_1 _res = {v___y_4887_, v_tag_4911_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_4915_; 
lean_dec_ref(v_val_4853_);
lean_dec_ref(v_args_4844_);
lean_dec_ref(v_f_4843_);
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
v_tag_4915_ = 1;
struct lean_results_1 _res = {v___y_4857_, v_tag_4915_};
return _res;
}
}
else
{
lean_object* v_a_4916_; uint8_t v_tag_4917_; 
lean_dec_ref(v_val_4853_);
lean_dec_ref(v_args_4844_);
lean_dec_ref(v_f_4843_);
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
v_a_4916_ = lean_ctor_get(v___x_4854_, 0);
lean_inc(v_a_4916_);
lean_dec_ref_known(v___x_4854_, 1);
v_tag_4917_ = 1;
struct lean_results_1 _res = {v_a_4916_, v_tag_4917_};
return _res;
}
}
else
{
lean_dec(v___y_4851_);
lean_dec_ref(v_args_4844_);
lean_dec_ref(v_f_4843_);
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
v___y_4791_ = v___y_4842_;
v___y_4792_ = v___y_4845_;
v___y_4793_ = v___y_4846_;
v___y_4794_ = v___y_4847_;
v___y_4795_ = v___y_4848_;
goto v___jp_4790_;
}
}
else
{
uint8_t v_tag_4918_; 
lean_dec_ref(v_args_4844_);
lean_dec_ref(v_f_4843_);
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4918_ = 1;
struct lean_results_1 _res = {v___y_4851_, v_tag_4918_};
return _res;
}
}
else
{
lean_dec_ref(v_args_4844_);
lean_dec_ref(v_f_4843_);
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
v___y_4791_ = v___y_4842_;
v___y_4792_ = v___y_4845_;
v___y_4793_ = v___y_4846_;
v___y_4794_ = v___y_4847_;
v___y_4795_ = v___y_4848_;
goto v___jp_4790_;
}
}
v___jp_4919_:
{
lean_object* v___x_4925_; 
lean_inc_ref(v_inst_4449_);
v___x_4925_ = lean_whnf(v_inst_4449_, v___y_4921_, v___y_4922_, v___y_4923_, v___y_4924_);
if (lean_ptr_tag(v___x_4925_) == 0)
{
lean_object* v_a_4926_; lean_object* v___x_4927_; uint8_t v___x_4928_; 
v_a_4926_ = lean_ctor_get(v___x_4925_, 0);
lean_inc(v_a_4926_);
lean_dec_ref_known(v___x_4925_, 1);
v___x_4927_ = l_Lean_Expr_getAppFn(v_a_4926_);
v___x_4928_ = l_Lean_Expr_isApp(v_a_4926_);
if (v___x_4928_ == 0)
{
lean_object* v___x_4929_; 
lean_dec(v_a_4926_);
v___x_4929_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__0));
v___y_4842_ = v___y_4920_;
v_f_4843_ = v___x_4927_;
v_args_4844_ = v___x_4929_;
v___y_4845_ = v___y_4921_;
v___y_4846_ = v___y_4922_;
v___y_4847_ = v___y_4923_;
v___y_4848_ = v___y_4924_;
goto v___jp_4841_;
}
else
{
lean_object* v___x_4930_; lean_object* v___x_4931_; 
v___x_4930_ = l_Lean_Expr_getAppNumArgs(v_a_4926_);
v___x_4931_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4930_, v_a_4926_);
lean_dec(v_a_4926_);
lean_dec(v___x_4930_);
v___y_4842_ = v___y_4920_;
v_f_4843_ = v___x_4927_;
v_args_4844_ = v___x_4931_;
v___y_4845_ = v___y_4921_;
v___y_4846_ = v___y_4922_;
v___y_4847_ = v___y_4923_;
v___y_4848_ = v___y_4924_;
goto v___jp_4841_;
}
}
else
{
lean_object* v_a_4932_; uint8_t v_tag_4933_; 
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_a_4932_ = lean_ctor_get(v___x_4925_, 0);
lean_inc(v_a_4932_);
lean_dec_ref_known(v___x_4925_, 1);
v_tag_4933_ = 1;
struct lean_results_1 _res = {v_a_4932_, v_tag_4933_};
return _res;
}
}
v___jp_4934_:
{
lean_object* v___y_4939_; uint8_t v___y_4940_; 
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_expectedType_4450_, v___y_4935_, v___y_4936_, v___y_4937_, v___y_4938_);
v___y_4939_ = _res.v0;
v___y_4940_ = _res.v1;
}
if (v___y_4940_ == 0)
{
uint8_t v___x_4941_; uint8_t v___x_4942_; 
v___x_4941_ = 1;
v___x_4942_ = lean_unbox(v___y_4939_);
lean_dec(v___y_4939_);
if (v___x_4942_ == 0)
{
lean_object* v___x_4943_; 
v___x_4943_ = l_Lean_Expr_getAppFn(v_inst_4449_);
if (lean_ptr_tag(v___x_4943_) == 4)
{
lean_object* v_declName_4944_; lean_object* v___y_4945_; uint8_t v___y_4946_; 
v_declName_4944_ = lean_ctor_get(v___x_4943_, 0);
lean_inc(v_declName_4944_);
lean_dec_ref_known(v___x_4943_, 2);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14(v_declName_4944_, v_isMeta_4447_, v___y_4935_, v___y_4936_, v___y_4937_, v___y_4938_);
v___y_4945_ = _res.v0;
v___y_4946_ = _res.v1;
}
if (v___y_4946_ == 0)
{
lean_dec(v___y_4945_);
v___y_4920_ = v___x_4941_;
v___y_4921_ = v___y_4935_;
v___y_4922_ = v___y_4936_;
v___y_4923_ = v___y_4937_;
v___y_4924_ = v___y_4938_;
goto v___jp_4919_;
}
else
{
uint8_t v_tag_4947_; 
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4947_ = 1;
struct lean_results_1 _res = {v___y_4945_, v_tag_4947_};
return _res;
}
}
else
{
lean_dec_ref(v___x_4943_);
v___y_4920_ = v___x_4941_;
v___y_4921_ = v___y_4935_;
v___y_4922_ = v___y_4936_;
v___y_4923_ = v___y_4937_;
v___y_4924_ = v___y_4938_;
goto v___jp_4919_;
}
}
else
{
lean_object* v___x_4948_; lean_object* v___x_4949_; uint8_t v___x_4950_; 
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
v___x_4948_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4937_);
v___x_4949_ = l_Lean_Meta_backward_inferInstanceAs_wrap_instances;
v___x_4950_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_4948_, v___x_4949_);
lean_dec_ref(v___x_4948_);
if (v___x_4950_ == 0)
{
lean_object* v___x_4951_; uint8_t v_tag_4952_; 
lean_dec_ref(v_expectedType_4450_);
v___x_4951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4951_, 0, v_inst_4449_);
v_tag_4952_ = 0;
struct lean_results_1 _res = {v___x_4951_, v_tag_4952_};
return _res;
}
else
{
lean_object* v___x_4953_; lean_object* v___y_4954_; uint8_t v___y_4955_; 
v___x_4953_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxTheorem(v_expectedType_4450_, v_inst_4449_, v___x_4941_, v___x_4953_, v___x_4941_, v___y_4935_, v___y_4936_, v___y_4937_, v___y_4938_);
v___y_4954_ = _res.v0;
v___y_4955_ = _res.v1;
}
if (v___y_4955_ == 0)
{
lean_object* v___x_4956_; uint8_t v_tag_4957_; 
v___x_4956_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4956_, 0, v___y_4954_);
v_tag_4957_ = 0;
struct lean_results_1 _res = {v___x_4956_, v_tag_4957_};
return _res;
}
else
{
uint8_t v_tag_4958_; 
v_tag_4958_ = 1;
struct lean_results_1 _res = {v___y_4954_, v_tag_4958_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4959_; 
lean_del_object(v___x_4810_);
lean_dec(v_val_4808_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4959_ = 1;
struct lean_results_1 _res = {v___y_4939_, v_tag_4959_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4971_; uint8_t v_tag_4972_; 
lean_dec(v___y_4806_);
lean_dec_ref(v_expectedType_4450_);
v___x_4971_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4971_, 0, v_inst_4449_);
v_tag_4972_ = 0;
struct lean_results_1 _res = {v___x_4971_, v_tag_4972_};
return _res;
}
}
else
{
uint8_t v_tag_4973_; 
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4973_ = 1;
struct lean_results_1 _res = {v___y_4806_, v_tag_4973_};
return _res;
}
v___jp_4790_:
{
lean_object* v___y_4796_; uint8_t v___y_4797_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_4789_, v___y_4792_, v___y_4793_, v___y_4794_, v___y_4795_);
v___y_4796_ = _res.v0;
v___y_4797_ = _res.v1;
}
if (v___y_4797_ == 0)
{
uint8_t v___x_4798_; 
v___x_4798_ = lean_unbox(v___y_4796_);
lean_dec(v___y_4796_);
if (v___x_4798_ == 0)
{
v___y_4701_ = v___y_4791_;
v___y_4702_ = v___y_4792_;
v___y_4703_ = v___y_4793_;
v___y_4704_ = v___y_4794_;
v___y_4705_ = v___y_4795_;
goto v___jp_4700_;
}
else
{
lean_object* v___x_4799_; lean_object* v___x_4800_; lean_object* v___x_4801_; lean_object* v___y_4802_; uint8_t v___y_4803_; 
v___x_4799_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1);
lean_inc_ref(v_inst_4449_);
v___x_4800_ = l_Lean_MessageData_ofExpr(v_inst_4449_);
v___x_4801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4801_, 0, v___x_4799_);
lean_ctor_set(v___x_4801_, 1, v___x_4800_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_4789_, v___x_4801_, v___y_4792_, v___y_4793_, v___y_4794_, v___y_4795_);
v___y_4802_ = _res.v0;
v___y_4803_ = _res.v1;
}
if (v___y_4803_ == 0)
{
lean_dec(v___y_4802_);
v___y_4701_ = v___y_4791_;
v___y_4702_ = v___y_4792_;
v___y_4703_ = v___y_4793_;
v___y_4704_ = v___y_4794_;
v___y_4705_ = v___y_4795_;
goto v___jp_4700_;
}
else
{
uint8_t v_tag_4804_; 
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4804_ = 1;
struct lean_results_1 _res = {v___y_4802_, v_tag_4804_};
return _res;
}
}
}
else
{
uint8_t v_tag_4805_; 
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4805_ = 1;
struct lean_results_1 _res = {v___y_4796_, v_tag_4805_};
return _res;
}
}
}
else
{
lean_object* v___f_4974_; lean_object* v___f_4975_; lean_object* v___x_4976_; lean_object* v___x_4977_; uint8_t v___x_4978_; lean_object* v___y_4980_; lean_object* v___y_4981_; lean_object* v_a_4982_; lean_object* v___y_4996_; lean_object* v___y_4997_; lean_object* v_a_4998_; lean_object* v___y_5001_; lean_object* v___y_5002_; lean_object* v_a_5003_; lean_object* v___y_5006_; lean_object* v___y_5007_; lean_object* v___y_5008_; lean_object* v___y_5012_; lean_object* v___y_5013_; lean_object* v_a_5014_; lean_object* v___y_5025_; lean_object* v___y_5026_; lean_object* v_a_5027_; lean_object* v___y_5030_; lean_object* v___y_5031_; lean_object* v_a_5032_; lean_object* v___y_5035_; lean_object* v___y_5036_; lean_object* v___y_5037_; 
lean_inc_ref(v_expectedType_4450_);
v___f_4974_ = lean_alloc_closure((void*)(l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__1___boxed), 7, 1);
lean_closure_set(v___f_4974_, 0, v_expectedType_4450_);
v___f_4975_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___closed__0));
v___x_4976_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__0___closed__0));
v___x_4977_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__3);
v___x_4978_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4735_, v_options_4734_, v___x_4977_);
if (v___x_4978_ == 0)
{
lean_object* v___x_5078_; uint8_t v___x_5079_; 
v___x_5078_ = l_Lean_trace_profiler;
v___x_5079_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v_options_4734_, v___x_5078_);
if (v___x_5079_ == 0)
{
lean_object* v___y_5081_; lean_object* v___y_5082_; lean_object* v___y_5083_; lean_object* v___y_5084_; lean_object* v___y_5095_; uint8_t v___y_5096_; 
lean_dec_ref(v___f_4974_);
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_isClass_x3f(v_expectedType_4450_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_5095_ = _res.v0;
v___y_5096_ = _res.v1;
}
if (v___y_5096_ == 0)
{
if (lean_obj_tag(v___y_5095_) == 1)
{
lean_object* v_val_5097_; lean_object* v___x_5099_; uint8_t v_isShared_5100_; uint8_t v_isSharedCheck_5256_; 
v_val_5097_ = lean_ctor_get(v___y_5095_, 0);
v_isSharedCheck_5256_ = !lean_is_exclusive(v___y_5095_);
if (v_isSharedCheck_5256_ == 0)
{
v___x_5099_ = v___y_5095_;
v_isShared_5100_ = v_isSharedCheck_5256_;
goto v_resetjp_5098_;
}
else
{
lean_inc(v_val_5097_);
lean_dec(v___y_5095_);
v___x_5099_ = lean_box(0);
v_isShared_5100_ = v_isSharedCheck_5256_;
goto v_resetjp_5098_;
}
v_resetjp_5098_:
{
lean_object* v___y_5102_; lean_object* v___y_5103_; lean_object* v___y_5104_; lean_object* v___y_5105_; lean_object* v_numParams_5106_; lean_object* v___y_5107_; lean_object* v___y_5108_; lean_object* v___y_5109_; lean_object* v___y_5110_; lean_object* v_f_5131_; lean_object* v_args_5132_; lean_object* v___y_5133_; lean_object* v___y_5134_; lean_object* v___y_5135_; lean_object* v___y_5136_; lean_object* v___y_5208_; lean_object* v___y_5209_; lean_object* v___y_5210_; lean_object* v___y_5211_; lean_object* v___y_5222_; lean_object* v___y_5223_; lean_object* v___y_5224_; lean_object* v___y_5225_; lean_object* v___y_5246_; uint8_t v___y_5247_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_4789_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_5246_ = _res.v0;
v___y_5247_ = _res.v1;
}
if (v___y_5247_ == 0)
{
uint8_t v___x_5248_; 
v___x_5248_ = lean_unbox(v___y_5246_);
lean_dec(v___y_5246_);
if (v___x_5248_ == 0)
{
v___y_5222_ = v_a_4452_;
v___y_5223_ = v_a_4453_;
v___y_5224_ = v_a_4454_;
v___y_5225_ = v_a_4455_;
goto v___jp_5221_;
}
else
{
lean_object* v___x_5249_; lean_object* v___x_5250_; lean_object* v___x_5251_; lean_object* v___y_5252_; uint8_t v___y_5253_; 
v___x_5249_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1);
lean_inc(v_val_5097_);
v___x_5250_ = l_Lean_MessageData_ofName(v_val_5097_);
v___x_5251_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5251_, 0, v___x_5249_);
lean_ctor_set(v___x_5251_, 1, v___x_5250_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_4789_, v___x_5251_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_5252_ = _res.v0;
v___y_5253_ = _res.v1;
}
if (v___y_5253_ == 0)
{
lean_dec(v___y_5252_);
v___y_5222_ = v_a_4452_;
v___y_5223_ = v_a_4453_;
v___y_5224_ = v_a_4454_;
v___y_5225_ = v_a_4455_;
goto v___jp_5221_;
}
else
{
uint8_t v_tag_5254_; 
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_5254_ = 1;
struct lean_results_1 _res = {v___y_5252_, v_tag_5254_};
return _res;
}
}
}
else
{
uint8_t v_tag_5255_; 
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_5255_ = 1;
struct lean_results_1 _res = {v___y_5246_, v_tag_5255_};
return _res;
}
v___jp_5101_:
{
lean_object* v___x_5111_; lean_object* v___x_5112_; lean_object* v___x_5113_; lean_object* v___y_5114_; uint8_t v___y_5115_; 
v___x_5111_ = lean_box(0);
v___x_5112_ = lean_box(v_isEta_4451_);
v___x_5113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5113_, 0, v___x_5111_);
lean_ctor_set(v___x_5113_, 1, v___x_5112_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg(v___y_5103_, v___y_5105_, v___y_5104_, v_compile_4445_, v_logCompileErrors_4446_, v_isMeta_4447_, v_hasTrace_4736_, v_exposeAux_4448_, v_val_5097_, v_expectedType_4450_, v_numParams_5106_, v___x_5113_, v___y_5107_, v___y_5108_, v___y_5109_, v___y_5110_);
v___y_5114_ = _res.v0;
v___y_5115_ = _res.v1;
}
lean_dec_ref(v___y_5104_);
lean_dec(v___y_5103_);
if (v___y_5115_ == 0)
{
lean_object* v_fst_5116_; 
v_fst_5116_ = lean_ctor_get(v___y_5114_, 0);
lean_inc(v_fst_5116_);
lean_dec(v___y_5114_);
if (!lean_is_scalar(v_fst_5116_))
{
lean_object* v_val_5127_; uint8_t v_tag_5128_; 
lean_dec_ref(v___y_5105_);
lean_dec_ref(v___y_5102_);
lean_del_object(v___x_5099_);
v_val_5127_ = lean_ctor_get(v_fst_5116_, 0);
lean_inc(v_val_5127_);
lean_dec_ref_known(v_fst_5116_, 1);
v_tag_5128_ = 0;
struct lean_results_1 _res = {v_val_5127_, v_tag_5128_};
return _res;
}
else
{
size_t v_sz_5117_; size_t v___x_5118_; lean_object* v___y_5119_; uint8_t v___y_5120_; 
v_sz_5117_ = lean_array_size(v___y_5105_);
v___x_5118_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__9(v_sz_5117_, v___x_5118_, v___y_5105_, v___y_5107_, v___y_5108_, v___y_5109_, v___y_5110_);
v___y_5119_ = _res.v0;
v___y_5120_ = _res.v1;
}
if (v___y_5120_ == 0)
{
lean_object* v___x_5121_; lean_object* v___x_5123_; 
v___x_5121_ = l_Lean_mkAppN(v___y_5102_, v___y_5119_);
lean_dec(v___y_5119_);
if (v_isShared_5100_ == 0)
{
lean_ctor_set(v___x_5099_, 0, v___x_5121_);
v___x_5123_ = v___x_5099_;
goto v_reusejp_5122_;
}
else
{
lean_object* v_reuseFailAlloc_5125_; 
v_reuseFailAlloc_5125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5125_, 0, v___x_5121_);
v___x_5123_ = v_reuseFailAlloc_5125_;
goto v_reusejp_5122_;
}
v_reusejp_5122_:
{
uint8_t v_tag_5124_; 
v_tag_5124_ = 0;
struct lean_results_1 _res = {v___x_5123_, v_tag_5124_};
return _res;
}
}
else
{
uint8_t v_tag_5126_; 
lean_dec_ref(v___y_5102_);
lean_del_object(v___x_5099_);
v_tag_5126_ = 1;
struct lean_results_1 _res = {v___y_5119_, v_tag_5126_};
return _res;
}
}
}
else
{
uint8_t v_tag_5129_; 
lean_dec_ref(v___y_5105_);
lean_dec_ref(v___y_5102_);
lean_del_object(v___x_5099_);
v_tag_5129_ = 1;
struct lean_results_1 _res = {v___y_5114_, v_tag_5129_};
return _res;
}
}
v___jp_5130_:
{
lean_object* v___x_5137_; 
v___x_5137_ = l_Lean_Expr_constName_x3f(v_f_5131_);
if (!lean_is_scalar(v___x_5137_))
{
lean_object* v_val_5138_; lean_object* v___y_5139_; uint8_t v___y_5140_; 
v_val_5138_ = lean_ctor_get(v___x_5137_, 0);
lean_inc(v_val_5138_);
lean_dec_ref_known(v___x_5137_, 1);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7(v_val_5138_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_);
v___y_5139_ = _res.v0;
v___y_5140_ = _res.v1;
}
if (v___y_5140_ == 0)
{
if (lean_obj_tag(v___y_5139_) == 6)
{
lean_object* v_val_5141_; lean_object* v___x_5142_; 
lean_dec_ref(v_inst_4449_);
v_val_5141_ = lean_ctor_get(v___y_5139_, 0);
lean_inc_ref(v_val_5141_);
lean_dec_ref_known(v___y_5139_, 1);
lean_inc_ref(v_f_5131_);
v___x_5142_ = lean_infer_type(v_f_5131_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_);
if (lean_ptr_tag(v___x_5142_) == 0)
{
lean_object* v_a_5143_; uint8_t v___x_5144_; lean_object* v___y_5145_; uint8_t v___y_5146_; 
v_a_5143_ = lean_ctor_get(v___x_5142_, 0);
lean_inc(v_a_5143_);
lean_dec_ref_known(v___x_5142_, 1);
v___x_5144_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_a_5143_, v___x_5144_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_);
v___y_5145_ = _res.v0;
v___y_5146_ = _res.v1;
}
if (v___y_5146_ == 0)
{
lean_object* v_snd_5147_; lean_object* v_fst_5148_; lean_object* v___x_5150_; uint8_t v_isShared_5151_; uint8_t v_isSharedCheck_5202_; 
v_snd_5147_ = lean_ctor_get(v___y_5145_, 1);
v_fst_5148_ = lean_ctor_get(v___y_5145_, 0);
v_isSharedCheck_5202_ = !lean_is_exclusive(v___y_5145_);
if (v_isSharedCheck_5202_ == 0)
{
v___x_5150_ = v___y_5145_;
v_isShared_5151_ = v_isSharedCheck_5202_;
goto v_resetjp_5149_;
}
else
{
lean_inc(v_snd_5147_);
lean_inc(v_fst_5148_);
lean_dec(v___y_5145_);
v___x_5150_ = lean_box(0);
v_isShared_5151_ = v_isSharedCheck_5202_;
goto v_resetjp_5149_;
}
v_resetjp_5149_:
{
lean_object* v_snd_5152_; lean_object* v___x_5154_; uint8_t v_isShared_5155_; uint8_t v_isSharedCheck_5200_; 
v_snd_5152_ = lean_ctor_get(v_snd_5147_, 1);
v_isSharedCheck_5200_ = !lean_is_exclusive(v_snd_5147_);
if (v_isSharedCheck_5200_ == 0)
{
lean_object* v_unused_5201_; 
v_unused_5201_ = lean_ctor_get(v_snd_5147_, 0);
lean_dec(v_unused_5201_);
v___x_5154_ = v_snd_5147_;
v_isShared_5155_ = v_isSharedCheck_5200_;
goto v_resetjp_5153_;
}
else
{
lean_inc(v_snd_5152_);
lean_dec(v_snd_5147_);
v___x_5154_ = lean_box(0);
v_isShared_5155_ = v_isSharedCheck_5200_;
goto v_resetjp_5153_;
}
v_resetjp_5153_:
{
lean_object* v___x_5156_; lean_object* v___x_5157_; uint8_t v___x_5158_; 
v___x_5156_ = lean_array_get_size(v_args_5132_);
v___x_5157_ = lean_array_get_size(v_fst_5148_);
v___x_5158_ = lean_nat_dec_eq(v___x_5156_, v___x_5157_);
if (v___x_5158_ == 0)
{
lean_object* v___x_5159_; lean_object* v___x_5160_; lean_object* v___x_5162_; 
lean_dec(v_snd_5152_);
lean_dec(v_fst_5148_);
lean_dec_ref(v_val_5141_);
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
v___x_5159_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__3);
v___x_5160_ = l_Lean_MessageData_ofExpr(v_f_5131_);
if (v_isShared_5155_ == 0)
{
lean_ctor_set_tag(v___x_5154_, 8);
lean_ctor_set(v___x_5154_, 1, v___x_5160_);
lean_ctor_set(v___x_5154_, 0, v___x_5159_);
v___x_5162_ = v___x_5154_;
goto v_reusejp_5161_;
}
else
{
lean_object* v_reuseFailAlloc_5174_; 
v_reuseFailAlloc_5174_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5174_, 0, v___x_5159_);
lean_ctor_set(v_reuseFailAlloc_5174_, 1, v___x_5160_);
v___x_5162_ = v_reuseFailAlloc_5174_;
goto v_reusejp_5161_;
}
v_reusejp_5161_:
{
lean_object* v___x_5163_; lean_object* v___x_5165_; 
v___x_5163_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__7___closed__3);
if (v_isShared_5151_ == 0)
{
lean_ctor_set_tag(v___x_5150_, 8);
lean_ctor_set(v___x_5150_, 1, v___x_5163_);
lean_ctor_set(v___x_5150_, 0, v___x_5162_);
v___x_5165_ = v___x_5150_;
goto v_reusejp_5164_;
}
else
{
lean_object* v_reuseFailAlloc_5173_; 
v_reuseFailAlloc_5173_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5173_, 0, v___x_5162_);
lean_ctor_set(v_reuseFailAlloc_5173_, 1, v___x_5163_);
v___x_5165_ = v_reuseFailAlloc_5173_;
goto v_reusejp_5164_;
}
v_reusejp_5164_:
{
lean_object* v___x_5166_; lean_object* v___x_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; lean_object* v___x_5170_; 
v___x_5166_ = lean_array_to_list(v_args_5132_);
v___x_5167_ = lean_box(0);
v___x_5168_ = l_List_mapTR_loop___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__13(v___x_5166_, v___x_5167_);
v___x_5169_ = l_Lean_MessageData_ofList(v___x_5168_);
v___x_5170_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5170_, 0, v___x_5165_);
lean_ctor_set(v___x_5170_, 1, v___x_5169_);
return l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v___x_5170_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_);
}
}
}
else
{
lean_object* v___y_5175_; uint8_t v___y_5176_; 
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4450_, v_snd_5152_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_);
v___y_5175_ = _res.v0;
v___y_5176_ = _res.v1;
}
if (v___y_5176_ == 0)
{
uint8_t v___x_5177_; 
v___x_5177_ = lean_unbox(v___y_5175_);
if (v___x_5177_ == 0)
{
lean_object* v_toConstantVal_5178_; lean_object* v_numParams_5179_; lean_object* v_name_5180_; lean_object* v___x_5181_; lean_object* v___x_5182_; lean_object* v___x_5184_; 
v_toConstantVal_5178_ = lean_ctor_get(v_val_5141_, 0);
lean_inc_ref(v_toConstantVal_5178_);
v_numParams_5179_ = lean_ctor_get(v_val_5141_, 3);
lean_inc(v_numParams_5179_);
lean_dec_ref(v_val_5141_);
v_name_5180_ = lean_ctor_get(v_toConstantVal_5178_, 0);
lean_inc(v_name_5180_);
lean_dec_ref(v_toConstantVal_5178_);
v___x_5181_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__5);
lean_inc_ref(v_expectedType_4450_);
v___x_5182_ = l_Lean_MessageData_ofExpr(v_expectedType_4450_);
if (v_isShared_5155_ == 0)
{
lean_ctor_set_tag(v___x_5154_, 8);
lean_ctor_set(v___x_5154_, 1, v___x_5182_);
lean_ctor_set(v___x_5154_, 0, v___x_5181_);
v___x_5184_ = v___x_5154_;
goto v_reusejp_5183_;
}
else
{
lean_object* v_reuseFailAlloc_5197_; 
v_reuseFailAlloc_5197_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5197_, 0, v___x_5181_);
lean_ctor_set(v_reuseFailAlloc_5197_, 1, v___x_5182_);
v___x_5184_ = v_reuseFailAlloc_5197_;
goto v_reusejp_5183_;
}
v_reusejp_5183_:
{
lean_object* v___x_5185_; lean_object* v___x_5187_; 
v___x_5185_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__7);
if (v_isShared_5151_ == 0)
{
lean_ctor_set_tag(v___x_5150_, 8);
lean_ctor_set(v___x_5150_, 1, v___x_5185_);
lean_ctor_set(v___x_5150_, 0, v___x_5184_);
v___x_5187_ = v___x_5150_;
goto v_reusejp_5186_;
}
else
{
lean_object* v_reuseFailAlloc_5196_; 
v_reuseFailAlloc_5196_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5196_, 0, v___x_5184_);
lean_ctor_set(v_reuseFailAlloc_5196_, 1, v___x_5185_);
v___x_5187_ = v_reuseFailAlloc_5196_;
goto v_reusejp_5186_;
}
v_reusejp_5186_:
{
uint8_t v___x_5188_; lean_object* v___x_5189_; lean_object* v___x_5190_; lean_object* v___x_5191_; lean_object* v___x_5192_; lean_object* v___y_5193_; uint8_t v___y_5194_; 
v___x_5188_ = lean_unbox(v___y_5175_);
lean_dec(v___y_5175_);
v___x_5189_ = l_Lean_MessageData_ofConstName(v_name_5180_, v___x_5188_);
v___x_5190_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5190_, 0, v___x_5187_);
lean_ctor_set(v___x_5190_, 1, v___x_5189_);
v___x_5191_ = lean_obj_once(&l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7, &l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7_once, _init_l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__7);
v___x_5192_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5192_, 0, v___x_5190_);
lean_ctor_set(v___x_5192_, 1, v___x_5191_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getFieldOrigin_spec__1___redArg(v___x_5192_, v___y_5133_, v___y_5134_, v___y_5135_, v___y_5136_);
v___y_5193_ = _res.v0;
v___y_5194_ = _res.v1;
}
if (v___y_5194_ == 0)
{
lean_dec(v___y_5193_);
v___y_5102_ = v_f_5131_;
v___y_5103_ = v___x_5156_;
v___y_5104_ = v_args_5132_;
v___y_5105_ = v_fst_5148_;
v_numParams_5106_ = v_numParams_5179_;
v___y_5107_ = v___y_5133_;
v___y_5108_ = v___y_5134_;
v___y_5109_ = v___y_5135_;
v___y_5110_ = v___y_5136_;
goto v___jp_5101_;
}
else
{
uint8_t v_tag_5195_; 
lean_dec(v_numParams_5179_);
lean_dec(v_fst_5148_);
lean_dec_ref(v_args_5132_);
lean_dec_ref(v_f_5131_);
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
v_tag_5195_ = 1;
struct lean_results_1 _res = {v___y_5193_, v_tag_5195_};
return _res;
}
}
}
}
else
{
lean_object* v_numParams_5198_; 
lean_dec(v___y_5175_);
lean_del_object(v___x_5154_);
lean_del_object(v___x_5150_);
v_numParams_5198_ = lean_ctor_get(v_val_5141_, 3);
lean_inc(v_numParams_5198_);
lean_dec_ref(v_val_5141_);
v___y_5102_ = v_f_5131_;
v___y_5103_ = v___x_5156_;
v___y_5104_ = v_args_5132_;
v___y_5105_ = v_fst_5148_;
v_numParams_5106_ = v_numParams_5198_;
v___y_5107_ = v___y_5133_;
v___y_5108_ = v___y_5134_;
v___y_5109_ = v___y_5135_;
v___y_5110_ = v___y_5136_;
goto v___jp_5101_;
}
}
else
{
uint8_t v_tag_5199_; 
lean_del_object(v___x_5154_);
lean_del_object(v___x_5150_);
lean_dec(v_fst_5148_);
lean_dec_ref(v_val_5141_);
lean_dec_ref(v_args_5132_);
lean_dec_ref(v_f_5131_);
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
v_tag_5199_ = 1;
struct lean_results_1 _res = {v___y_5175_, v_tag_5199_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_5203_; 
lean_dec_ref(v_val_5141_);
lean_dec_ref(v_args_5132_);
lean_dec_ref(v_f_5131_);
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
v_tag_5203_ = 1;
struct lean_results_1 _res = {v___y_5145_, v_tag_5203_};
return _res;
}
}
else
{
lean_object* v_a_5204_; uint8_t v_tag_5205_; 
lean_dec_ref(v_val_5141_);
lean_dec_ref(v_args_5132_);
lean_dec_ref(v_f_5131_);
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
v_a_5204_ = lean_ctor_get(v___x_5142_, 0);
lean_inc(v_a_5204_);
lean_dec_ref_known(v___x_5142_, 1);
v_tag_5205_ = 1;
struct lean_results_1 _res = {v_a_5204_, v_tag_5205_};
return _res;
}
}
else
{
lean_dec(v___y_5139_);
lean_dec_ref(v_args_5132_);
lean_dec_ref(v_f_5131_);
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
v___y_5081_ = v___y_5133_;
v___y_5082_ = v___y_5134_;
v___y_5083_ = v___y_5135_;
v___y_5084_ = v___y_5136_;
goto v___jp_5080_;
}
}
else
{
uint8_t v_tag_5206_; 
lean_dec_ref(v_args_5132_);
lean_dec_ref(v_f_5131_);
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_5206_ = 1;
struct lean_results_1 _res = {v___y_5139_, v_tag_5206_};
return _res;
}
}
else
{
lean_dec_ref(v_args_5132_);
lean_dec_ref(v_f_5131_);
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
v___y_5081_ = v___y_5133_;
v___y_5082_ = v___y_5134_;
v___y_5083_ = v___y_5135_;
v___y_5084_ = v___y_5136_;
goto v___jp_5080_;
}
}
v___jp_5207_:
{
lean_object* v___x_5212_; 
lean_inc_ref(v_inst_4449_);
v___x_5212_ = lean_whnf(v_inst_4449_, v___y_5208_, v___y_5209_, v___y_5210_, v___y_5211_);
if (lean_ptr_tag(v___x_5212_) == 0)
{
lean_object* v_a_5213_; lean_object* v___x_5214_; uint8_t v___x_5215_; 
v_a_5213_ = lean_ctor_get(v___x_5212_, 0);
lean_inc(v_a_5213_);
lean_dec_ref_known(v___x_5212_, 1);
v___x_5214_ = l_Lean_Expr_getAppFn(v_a_5213_);
v___x_5215_ = l_Lean_Expr_isApp(v_a_5213_);
if (v___x_5215_ == 0)
{
lean_object* v___x_5216_; 
lean_dec(v_a_5213_);
v___x_5216_ = ((lean_object*)(l_List_foldlM___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_getParentStructType_x3f_spec__1___closed__0));
v_f_5131_ = v___x_5214_;
v_args_5132_ = v___x_5216_;
v___y_5133_ = v___y_5208_;
v___y_5134_ = v___y_5209_;
v___y_5135_ = v___y_5210_;
v___y_5136_ = v___y_5211_;
goto v___jp_5130_;
}
else
{
lean_object* v___x_5217_; lean_object* v___x_5218_; 
v___x_5217_ = l_Lean_Expr_getAppNumArgs(v_a_5213_);
v___x_5218_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_5217_, v_a_5213_);
lean_dec(v_a_5213_);
lean_dec(v___x_5217_);
v_f_5131_ = v___x_5214_;
v_args_5132_ = v___x_5218_;
v___y_5133_ = v___y_5208_;
v___y_5134_ = v___y_5209_;
v___y_5135_ = v___y_5210_;
v___y_5136_ = v___y_5211_;
goto v___jp_5130_;
}
}
else
{
lean_object* v_a_5219_; uint8_t v_tag_5220_; 
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_a_5219_ = lean_ctor_get(v___x_5212_, 0);
lean_inc(v_a_5219_);
lean_dec_ref_known(v___x_5212_, 1);
v_tag_5220_ = 1;
struct lean_results_1 _res = {v_a_5219_, v_tag_5220_};
return _res;
}
}
v___jp_5221_:
{
lean_object* v___y_5226_; uint8_t v___y_5227_; 
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_expectedType_4450_, v___y_5222_, v___y_5223_, v___y_5224_, v___y_5225_);
v___y_5226_ = _res.v0;
v___y_5227_ = _res.v1;
}
if (v___y_5227_ == 0)
{
uint8_t v___x_5228_; 
v___x_5228_ = lean_unbox(v___y_5226_);
lean_dec(v___y_5226_);
if (v___x_5228_ == 0)
{
lean_object* v___x_5229_; 
v___x_5229_ = l_Lean_Expr_getAppFn(v_inst_4449_);
if (lean_ptr_tag(v___x_5229_) == 4)
{
lean_object* v_declName_5230_; lean_object* v___y_5231_; uint8_t v___y_5232_; 
v_declName_5230_ = lean_ctor_get(v___x_5229_, 0);
lean_inc(v_declName_5230_);
lean_dec_ref_known(v___x_5229_, 2);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14(v_declName_5230_, v_isMeta_4447_, v___y_5222_, v___y_5223_, v___y_5224_, v___y_5225_);
v___y_5231_ = _res.v0;
v___y_5232_ = _res.v1;
}
if (v___y_5232_ == 0)
{
lean_dec(v___y_5231_);
v___y_5208_ = v___y_5222_;
v___y_5209_ = v___y_5223_;
v___y_5210_ = v___y_5224_;
v___y_5211_ = v___y_5225_;
goto v___jp_5207_;
}
else
{
uint8_t v_tag_5233_; 
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_5233_ = 1;
struct lean_results_1 _res = {v___y_5231_, v_tag_5233_};
return _res;
}
}
else
{
lean_dec_ref(v___x_5229_);
v___y_5208_ = v___y_5222_;
v___y_5209_ = v___y_5223_;
v___y_5210_ = v___y_5224_;
v___y_5211_ = v___y_5225_;
goto v___jp_5207_;
}
}
else
{
lean_object* v___x_5234_; lean_object* v___x_5235_; uint8_t v___x_5236_; 
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
v___x_5234_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_5224_);
v___x_5235_ = l_Lean_Meta_backward_inferInstanceAs_wrap_instances;
v___x_5236_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_5234_, v___x_5235_);
lean_dec_ref(v___x_5234_);
if (v___x_5236_ == 0)
{
lean_object* v___x_5237_; uint8_t v_tag_5238_; 
lean_dec_ref(v_expectedType_4450_);
v___x_5237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5237_, 0, v_inst_4449_);
v_tag_5238_ = 0;
struct lean_results_1 _res = {v___x_5237_, v_tag_5238_};
return _res;
}
else
{
lean_object* v___x_5239_; lean_object* v___y_5240_; uint8_t v___y_5241_; 
v___x_5239_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkAuxTheorem(v_expectedType_4450_, v_inst_4449_, v_hasTrace_4736_, v___x_5239_, v_hasTrace_4736_, v___y_5222_, v___y_5223_, v___y_5224_, v___y_5225_);
v___y_5240_ = _res.v0;
v___y_5241_ = _res.v1;
}
if (v___y_5241_ == 0)
{
lean_object* v___x_5242_; uint8_t v_tag_5243_; 
v___x_5242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5242_, 0, v___y_5240_);
v_tag_5243_ = 0;
struct lean_results_1 _res = {v___x_5242_, v_tag_5243_};
return _res;
}
else
{
uint8_t v_tag_5244_; 
v_tag_5244_ = 1;
struct lean_results_1 _res = {v___y_5240_, v_tag_5244_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_5245_; 
lean_del_object(v___x_5099_);
lean_dec(v_val_5097_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_5245_ = 1;
struct lean_results_1 _res = {v___y_5226_, v_tag_5245_};
return _res;
}
}
}
}
else
{
lean_object* v___x_5257_; uint8_t v_tag_5258_; 
lean_dec(v___y_5095_);
lean_dec_ref(v_expectedType_4450_);
v___x_5257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5257_, 0, v_inst_4449_);
v_tag_5258_ = 0;
struct lean_results_1 _res = {v___x_5257_, v_tag_5258_};
return _res;
}
}
else
{
uint8_t v_tag_5259_; 
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_5259_ = 1;
struct lean_results_1 _res = {v___y_5095_, v_tag_5259_};
return _res;
}
v___jp_5080_:
{
lean_object* v___y_5085_; uint8_t v___y_5086_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_4789_, v___y_5081_, v___y_5082_, v___y_5083_, v___y_5084_);
v___y_5085_ = _res.v0;
v___y_5086_ = _res.v1;
}
if (v___y_5086_ == 0)
{
uint8_t v___x_5087_; 
v___x_5087_ = lean_unbox(v___y_5085_);
lean_dec(v___y_5085_);
if (v___x_5087_ == 0)
{
v___y_4758_ = v___y_5081_;
v___y_4759_ = v___y_5082_;
v___y_4760_ = v___y_5083_;
v___y_4761_ = v___y_5084_;
goto v___jp_4757_;
}
else
{
lean_object* v___x_5088_; lean_object* v___x_5089_; lean_object* v___x_5090_; lean_object* v___y_5091_; uint8_t v___y_5092_; 
v___x_5088_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___closed__1);
lean_inc_ref(v_inst_4449_);
v___x_5089_ = l_Lean_MessageData_ofExpr(v_inst_4449_);
v___x_5090_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5090_, 0, v___x_5088_);
lean_ctor_set(v___x_5090_, 1, v___x_5089_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_4789_, v___x_5090_, v___y_5081_, v___y_5082_, v___y_5083_, v___y_5084_);
v___y_5091_ = _res.v0;
v___y_5092_ = _res.v1;
}
if (v___y_5092_ == 0)
{
lean_dec(v___y_5091_);
v___y_4758_ = v___y_5081_;
v___y_4759_ = v___y_5082_;
v___y_4760_ = v___y_5083_;
v___y_4761_ = v___y_5084_;
goto v___jp_4757_;
}
else
{
uint8_t v_tag_5093_; 
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_5093_ = 1;
struct lean_results_1 _res = {v___y_5091_, v_tag_5093_};
return _res;
}
}
}
else
{
uint8_t v_tag_5094_; 
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_5094_ = 1;
struct lean_results_1 _res = {v___y_5085_, v_tag_5094_};
return _res;
}
}
}
else
{
goto v___jp_5040_;
}
}
else
{
goto v___jp_5040_;
}
v___jp_4979_:
{
lean_object* v___x_4983_; double v___x_4984_; double v___x_4985_; double v___x_4986_; double v___x_4987_; double v___x_4988_; lean_object* v___x_4989_; lean_object* v___x_4990_; lean_object* v___x_4991_; lean_object* v___x_4992_; 
v___x_4983_ = lean_io_mono_nanos_now();
v___x_4984_ = lean_float_of_nat(v___y_4981_);
lean_dec(v___y_4981_);
v___x_4985_ = lean_float_of_bits(4741671816366391296ULL);
v___x_4986_ = lean_float_div(v___x_4984_, v___x_4985_);
v___x_4987_ = lean_float_of_nat(v___x_4983_);
lean_dec(v___x_4983_);
v___x_4988_ = lean_float_div(v___x_4987_, v___x_4985_);
v___x_4989_ = lean_box_float(v___x_4986_);
v___x_4990_ = lean_box_float(v___x_4988_);
v___x_4991_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4991_, 0, v___x_4989_);
lean_ctor_set(v___x_4991_, 1, v___x_4990_);
v___x_4992_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4992_, 0, v_a_4982_);
lean_ctor_set(v___x_4992_, 1, v___x_4991_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16(v_cls_4789_, v_hasTrace_4736_, v___x_4976_, v_options_4734_, v___x_4978_, v___y_4980_, v___f_4974_, v___x_4992_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
}
v___jp_4995_:
{
lean_object* v___x_4999_; 
v___x_4999_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4999_, 0, v_a_4998_);
v___y_4980_ = v___y_4996_;
v___y_4981_ = v___y_4997_;
v_a_4982_ = v___x_4999_;
goto v___jp_4979_;
}
v___jp_5000_:
{
lean_object* v___x_5004_; 
v___x_5004_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5004_, 0, v_a_5003_);
v___y_4980_ = v___y_5001_;
v___y_4981_ = v___y_5002_;
v_a_4982_ = v___x_5004_;
goto v___jp_4979_;
}
v___jp_5005_:
{
if (lean_ptr_tag(v___y_5008_) == 0)
{
lean_object* v_a_5009_; 
v_a_5009_ = lean_ctor_get(v___y_5008_, 0);
lean_inc(v_a_5009_);
lean_dec_ref_known(v___y_5008_, 1);
v___y_5001_ = v___y_5006_;
v___y_5002_ = v___y_5007_;
v_a_5003_ = v_a_5009_;
goto v___jp_5000_;
}
else
{
lean_object* v_a_5010_; 
v_a_5010_ = lean_ctor_get(v___y_5008_, 0);
lean_inc(v_a_5010_);
lean_dec_ref_known(v___y_5008_, 1);
v___y_4996_ = v___y_5006_;
v___y_4997_ = v___y_5007_;
v_a_4998_ = v_a_5010_;
goto v___jp_4995_;
}
}
v___jp_5011_:
{
lean_object* v___x_5015_; double v___x_5016_; double v___x_5017_; lean_object* v___x_5018_; lean_object* v___x_5019_; lean_object* v___x_5020_; lean_object* v___x_5021_; 
v___x_5015_ = lean_io_get_num_heartbeats();
v___x_5016_ = lean_float_of_nat(v___y_5013_);
lean_dec(v___y_5013_);
v___x_5017_ = lean_float_of_nat(v___x_5015_);
lean_dec(v___x_5015_);
v___x_5018_ = lean_box_float(v___x_5016_);
v___x_5019_ = lean_box_float(v___x_5017_);
v___x_5020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5020_, 0, v___x_5018_);
lean_ctor_set(v___x_5020_, 1, v___x_5019_);
v___x_5021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5021_, 0, v_a_5014_);
lean_ctor_set(v___x_5021_, 1, v___x_5020_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16(v_cls_4789_, v_hasTrace_4736_, v___x_4976_, v_options_4734_, v___x_4978_, v___y_5012_, v___f_4974_, v___x_5021_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
}
v___jp_5024_:
{
lean_object* v___x_5028_; 
v___x_5028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5028_, 0, v_a_5027_);
v___y_5012_ = v___y_5025_;
v___y_5013_ = v___y_5026_;
v_a_5014_ = v___x_5028_;
goto v___jp_5011_;
}
v___jp_5029_:
{
lean_object* v___x_5033_; 
v___x_5033_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5033_, 0, v_a_5032_);
v___y_5012_ = v___y_5030_;
v___y_5013_ = v___y_5031_;
v_a_5014_ = v___x_5033_;
goto v___jp_5011_;
}
v___jp_5034_:
{
if (lean_ptr_tag(v___y_5037_) == 0)
{
lean_object* v_a_5038_; 
v_a_5038_ = lean_ctor_get(v___y_5037_, 0);
lean_inc(v_a_5038_);
lean_dec_ref_known(v___y_5037_, 1);
v___y_5025_ = v___y_5035_;
v___y_5026_ = v___y_5036_;
v_a_5027_ = v_a_5038_;
goto v___jp_5024_;
}
else
{
lean_object* v_a_5039_; 
v_a_5039_ = lean_ctor_get(v___y_5037_, 0);
lean_inc(v_a_5039_);
lean_dec_ref_known(v___y_5037_, 1);
v___y_5030_ = v___y_5035_;
v___y_5031_ = v___y_5036_;
v_a_5032_ = v_a_5039_;
goto v___jp_5029_;
}
}
v___jp_5040_:
{
lean_object* v___y_5041_; uint8_t v___y_5042_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__15___redArg(v_a_4455_);
v___y_5041_ = _res.v0;
v___y_5042_ = _res.v1;
}
if (v___y_5042_ == 0)
{
lean_object* v___x_5043_; uint8_t v___x_5044_; 
v___x_5043_ = l_Lean_trace_profiler_useHeartbeats;
v___x_5044_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v_options_4734_, v___x_5043_);
if (v___x_5044_ == 0)
{
lean_object* v___x_5045_; lean_object* v___y_5046_; uint8_t v___y_5047_; 
v___x_5045_ = lean_io_mono_nanos_now();
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_isClass_x3f(v_expectedType_4450_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_5046_ = _res.v0;
v___y_5047_ = _res.v1;
}
if (v___y_5047_ == 0)
{
if (lean_obj_tag(v___y_5046_) == 1)
{
lean_object* v_val_5048_; lean_object* v___y_5049_; uint8_t v___y_5050_; 
v_val_5048_ = lean_ctor_get(v___y_5046_, 0);
lean_inc(v_val_5048_);
lean_dec_ref_known(v___y_5046_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_4789_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_5049_ = _res.v0;
v___y_5050_ = _res.v1;
}
if (v___y_5050_ == 0)
{
uint8_t v___x_5051_; 
v___x_5051_ = lean_unbox(v___y_5049_);
lean_dec(v___y_5049_);
if (v___x_5051_ == 0)
{
lean_object* v___x_5052_; lean_object* v___x_5053_; 
v___x_5052_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__4(v_compile_4445_, v_logCompileErrors_4446_, v_isMeta_4447_, v_expectedType_4450_, v_inst_4449_, v_hasTrace_4736_, v_exposeAux_4448_, v___f_4975_, v_cls_4789_, v_isEta_4451_, v_val_5048_, v___x_5052_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___x_5053_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5053_, 0, _res.v0);
}
v___y_5006_ = v___y_5041_;
v___y_5007_ = v___x_5045_;
v___y_5008_ = v___x_5053_;
goto v___jp_5005_;
}
else
{
lean_object* v___x_5054_; lean_object* v___x_5055_; lean_object* v___x_5056_; lean_object* v___y_5057_; uint8_t v___y_5058_; 
v___x_5054_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1);
lean_inc(v_val_5048_);
v___x_5055_ = l_Lean_MessageData_ofName(v_val_5048_);
v___x_5056_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5056_, 0, v___x_5054_);
lean_ctor_set(v___x_5056_, 1, v___x_5055_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_4789_, v___x_5056_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_5057_ = _res.v0;
v___y_5058_ = _res.v1;
}
if (v___y_5058_ == 0)
{
lean_object* v___x_5059_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__4(v_compile_4445_, v_logCompileErrors_4446_, v_isMeta_4447_, v_expectedType_4450_, v_inst_4449_, v_hasTrace_4736_, v_exposeAux_4448_, v___f_4975_, v_cls_4789_, v_isEta_4451_, v_val_5048_, v___y_5057_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___x_5059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5059_, 0, _res.v0);
}
v___y_5006_ = v___y_5041_;
v___y_5007_ = v___x_5045_;
v___y_5008_ = v___x_5059_;
goto v___jp_5005_;
}
else
{
lean_dec(v_val_5048_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v___y_4996_ = v___y_5041_;
v___y_4997_ = v___x_5045_;
v_a_4998_ = v___y_5057_;
goto v___jp_4995_;
}
}
}
else
{
lean_dec(v_val_5048_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v___y_4996_ = v___y_5041_;
v___y_4997_ = v___x_5045_;
v_a_4998_ = v___y_5049_;
goto v___jp_4995_;
}
}
else
{
lean_object* v___x_5060_; 
lean_dec(v___y_5046_);
lean_dec_ref(v_expectedType_4450_);
v___x_5060_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5060_, 0, v_inst_4449_);
v___y_5001_ = v___y_5041_;
v___y_5002_ = v___x_5045_;
v_a_5003_ = v___x_5060_;
goto v___jp_5000_;
}
}
else
{
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v___y_4996_ = v___y_5041_;
v___y_4997_ = v___x_5045_;
v_a_4998_ = v___y_5046_;
goto v___jp_4995_;
}
}
else
{
lean_object* v___x_5061_; lean_object* v___y_5062_; uint8_t v___y_5063_; 
v___x_5061_ = lean_io_get_num_heartbeats();
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_isClass_x3f(v_expectedType_4450_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_5062_ = _res.v0;
v___y_5063_ = _res.v1;
}
if (v___y_5063_ == 0)
{
if (lean_obj_tag(v___y_5062_) == 1)
{
lean_object* v_val_5064_; lean_object* v___y_5065_; uint8_t v___y_5066_; 
v_val_5064_ = lean_ctor_get(v___y_5062_, 0);
lean_inc(v_val_5064_);
lean_dec_ref_known(v___y_5062_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__0(v_cls_4789_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_5065_ = _res.v0;
v___y_5066_ = _res.v1;
}
if (v___y_5066_ == 0)
{
uint8_t v___x_5067_; 
v___x_5067_ = lean_unbox(v___y_5065_);
lean_dec(v___y_5065_);
if (v___x_5067_ == 0)
{
lean_object* v___x_5068_; lean_object* v___x_5069_; 
v___x_5068_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2(v_compile_4445_, v_logCompileErrors_4446_, v_isMeta_4447_, v_expectedType_4450_, v_inst_4449_, v___x_5044_, v_exposeAux_4448_, v___f_4975_, v_cls_4789_, v_isEta_4451_, v_val_5064_, v___x_5068_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___x_5069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5069_, 0, _res.v0);
}
v___y_5035_ = v___y_5041_;
v___y_5036_ = v___x_5061_;
v___y_5037_ = v___x_5069_;
goto v___jp_5034_;
}
else
{
lean_object* v___x_5070_; lean_object* v___x_5071_; lean_object* v___x_5072_; lean_object* v___y_5073_; uint8_t v___y_5074_; 
v___x_5070_ = lean_obj_once(&l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1, &l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1_once, _init_l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___closed__1);
lean_inc(v_val_5064_);
v___x_5071_ = l_Lean_MessageData_ofName(v_val_5064_);
v___x_5072_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5072_, 0, v___x_5070_);
lean_ctor_set(v___x_5072_, 1, v___x_5071_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__6(v_cls_4789_, v___x_5072_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___y_5073_ = _res.v0;
v___y_5074_ = _res.v1;
}
if (v___y_5074_ == 0)
{
lean_object* v___x_5075_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2(v_compile_4445_, v_logCompileErrors_4446_, v_isMeta_4447_, v_expectedType_4450_, v_inst_4449_, v___x_5044_, v_exposeAux_4448_, v___f_4975_, v_cls_4789_, v_isEta_4451_, v_val_5064_, v___y_5073_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v___x_5075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5075_, 0, _res.v0);
}
v___y_5035_ = v___y_5041_;
v___y_5036_ = v___x_5061_;
v___y_5037_ = v___x_5075_;
goto v___jp_5034_;
}
else
{
lean_dec(v_val_5064_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v___y_5030_ = v___y_5041_;
v___y_5031_ = v___x_5061_;
v_a_5032_ = v___y_5073_;
goto v___jp_5029_;
}
}
}
else
{
lean_dec(v_val_5064_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v___y_5030_ = v___y_5041_;
v___y_5031_ = v___x_5061_;
v_a_5032_ = v___y_5065_;
goto v___jp_5029_;
}
}
else
{
lean_object* v___x_5076_; 
lean_dec(v___y_5062_);
lean_dec_ref(v_expectedType_4450_);
v___x_5076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5076_, 0, v_inst_4449_);
v___y_5025_ = v___y_5041_;
v___y_5026_ = v___x_5061_;
v_a_5027_ = v___x_5076_;
goto v___jp_5024_;
}
}
else
{
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v___y_5030_ = v___y_5041_;
v___y_5031_ = v___x_5061_;
v_a_5032_ = v___y_5062_;
goto v___jp_5029_;
}
}
}
else
{
uint8_t v_tag_5077_; 
lean_dec_ref(v___f_4974_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_5077_ = 1;
struct lean_results_1 _res = {v___y_5041_, v_tag_5077_};
return _res;
}
}
}
v___jp_4457_:
{
lean_object* v___y_4462_; uint8_t v___y_4463_; 
{
struct lean_results_1 _res = l_Lean_enableRealizationsForConst(v___y_4459_, v___y_4460_, v___y_4461_);
v___y_4462_ = _res.v0;
v___y_4463_ = _res.v1;
}
if (v___y_4463_ == 0)
{
lean_object* v___x_4464_; uint8_t v_tag_4465_; 
lean_dec(v___y_4462_);
v___x_4464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4464_, 0, v___y_4458_);
v_tag_4465_ = 0;
struct lean_results_1 _res = {v___x_4464_, v_tag_4465_};
return _res;
}
else
{
uint8_t v_tag_4466_; 
lean_dec_ref(v___y_4458_);
v_tag_4466_ = 1;
struct lean_results_1 _res = {v___y_4462_, v_tag_4466_};
return _res;
}
}
v___jp_4467_:
{
if (v_compile_4445_ == 0)
{
v___y_4458_ = v___y_4468_;
v___y_4459_ = v___y_4469_;
v___y_4460_ = v___y_4470_;
v___y_4461_ = v___y_4471_;
goto v___jp_4457_;
}
else
{
lean_object* v___x_4472_; lean_object* v___x_4473_; lean_object* v___x_4474_; lean_object* v___y_4475_; uint8_t v___y_4476_; 
v___x_4472_ = lean_unsigned_to_nat(1u);
v___x_4473_ = lean_mk_empty_array_with_capacity(v___x_4472_);
lean_inc(v___y_4469_);
v___x_4474_ = lean_array_push(v___x_4473_, v___y_4469_);
{
struct lean_results_1 _res = l_Lean_compileDecls(v___x_4474_, v_logCompileErrors_4446_, v___y_4470_, v___y_4471_);
v___y_4475_ = _res.v0;
v___y_4476_ = _res.v1;
}
if (v___y_4476_ == 0)
{
lean_dec(v___y_4475_);
v___y_4458_ = v___y_4468_;
v___y_4459_ = v___y_4469_;
v___y_4460_ = v___y_4470_;
v___y_4461_ = v___y_4471_;
goto v___jp_4457_;
}
else
{
uint8_t v_tag_4477_; 
lean_dec(v___y_4469_);
lean_dec_ref(v___y_4468_);
v_tag_4477_ = 1;
struct lean_results_1 _res = {v___y_4475_, v_tag_4477_};
return _res;
}
}
}
v___jp_4478_:
{
lean_object* v___y_4485_; uint8_t v___y_4486_; 
lean_inc(v___y_4481_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg(v___y_4481_, v___y_4484_, v___y_4482_, v___y_4483_);
v___y_4485_ = _res.v0;
v___y_4486_ = _res.v1;
}
if (v___y_4486_ == 0)
{
lean_dec(v___y_4485_);
if (v_isMeta_4447_ == 0)
{
v___y_4468_ = v___y_4480_;
v___y_4469_ = v___y_4481_;
v___y_4470_ = v___y_4479_;
v___y_4471_ = v___y_4483_;
goto v___jp_4467_;
}
else
{
lean_object* v___x_4487_; lean_object* v_env_4488_; lean_object* v_nextMacroScope_4489_; lean_object* v_ngen_4490_; lean_object* v_auxDeclNGen_4491_; lean_object* v_traceState_4492_; lean_object* v_recordedDeps_4493_; lean_object* v_messages_4494_; lean_object* v_infoState_4495_; lean_object* v_snapshotTasks_4496_; lean_object* v___x_4498_; uint8_t v_isShared_4499_; uint8_t v_isSharedCheck_4521_; 
v___x_4487_ = lean_st_ref_take(v___y_4483_);
v_env_4488_ = lean_ctor_get(v___x_4487_, 0);
v_nextMacroScope_4489_ = lean_ctor_get(v___x_4487_, 1);
v_ngen_4490_ = lean_ctor_get(v___x_4487_, 2);
v_auxDeclNGen_4491_ = lean_ctor_get(v___x_4487_, 3);
v_traceState_4492_ = lean_ctor_get(v___x_4487_, 4);
v_recordedDeps_4493_ = lean_ctor_get(v___x_4487_, 6);
v_messages_4494_ = lean_ctor_get(v___x_4487_, 7);
v_infoState_4495_ = lean_ctor_get(v___x_4487_, 8);
v_snapshotTasks_4496_ = lean_ctor_get(v___x_4487_, 9);
v_isSharedCheck_4521_ = !lean_is_exclusive(v___x_4487_);
if (v_isSharedCheck_4521_ == 0)
{
lean_object* v_unused_4522_; 
v_unused_4522_ = lean_ctor_get(v___x_4487_, 5);
lean_dec(v_unused_4522_);
v___x_4498_ = v___x_4487_;
v_isShared_4499_ = v_isSharedCheck_4521_;
goto v_resetjp_4497_;
}
else
{
lean_inc(v_snapshotTasks_4496_);
lean_inc(v_infoState_4495_);
lean_inc(v_messages_4494_);
lean_inc(v_recordedDeps_4493_);
lean_inc(v_traceState_4492_);
lean_inc(v_auxDeclNGen_4491_);
lean_inc(v_ngen_4490_);
lean_inc(v_nextMacroScope_4489_);
lean_inc(v_env_4488_);
lean_dec(v___x_4487_);
v___x_4498_ = lean_box(0);
v_isShared_4499_ = v_isSharedCheck_4521_;
goto v_resetjp_4497_;
}
v_resetjp_4497_:
{
lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4503_; 
lean_inc(v___y_4481_);
v___x_4500_ = l_Lean_markMeta(v_env_4488_, v___y_4481_);
v___x_4501_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1);
if (v_isShared_4499_ == 0)
{
lean_ctor_set(v___x_4498_, 5, v___x_4501_);
lean_ctor_set(v___x_4498_, 0, v___x_4500_);
v___x_4503_ = v___x_4498_;
goto v_reusejp_4502_;
}
else
{
lean_object* v_reuseFailAlloc_4520_; 
v_reuseFailAlloc_4520_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4520_, 0, v___x_4500_);
lean_ctor_set(v_reuseFailAlloc_4520_, 1, v_nextMacroScope_4489_);
lean_ctor_set(v_reuseFailAlloc_4520_, 2, v_ngen_4490_);
lean_ctor_set(v_reuseFailAlloc_4520_, 3, v_auxDeclNGen_4491_);
lean_ctor_set(v_reuseFailAlloc_4520_, 4, v_traceState_4492_);
lean_ctor_set(v_reuseFailAlloc_4520_, 5, v___x_4501_);
lean_ctor_set(v_reuseFailAlloc_4520_, 6, v_recordedDeps_4493_);
lean_ctor_set(v_reuseFailAlloc_4520_, 7, v_messages_4494_);
lean_ctor_set(v_reuseFailAlloc_4520_, 8, v_infoState_4495_);
lean_ctor_set(v_reuseFailAlloc_4520_, 9, v_snapshotTasks_4496_);
v___x_4503_ = v_reuseFailAlloc_4520_;
goto v_reusejp_4502_;
}
v_reusejp_4502_:
{
lean_object* v___x_4504_; lean_object* v___x_4505_; lean_object* v_mctx_4506_; lean_object* v_zetaDeltaFVarIds_4507_; lean_object* v_postponed_4508_; lean_object* v_diag_4509_; lean_object* v___x_4511_; uint8_t v_isShared_4512_; uint8_t v_isSharedCheck_4518_; 
v___x_4504_ = lean_st_ref_put(v___y_4483_, v___x_4503_);
v___x_4505_ = lean_st_ref_take(v___y_4482_);
v_mctx_4506_ = lean_ctor_get(v___x_4505_, 0);
v_zetaDeltaFVarIds_4507_ = lean_ctor_get(v___x_4505_, 2);
v_postponed_4508_ = lean_ctor_get(v___x_4505_, 3);
v_diag_4509_ = lean_ctor_get(v___x_4505_, 4);
v_isSharedCheck_4518_ = !lean_is_exclusive(v___x_4505_);
if (v_isSharedCheck_4518_ == 0)
{
lean_object* v_unused_4519_; 
v_unused_4519_ = lean_ctor_get(v___x_4505_, 1);
lean_dec(v_unused_4519_);
v___x_4511_ = v___x_4505_;
v_isShared_4512_ = v_isSharedCheck_4518_;
goto v_resetjp_4510_;
}
else
{
lean_inc(v_diag_4509_);
lean_inc(v_postponed_4508_);
lean_inc(v_zetaDeltaFVarIds_4507_);
lean_inc(v_mctx_4506_);
lean_dec(v___x_4505_);
v___x_4511_ = lean_box(0);
v_isShared_4512_ = v_isSharedCheck_4518_;
goto v_resetjp_4510_;
}
v_resetjp_4510_:
{
lean_object* v___x_4513_; lean_object* v___x_4515_; 
v___x_4513_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6);
if (v_isShared_4512_ == 0)
{
lean_ctor_set(v___x_4511_, 1, v___x_4513_);
v___x_4515_ = v___x_4511_;
goto v_reusejp_4514_;
}
else
{
lean_object* v_reuseFailAlloc_4517_; 
v_reuseFailAlloc_4517_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4517_, 0, v_mctx_4506_);
lean_ctor_set(v_reuseFailAlloc_4517_, 1, v___x_4513_);
lean_ctor_set(v_reuseFailAlloc_4517_, 2, v_zetaDeltaFVarIds_4507_);
lean_ctor_set(v_reuseFailAlloc_4517_, 3, v_postponed_4508_);
lean_ctor_set(v_reuseFailAlloc_4517_, 4, v_diag_4509_);
v___x_4515_ = v_reuseFailAlloc_4517_;
goto v_reusejp_4514_;
}
v_reusejp_4514_:
{
lean_object* v___x_4516_; 
v___x_4516_ = lean_st_ref_put(v___y_4482_, v___x_4515_);
v___y_4468_ = v___y_4480_;
v___y_4469_ = v___y_4481_;
v___y_4470_ = v___y_4479_;
v___y_4471_ = v___y_4483_;
goto v___jp_4467_;
}
}
}
}
}
}
else
{
uint8_t v_tag_4523_; 
lean_dec(v___y_4481_);
lean_dec_ref(v___y_4480_);
v_tag_4523_ = 1;
struct lean_results_1 _res = {v___y_4485_, v_tag_4523_};
return _res;
}
}
v___jp_4524_:
{
if (lean_ptr_tag(v___y_4530_) == 0)
{
lean_object* v_a_4531_; uint8_t v___x_4532_; 
v_a_4531_ = lean_ctor_get(v___y_4530_, 0);
lean_inc(v_a_4531_);
lean_dec_ref_known(v___y_4530_, 1);
v___x_4532_ = lean_unbox(v_a_4531_);
lean_dec(v_a_4531_);
if (v___x_4532_ == 0)
{
uint8_t v___x_4533_; 
v___x_4533_ = 1;
v___y_4479_ = v___y_4525_;
v___y_4480_ = v___y_4526_;
v___y_4481_ = v___y_4527_;
v___y_4482_ = v___y_4528_;
v___y_4483_ = v___y_4529_;
v___y_4484_ = v___x_4533_;
goto v___jp_4478_;
}
else
{
uint8_t v___x_4534_; 
v___x_4534_ = 3;
v___y_4479_ = v___y_4525_;
v___y_4480_ = v___y_4526_;
v___y_4481_ = v___y_4527_;
v___y_4482_ = v___y_4528_;
v___y_4483_ = v___y_4529_;
v___y_4484_ = v___x_4534_;
goto v___jp_4478_;
}
}
else
{
lean_object* v_a_4535_; uint8_t v_tag_4536_; 
lean_dec(v___y_4527_);
lean_dec_ref(v___y_4526_);
v_a_4535_ = lean_ctor_get(v___y_4530_, 0);
lean_inc(v_a_4535_);
lean_dec_ref_known(v___y_4530_, 1);
v_tag_4536_ = 1;
struct lean_results_1 _res = {v_a_4535_, v_tag_4536_};
return _res;
}
}
v___jp_4537_:
{
lean_object* v___y_4546_; uint8_t v___y_4547_; 
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(v___y_4543_, v___y_4545_, v___y_4539_, v___y_4541_, v___y_4538_, v___y_4544_);
v___y_4546_ = _res.v0;
v___y_4547_ = _res.v1;
}
if (v___y_4547_ == 0)
{
lean_object* v___x_4548_; uint8_t v_transparency_4549_; uint8_t v___x_4550_; uint8_t v___x_4551_; 
v___x_4548_ = l_Lean_Meta_Context_config(v___y_4539_);
v_transparency_4549_ = lean_ctor_get_uint8(v___x_4548_, 9);
lean_dec_ref(v___x_4548_);
v___x_4550_ = 5;
v___x_4551_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4549_, v___x_4550_);
if (v___x_4551_ == 0)
{
lean_object* v_keyedConfig_4552_; uint8_t v_trackZetaDelta_4553_; lean_object* v_zetaDeltaSet_4554_; lean_object* v_lctx_4555_; lean_object* v_localInstances_4556_; lean_object* v_defEqCtx_x3f_4557_; lean_object* v_synthPendingDepth_4558_; lean_object* v_customCanUnfoldPredicate_x3f_4559_; uint8_t v_univApprox_4560_; uint8_t v_inTypeClassResolution_4561_; uint8_t v_cacheInferType_4562_; lean_object* v___x_4563_; lean_object* v___x_4564_; lean_object* v___x_4565_; 
v_keyedConfig_4552_ = lean_ctor_get(v___y_4539_, 0);
v_trackZetaDelta_4553_ = lean_ctor_get_uint8(v___y_4539_, sizeof(void*)*7);
v_zetaDeltaSet_4554_ = lean_ctor_get(v___y_4539_, 1);
v_lctx_4555_ = lean_ctor_get(v___y_4539_, 2);
v_localInstances_4556_ = lean_ctor_get(v___y_4539_, 3);
v_defEqCtx_x3f_4557_ = lean_ctor_get(v___y_4539_, 4);
v_synthPendingDepth_4558_ = lean_ctor_get(v___y_4539_, 5);
v_customCanUnfoldPredicate_x3f_4559_ = lean_ctor_get(v___y_4539_, 6);
v_univApprox_4560_ = lean_ctor_get_uint8(v___y_4539_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4561_ = lean_ctor_get_uint8(v___y_4539_, sizeof(void*)*7 + 2);
v_cacheInferType_4562_ = lean_ctor_get_uint8(v___y_4539_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_4552_);
v___x_4563_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4550_, v_keyedConfig_4552_);
lean_inc(v_customCanUnfoldPredicate_x3f_4559_);
lean_inc(v_synthPendingDepth_4558_);
lean_inc(v_defEqCtx_x3f_4557_);
lean_inc_ref(v_localInstances_4556_);
lean_inc_ref(v_lctx_4555_);
lean_inc(v_zetaDeltaSet_4554_);
v___x_4564_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4564_, 0, v___x_4563_);
lean_ctor_set(v___x_4564_, 1, v_zetaDeltaSet_4554_);
lean_ctor_set(v___x_4564_, 2, v_lctx_4555_);
lean_ctor_set(v___x_4564_, 3, v_localInstances_4556_);
lean_ctor_set(v___x_4564_, 4, v_defEqCtx_x3f_4557_);
lean_ctor_set(v___x_4564_, 5, v_synthPendingDepth_4558_);
lean_ctor_set(v___x_4564_, 6, v_customCanUnfoldPredicate_x3f_4559_);
lean_ctor_set_uint8(v___x_4564_, sizeof(void*)*7, v_trackZetaDelta_4553_);
lean_ctor_set_uint8(v___x_4564_, sizeof(void*)*7 + 1, v_univApprox_4560_);
lean_ctor_set_uint8(v___x_4564_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4561_);
lean_ctor_set_uint8(v___x_4564_, sizeof(void*)*7 + 3, v_cacheInferType_4562_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4450_, v___y_4542_, v___x_4564_, v___y_4541_, v___y_4538_, v___y_4544_);
v___x_4565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4565_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4564_, 7);
v___y_4525_ = v___y_4538_;
v___y_4526_ = v___y_4546_;
v___y_4527_ = v___y_4540_;
v___y_4528_ = v___y_4541_;
v___y_4529_ = v___y_4544_;
v___y_4530_ = v___x_4565_;
goto v___jp_4524_;
}
else
{
lean_object* v___x_4566_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4450_, v___y_4542_, v___y_4539_, v___y_4541_, v___y_4538_, v___y_4544_);
v___x_4566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4566_, 0, _res.v0);
}
v___y_4525_ = v___y_4538_;
v___y_4526_ = v___y_4546_;
v___y_4527_ = v___y_4540_;
v___y_4528_ = v___y_4541_;
v___y_4529_ = v___y_4544_;
v___y_4530_ = v___x_4566_;
goto v___jp_4524_;
}
}
else
{
uint8_t v_tag_4567_; 
lean_dec_ref(v___y_4542_);
lean_dec(v___y_4540_);
lean_dec_ref(v_expectedType_4450_);
v_tag_4567_ = 1;
struct lean_results_1 _res = {v___y_4546_, v_tag_4567_};
return _res;
}
}
v___jp_4568_:
{
lean_object* v___y_4573_; uint8_t v___y_4574_; 
{
struct lean_results_1 _res = l_Lean_enableRealizationsForConst(v___y_4570_, v___y_4571_, v___y_4572_);
v___y_4573_ = _res.v0;
v___y_4574_ = _res.v1;
}
if (v___y_4574_ == 0)
{
lean_object* v___x_4575_; uint8_t v_tag_4576_; 
lean_dec(v___y_4573_);
v___x_4575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4575_, 0, v___y_4569_);
v_tag_4576_ = 0;
struct lean_results_1 _res = {v___x_4575_, v_tag_4576_};
return _res;
}
else
{
uint8_t v_tag_4577_; 
lean_dec_ref(v___y_4569_);
v_tag_4577_ = 1;
struct lean_results_1 _res = {v___y_4573_, v_tag_4577_};
return _res;
}
}
v___jp_4578_:
{
if (v_compile_4445_ == 0)
{
v___y_4569_ = v___y_4579_;
v___y_4570_ = v___y_4580_;
v___y_4571_ = v___y_4581_;
v___y_4572_ = v___y_4582_;
goto v___jp_4568_;
}
else
{
lean_object* v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4585_; lean_object* v___y_4586_; uint8_t v___y_4587_; 
v___x_4583_ = lean_unsigned_to_nat(1u);
v___x_4584_ = lean_mk_empty_array_with_capacity(v___x_4583_);
lean_inc(v___y_4580_);
v___x_4585_ = lean_array_push(v___x_4584_, v___y_4580_);
{
struct lean_results_1 _res = l_Lean_compileDecls(v___x_4585_, v_logCompileErrors_4446_, v___y_4581_, v___y_4582_);
v___y_4586_ = _res.v0;
v___y_4587_ = _res.v1;
}
if (v___y_4587_ == 0)
{
lean_dec(v___y_4586_);
v___y_4569_ = v___y_4579_;
v___y_4570_ = v___y_4580_;
v___y_4571_ = v___y_4581_;
v___y_4572_ = v___y_4582_;
goto v___jp_4568_;
}
else
{
uint8_t v_tag_4588_; 
lean_dec(v___y_4580_);
lean_dec_ref(v___y_4579_);
v_tag_4588_ = 1;
struct lean_results_1 _res = {v___y_4586_, v_tag_4588_};
return _res;
}
}
}
v___jp_4589_:
{
lean_object* v___y_4596_; uint8_t v___y_4597_; 
lean_inc(v___y_4594_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg(v___y_4594_, v___y_4595_, v___y_4593_, v___y_4592_);
v___y_4596_ = _res.v0;
v___y_4597_ = _res.v1;
}
if (v___y_4597_ == 0)
{
lean_dec(v___y_4596_);
if (v_isMeta_4447_ == 0)
{
v___y_4579_ = v___y_4590_;
v___y_4580_ = v___y_4594_;
v___y_4581_ = v___y_4591_;
v___y_4582_ = v___y_4592_;
goto v___jp_4578_;
}
else
{
lean_object* v___x_4598_; lean_object* v_env_4599_; lean_object* v_nextMacroScope_4600_; lean_object* v_ngen_4601_; lean_object* v_auxDeclNGen_4602_; lean_object* v_traceState_4603_; lean_object* v_recordedDeps_4604_; lean_object* v_messages_4605_; lean_object* v_infoState_4606_; lean_object* v_snapshotTasks_4607_; lean_object* v___x_4609_; uint8_t v_isShared_4610_; uint8_t v_isSharedCheck_4632_; 
v___x_4598_ = lean_st_ref_take(v___y_4592_);
v_env_4599_ = lean_ctor_get(v___x_4598_, 0);
v_nextMacroScope_4600_ = lean_ctor_get(v___x_4598_, 1);
v_ngen_4601_ = lean_ctor_get(v___x_4598_, 2);
v_auxDeclNGen_4602_ = lean_ctor_get(v___x_4598_, 3);
v_traceState_4603_ = lean_ctor_get(v___x_4598_, 4);
v_recordedDeps_4604_ = lean_ctor_get(v___x_4598_, 6);
v_messages_4605_ = lean_ctor_get(v___x_4598_, 7);
v_infoState_4606_ = lean_ctor_get(v___x_4598_, 8);
v_snapshotTasks_4607_ = lean_ctor_get(v___x_4598_, 9);
v_isSharedCheck_4632_ = !lean_is_exclusive(v___x_4598_);
if (v_isSharedCheck_4632_ == 0)
{
lean_object* v_unused_4633_; 
v_unused_4633_ = lean_ctor_get(v___x_4598_, 5);
lean_dec(v_unused_4633_);
v___x_4609_ = v___x_4598_;
v_isShared_4610_ = v_isSharedCheck_4632_;
goto v_resetjp_4608_;
}
else
{
lean_inc(v_snapshotTasks_4607_);
lean_inc(v_infoState_4606_);
lean_inc(v_messages_4605_);
lean_inc(v_recordedDeps_4604_);
lean_inc(v_traceState_4603_);
lean_inc(v_auxDeclNGen_4602_);
lean_inc(v_ngen_4601_);
lean_inc(v_nextMacroScope_4600_);
lean_inc(v_env_4599_);
lean_dec(v___x_4598_);
v___x_4609_ = lean_box(0);
v_isShared_4610_ = v_isSharedCheck_4632_;
goto v_resetjp_4608_;
}
v_resetjp_4608_:
{
lean_object* v___x_4611_; lean_object* v___x_4612_; lean_object* v___x_4614_; 
lean_inc(v___y_4594_);
v___x_4611_ = l_Lean_markMeta(v_env_4599_, v___y_4594_);
v___x_4612_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__1);
if (v_isShared_4610_ == 0)
{
lean_ctor_set(v___x_4609_, 5, v___x_4612_);
lean_ctor_set(v___x_4609_, 0, v___x_4611_);
v___x_4614_ = v___x_4609_;
goto v_reusejp_4613_;
}
else
{
lean_object* v_reuseFailAlloc_4631_; 
v_reuseFailAlloc_4631_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_4631_, 0, v___x_4611_);
lean_ctor_set(v_reuseFailAlloc_4631_, 1, v_nextMacroScope_4600_);
lean_ctor_set(v_reuseFailAlloc_4631_, 2, v_ngen_4601_);
lean_ctor_set(v_reuseFailAlloc_4631_, 3, v_auxDeclNGen_4602_);
lean_ctor_set(v_reuseFailAlloc_4631_, 4, v_traceState_4603_);
lean_ctor_set(v_reuseFailAlloc_4631_, 5, v___x_4612_);
lean_ctor_set(v_reuseFailAlloc_4631_, 6, v_recordedDeps_4604_);
lean_ctor_set(v_reuseFailAlloc_4631_, 7, v_messages_4605_);
lean_ctor_set(v_reuseFailAlloc_4631_, 8, v_infoState_4606_);
lean_ctor_set(v_reuseFailAlloc_4631_, 9, v_snapshotTasks_4607_);
v___x_4614_ = v_reuseFailAlloc_4631_;
goto v_reusejp_4613_;
}
v_reusejp_4613_:
{
lean_object* v___x_4615_; lean_object* v___x_4616_; lean_object* v_mctx_4617_; lean_object* v_zetaDeltaFVarIds_4618_; lean_object* v_postponed_4619_; lean_object* v_diag_4620_; lean_object* v___x_4622_; uint8_t v_isShared_4623_; uint8_t v_isSharedCheck_4629_; 
v___x_4615_ = lean_st_ref_put(v___y_4592_, v___x_4614_);
v___x_4616_ = lean_st_ref_take(v___y_4593_);
v_mctx_4617_ = lean_ctor_get(v___x_4616_, 0);
v_zetaDeltaFVarIds_4618_ = lean_ctor_get(v___x_4616_, 2);
v_postponed_4619_ = lean_ctor_get(v___x_4616_, 3);
v_diag_4620_ = lean_ctor_get(v___x_4616_, 4);
v_isSharedCheck_4629_ = !lean_is_exclusive(v___x_4616_);
if (v_isSharedCheck_4629_ == 0)
{
lean_object* v_unused_4630_; 
v_unused_4630_ = lean_ctor_get(v___x_4616_, 1);
lean_dec(v_unused_4630_);
v___x_4622_ = v___x_4616_;
v_isShared_4623_ = v_isSharedCheck_4629_;
goto v_resetjp_4621_;
}
else
{
lean_inc(v_diag_4620_);
lean_inc(v_postponed_4619_);
lean_inc(v_zetaDeltaFVarIds_4618_);
lean_inc(v_mctx_4617_);
lean_dec(v___x_4616_);
v___x_4622_ = lean_box(0);
v_isShared_4623_ = v_isSharedCheck_4629_;
goto v_resetjp_4621_;
}
v_resetjp_4621_:
{
lean_object* v___x_4624_; lean_object* v___x_4626_; 
v___x_4624_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__6);
if (v_isShared_4623_ == 0)
{
lean_ctor_set(v___x_4622_, 1, v___x_4624_);
v___x_4626_ = v___x_4622_;
goto v_reusejp_4625_;
}
else
{
lean_object* v_reuseFailAlloc_4628_; 
v_reuseFailAlloc_4628_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4628_, 0, v_mctx_4617_);
lean_ctor_set(v_reuseFailAlloc_4628_, 1, v___x_4624_);
lean_ctor_set(v_reuseFailAlloc_4628_, 2, v_zetaDeltaFVarIds_4618_);
lean_ctor_set(v_reuseFailAlloc_4628_, 3, v_postponed_4619_);
lean_ctor_set(v_reuseFailAlloc_4628_, 4, v_diag_4620_);
v___x_4626_ = v_reuseFailAlloc_4628_;
goto v_reusejp_4625_;
}
v_reusejp_4625_:
{
lean_object* v___x_4627_; 
v___x_4627_ = lean_st_ref_put(v___y_4593_, v___x_4626_);
v___y_4579_ = v___y_4590_;
v___y_4580_ = v___y_4594_;
v___y_4581_ = v___y_4591_;
v___y_4582_ = v___y_4592_;
goto v___jp_4578_;
}
}
}
}
}
}
else
{
uint8_t v_tag_4634_; 
lean_dec(v___y_4594_);
lean_dec_ref(v___y_4590_);
v_tag_4634_ = 1;
struct lean_results_1 _res = {v___y_4596_, v_tag_4634_};
return _res;
}
}
v___jp_4635_:
{
if (lean_ptr_tag(v___y_4641_) == 0)
{
lean_object* v_a_4642_; uint8_t v___x_4643_; 
v_a_4642_ = lean_ctor_get(v___y_4641_, 0);
lean_inc(v_a_4642_);
lean_dec_ref_known(v___y_4641_, 1);
v___x_4643_ = lean_unbox(v_a_4642_);
lean_dec(v_a_4642_);
if (v___x_4643_ == 0)
{
uint8_t v___x_4644_; 
v___x_4644_ = 1;
v___y_4590_ = v___y_4636_;
v___y_4591_ = v___y_4637_;
v___y_4592_ = v___y_4639_;
v___y_4593_ = v___y_4638_;
v___y_4594_ = v___y_4640_;
v___y_4595_ = v___x_4644_;
goto v___jp_4589_;
}
else
{
uint8_t v___x_4645_; 
v___x_4645_ = 3;
v___y_4590_ = v___y_4636_;
v___y_4591_ = v___y_4637_;
v___y_4592_ = v___y_4639_;
v___y_4593_ = v___y_4638_;
v___y_4594_ = v___y_4640_;
v___y_4595_ = v___x_4645_;
goto v___jp_4589_;
}
}
else
{
lean_object* v_a_4646_; uint8_t v_tag_4647_; 
lean_dec(v___y_4640_);
lean_dec_ref(v___y_4636_);
v_a_4646_ = lean_ctor_get(v___y_4641_, 0);
lean_inc(v_a_4646_);
lean_dec_ref_known(v___y_4641_, 1);
v_tag_4647_ = 1;
struct lean_results_1 _res = {v_a_4646_, v_tag_4647_};
return _res;
}
}
v___jp_4648_:
{
lean_object* v___y_4657_; uint8_t v___y_4658_; 
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(v___y_4650_, v___y_4656_, v___y_4654_, v___y_4653_, v___y_4649_, v___y_4652_);
v___y_4657_ = _res.v0;
v___y_4658_ = _res.v1;
}
if (v___y_4658_ == 0)
{
lean_object* v___x_4659_; uint8_t v_transparency_4660_; uint8_t v___x_4661_; uint8_t v___x_4662_; 
v___x_4659_ = l_Lean_Meta_Context_config(v___y_4654_);
v_transparency_4660_ = lean_ctor_get_uint8(v___x_4659_, 9);
lean_dec_ref(v___x_4659_);
v___x_4661_ = 5;
v___x_4662_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4660_, v___x_4661_);
if (v___x_4662_ == 0)
{
lean_object* v_keyedConfig_4663_; uint8_t v_trackZetaDelta_4664_; lean_object* v_zetaDeltaSet_4665_; lean_object* v_lctx_4666_; lean_object* v_localInstances_4667_; lean_object* v_defEqCtx_x3f_4668_; lean_object* v_synthPendingDepth_4669_; lean_object* v_customCanUnfoldPredicate_x3f_4670_; uint8_t v_univApprox_4671_; uint8_t v_inTypeClassResolution_4672_; uint8_t v_cacheInferType_4673_; lean_object* v___x_4674_; lean_object* v___x_4675_; lean_object* v___x_4676_; 
v_keyedConfig_4663_ = lean_ctor_get(v___y_4654_, 0);
v_trackZetaDelta_4664_ = lean_ctor_get_uint8(v___y_4654_, sizeof(void*)*7);
v_zetaDeltaSet_4665_ = lean_ctor_get(v___y_4654_, 1);
v_lctx_4666_ = lean_ctor_get(v___y_4654_, 2);
v_localInstances_4667_ = lean_ctor_get(v___y_4654_, 3);
v_defEqCtx_x3f_4668_ = lean_ctor_get(v___y_4654_, 4);
v_synthPendingDepth_4669_ = lean_ctor_get(v___y_4654_, 5);
v_customCanUnfoldPredicate_x3f_4670_ = lean_ctor_get(v___y_4654_, 6);
v_univApprox_4671_ = lean_ctor_get_uint8(v___y_4654_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4672_ = lean_ctor_get_uint8(v___y_4654_, sizeof(void*)*7 + 2);
v_cacheInferType_4673_ = lean_ctor_get_uint8(v___y_4654_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_4663_);
v___x_4674_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4661_, v_keyedConfig_4663_);
lean_inc(v_customCanUnfoldPredicate_x3f_4670_);
lean_inc(v_synthPendingDepth_4669_);
lean_inc(v_defEqCtx_x3f_4668_);
lean_inc_ref(v_localInstances_4667_);
lean_inc_ref(v_lctx_4666_);
lean_inc(v_zetaDeltaSet_4665_);
v___x_4675_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4675_, 0, v___x_4674_);
lean_ctor_set(v___x_4675_, 1, v_zetaDeltaSet_4665_);
lean_ctor_set(v___x_4675_, 2, v_lctx_4666_);
lean_ctor_set(v___x_4675_, 3, v_localInstances_4667_);
lean_ctor_set(v___x_4675_, 4, v_defEqCtx_x3f_4668_);
lean_ctor_set(v___x_4675_, 5, v_synthPendingDepth_4669_);
lean_ctor_set(v___x_4675_, 6, v_customCanUnfoldPredicate_x3f_4670_);
lean_ctor_set_uint8(v___x_4675_, sizeof(void*)*7, v_trackZetaDelta_4664_);
lean_ctor_set_uint8(v___x_4675_, sizeof(void*)*7 + 1, v_univApprox_4671_);
lean_ctor_set_uint8(v___x_4675_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4672_);
lean_ctor_set_uint8(v___x_4675_, sizeof(void*)*7 + 3, v_cacheInferType_4673_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4450_, v___y_4651_, v___x_4675_, v___y_4653_, v___y_4649_, v___y_4652_);
v___x_4676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4676_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4675_, 7);
v___y_4636_ = v___y_4657_;
v___y_4637_ = v___y_4649_;
v___y_4638_ = v___y_4653_;
v___y_4639_ = v___y_4652_;
v___y_4640_ = v___y_4655_;
v___y_4641_ = v___x_4676_;
goto v___jp_4635_;
}
else
{
lean_object* v___x_4677_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4450_, v___y_4651_, v___y_4654_, v___y_4653_, v___y_4649_, v___y_4652_);
v___x_4677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4677_, 0, _res.v0);
}
v___y_4636_ = v___y_4657_;
v___y_4637_ = v___y_4649_;
v___y_4638_ = v___y_4653_;
v___y_4639_ = v___y_4652_;
v___y_4640_ = v___y_4655_;
v___y_4641_ = v___x_4677_;
goto v___jp_4635_;
}
}
else
{
uint8_t v_tag_4678_; 
lean_dec(v___y_4655_);
lean_dec_ref(v___y_4651_);
lean_dec_ref(v_expectedType_4450_);
v_tag_4678_ = 1;
struct lean_results_1 _res = {v___y_4657_, v_tag_4678_};
return _res;
}
}
v___jp_4679_:
{
lean_object* v___x_4687_; lean_object* v___x_4688_; uint8_t v___x_4689_; 
v___x_4687_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4685_);
v___x_4688_ = l_Lean_Meta_backward_inferInstanceAs_wrap_instances;
v___x_4689_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_4687_, v___x_4688_);
lean_dec_ref(v___x_4687_);
if (v___x_4689_ == 0)
{
lean_object* v___x_4690_; uint8_t v_tag_4691_; 
lean_dec_ref(v___y_4682_);
lean_dec_ref(v_expectedType_4450_);
v___x_4690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4690_, 0, v_inst_4449_);
v_tag_4691_ = 0;
struct lean_results_1 _res = {v___x_4690_, v_tag_4691_};
return _res;
}
else
{
lean_object* v___x_4692_; lean_object* v___y_4693_; uint8_t v___y_4694_; 
v___x_4692_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__1));
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg(v___x_4692_, v___y_4686_);
v___y_4693_ = _res.v0;
v___y_4694_ = _res.v1;
}
if (v___y_4694_ == 0)
{
lean_object* v___x_4695_; lean_object* v___x_4696_; lean_object* v___x_4697_; lean_object* v___x_4698_; 
v___x_4695_ = lean_box(v___y_4680_);
v___x_4696_ = lean_box(v___y_4680_);
v___x_4697_ = lean_box(v___y_4681_);
lean_inc_ref(v_expectedType_4450_);
lean_inc(v___y_4693_);
v___x_4698_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxDefinition___boxed), 11, 6);
lean_closure_set(v___x_4698_, 0, v___y_4693_);
lean_closure_set(v___x_4698_, 1, v_expectedType_4450_);
lean_closure_set(v___x_4698_, 2, v_inst_4449_);
lean_closure_set(v___x_4698_, 3, v___x_4695_);
lean_closure_set(v___x_4698_, 4, v___x_4696_);
lean_closure_set(v___x_4698_, 5, v___x_4697_);
if (v_exposeAux_4448_ == 0)
{
v___y_4649_ = v___y_4685_;
v___y_4650_ = v___x_4698_;
v___y_4651_ = v___y_4682_;
v___y_4652_ = v___y_4686_;
v___y_4653_ = v___y_4684_;
v___y_4654_ = v___y_4683_;
v___y_4655_ = v___y_4693_;
v___y_4656_ = v___x_4689_;
goto v___jp_4648_;
}
else
{
v___y_4649_ = v___y_4685_;
v___y_4650_ = v___x_4698_;
v___y_4651_ = v___y_4682_;
v___y_4652_ = v___y_4686_;
v___y_4653_ = v___y_4684_;
v___y_4654_ = v___y_4683_;
v___y_4655_ = v___y_4693_;
v___y_4656_ = v___y_4680_;
goto v___jp_4648_;
}
}
else
{
uint8_t v_tag_4699_; 
lean_dec_ref(v___y_4682_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4699_ = 1;
struct lean_results_1 _res = {v___y_4693_, v_tag_4699_};
return _res;
}
}
}
v___jp_4700_:
{
lean_object* v___x_4706_; 
lean_inc_ref(v_inst_4449_);
v___x_4706_ = lean_infer_type(v_inst_4449_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_);
if (lean_ptr_tag(v___x_4706_) == 0)
{
lean_object* v_a_4707_; lean_object* v___x_4709_; uint8_t v_isShared_4710_; uint8_t v_isSharedCheck_4730_; 
v_a_4707_ = lean_ctor_get(v___x_4706_, 0);
v_isSharedCheck_4730_ = !lean_is_exclusive(v___x_4706_);
if (v_isSharedCheck_4730_ == 0)
{
v___x_4709_ = v___x_4706_;
v_isShared_4710_ = v_isSharedCheck_4730_;
goto v_resetjp_4708_;
}
else
{
lean_inc(v_a_4707_);
lean_dec(v___x_4706_);
v___x_4709_ = lean_box(0);
v_isShared_4710_ = v_isSharedCheck_4730_;
goto v_resetjp_4708_;
}
v_resetjp_4708_:
{
lean_object* v___y_4711_; uint8_t v___y_4712_; 
lean_inc(v_a_4707_);
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4450_, v_a_4707_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_);
v___y_4711_ = _res.v0;
v___y_4712_ = _res.v1;
}
if (v___y_4712_ == 0)
{
uint8_t v___x_4713_; 
v___x_4713_ = lean_unbox(v___y_4711_);
if (v___x_4713_ == 0)
{
lean_object* v___x_4714_; lean_object* v___x_4715_; uint8_t v___x_4716_; 
lean_del_object(v___x_4709_);
v___x_4714_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4704_);
v___x_4715_ = l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances;
v___x_4716_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_4714_, v___x_4715_);
lean_dec_ref(v___x_4714_);
if (v___x_4716_ == 0)
{
uint8_t v___x_4717_; 
v___x_4717_ = lean_unbox(v___y_4711_);
lean_dec(v___y_4711_);
v___y_4680_ = v___x_4717_;
v___y_4681_ = v___y_4701_;
v___y_4682_ = v_a_4707_;
v___y_4683_ = v___y_4702_;
v___y_4684_ = v___y_4703_;
v___y_4685_ = v___y_4704_;
v___y_4686_ = v___y_4705_;
goto v___jp_4679_;
}
else
{
lean_object* v___y_4718_; uint8_t v___y_4719_; 
lean_inc_ref(v_inst_4449_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f(v_inst_4449_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_);
v___y_4718_ = _res.v0;
v___y_4719_ = _res.v1;
}
if (v___y_4719_ == 0)
{
if (lean_obj_tag(v___y_4718_) == 1)
{
lean_object* v_val_4720_; lean_object* v___y_4721_; uint8_t v___y_4722_; 
v_val_4720_ = lean_ctor_get(v___y_4718_, 0);
lean_inc(v_val_4720_);
lean_dec_ref_known(v___y_4718_, 1);
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(v_compile_4445_, v_logCompileErrors_4446_, v_isMeta_4447_, v_exposeAux_4448_, v_val_4720_, v_expectedType_4450_, v___y_4701_, v___y_4702_, v___y_4703_, v___y_4704_, v___y_4705_);
v___y_4721_ = _res.v0;
v___y_4722_ = _res.v1;
}
if (v___y_4722_ == 0)
{
if (lean_obj_tag(v___y_4721_) == 1)
{
lean_dec(v___y_4711_);
lean_dec(v_a_4707_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
struct lean_results_1 _res = {v___y_4721_, v___y_4722_};
return _res;
}
else
{
uint8_t v___x_4723_; 
lean_dec(v___y_4721_);
v___x_4723_ = lean_unbox(v___y_4711_);
lean_dec(v___y_4711_);
v___y_4680_ = v___x_4723_;
v___y_4681_ = v___y_4701_;
v___y_4682_ = v_a_4707_;
v___y_4683_ = v___y_4702_;
v___y_4684_ = v___y_4703_;
v___y_4685_ = v___y_4704_;
v___y_4686_ = v___y_4705_;
goto v___jp_4679_;
}
}
else
{
lean_dec(v___y_4711_);
lean_dec(v_a_4707_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
struct lean_results_1 _res = {v___y_4721_, v___y_4722_};
return _res;
}
}
else
{
uint8_t v___x_4724_; 
lean_dec(v___y_4718_);
v___x_4724_ = lean_unbox(v___y_4711_);
lean_dec(v___y_4711_);
v___y_4680_ = v___x_4724_;
v___y_4681_ = v___y_4701_;
v___y_4682_ = v_a_4707_;
v___y_4683_ = v___y_4702_;
v___y_4684_ = v___y_4703_;
v___y_4685_ = v___y_4704_;
v___y_4686_ = v___y_4705_;
goto v___jp_4679_;
}
}
else
{
lean_dec(v___y_4711_);
lean_dec(v_a_4707_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
struct lean_results_1 _res = {v___y_4718_, v___y_4719_};
return _res;
}
}
}
else
{
lean_object* v___x_4726_; 
lean_dec(v___y_4711_);
lean_dec(v_a_4707_);
lean_dec_ref(v_expectedType_4450_);
if (v_isShared_4710_ == 0)
{
lean_ctor_set_tag(v___x_4709_, 1);
lean_ctor_set(v___x_4709_, 0, v_inst_4449_);
v___x_4726_ = v___x_4709_;
goto v_reusejp_4725_;
}
else
{
lean_object* v_reuseFailAlloc_4728_; 
v_reuseFailAlloc_4728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4728_, 0, v_inst_4449_);
v___x_4726_ = v_reuseFailAlloc_4728_;
goto v_reusejp_4725_;
}
v_reusejp_4725_:
{
uint8_t v_tag_4727_; 
v_tag_4727_ = 0;
struct lean_results_1 _res = {v___x_4726_, v_tag_4727_};
return _res;
}
}
}
else
{
uint8_t v_tag_4729_; 
lean_del_object(v___x_4709_);
lean_dec(v_a_4707_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4729_ = 1;
struct lean_results_1 _res = {v___y_4711_, v_tag_4729_};
return _res;
}
}
}
else
{
lean_object* v_a_4731_; uint8_t v_tag_4732_; 
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_a_4731_ = lean_ctor_get(v___x_4706_, 0);
lean_inc(v_a_4731_);
lean_dec_ref_known(v___x_4706_, 1);
v_tag_4732_ = 1;
struct lean_results_1 _res = {v_a_4731_, v_tag_4732_};
return _res;
}
}
v___jp_4737_:
{
lean_object* v___x_4744_; lean_object* v___x_4745_; uint8_t v___x_4746_; 
v___x_4744_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4742_);
v___x_4745_ = l_Lean_Meta_backward_inferInstanceAs_wrap_instances;
v___x_4746_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_4744_, v___x_4745_);
lean_dec_ref(v___x_4744_);
if (v___x_4746_ == 0)
{
lean_object* v___x_4747_; uint8_t v_tag_4748_; 
lean_dec_ref(v___y_4739_);
lean_dec_ref(v_expectedType_4450_);
v___x_4747_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4747_, 0, v_inst_4449_);
v_tag_4748_ = 0;
struct lean_results_1 _res = {v___x_4747_, v_tag_4748_};
return _res;
}
else
{
lean_object* v___x_4749_; lean_object* v___y_4750_; uint8_t v___y_4751_; 
v___x_4749_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__0___closed__1));
{
struct lean_results_1 _res = l_Lean_mkAuxDeclName___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__1___redArg(v___x_4749_, v___y_4743_);
v___y_4750_ = _res.v0;
v___y_4751_ = _res.v1;
}
if (v___y_4751_ == 0)
{
lean_object* v___x_4752_; lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4755_; 
v___x_4752_ = lean_box(v___y_4738_);
v___x_4753_ = lean_box(v___y_4738_);
v___x_4754_ = lean_box(v_hasTrace_4736_);
lean_inc_ref(v_expectedType_4450_);
lean_inc(v___y_4750_);
v___x_4755_ = lean_alloc_closure((void*)(l_Lean_Meta_mkAuxDefinition___boxed), 11, 6);
lean_closure_set(v___x_4755_, 0, v___y_4750_);
lean_closure_set(v___x_4755_, 1, v_expectedType_4450_);
lean_closure_set(v___x_4755_, 2, v_inst_4449_);
lean_closure_set(v___x_4755_, 3, v___x_4752_);
lean_closure_set(v___x_4755_, 4, v___x_4753_);
lean_closure_set(v___x_4755_, 5, v___x_4754_);
if (v_exposeAux_4448_ == 0)
{
v___y_4538_ = v___y_4742_;
v___y_4539_ = v___y_4740_;
v___y_4540_ = v___y_4750_;
v___y_4541_ = v___y_4741_;
v___y_4542_ = v___y_4739_;
v___y_4543_ = v___x_4755_;
v___y_4544_ = v___y_4743_;
v___y_4545_ = v___x_4746_;
goto v___jp_4537_;
}
else
{
v___y_4538_ = v___y_4742_;
v___y_4539_ = v___y_4740_;
v___y_4540_ = v___y_4750_;
v___y_4541_ = v___y_4741_;
v___y_4542_ = v___y_4739_;
v___y_4543_ = v___x_4755_;
v___y_4544_ = v___y_4743_;
v___y_4545_ = v___y_4738_;
goto v___jp_4537_;
}
}
else
{
uint8_t v_tag_4756_; 
lean_dec_ref(v___y_4739_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4756_ = 1;
struct lean_results_1 _res = {v___y_4750_, v_tag_4756_};
return _res;
}
}
}
v___jp_4757_:
{
lean_object* v___x_4762_; 
lean_inc_ref(v_inst_4449_);
v___x_4762_ = lean_infer_type(v_inst_4449_, v___y_4758_, v___y_4759_, v___y_4760_, v___y_4761_);
if (lean_ptr_tag(v___x_4762_) == 0)
{
lean_object* v_a_4763_; lean_object* v___x_4765_; uint8_t v_isShared_4766_; uint8_t v_isSharedCheck_4786_; 
v_a_4763_ = lean_ctor_get(v___x_4762_, 0);
v_isSharedCheck_4786_ = !lean_is_exclusive(v___x_4762_);
if (v_isSharedCheck_4786_ == 0)
{
v___x_4765_ = v___x_4762_;
v_isShared_4766_ = v_isSharedCheck_4786_;
goto v_resetjp_4764_;
}
else
{
lean_inc(v_a_4763_);
lean_dec(v___x_4762_);
v___x_4765_ = lean_box(0);
v_isShared_4766_ = v_isSharedCheck_4786_;
goto v_resetjp_4764_;
}
v_resetjp_4764_:
{
lean_object* v___y_4767_; uint8_t v___y_4768_; 
lean_inc(v_a_4763_);
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_expectedType_4450_, v_a_4763_, v___y_4758_, v___y_4759_, v___y_4760_, v___y_4761_);
v___y_4767_ = _res.v0;
v___y_4768_ = _res.v1;
}
if (v___y_4768_ == 0)
{
uint8_t v___x_4769_; 
v___x_4769_ = lean_unbox(v___y_4767_);
if (v___x_4769_ == 0)
{
lean_object* v___x_4770_; lean_object* v___x_4771_; uint8_t v___x_4772_; 
lean_del_object(v___x_4765_);
v___x_4770_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4760_);
v___x_4771_ = l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances;
v___x_4772_ = l_Lean_Option_get___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__0(v___x_4770_, v___x_4771_);
lean_dec_ref(v___x_4770_);
if (v___x_4772_ == 0)
{
uint8_t v___x_4773_; 
v___x_4773_ = lean_unbox(v___y_4767_);
lean_dec(v___y_4767_);
v___y_4738_ = v___x_4773_;
v___y_4739_ = v_a_4763_;
v___y_4740_ = v___y_4758_;
v___y_4741_ = v___y_4759_;
v___y_4742_ = v___y_4760_;
v___y_4743_ = v___y_4761_;
goto v___jp_4737_;
}
else
{
lean_object* v___y_4774_; uint8_t v___y_4775_; 
lean_inc_ref(v_inst_4449_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f(v_inst_4449_, v___y_4758_, v___y_4759_, v___y_4760_, v___y_4761_);
v___y_4774_ = _res.v0;
v___y_4775_ = _res.v1;
}
if (v___y_4775_ == 0)
{
if (lean_obj_tag(v___y_4774_) == 1)
{
lean_object* v_val_4776_; lean_object* v___y_4777_; uint8_t v___y_4778_; 
v_val_4776_ = lean_ctor_get(v___y_4774_, 0);
lean_inc(v_val_4776_);
lean_dec_ref_known(v___y_4774_, 1);
lean_inc_ref(v_expectedType_4450_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(v_compile_4445_, v_logCompileErrors_4446_, v_isMeta_4447_, v_exposeAux_4448_, v_val_4776_, v_expectedType_4450_, v_hasTrace_4736_, v___y_4758_, v___y_4759_, v___y_4760_, v___y_4761_);
v___y_4777_ = _res.v0;
v___y_4778_ = _res.v1;
}
if (v___y_4778_ == 0)
{
if (lean_obj_tag(v___y_4777_) == 1)
{
lean_dec(v___y_4767_);
lean_dec(v_a_4763_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
struct lean_results_1 _res = {v___y_4777_, v___y_4778_};
return _res;
}
else
{
uint8_t v___x_4779_; 
lean_dec(v___y_4777_);
v___x_4779_ = lean_unbox(v___y_4767_);
lean_dec(v___y_4767_);
v___y_4738_ = v___x_4779_;
v___y_4739_ = v_a_4763_;
v___y_4740_ = v___y_4758_;
v___y_4741_ = v___y_4759_;
v___y_4742_ = v___y_4760_;
v___y_4743_ = v___y_4761_;
goto v___jp_4737_;
}
}
else
{
lean_dec(v___y_4767_);
lean_dec(v_a_4763_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
struct lean_results_1 _res = {v___y_4777_, v___y_4778_};
return _res;
}
}
else
{
uint8_t v___x_4780_; 
lean_dec(v___y_4774_);
v___x_4780_ = lean_unbox(v___y_4767_);
lean_dec(v___y_4767_);
v___y_4738_ = v___x_4780_;
v___y_4739_ = v_a_4763_;
v___y_4740_ = v___y_4758_;
v___y_4741_ = v___y_4759_;
v___y_4742_ = v___y_4760_;
v___y_4743_ = v___y_4761_;
goto v___jp_4737_;
}
}
else
{
lean_dec(v___y_4767_);
lean_dec(v_a_4763_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
struct lean_results_1 _res = {v___y_4774_, v___y_4775_};
return _res;
}
}
}
else
{
lean_object* v___x_4782_; 
lean_dec(v___y_4767_);
lean_dec(v_a_4763_);
lean_dec_ref(v_expectedType_4450_);
if (v_isShared_4766_ == 0)
{
lean_ctor_set_tag(v___x_4765_, 1);
lean_ctor_set(v___x_4765_, 0, v_inst_4449_);
v___x_4782_ = v___x_4765_;
goto v_reusejp_4781_;
}
else
{
lean_object* v_reuseFailAlloc_4784_; 
v_reuseFailAlloc_4784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4784_, 0, v_inst_4449_);
v___x_4782_ = v_reuseFailAlloc_4784_;
goto v_reusejp_4781_;
}
v_reusejp_4781_:
{
uint8_t v_tag_4783_; 
v_tag_4783_ = 0;
struct lean_results_1 _res = {v___x_4782_, v_tag_4783_};
return _res;
}
}
}
else
{
uint8_t v_tag_4785_; 
lean_del_object(v___x_4765_);
lean_dec(v_a_4763_);
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_tag_4785_ = 1;
struct lean_results_1 _res = {v___y_4767_, v_tag_4785_};
return _res;
}
}
}
else
{
lean_object* v_a_4787_; uint8_t v_tag_4788_; 
lean_dec_ref(v_expectedType_4450_);
lean_dec_ref(v_inst_4449_);
v_a_4787_ = lean_ctor_get(v___x_4762_, 0);
lean_inc(v_a_4787_);
lean_dec_ref_known(v___x_4762_, 1);
v_tag_4788_ = 1;
struct lean_results_1 _res = {v_a_4787_, v_tag_4788_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3(lean_object* v___x_5260_, lean_object* v___x_5261_, uint8_t v_compile_5262_, uint8_t v_logCompileErrors_5263_, uint8_t v_isMeta_5264_, uint8_t v_exposeAux_5265_, lean_object* v___x_5266_, lean_object* v_a_5267_, uint8_t v_a_5268_, uint8_t v___x_5269_, lean_object* v_____r_5270_, uint8_t v_isEta_5271_, lean_object* v___y_5272_, lean_object* v___y_5273_, lean_object* v___y_5274_, lean_object* v___y_5275_){
_start:
{
lean_object* v___y_5278_; uint8_t v___y_5279_; lean_object* v___y_5280_; 
if (v_isEta_5271_ == 0)
{
goto v___jp_5288_;
}
else
{
lean_object* v___y_5295_; uint8_t v___y_5296_; 
lean_inc_ref(v___x_5266_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_etaStructExpand_x3f(v___x_5266_, v___y_5272_, v___y_5273_, v___y_5274_, v___y_5275_);
v___y_5295_ = _res.v0;
v___y_5296_ = _res.v1;
}
if (v___y_5296_ == 0)
{
if (lean_obj_tag(v___y_5295_) == 1)
{
lean_object* v_val_5297_; lean_object* v___y_5298_; uint8_t v___y_5299_; 
v_val_5297_ = lean_ctor_get(v___y_5295_, 0);
lean_inc(v_val_5297_);
lean_dec_ref_known(v___y_5295_, 1);
lean_inc_ref(v_a_5267_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(v_compile_5262_, v_logCompileErrors_5263_, v_isMeta_5264_, v_exposeAux_5265_, v_val_5297_, v_a_5267_, v___x_5269_, v___y_5272_, v___y_5273_, v___y_5274_, v___y_5275_);
v___y_5298_ = _res.v0;
v___y_5299_ = _res.v1;
}
if (v___y_5299_ == 0)
{
if (lean_obj_tag(v___y_5298_) == 1)
{
lean_object* v_val_5300_; lean_object* v___x_5302_; uint8_t v_isShared_5303_; uint8_t v_isSharedCheck_5313_; 
lean_dec_ref(v_a_5267_);
lean_dec_ref(v___x_5266_);
v_val_5300_ = lean_ctor_get(v___y_5298_, 0);
v_isSharedCheck_5313_ = !lean_is_exclusive(v___y_5298_);
if (v_isSharedCheck_5313_ == 0)
{
v___x_5302_ = v___y_5298_;
v_isShared_5303_ = v_isSharedCheck_5313_;
goto v_resetjp_5301_;
}
else
{
lean_inc(v_val_5300_);
lean_dec(v___y_5298_);
v___x_5302_ = lean_box(0);
v_isShared_5303_ = v_isSharedCheck_5313_;
goto v_resetjp_5301_;
}
v_resetjp_5301_:
{
lean_object* v___y_5304_; uint8_t v___y_5305_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_5260_, v_val_5300_, v___y_5273_);
v___y_5304_ = _res.v0;
v___y_5305_ = _res.v1;
}
if (v___y_5305_ == 0)
{
lean_object* v___x_5306_; lean_object* v___x_5307_; lean_object* v___x_5309_; 
lean_dec(v___y_5304_);
v___x_5306_ = lean_box(v_a_5268_);
v___x_5307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5307_, 0, v___x_5261_);
lean_ctor_set(v___x_5307_, 1, v___x_5306_);
if (v_isShared_5303_ == 0)
{
lean_ctor_set(v___x_5302_, 0, v___x_5307_);
v___x_5309_ = v___x_5302_;
goto v_reusejp_5308_;
}
else
{
lean_object* v_reuseFailAlloc_5311_; 
v_reuseFailAlloc_5311_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5311_, 0, v___x_5307_);
v___x_5309_ = v_reuseFailAlloc_5311_;
goto v_reusejp_5308_;
}
v_reusejp_5308_:
{
uint8_t v_tag_5310_; 
v_tag_5310_ = 0;
struct lean_results_1 _res = {v___x_5309_, v_tag_5310_};
return _res;
}
}
else
{
uint8_t v_tag_5312_; 
lean_del_object(v___x_5302_);
lean_dec(v___x_5261_);
v_tag_5312_ = 1;
struct lean_results_1 _res = {v___y_5304_, v_tag_5312_};
return _res;
}
}
}
else
{
lean_dec(v___y_5298_);
goto v___jp_5288_;
}
}
else
{
uint8_t v_tag_5314_; 
lean_dec_ref(v_a_5267_);
lean_dec_ref(v___x_5266_);
lean_dec(v___x_5261_);
lean_dec(v___x_5260_);
v_tag_5314_ = 1;
struct lean_results_1 _res = {v___y_5298_, v_tag_5314_};
return _res;
}
}
else
{
lean_dec(v___y_5295_);
goto v___jp_5288_;
}
}
else
{
uint8_t v_tag_5315_; 
lean_dec_ref(v_a_5267_);
lean_dec_ref(v___x_5266_);
lean_dec(v___x_5261_);
lean_dec(v___x_5260_);
v_tag_5315_ = 1;
struct lean_results_1 _res = {v___y_5295_, v_tag_5315_};
return _res;
}
}
v___jp_5277_:
{
lean_object* v___y_5281_; uint8_t v___y_5282_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v___x_5260_, v___y_5280_, v___y_5278_);
v___y_5281_ = _res.v0;
v___y_5282_ = _res.v1;
}
if (v___y_5282_ == 0)
{
lean_object* v___x_5283_; lean_object* v___x_5284_; lean_object* v___x_5285_; uint8_t v_tag_5286_; 
lean_dec(v___y_5281_);
v___x_5283_ = lean_box(v___y_5279_);
v___x_5284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5284_, 0, v___x_5261_);
lean_ctor_set(v___x_5284_, 1, v___x_5283_);
v___x_5285_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5285_, 0, v___x_5284_);
v_tag_5286_ = 0;
struct lean_results_1 _res = {v___x_5285_, v_tag_5286_};
return _res;
}
else
{
uint8_t v_tag_5287_; 
lean_dec(v___x_5261_);
v_tag_5287_ = 1;
struct lean_results_1 _res = {v___y_5281_, v_tag_5287_};
return _res;
}
}
v___jp_5288_:
{
lean_object* v___y_5289_; uint8_t v___y_5290_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(v_compile_5262_, v_logCompileErrors_5263_, v_isMeta_5264_, v_exposeAux_5265_, v___x_5266_, v_a_5267_, v_a_5268_, v___y_5272_, v___y_5273_, v___y_5274_, v___y_5275_);
v___y_5289_ = _res.v0;
v___y_5290_ = _res.v1;
}
if (v___y_5290_ == 0)
{
if (!lean_is_scalar(v___y_5289_))
{
lean_object* v_val_5293_; 
v_val_5293_ = lean_ctor_get(v___y_5289_, 0);
lean_inc(v_val_5293_);
lean_dec_ref_known(v___y_5289_, 1);
v___y_5278_ = v___y_5273_;
v___y_5279_ = v_isEta_5271_;
v___y_5280_ = v_val_5293_;
goto v___jp_5277_;
}
else
{
lean_object* v___x_5291_; lean_object* v___x_5292_; 
v___x_5291_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3);
v___x_5292_ = l_panic___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__11(v___x_5291_);
v___y_5278_ = v___y_5273_;
v___y_5279_ = v_isEta_5271_;
v___y_5280_ = v___x_5292_;
goto v___jp_5277_;
}
}
else
{
uint8_t v_tag_5294_; 
lean_dec(v___x_5261_);
lean_dec(v___x_5260_);
v_tag_5294_ = 1;
struct lean_results_1 _res = {v___y_5289_, v_tag_5294_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___boxed(lean_object** _args){
lean_object* v___x_5316_ = _args[0];
lean_object* v___x_5317_ = _args[1];
lean_object* v_compile_5318_ = _args[2];
lean_object* v_logCompileErrors_5319_ = _args[3];
lean_object* v_isMeta_5320_ = _args[4];
lean_object* v_exposeAux_5321_ = _args[5];
lean_object* v___x_5322_ = _args[6];
lean_object* v_a_5323_ = _args[7];
lean_object* v_a_5324_ = _args[8];
lean_object* v___x_5325_ = _args[9];
lean_object* v_____r_5326_ = _args[10];
lean_object* v_isEta_5327_ = _args[11];
lean_object* v___y_5328_ = _args[12];
lean_object* v___y_5329_ = _args[13];
lean_object* v___y_5330_ = _args[14];
lean_object* v___y_5331_ = _args[15];
lean_object* v___y_5332_ = _args[16];
_start:
{
uint8_t v_compile_boxed_5333_; uint8_t v_logCompileErrors_boxed_5334_; uint8_t v_isMeta_boxed_5335_; uint8_t v_exposeAux_boxed_5336_; uint8_t v_a_156313__boxed_5337_; uint8_t v___x_156314__boxed_5338_; uint8_t v_isEta_boxed_5339_; lean_object* v_res_5340_; 
v_compile_boxed_5333_ = lean_unbox(v_compile_5318_);
v_logCompileErrors_boxed_5334_ = lean_unbox(v_logCompileErrors_5319_);
v_isMeta_boxed_5335_ = lean_unbox(v_isMeta_5320_);
v_exposeAux_boxed_5336_ = lean_unbox(v_exposeAux_5321_);
v_a_156313__boxed_5337_ = lean_unbox(v_a_5324_);
v___x_156314__boxed_5338_ = lean_unbox(v___x_5325_);
v_isEta_boxed_5339_ = lean_unbox(v_isEta_5327_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3(v___x_5316_, v___x_5317_, v_compile_boxed_5333_, v_logCompileErrors_boxed_5334_, v_isMeta_boxed_5335_, v_exposeAux_boxed_5336_, v___x_5322_, v_a_5323_, v_a_156313__boxed_5337_, v___x_156314__boxed_5338_, v_____r_5326_, v_isEta_boxed_5339_, v___y_5328_, v___y_5329_, v___y_5330_, v___y_5331_);
v_res_5340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5340_, 0, _res.v0);
}
lean_dec(v___y_5331_);
lean_dec_ref(v___y_5330_);
lean_dec(v___y_5329_);
lean_dec_ref(v___y_5328_);
return v_res_5340_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg___lam__4___boxed(lean_object** _args){
lean_object* v___x_5341_ = _args[0];
lean_object* v___x_5342_ = _args[1];
lean_object* v_compile_5343_ = _args[2];
lean_object* v_logCompileErrors_5344_ = _args[3];
lean_object* v_isMeta_5345_ = _args[4];
lean_object* v_exposeAux_5346_ = _args[5];
lean_object* v___x_5347_ = _args[6];
lean_object* v_a_5348_ = _args[7];
lean_object* v_a_5349_ = _args[8];
lean_object* v___x_5350_ = _args[9];
lean_object* v_____r_5351_ = _args[10];
lean_object* v_isEta_5352_ = _args[11];
lean_object* v___y_5353_ = _args[12];
lean_object* v___y_5354_ = _args[13];
lean_object* v___y_5355_ = _args[14];
lean_object* v___y_5356_ = _args[15];
lean_object* v___y_5357_ = _args[16];
_start:
{
uint8_t v_compile_boxed_5358_; uint8_t v_logCompileErrors_boxed_5359_; uint8_t v_isMeta_boxed_5360_; uint8_t v_exposeAux_boxed_5361_; uint8_t v_a_156356__boxed_5362_; uint8_t v___x_156357__boxed_5363_; uint8_t v_isEta_boxed_5364_; lean_object* v_res_5365_; 
v_compile_boxed_5358_ = lean_unbox(v_compile_5343_);
v_logCompileErrors_boxed_5359_ = lean_unbox(v_logCompileErrors_5344_);
v_isMeta_boxed_5360_ = lean_unbox(v_isMeta_5345_);
v_exposeAux_boxed_5361_ = lean_unbox(v_exposeAux_5346_);
v_a_156356__boxed_5362_ = lean_unbox(v_a_5349_);
v___x_156357__boxed_5363_ = lean_unbox(v___x_5350_);
v_isEta_boxed_5364_ = lean_unbox(v_isEta_5352_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg___lam__4(v___x_5341_, v___x_5342_, v_compile_boxed_5358_, v_logCompileErrors_boxed_5359_, v_isMeta_boxed_5360_, v_exposeAux_boxed_5361_, v___x_5347_, v_a_5348_, v_a_156356__boxed_5362_, v___x_156357__boxed_5363_, v_____r_5351_, v_isEta_boxed_5364_, v___y_5353_, v___y_5354_, v___y_5355_, v___y_5356_);
v_res_5365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5365_, 0, _res.v0);
}
lean_dec(v___y_5356_);
lean_dec_ref(v___y_5355_);
lean_dec(v___y_5354_);
lean_dec_ref(v___y_5353_);
return v_res_5365_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___boxed(lean_object* v_upperBound_5366_, lean_object* v_fst_5367_, lean_object* v_args_5368_, lean_object* v_compile_5369_, lean_object* v_logCompileErrors_5370_, lean_object* v_isMeta_5371_, lean_object* v_exposeAux_5372_, lean_object* v_val_5373_, lean_object* v_expectedType_5374_, lean_object* v_a_5375_, lean_object* v_b_5376_, lean_object* v___y_5377_, lean_object* v___y_5378_, lean_object* v___y_5379_, lean_object* v___y_5380_, lean_object* v___y_5381_){
_start:
{
uint8_t v_compile_boxed_5382_; uint8_t v_logCompileErrors_boxed_5383_; uint8_t v_isMeta_boxed_5384_; uint8_t v_exposeAux_boxed_5385_; lean_object* v_res_5386_; 
v_compile_boxed_5382_ = lean_unbox(v_compile_5369_);
v_logCompileErrors_boxed_5383_ = lean_unbox(v_logCompileErrors_5370_);
v_isMeta_boxed_5384_ = lean_unbox(v_isMeta_5371_);
v_exposeAux_boxed_5385_ = lean_unbox(v_exposeAux_5372_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg(v_upperBound_5366_, v_fst_5367_, v_args_5368_, v_compile_boxed_5382_, v_logCompileErrors_boxed_5383_, v_isMeta_boxed_5384_, v_exposeAux_boxed_5385_, v_val_5373_, v_expectedType_5374_, v_a_5375_, v_b_5376_, v___y_5377_, v___y_5378_, v___y_5379_, v___y_5380_);
v_res_5386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5386_, 0, _res.v0);
}
lean_dec(v___y_5380_);
lean_dec_ref(v___y_5379_);
lean_dec(v___y_5378_);
lean_dec_ref(v___y_5377_);
lean_dec_ref(v_args_5368_);
lean_dec_ref(v_fst_5367_);
lean_dec(v_upperBound_5366_);
return v_res_5386_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_5387_ = _args[0];
lean_object* v_fst_5388_ = _args[1];
lean_object* v_args_5389_ = _args[2];
lean_object* v_compile_5390_ = _args[3];
lean_object* v_logCompileErrors_5391_ = _args[4];
lean_object* v_isMeta_5392_ = _args[5];
lean_object* v___x_5393_ = _args[6];
lean_object* v_exposeAux_5394_ = _args[7];
lean_object* v_val_5395_ = _args[8];
lean_object* v_expectedType_5396_ = _args[9];
lean_object* v_a_5397_ = _args[10];
lean_object* v_b_5398_ = _args[11];
lean_object* v___y_5399_ = _args[12];
lean_object* v___y_5400_ = _args[13];
lean_object* v___y_5401_ = _args[14];
lean_object* v___y_5402_ = _args[15];
lean_object* v___y_5403_ = _args[16];
_start:
{
uint8_t v_compile_boxed_5404_; uint8_t v_logCompileErrors_boxed_5405_; uint8_t v_isMeta_boxed_5406_; uint8_t v___x_156584__boxed_5407_; uint8_t v_exposeAux_boxed_5408_; lean_object* v_res_5409_; 
v_compile_boxed_5404_ = lean_unbox(v_compile_5390_);
v_logCompileErrors_boxed_5405_ = lean_unbox(v_logCompileErrors_5391_);
v_isMeta_boxed_5406_ = lean_unbox(v_isMeta_5392_);
v___x_156584__boxed_5407_ = lean_unbox(v___x_5393_);
v_exposeAux_boxed_5408_ = lean_unbox(v_exposeAux_5394_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg(v_upperBound_5387_, v_fst_5388_, v_args_5389_, v_compile_boxed_5404_, v_logCompileErrors_boxed_5405_, v_isMeta_boxed_5406_, v___x_156584__boxed_5407_, v_exposeAux_boxed_5408_, v_val_5395_, v_expectedType_5396_, v_a_5397_, v_b_5398_, v___y_5399_, v___y_5400_, v___y_5401_, v___y_5402_);
v_res_5409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5409_, 0, _res.v0);
}
lean_dec(v___y_5402_);
lean_dec_ref(v___y_5401_);
lean_dec(v___y_5400_);
lean_dec_ref(v___y_5399_);
lean_dec_ref(v_args_5389_);
lean_dec_ref(v_fst_5388_);
lean_dec(v_upperBound_5387_);
return v_res_5409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2___boxed(lean_object** _args){
lean_object* v_compile_5410_ = _args[0];
lean_object* v_logCompileErrors_5411_ = _args[1];
lean_object* v_isMeta_5412_ = _args[2];
lean_object* v_expectedType_5413_ = _args[3];
lean_object* v_inst_5414_ = _args[4];
lean_object* v___x_5415_ = _args[5];
lean_object* v_exposeAux_5416_ = _args[6];
lean_object* v___f_5417_ = _args[7];
lean_object* v_cls_5418_ = _args[8];
lean_object* v_isEta_5419_ = _args[9];
lean_object* v_val_5420_ = _args[10];
lean_object* v_____r_5421_ = _args[11];
lean_object* v___y_5422_ = _args[12];
lean_object* v___y_5423_ = _args[13];
lean_object* v___y_5424_ = _args[14];
lean_object* v___y_5425_ = _args[15];
lean_object* v___y_5426_ = _args[16];
_start:
{
uint8_t v_compile_boxed_5427_; uint8_t v_logCompileErrors_boxed_5428_; uint8_t v_isMeta_boxed_5429_; uint8_t v___x_156762__boxed_5430_; uint8_t v_exposeAux_boxed_5431_; uint8_t v_isEta_boxed_5432_; lean_object* v_res_5433_; 
v_compile_boxed_5427_ = lean_unbox(v_compile_5410_);
v_logCompileErrors_boxed_5428_ = lean_unbox(v_logCompileErrors_5411_);
v_isMeta_boxed_5429_ = lean_unbox(v_isMeta_5412_);
v___x_156762__boxed_5430_ = lean_unbox(v___x_5415_);
v_exposeAux_boxed_5431_ = lean_unbox(v_exposeAux_5416_);
v_isEta_boxed_5432_ = lean_unbox(v_isEta_5419_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__2(v_compile_boxed_5427_, v_logCompileErrors_boxed_5428_, v_isMeta_boxed_5429_, v_expectedType_5413_, v_inst_5414_, v___x_156762__boxed_5430_, v_exposeAux_boxed_5431_, v___f_5417_, v_cls_5418_, v_isEta_boxed_5432_, v_val_5420_, v_____r_5421_, v___y_5422_, v___y_5423_, v___y_5424_, v___y_5425_);
v_res_5433_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5433_, 0, _res.v0);
}
lean_dec(v___y_5425_);
lean_dec_ref(v___y_5424_);
lean_dec(v___y_5423_);
lean_dec_ref(v___y_5422_);
return v_res_5433_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__4___boxed(lean_object** _args){
lean_object* v_compile_5434_ = _args[0];
lean_object* v_logCompileErrors_5435_ = _args[1];
lean_object* v_isMeta_5436_ = _args[2];
lean_object* v_expectedType_5437_ = _args[3];
lean_object* v_inst_5438_ = _args[4];
lean_object* v_hasTrace_5439_ = _args[5];
lean_object* v_exposeAux_5440_ = _args[6];
lean_object* v___f_5441_ = _args[7];
lean_object* v_cls_5442_ = _args[8];
lean_object* v_isEta_5443_ = _args[9];
lean_object* v_val_5444_ = _args[10];
lean_object* v_____r_5445_ = _args[11];
lean_object* v___y_5446_ = _args[12];
lean_object* v___y_5447_ = _args[13];
lean_object* v___y_5448_ = _args[14];
lean_object* v___y_5449_ = _args[15];
lean_object* v___y_5450_ = _args[16];
_start:
{
uint8_t v_compile_boxed_5451_; uint8_t v_logCompileErrors_boxed_5452_; uint8_t v_isMeta_boxed_5453_; uint8_t v_hasTrace_boxed_5454_; uint8_t v_exposeAux_boxed_5455_; uint8_t v_isEta_boxed_5456_; lean_object* v_res_5457_; 
v_compile_boxed_5451_ = lean_unbox(v_compile_5434_);
v_logCompileErrors_boxed_5452_ = lean_unbox(v_logCompileErrors_5435_);
v_isMeta_boxed_5453_ = lean_unbox(v_isMeta_5436_);
v_hasTrace_boxed_5454_ = lean_unbox(v_hasTrace_5439_);
v_exposeAux_boxed_5455_ = lean_unbox(v_exposeAux_5440_);
v_isEta_boxed_5456_ = lean_unbox(v_isEta_5443_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___lam__4(v_compile_boxed_5451_, v_logCompileErrors_boxed_5452_, v_isMeta_boxed_5453_, v_expectedType_5437_, v_inst_5438_, v_hasTrace_boxed_5454_, v_exposeAux_boxed_5455_, v___f_5441_, v_cls_5442_, v_isEta_boxed_5456_, v_val_5444_, v_____r_5445_, v___y_5446_, v___y_5447_, v___y_5448_, v___y_5449_);
v_res_5457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5457_, 0, _res.v0);
}
lean_dec(v___y_5449_);
lean_dec_ref(v___y_5448_);
lean_dec(v___y_5447_);
lean_dec_ref(v___y_5446_);
return v_res_5457_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go___boxed(lean_object* v_compile_5458_, lean_object* v_logCompileErrors_5459_, lean_object* v_isMeta_5460_, lean_object* v_exposeAux_5461_, lean_object* v_inst_5462_, lean_object* v_expectedType_5463_, lean_object* v_isEta_5464_, lean_object* v_a_5465_, lean_object* v_a_5466_, lean_object* v_a_5467_, lean_object* v_a_5468_, lean_object* v_a_5469_){
_start:
{
uint8_t v_compile_boxed_5470_; uint8_t v_logCompileErrors_boxed_5471_; uint8_t v_isMeta_boxed_5472_; uint8_t v_exposeAux_boxed_5473_; uint8_t v_isEta_boxed_5474_; lean_object* v_res_5475_; 
v_compile_boxed_5470_ = lean_unbox(v_compile_5458_);
v_logCompileErrors_boxed_5471_ = lean_unbox(v_logCompileErrors_5459_);
v_isMeta_boxed_5472_ = lean_unbox(v_isMeta_5460_);
v_exposeAux_boxed_5473_ = lean_unbox(v_exposeAux_5461_);
v_isEta_boxed_5474_ = lean_unbox(v_isEta_5464_);
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(v_compile_boxed_5470_, v_logCompileErrors_boxed_5471_, v_isMeta_boxed_5472_, v_exposeAux_boxed_5473_, v_inst_5462_, v_expectedType_5463_, v_isEta_boxed_5474_, v_a_5465_, v_a_5466_, v_a_5467_, v_a_5468_);
v_res_5475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5475_, 0, _res.v0);
}
lean_dec(v_a_5468_);
lean_dec_ref(v_a_5467_);
lean_dec(v_a_5466_);
lean_dec_ref(v_a_5465_);
return v_res_5475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2(lean_object* v_00_u03b1_5476_, lean_object* v_x_5477_, uint8_t v_when_5478_, lean_object* v___y_5479_, lean_object* v___y_5480_, lean_object* v___y_5481_, lean_object* v___y_5482_){
_start:
{
return l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___redArg(v_x_5477_, v_when_5478_, v___y_5479_, v___y_5480_, v___y_5481_, v___y_5482_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2___boxed(lean_object* v_00_u03b1_5486_, lean_object* v_x_5487_, lean_object* v_when_5488_, lean_object* v___y_5489_, lean_object* v___y_5490_, lean_object* v___y_5491_, lean_object* v___y_5492_, lean_object* v___y_5493_){
_start:
{
uint8_t v_when_boxed_5494_; lean_object* v_res_5495_; 
v_when_boxed_5494_ = lean_unbox(v_when_5488_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2(v_00_u03b1_5486_, v_x_5487_, v_when_boxed_5494_, v___y_5489_, v___y_5490_, v___y_5491_, v___y_5492_);
v_res_5495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5495_, 0, _res.v0);
}
lean_dec(v___y_5492_);
lean_dec_ref(v___y_5491_);
lean_dec(v___y_5490_);
lean_dec_ref(v___y_5489_);
return v_res_5495_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3(lean_object* v_declName_5496_, uint8_t v_s_5497_, lean_object* v___y_5498_, lean_object* v___y_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_){
_start:
{
return l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg(v_declName_5496_, v_s_5497_, v___y_5499_, v___y_5501_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___boxed(lean_object* v_declName_5505_, lean_object* v_s_5506_, lean_object* v___y_5507_, lean_object* v___y_5508_, lean_object* v___y_5509_, lean_object* v___y_5510_, lean_object* v___y_5511_){
_start:
{
uint8_t v_s_boxed_5512_; lean_object* v_res_5513_; 
v_s_boxed_5512_ = lean_unbox(v_s_5506_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3(v_declName_5505_, v_s_boxed_5512_, v___y_5507_, v___y_5508_, v___y_5509_, v___y_5510_);
v_res_5513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5513_, 0, _res.v0);
}
lean_dec(v___y_5510_);
lean_dec_ref(v___y_5509_);
lean_dec(v___y_5508_);
lean_dec_ref(v___y_5507_);
return v_res_5513_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4_spec__5(lean_object* v_00_u03b2_5514_){
_start:
{
lean_object* v___x_5515_; 
v___x_5515_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2);
return v___x_5515_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4___redArg(){
_start:
{
lean_object* v___x_5517_; 
v___x_5517_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2);
return v___x_5517_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4___redArg___boxed(lean_object* v___dummy_5518_){
_start:
{
lean_object* v_res_5519_; 
v_res_5519_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4___redArg();
return v_res_5519_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__4(lean_object* v_00_u03b2_5520_){
_start:
{
lean_object* v___x_5521_; 
v___x_5521_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__3___redArg___closed__2);
return v___x_5521_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10(lean_object* v_mvarId_5522_, lean_object* v_val_5523_, lean_object* v___y_5524_, lean_object* v___y_5525_, lean_object* v___y_5526_, lean_object* v___y_5527_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___redArg(v_mvarId_5522_, v_val_5523_, v___y_5525_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10___boxed(lean_object* v_mvarId_5531_, lean_object* v_val_5532_, lean_object* v___y_5533_, lean_object* v___y_5534_, lean_object* v___y_5535_, lean_object* v___y_5536_, lean_object* v___y_5537_){
_start:
{
lean_object* v_res_5538_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10(v_mvarId_5531_, v_val_5532_, v___y_5533_, v___y_5534_, v___y_5535_, v___y_5536_);
v_res_5538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5538_, 0, _res.v0);
}
lean_dec(v___y_5536_);
lean_dec_ref(v___y_5535_);
lean_dec(v___y_5534_);
lean_dec_ref(v___y_5533_);
return v_res_5538_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12(lean_object* v_upperBound_5539_, lean_object* v_fst_5540_, lean_object* v_args_5541_, uint8_t v_compile_5542_, uint8_t v_logCompileErrors_5543_, uint8_t v_isMeta_5544_, uint8_t v_exposeAux_5545_, lean_object* v_val_5546_, lean_object* v_expectedType_5547_, lean_object* v_inst_5548_, lean_object* v_R_5549_, lean_object* v_a_5550_, lean_object* v_b_5551_, lean_object* v_c_5552_, lean_object* v___y_5553_, lean_object* v___y_5554_, lean_object* v___y_5555_, lean_object* v___y_5556_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg(v_upperBound_5539_, v_fst_5540_, v_args_5541_, v_compile_5542_, v_logCompileErrors_5543_, v_isMeta_5544_, v_exposeAux_5545_, v_val_5546_, v_expectedType_5547_, v_a_5550_, v_b_5551_, v___y_5553_, v___y_5554_, v___y_5555_, v___y_5556_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___boxed(lean_object** _args){
lean_object* v_upperBound_5560_ = _args[0];
lean_object* v_fst_5561_ = _args[1];
lean_object* v_args_5562_ = _args[2];
lean_object* v_compile_5563_ = _args[3];
lean_object* v_logCompileErrors_5564_ = _args[4];
lean_object* v_isMeta_5565_ = _args[5];
lean_object* v_exposeAux_5566_ = _args[6];
lean_object* v_val_5567_ = _args[7];
lean_object* v_expectedType_5568_ = _args[8];
lean_object* v_inst_5569_ = _args[9];
lean_object* v_R_5570_ = _args[10];
lean_object* v_a_5571_ = _args[11];
lean_object* v_b_5572_ = _args[12];
lean_object* v_c_5573_ = _args[13];
lean_object* v___y_5574_ = _args[14];
lean_object* v___y_5575_ = _args[15];
lean_object* v___y_5576_ = _args[16];
lean_object* v___y_5577_ = _args[17];
lean_object* v___y_5578_ = _args[18];
_start:
{
uint8_t v_compile_boxed_5579_; uint8_t v_logCompileErrors_boxed_5580_; uint8_t v_isMeta_boxed_5581_; uint8_t v_exposeAux_boxed_5582_; lean_object* v_res_5583_; 
v_compile_boxed_5579_ = lean_unbox(v_compile_5563_);
v_logCompileErrors_boxed_5580_ = lean_unbox(v_logCompileErrors_5564_);
v_isMeta_boxed_5581_ = lean_unbox(v_isMeta_5565_);
v_exposeAux_boxed_5582_ = lean_unbox(v_exposeAux_5566_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12(v_upperBound_5560_, v_fst_5561_, v_args_5562_, v_compile_boxed_5579_, v_logCompileErrors_boxed_5580_, v_isMeta_boxed_5581_, v_exposeAux_boxed_5582_, v_val_5567_, v_expectedType_5568_, v_inst_5569_, v_R_5570_, v_a_5571_, v_b_5572_, v_c_5573_, v___y_5574_, v___y_5575_, v___y_5576_, v___y_5577_);
v_res_5583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5583_, 0, _res.v0);
}
lean_dec(v___y_5577_);
lean_dec_ref(v___y_5576_);
lean_dec(v___y_5575_);
lean_dec_ref(v___y_5574_);
lean_dec_ref(v_args_5562_);
lean_dec_ref(v_fst_5561_);
lean_dec(v_upperBound_5560_);
return v_res_5583_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24(lean_object* v_00_u03b1_5584_, lean_object* v_x_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_, lean_object* v___y_5589_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24___redArg(v_x_5585_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24___boxed(lean_object* v_00_u03b1_5593_, lean_object* v_x_5594_, lean_object* v___y_5595_, lean_object* v___y_5596_, lean_object* v___y_5597_, lean_object* v___y_5598_, lean_object* v___y_5599_){
_start:
{
lean_object* v_res_5600_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__16_spec__24(v_00_u03b1_5593_, v_x_5594_, v___y_5595_, v___y_5596_, v___y_5597_, v___y_5598_);
v_res_5600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5600_, 0, _res.v0);
}
lean_dec(v___y_5598_);
lean_dec_ref(v___y_5597_);
lean_dec(v___y_5596_);
lean_dec_ref(v___y_5595_);
lean_dec_ref(v_x_5594_);
return v_res_5600_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17(lean_object* v_upperBound_5601_, lean_object* v_fst_5602_, lean_object* v_args_5603_, uint8_t v_compile_5604_, uint8_t v_logCompileErrors_5605_, uint8_t v_isMeta_5606_, uint8_t v___x_5607_, uint8_t v_exposeAux_5608_, lean_object* v_val_5609_, lean_object* v_expectedType_5610_, lean_object* v_inst_5611_, lean_object* v_R_5612_, lean_object* v_a_5613_, lean_object* v_b_5614_, lean_object* v_c_5615_, lean_object* v___y_5616_, lean_object* v___y_5617_, lean_object* v___y_5618_, lean_object* v___y_5619_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___redArg(v_upperBound_5601_, v_fst_5602_, v_args_5603_, v_compile_5604_, v_logCompileErrors_5605_, v_isMeta_5606_, v___x_5607_, v_exposeAux_5608_, v_val_5609_, v_expectedType_5610_, v_a_5613_, v_b_5614_, v___y_5616_, v___y_5617_, v___y_5618_, v___y_5619_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17___boxed(lean_object** _args){
lean_object* v_upperBound_5623_ = _args[0];
lean_object* v_fst_5624_ = _args[1];
lean_object* v_args_5625_ = _args[2];
lean_object* v_compile_5626_ = _args[3];
lean_object* v_logCompileErrors_5627_ = _args[4];
lean_object* v_isMeta_5628_ = _args[5];
lean_object* v___x_5629_ = _args[6];
lean_object* v_exposeAux_5630_ = _args[7];
lean_object* v_val_5631_ = _args[8];
lean_object* v_expectedType_5632_ = _args[9];
lean_object* v_inst_5633_ = _args[10];
lean_object* v_R_5634_ = _args[11];
lean_object* v_a_5635_ = _args[12];
lean_object* v_b_5636_ = _args[13];
lean_object* v_c_5637_ = _args[14];
lean_object* v___y_5638_ = _args[15];
lean_object* v___y_5639_ = _args[16];
lean_object* v___y_5640_ = _args[17];
lean_object* v___y_5641_ = _args[18];
lean_object* v___y_5642_ = _args[19];
_start:
{
uint8_t v_compile_boxed_5643_; uint8_t v_logCompileErrors_boxed_5644_; uint8_t v_isMeta_boxed_5645_; uint8_t v___x_160269__boxed_5646_; uint8_t v_exposeAux_boxed_5647_; lean_object* v_res_5648_; 
v_compile_boxed_5643_ = lean_unbox(v_compile_5626_);
v_logCompileErrors_boxed_5644_ = lean_unbox(v_logCompileErrors_5627_);
v_isMeta_boxed_5645_ = lean_unbox(v_isMeta_5628_);
v___x_160269__boxed_5646_ = lean_unbox(v___x_5629_);
v_exposeAux_boxed_5647_ = lean_unbox(v_exposeAux_5630_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__17(v_upperBound_5623_, v_fst_5624_, v_args_5625_, v_compile_boxed_5643_, v_logCompileErrors_boxed_5644_, v_isMeta_boxed_5645_, v___x_160269__boxed_5646_, v_exposeAux_boxed_5647_, v_val_5631_, v_expectedType_5632_, v_inst_5633_, v_R_5634_, v_a_5635_, v_b_5636_, v_c_5637_, v___y_5638_, v___y_5639_, v___y_5640_, v___y_5641_);
v_res_5648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5648_, 0, _res.v0);
}
lean_dec(v___y_5641_);
lean_dec_ref(v___y_5640_);
lean_dec(v___y_5639_);
lean_dec_ref(v___y_5638_);
lean_dec_ref(v_args_5625_);
lean_dec_ref(v_fst_5624_);
lean_dec(v_upperBound_5623_);
return v_res_5648_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2(lean_object* v_00_u03b1_5649_, lean_object* v_x_5650_, uint8_t v_isExporting_5651_, lean_object* v___y_5652_, lean_object* v___y_5653_, lean_object* v___y_5654_, lean_object* v___y_5655_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___redArg(v_x_5650_, v_isExporting_5651_, v___y_5652_, v___y_5653_, v___y_5654_, v___y_5655_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2___boxed(lean_object* v_00_u03b1_5659_, lean_object* v_x_5660_, lean_object* v_isExporting_5661_, lean_object* v___y_5662_, lean_object* v___y_5663_, lean_object* v___y_5664_, lean_object* v___y_5665_, lean_object* v___y_5666_){
_start:
{
uint8_t v_isExporting_boxed_5667_; lean_object* v_res_5668_; 
v_isExporting_boxed_5667_ = lean_unbox(v_isExporting_5661_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__2_spec__2(v_00_u03b1_5659_, v_x_5660_, v_isExporting_boxed_5667_, v___y_5662_, v___y_5663_, v___y_5664_, v___y_5665_);
v_res_5668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5668_, 0, _res.v0);
}
lean_dec(v___y_5665_);
lean_dec_ref(v___y_5664_);
lean_dec(v___y_5663_);
lean_dec_ref(v___y_5662_);
return v_res_5668_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9(lean_object* v_00_u03b1_5669_, lean_object* v_constName_5670_, lean_object* v___y_5671_, lean_object* v___y_5672_, lean_object* v___y_5673_, lean_object* v___y_5674_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9___redArg(v_constName_5670_, v___y_5671_, v___y_5672_, v___y_5673_, v___y_5674_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9___boxed(lean_object* v_00_u03b1_5678_, lean_object* v_constName_5679_, lean_object* v___y_5680_, lean_object* v___y_5681_, lean_object* v___y_5682_, lean_object* v___y_5683_, lean_object* v___y_5684_){
_start:
{
lean_object* v_res_5685_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9(v_00_u03b1_5678_, v_constName_5679_, v___y_5680_, v___y_5681_, v___y_5682_, v___y_5683_);
v_res_5685_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5685_, 0, _res.v0);
}
lean_dec(v___y_5683_);
lean_dec_ref(v___y_5682_);
lean_dec(v___y_5681_);
lean_dec_ref(v___y_5680_);
return v_res_5685_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13(lean_object* v_00_u03b2_5686_, lean_object* v_x_5687_, lean_object* v_x_5688_, lean_object* v_x_5689_){
_start:
{
lean_object* v___x_5690_; 
v___x_5690_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13___redArg(v_x_5687_, v_x_5688_, v_x_5689_);
return v___x_5690_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20(lean_object* v_00_u03b2_5691_, lean_object* v_m_5692_, lean_object* v_a_5693_){
_start:
{
lean_object* v___x_5694_; 
v___x_5694_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20___redArg(v_m_5692_, v_a_5693_);
return v___x_5694_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20___boxed(lean_object* v_00_u03b2_5695_, lean_object* v_m_5696_, lean_object* v_a_5697_){
_start:
{
lean_object* v_res_5698_; 
v_res_5698_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20(v_00_u03b2_5695_, v_m_5696_, v_a_5697_);
lean_dec(v_a_5697_);
lean_dec_ref(v_m_5696_);
return v_res_5698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13(lean_object* v_00_u03b1_5699_, lean_object* v_ref_5700_, lean_object* v_constName_5701_, lean_object* v___y_5702_, lean_object* v___y_5703_, lean_object* v___y_5704_, lean_object* v___y_5705_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___redArg(v_ref_5700_, v_constName_5701_, v___y_5702_, v___y_5703_, v___y_5704_, v___y_5705_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13___boxed(lean_object* v_00_u03b1_5709_, lean_object* v_ref_5710_, lean_object* v_constName_5711_, lean_object* v___y_5712_, lean_object* v___y_5713_, lean_object* v___y_5714_, lean_object* v___y_5715_, lean_object* v___y_5716_){
_start:
{
lean_object* v_res_5717_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13(v_00_u03b1_5709_, v_ref_5710_, v_constName_5711_, v___y_5712_, v___y_5713_, v___y_5714_, v___y_5715_);
v_res_5717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5717_, 0, _res.v0);
}
lean_dec(v___y_5715_);
lean_dec_ref(v___y_5714_);
lean_dec(v___y_5713_);
lean_dec_ref(v___y_5712_);
lean_dec(v_ref_5710_);
return v_res_5717_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17(lean_object* v_00_u03b2_5718_, lean_object* v_x_5719_, size_t v_x_5720_, size_t v_x_5721_, lean_object* v_x_5722_, lean_object* v_x_5723_){
_start:
{
lean_object* v___x_5724_; 
v___x_5724_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___redArg(v_x_5719_, v_x_5720_, v_x_5721_, v_x_5722_, v_x_5723_);
return v___x_5724_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17___boxed(lean_object* v_00_u03b2_5725_, lean_object* v_x_5726_, lean_object* v_x_5727_, lean_object* v_x_5728_, lean_object* v_x_5729_, lean_object* v_x_5730_){
_start:
{
size_t v_x_160375__boxed_5731_; size_t v_x_160376__boxed_5732_; lean_object* v_res_5733_; 
v_x_160375__boxed_5731_ = lean_unbox_usize(v_x_5727_);
lean_dec(v_x_5727_);
v_x_160376__boxed_5732_ = lean_unbox_usize(v_x_5728_);
lean_dec(v_x_5728_);
v_res_5733_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17(v_00_u03b2_5725_, v_x_5726_, v_x_160375__boxed_5731_, v_x_160376__boxed_5732_, v_x_5729_, v_x_5730_);
return v_res_5733_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22(lean_object* v_00_u03b2_5734_, lean_object* v_x_5735_, lean_object* v_x_5736_){
_start:
{
uint8_t v___x_5737_; 
v___x_5737_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22___redArg(v_x_5735_, v_x_5736_);
return v___x_5737_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22___boxed(lean_object* v_00_u03b2_5738_, lean_object* v_x_5739_, lean_object* v_x_5740_){
_start:
{
uint8_t v_res_5741_; lean_object* v_r_5742_; 
v_res_5741_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22(v_00_u03b2_5738_, v_x_5739_, v_x_5740_);
lean_dec_ref(v_x_5740_);
lean_dec_ref(v_x_5739_);
v_r_5742_ = lean_box(v_res_5741_);
return v_r_5742_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25(lean_object* v_00_u03b2_5743_, lean_object* v_a_5744_, lean_object* v_x_5745_){
_start:
{
lean_object* v___x_5746_; 
v___x_5746_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25___redArg(v_a_5744_, v_x_5745_);
return v___x_5746_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25___boxed(lean_object* v_00_u03b2_5747_, lean_object* v_a_5748_, lean_object* v_x_5749_){
_start:
{
lean_object* v_res_5750_; 
v_res_5750_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__20_spec__25(v_00_u03b2_5747_, v_a_5748_, v_x_5749_);
lean_dec(v_x_5749_);
lean_dec(v_a_5748_);
return v_res_5750_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24(lean_object* v_00_u03b1_5751_, lean_object* v_ref_5752_, lean_object* v_msg_5753_, lean_object* v_declHint_5754_, lean_object* v___y_5755_, lean_object* v___y_5756_, lean_object* v___y_5757_, lean_object* v___y_5758_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24___redArg(v_ref_5752_, v_msg_5753_, v_declHint_5754_, v___y_5755_, v___y_5756_, v___y_5757_, v___y_5758_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24___boxed(lean_object* v_00_u03b1_5762_, lean_object* v_ref_5763_, lean_object* v_msg_5764_, lean_object* v_declHint_5765_, lean_object* v___y_5766_, lean_object* v___y_5767_, lean_object* v___y_5768_, lean_object* v___y_5769_, lean_object* v___y_5770_){
_start:
{
lean_object* v_res_5771_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24(v_00_u03b1_5762_, v_ref_5763_, v_msg_5764_, v_declHint_5765_, v___y_5766_, v___y_5767_, v___y_5768_, v___y_5769_);
v_res_5771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5771_, 0, _res.v0);
}
lean_dec(v___y_5769_);
lean_dec_ref(v___y_5768_);
lean_dec(v___y_5767_);
lean_dec_ref(v___y_5766_);
lean_dec(v_ref_5763_);
return v_res_5771_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27(lean_object* v_00_u03b2_5772_, lean_object* v_n_5773_, lean_object* v_k_5774_, lean_object* v_v_5775_){
_start:
{
lean_object* v___x_5776_; 
v___x_5776_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27___redArg(v_n_5773_, v_k_5774_, v_v_5775_);
return v___x_5776_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28(lean_object* v_00_u03b2_5777_, size_t v_depth_5778_, lean_object* v_keys_5779_, lean_object* v_vals_5780_, lean_object* v_heq_5781_, lean_object* v_i_5782_, lean_object* v_entries_5783_){
_start:
{
lean_object* v___x_5784_; 
v___x_5784_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28___redArg(v_depth_5778_, v_keys_5779_, v_vals_5780_, v_i_5782_, v_entries_5783_);
return v___x_5784_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28___boxed(lean_object* v_00_u03b2_5785_, lean_object* v_depth_5786_, lean_object* v_keys_5787_, lean_object* v_vals_5788_, lean_object* v_heq_5789_, lean_object* v_i_5790_, lean_object* v_entries_5791_){
_start:
{
size_t v_depth_boxed_5792_; lean_object* v_res_5793_; 
v_depth_boxed_5792_ = lean_unbox_usize(v_depth_5786_);
lean_dec(v_depth_5786_);
v_res_5793_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__28(v_00_u03b2_5785_, v_depth_boxed_5792_, v_keys_5787_, v_vals_5788_, v_heq_5789_, v_i_5790_, v_entries_5791_);
lean_dec_ref(v_vals_5788_);
lean_dec_ref(v_keys_5787_);
return v_res_5793_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31(lean_object* v_00_u03b2_5794_, lean_object* v_x_5795_, size_t v_x_5796_, lean_object* v_x_5797_){
_start:
{
uint8_t v___x_5798_; 
v___x_5798_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31___redArg(v_x_5795_, v_x_5796_, v_x_5797_);
return v___x_5798_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31___boxed(lean_object* v_00_u03b2_5799_, lean_object* v_x_5800_, lean_object* v_x_5801_, lean_object* v_x_5802_){
_start:
{
size_t v_x_160430__boxed_5803_; uint8_t v_res_5804_; lean_object* v_r_5805_; 
v_x_160430__boxed_5803_ = lean_unbox_usize(v_x_5801_);
lean_dec(v_x_5801_);
v_res_5804_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31(v_00_u03b2_5799_, v_x_5800_, v_x_160430__boxed_5803_, v_x_5802_);
lean_dec_ref(v_x_5802_);
lean_dec_ref(v_x_5800_);
v_r_5805_ = lean_box(v_res_5804_);
return v_r_5805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35(lean_object* v_msg_5806_, lean_object* v_declHint_5807_, lean_object* v___y_5808_, lean_object* v___y_5809_, lean_object* v___y_5810_, lean_object* v___y_5811_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___redArg(v_msg_5806_, v_declHint_5807_, v___y_5811_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35___boxed(lean_object* v_msg_5815_, lean_object* v_declHint_5816_, lean_object* v___y_5817_, lean_object* v___y_5818_, lean_object* v___y_5819_, lean_object* v___y_5820_, lean_object* v___y_5821_){
_start:
{
lean_object* v_res_5822_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__30_spec__35(v_msg_5815_, v_declHint_5816_, v___y_5817_, v___y_5818_, v___y_5819_, v___y_5820_);
v_res_5822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5822_, 0, _res.v0);
}
lean_dec(v___y_5820_);
lean_dec_ref(v___y_5819_);
lean_dec(v___y_5818_);
lean_dec_ref(v___y_5817_);
return v_res_5822_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31(lean_object* v_00_u03b1_5823_, lean_object* v_ref_5824_, lean_object* v_msg_5825_, lean_object* v___y_5826_, lean_object* v___y_5827_, lean_object* v___y_5828_, lean_object* v___y_5829_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31___redArg(v_ref_5824_, v_msg_5825_, v___y_5826_, v___y_5827_, v___y_5828_, v___y_5829_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31___boxed(lean_object* v_00_u03b1_5833_, lean_object* v_ref_5834_, lean_object* v_msg_5835_, lean_object* v___y_5836_, lean_object* v___y_5837_, lean_object* v___y_5838_, lean_object* v___y_5839_, lean_object* v___y_5840_){
_start:
{
lean_object* v_res_5841_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__7_spec__9_spec__13_spec__24_spec__31(v_00_u03b1_5833_, v_ref_5834_, v_msg_5835_, v___y_5836_, v___y_5837_, v___y_5838_, v___y_5839_);
v_res_5841_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5841_, 0, _res.v0);
}
lean_dec(v___y_5839_);
lean_dec_ref(v___y_5838_);
lean_dec(v___y_5837_);
lean_dec_ref(v___y_5836_);
lean_dec(v_ref_5834_);
return v_res_5841_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27_spec__34(lean_object* v_00_u03b2_5842_, lean_object* v_x_5843_, lean_object* v_x_5844_, lean_object* v_x_5845_, lean_object* v_x_5846_){
_start:
{
lean_object* v___x_5847_; 
v___x_5847_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__10_spec__13_spec__17_spec__27_spec__34___redArg(v_x_5843_, v_x_5844_, v_x_5845_, v_x_5846_);
return v___x_5847_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38(lean_object* v_00_u03b2_5848_, lean_object* v_keys_5849_, lean_object* v_vals_5850_, lean_object* v_heq_5851_, lean_object* v_k_5852_, uint8_t v_miss_5853_, size_t v_i_5854_){
_start:
{
uint8_t v___x_5855_; 
v___x_5855_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38___redArg(v_keys_5849_, v_k_5852_, v_miss_5853_, v_i_5854_);
return v___x_5855_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38___boxed(lean_object* v_00_u03b2_5856_, lean_object* v_keys_5857_, lean_object* v_vals_5858_, lean_object* v_heq_5859_, lean_object* v_k_5860_, lean_object* v_miss_5861_, lean_object* v_i_5862_){
_start:
{
uint8_t v_miss_boxed_5863_; size_t v_i_boxed_5864_; uint8_t v_res_5865_; lean_object* v_r_5866_; 
v_miss_boxed_5863_ = lean_unbox(v_miss_5861_);
v_i_boxed_5864_ = lean_unbox_usize(v_i_5862_);
lean_dec(v_i_5862_);
v_res_5865_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__14_spec__18_spec__22_spec__31_spec__38(v_00_u03b2_5856_, v_keys_5857_, v_vals_5858_, v_heq_5859_, v_k_5860_, v_miss_boxed_5863_, v_i_boxed_5864_);
lean_dec_ref(v_k_5860_);
lean_dec_ref(v_vals_5858_);
lean_dec_ref(v_keys_5857_);
v_r_5866_ = lean_box(v_res_5865_);
return v_r_5866_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_wrapInstance___lam__0(uint8_t v_compile_5867_, uint8_t v_logCompileErrors_5868_, uint8_t v_isMeta_5869_, uint8_t v_exposeAux_5870_, lean_object* v_inst_5871_, lean_object* v_expectedType_5872_, uint8_t v___x_5873_, lean_object* v___y_5874_, lean_object* v___y_5875_, lean_object* v___y_5876_, lean_object* v___y_5877_){
_start:
{
lean_object* v___y_5879_; uint8_t v___y_5880_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go(v_compile_5867_, v_logCompileErrors_5868_, v_isMeta_5869_, v_exposeAux_5870_, v_inst_5871_, v_expectedType_5872_, v___x_5873_, v___y_5874_, v___y_5875_, v___y_5876_, v___y_5877_);
v___y_5879_ = _res.v0;
v___y_5880_ = _res.v1;
}
if (v___y_5880_ == 0)
{
if (!lean_is_scalar(v___y_5879_))
{
lean_object* v_val_5884_; uint8_t v_tag_5885_; 
v_val_5884_ = lean_ctor_get(v___y_5879_, 0);
lean_inc(v_val_5884_);
lean_dec_ref_known(v___y_5879_, 1);
v_tag_5885_ = 0;
struct lean_results_1 _res = {v_val_5884_, v_tag_5885_};
return _res;
}
else
{
lean_object* v___x_5881_; lean_object* v___x_5882_; uint8_t v_tag_5883_; 
v___x_5881_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__12___redArg___lam__3___closed__3);
v___x_5882_ = l_panic___at___00__private_Lean_Meta_WrapInstance_0__Lean_Meta_wrapInstance_go_spec__11(v___x_5881_);
v_tag_5883_ = 0;
struct lean_results_1 _res = {v___x_5882_, v_tag_5883_};
return _res;
}
}
else
{
uint8_t v_tag_5886_; 
v_tag_5886_ = 1;
struct lean_results_1 _res = {v___y_5879_, v_tag_5886_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_wrapInstance___lam__0___boxed(lean_object* v_compile_5887_, lean_object* v_logCompileErrors_5888_, lean_object* v_isMeta_5889_, lean_object* v_exposeAux_5890_, lean_object* v_inst_5891_, lean_object* v_expectedType_5892_, lean_object* v___x_5893_, lean_object* v___y_5894_, lean_object* v___y_5895_, lean_object* v___y_5896_, lean_object* v___y_5897_, lean_object* v___y_5898_){
_start:
{
uint8_t v_compile_boxed_5899_; uint8_t v_logCompileErrors_boxed_5900_; uint8_t v_isMeta_boxed_5901_; uint8_t v_exposeAux_boxed_5902_; uint8_t v___x_356__boxed_5903_; lean_object* v_res_5904_; 
v_compile_boxed_5899_ = lean_unbox(v_compile_5887_);
v_logCompileErrors_boxed_5900_ = lean_unbox(v_logCompileErrors_5888_);
v_isMeta_boxed_5901_ = lean_unbox(v_isMeta_5889_);
v_exposeAux_boxed_5902_ = lean_unbox(v_exposeAux_5890_);
v___x_356__boxed_5903_ = lean_unbox(v___x_5893_);
{
struct lean_results_1 _res = l_Lean_Meta_wrapInstance___lam__0(v_compile_boxed_5899_, v_logCompileErrors_boxed_5900_, v_isMeta_boxed_5901_, v_exposeAux_boxed_5902_, v_inst_5891_, v_expectedType_5892_, v___x_356__boxed_5903_, v___y_5894_, v___y_5895_, v___y_5896_, v___y_5897_);
v_res_5904_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5904_, 0, _res.v0);
}
lean_dec(v___y_5897_);
lean_dec_ref(v___y_5896_);
lean_dec(v___y_5895_);
lean_dec_ref(v___y_5894_);
return v_res_5904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_wrapInstance(lean_object* v_inst_5905_, lean_object* v_expectedType_5906_, uint8_t v_compile_5907_, uint8_t v_logCompileErrors_5908_, uint8_t v_isMeta_5909_, uint8_t v_exposeAux_5910_, lean_object* v_a_5911_, lean_object* v_a_5912_, lean_object* v_a_5913_, lean_object* v_a_5914_){
_start:
{
lean_object* v___y_5917_; lean_object* v___x_5922_; uint8_t v_transparency_5923_; uint8_t v___x_5924_; uint8_t v___x_5925_; uint8_t v___x_5926_; 
v___x_5922_ = l_Lean_Meta_Context_config(v_a_5911_);
v_transparency_5923_ = lean_ctor_get_uint8(v___x_5922_, 9);
lean_dec_ref(v___x_5922_);
v___x_5924_ = 3;
v___x_5925_ = 0;
v___x_5926_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_5923_, v___x_5924_);
if (v___x_5926_ == 0)
{
lean_object* v_keyedConfig_5927_; uint8_t v_trackZetaDelta_5928_; lean_object* v_zetaDeltaSet_5929_; lean_object* v_lctx_5930_; lean_object* v_localInstances_5931_; lean_object* v_defEqCtx_x3f_5932_; lean_object* v_synthPendingDepth_5933_; lean_object* v_customCanUnfoldPredicate_x3f_5934_; uint8_t v_univApprox_5935_; uint8_t v_inTypeClassResolution_5936_; uint8_t v_cacheInferType_5937_; lean_object* v___x_5938_; lean_object* v___x_5939_; lean_object* v___x_5940_; 
v_keyedConfig_5927_ = lean_ctor_get(v_a_5911_, 0);
v_trackZetaDelta_5928_ = lean_ctor_get_uint8(v_a_5911_, sizeof(void*)*7);
v_zetaDeltaSet_5929_ = lean_ctor_get(v_a_5911_, 1);
v_lctx_5930_ = lean_ctor_get(v_a_5911_, 2);
v_localInstances_5931_ = lean_ctor_get(v_a_5911_, 3);
v_defEqCtx_x3f_5932_ = lean_ctor_get(v_a_5911_, 4);
v_synthPendingDepth_5933_ = lean_ctor_get(v_a_5911_, 5);
v_customCanUnfoldPredicate_x3f_5934_ = lean_ctor_get(v_a_5911_, 6);
v_univApprox_5935_ = lean_ctor_get_uint8(v_a_5911_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_5936_ = lean_ctor_get_uint8(v_a_5911_, sizeof(void*)*7 + 2);
v_cacheInferType_5937_ = lean_ctor_get_uint8(v_a_5911_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_5927_);
v___x_5938_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_5924_, v_keyedConfig_5927_);
lean_inc(v_customCanUnfoldPredicate_x3f_5934_);
lean_inc(v_synthPendingDepth_5933_);
lean_inc(v_defEqCtx_x3f_5932_);
lean_inc_ref(v_localInstances_5931_);
lean_inc_ref(v_lctx_5930_);
lean_inc(v_zetaDeltaSet_5929_);
v___x_5939_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_5939_, 0, v___x_5938_);
lean_ctor_set(v___x_5939_, 1, v_zetaDeltaSet_5929_);
lean_ctor_set(v___x_5939_, 2, v_lctx_5930_);
lean_ctor_set(v___x_5939_, 3, v_localInstances_5931_);
lean_ctor_set(v___x_5939_, 4, v_defEqCtx_x3f_5932_);
lean_ctor_set(v___x_5939_, 5, v_synthPendingDepth_5933_);
lean_ctor_set(v___x_5939_, 6, v_customCanUnfoldPredicate_x3f_5934_);
lean_ctor_set_uint8(v___x_5939_, sizeof(void*)*7, v_trackZetaDelta_5928_);
lean_ctor_set_uint8(v___x_5939_, sizeof(void*)*7 + 1, v_univApprox_5935_);
lean_ctor_set_uint8(v___x_5939_, sizeof(void*)*7 + 2, v_inTypeClassResolution_5936_);
lean_ctor_set_uint8(v___x_5939_, sizeof(void*)*7 + 3, v_cacheInferType_5937_);
{
struct lean_results_1 _res = l_Lean_Meta_wrapInstance___lam__0(v_compile_5907_, v_logCompileErrors_5908_, v_isMeta_5909_, v_exposeAux_5910_, v_inst_5905_, v_expectedType_5906_, v___x_5925_, v___x_5939_, v_a_5912_, v_a_5913_, v_a_5914_);
v___x_5940_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5940_, 0, _res.v0);
}
lean_dec_ref_known(v___x_5939_, 7);
v___y_5917_ = v___x_5940_;
goto v___jp_5916_;
}
else
{
lean_object* v___x_5941_; 
{
struct lean_results_1 _res = l_Lean_Meta_wrapInstance___lam__0(v_compile_5907_, v_logCompileErrors_5908_, v_isMeta_5909_, v_exposeAux_5910_, v_inst_5905_, v_expectedType_5906_, v___x_5925_, v_a_5911_, v_a_5912_, v_a_5913_, v_a_5914_);
v___x_5941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_5941_, 0, _res.v0);
}
v___y_5917_ = v___x_5941_;
goto v___jp_5916_;
}
v___jp_5916_:
{
if (lean_ptr_tag(v___y_5917_) == 0)
{
lean_object* v_a_5918_; uint8_t v_tag_5919_; 
v_a_5918_ = lean_ctor_get(v___y_5917_, 0);
lean_inc(v_a_5918_);
lean_dec_ref_known(v___y_5917_, 1);
v_tag_5919_ = 0;
struct lean_results_1 _res = {v_a_5918_, v_tag_5919_};
return _res;
}
else
{
lean_object* v_a_5920_; uint8_t v_tag_5921_; 
v_a_5920_ = lean_ctor_get(v___y_5917_, 0);
lean_inc(v_a_5920_);
lean_dec_ref_known(v___y_5917_, 1);
v_tag_5921_ = 1;
struct lean_results_1 _res = {v_a_5920_, v_tag_5921_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_wrapInstance___boxed(lean_object* v_inst_5942_, lean_object* v_expectedType_5943_, lean_object* v_compile_5944_, lean_object* v_logCompileErrors_5945_, lean_object* v_isMeta_5946_, lean_object* v_exposeAux_5947_, lean_object* v_a_5948_, lean_object* v_a_5949_, lean_object* v_a_5950_, lean_object* v_a_5951_, lean_object* v_a_5952_){
_start:
{
uint8_t v_compile_boxed_5953_; uint8_t v_logCompileErrors_boxed_5954_; uint8_t v_isMeta_boxed_5955_; uint8_t v_exposeAux_boxed_5956_; lean_object* v_res_5957_; 
v_compile_boxed_5953_ = lean_unbox(v_compile_5944_);
v_logCompileErrors_boxed_5954_ = lean_unbox(v_logCompileErrors_5945_);
v_isMeta_boxed_5955_ = lean_unbox(v_isMeta_5946_);
v_exposeAux_boxed_5956_ = lean_unbox(v_exposeAux_5947_);
{
struct lean_results_1 _res = l_Lean_Meta_wrapInstance(v_inst_5942_, v_expectedType_5943_, v_compile_boxed_5953_, v_logCompileErrors_boxed_5954_, v_isMeta_boxed_5955_, v_exposeAux_boxed_5956_, v_a_5948_, v_a_5949_, v_a_5950_, v_a_5951_);
v_res_5957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5957_, 0, _res.v0);
}
lean_dec(v_a_5951_);
lean_dec_ref(v_a_5950_);
lean_dec(v_a_5949_);
lean_dec_ref(v_a_5948_);
return v_res_5957_;
}
}
lean_object* runtime_initialize_Lean_Meta_Closure(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Structure(uint8_t builtin);
lean_object* runtime_initialize_Lean_ExtraModUses(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_WrapInstance(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ExtraModUses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_700393601____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_backward_inferInstanceAs_wrap = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_backward_inferInstanceAs_wrap);
lean_dec_ref(res);
res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_1995055096____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances);
lean_dec_ref(res);
res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2138875086____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_backward_inferInstanceAs_wrap_instances = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_backward_inferInstanceAs_wrap_instances);
lean_dec_ref(res);
res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_2650342594____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_backward_inferInstanceAs_wrap_data = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_backward_inferInstanceAs_wrap_data);
lean_dec_ref(res);
res = l___private_Lean_Meta_WrapInstance_0__Lean_Meta_initFn_00___x40_Lean_Meta_WrapInstance_3246864463____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_WrapInstance(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Closure(uint8_t builtin);
lean_object* initialize_Lean_Meta_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Structure(uint8_t builtin);
lean_object* initialize_Lean_ExtraModUses(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_WrapInstance(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Closure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Structure(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ExtraModUses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WrapInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_WrapInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_WrapInstance(builtin);
}
#ifdef __cplusplus
}
#endif
