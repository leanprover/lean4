// Lean compiler output
// Module: Lean.Meta.Constructions.CtorElim
// Imports: public import Lean.Meta.Basic public import Lean.Meta.InferType public import Lean.Meta.Constructions.CtorIdx import Lean.Meta.CompletionName import Lean.Meta.NatTable import Lean.Elab.App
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
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
struct lean_results_1 l_Lean_Meta_mkEqNDRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_Meta_forallBoundedTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getConstVal___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_privatePrefix_x3f(lean_object*);
lean_object* l_Lean_privateToUserName(lean_object*);
lean_object* l_Lean_Name_appendCore(lean_object*, lean_object*);
lean_object* l_Lean_mkCasesOnName(lean_object*);
lean_object* l_Lean_Meta_getLevel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Subarray_copy___redArg(lean_object*);
lean_object* l_Lean_mkCtorIdxName(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Subarray_get___redArg(lean_object*, lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addAndCompile(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_markAuxRecursor(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_markSparseCasesOn(lean_object*, lean_object*);
lean_object* l_Lean_Meta_addToCompletionBlackList(lean_object*, lean_object*);
lean_object* l_Lean_addProtected(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_elabAsElim;
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_EnvExtension_asyncMayModify___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_asyncPrefix_x3f(lean_object*);
extern lean_object* l_Lean_MessageData_nil;
lean_object* l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_Environment_findConstVal_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Meta_forallTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_getConstInfoCtor___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getConstInfoInduct___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_Level_normalize(lean_object*);
lean_object* lean_array_pop(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_mkLevelMax(lean_object*, lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
struct lean_results_1 l_Lean_mkNatLookupTable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
extern lean_object* l_Lean_Nat_mkType;
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
struct lean_results_1 l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkCtorIdxApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_Lean_Meta_withLocalDeclD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqAttributeKind_beq(uint8_t, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_mkCtorIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerBuiltinAttribute(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_maxArgs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax(lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.Constructions.CtorElim"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "_private.Lean.Meta.Constructions.CtorElim.0.Lean.maxLevels"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "assertion violation: es.size > 0\n  "};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "PULift"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 77, 143, 37, 66, 207, 42, 107)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "withMkPULiftUp: expected PULift type, got "};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__1;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "up"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 77, 143, 37, 66, 207, 42, 107)}};
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__2_value),LEAN_SCALAR_PTR_LITERAL(117, 120, 128, 163, 171, 232, 167, 16)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__3 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "mkULiftDown: expected ULift type, got "};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__1;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "down"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 77, 143, 37, 66, 207, 42, 107)}};
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__2_value),LEAN_SCALAR_PTR_LITERAL(147, 247, 173, 71, 100, 103, 101, 210)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__3 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "ctorElimType"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName(lean_object*);
static const lean_string_object l_Lean_mkCtorElimName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ctorElim"};
static const lean_object* l_Lean_mkCtorElimName___closed__0 = (const lean_object*)&l_Lean_mkCtorElimName___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mkCtorElimName(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_asPrivateAs(lean_object*, lean_object*);
static const lean_string_object l_Lean_mkConstructorElimName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elim"};
static const lean_object* l_Lean_mkConstructorElimName___closed__0 = (const lean_object*)&l_Lean_mkConstructorElimName___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_mkConstructorElimName(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7(lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ctorIdx"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(26, 144, 38, 31, 46, 196, 243, 73)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__3;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__4;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5;
static lean_once_cell_t l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkCtorElimType"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___boxed(lean_object**);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "k"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 52, 149, 243, 146, 99, 67, 163)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__0(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkIndCtorElim"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "unexpected universe levels on `casesOn`"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2___boxed(lean_object**);
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Cannot add attribute `["};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` to declaration `"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3;
static const lean_string_object l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "` because it is in an imported module"};
static const lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__4 = (const lean_object*)&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__4_value;
static lean_once_cell_t l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "` because it is not from the present async context"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkConstructorElim"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorElim___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorElim___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Invalid attribute scope: Attribute `["};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "]` must be global, not `"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__3;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "global"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__4 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__4_value;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "local"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__5 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__5_value;
static const lean_string_object l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "scoped"};
static const lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__6 = (const lean_object*)&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Attribute `["};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` cannot be erased"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Constructions"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__6_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(224, 107, 212, 234, 74, 49, 105, 87)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "CtorElim"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__8_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(119, 253, 69, 137, 213, 7, 141, 52)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__10_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(138, 217, 179, 185, 248, 184, 54, 141)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__11_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(139, 224, 8, 193, 47, 190, 182, 11)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__12_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__13_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(58, 6, 21, 1, 55, 47, 253, 187)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__14_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__15_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(179, 144, 244, 152, 195, 165, 36, 15)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__16_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(158, 198, 213, 216, 190, 23, 241, 76)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__17_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(138, 17, 191, 88, 165, 126, 19, 129)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__18_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__7_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(4, 199, 211, 227, 241, 205, 232, 129)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__19_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__9_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(171, 138, 84, 9, 24, 18, 85, 236)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__20_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)(((size_t)(299025572) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(230, 184, 217, 127, 62, 217, 243, 107)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__21_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__22_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(33, 105, 93, 149, 36, 247, 240, 255)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__25_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__23_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__24_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(25, 201, 74, 183, 227, 228, 127, 217)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__25_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__25_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__26_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__25_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(68, 15, 105, 173, 83, 172, 219, 199)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__26_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__26_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__27_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "gen_constructor_elims"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__27_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__27_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__28_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__27_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(73, 157, 17, 212, 199, 20, 220, 215)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__28_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__28_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__29_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed, .m_arity = 9, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__28_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__29_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__29_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__30_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed, .m_arity = 5, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__28_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value)} };
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__30_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__30_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__31_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "generate the `.toCtorIdx` and `.ctor.elim` definitions for the given inductive"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__31_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__31_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__32_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__26_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__28_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__31_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__32_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__32_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__33_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__32_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__29_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__30_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__33_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__33_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 261, .m_capacity = 261, .m_length = 260, .m_data = "Generate the `.toCtorIdx` and `.ctor.elim` definitions for the given inductive.\n\nThis attribute is only meant to be used in `Init.Prelude` to build these constructions for\ntypes where we did not generate them immediately (due to `set_option genCtorIdx false`)."};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__1(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__3(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dite"};
static const lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(137, 166, 197, 161, 68, 218, 116, 116)}};
static const lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ctorIdx_ne"};
static const lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__5___closed__0 = (const lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__5___closed__0_value;
static const lean_ctor_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(82, 8, 62, 122, 241, 205, 136, 100)}};
static const lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__5___closed__1 = (const lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__5___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0;
static lean_once_cell_t l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1;
static lean_once_cell_t l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__2;
static const lean_string_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decEq"};
static const lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__3 = (const lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__3_value;
static const lean_ctor_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__3_value),LEAN_SCALAR_PTR_LITERAL(13, 188, 70, 193, 211, 173, 121, 176)}};
static const lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__4 = (const lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__4_value;
static lean_once_cell_t l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__5;
static const lean_string_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "ctorIdx_eq"};
static const lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__6 = (const lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__6_value;
static const lean_ctor_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__6_value),LEAN_SCALAR_PTR_LITERAL(157, 246, 75, 79, 231, 43, 172, 165)}};
static const lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__7 = (const lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__7_value;
static const lean_string_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rfl"};
static const lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__8 = (const lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__8_value;
static const lean_ctor_object l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__8_value),LEAN_SCALAR_PTR_LITERAL(77, 42, 253, 71, 61, 132, 173, 240)}};
static const lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__9 = (const lean_object*)&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__9_value;
static lean_once_cell_t l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__10;
static lean_once_cell_t l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__11;
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__2(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.mkCtorElimAppAux"};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__9(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "Error in `"};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__0 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__1;
static const lean_string_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "mkCtorElimAppAux"};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__2 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__2_value;
static const lean_ctor_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 40, 103, 241, 87, 21, 248, 229)}};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3_value;
static const lean_string_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "`: The inductive `"};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__4 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__4_value;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__5;
static const lean_string_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "` does not have large elimination"};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__6 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__6_value;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__7;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__11(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__11___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 77, .m_capacity = 77, .m_length = 76, .m_data = "assertion violation: args.size = indInfo.numParams + indInfo.numIndices\n    "};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__0 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Invalid input to `"};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__0 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1;
static const lean_string_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "`; expected `"};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__2 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__3;
static const lean_string_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` to be a constructor of `"};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__4 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__4_value;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__5;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__6;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__7;
static const lean_string_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "`; expected inductive type at"};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__8 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__8_value;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__9;
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__10;
static const lean_array_object l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__11 = (const lean_object*)&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__15___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_maxArgs(lean_object* v_l_1_, lean_object* v_lvls_2_){
_start:
{
if (lean_obj_tag(v_l_1_) == 2)
{
lean_object* v_a_3_; lean_object* v_a_4_; lean_object* v___x_5_; 
v_a_3_ = lean_ctor_get(v_l_1_, 0);
lean_inc(v_a_3_);
v_a_4_ = lean_ctor_get(v_l_1_, 1);
lean_inc(v_a_4_);
lean_dec_ref_known(v_l_1_, 2);
v___x_5_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_maxArgs(v_a_3_, v_lvls_2_);
v_l_1_ = v_a_4_;
v_lvls_2_ = v___x_5_;
goto _start;
}
else
{
lean_object* v___x_7_; 
v___x_7_ = lean_array_push(v_lvls_2_, v_l_1_);
return v___x_7_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_spec__0(lean_object* v_as_8_, size_t v_i_9_, size_t v_stop_10_, lean_object* v_b_11_){
_start:
{
uint8_t v___x_12_; 
v___x_12_ = lean_usize_dec_eq(v_i_9_, v_stop_10_);
if (v___x_12_ == 0)
{
size_t v___x_13_; size_t v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_13_ = ((size_t)1ULL);
v___x_14_ = lean_usize_sub(v_i_9_, v___x_13_);
v___x_15_ = lean_array_uget_borrowed(v_as_8_, v___x_14_);
lean_inc(v___x_15_);
v___x_16_ = l_Lean_mkLevelMax(v___x_15_, v_b_11_);
v_i_9_ = v___x_14_;
v_b_11_ = v___x_16_;
goto _start;
}
else
{
return v_b_11_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_spec__0___boxed(lean_object* v_as_18_, lean_object* v_i_19_, lean_object* v_stop_20_, lean_object* v_b_21_){
_start:
{
size_t v_i_boxed_22_; size_t v_stop_boxed_23_; lean_object* v_res_24_; 
v_i_boxed_22_ = lean_unbox_usize(v_i_19_);
lean_dec(v_i_19_);
v_stop_boxed_23_ = lean_unbox_usize(v_stop_20_);
lean_dec(v_stop_20_);
v_res_24_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_spec__0(v_as_18_, v_i_boxed_22_, v_stop_boxed_23_, v_b_21_);
lean_dec_ref(v_as_18_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax(lean_object* v_l_27_){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v_lvls_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v_last_35_; lean_object* v___x_36_; lean_object* v___x_37_; uint8_t v___x_38_; 
v___x_28_ = lean_box(0);
v___x_29_ = lean_unsigned_to_nat(0u);
v___x_30_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax___closed__0));
v_lvls_31_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_maxArgs(v_l_27_, v___x_30_);
v___x_32_ = lean_array_get_size(v_lvls_31_);
v___x_33_ = lean_unsigned_to_nat(1u);
v___x_34_ = lean_nat_sub(v___x_32_, v___x_33_);
v_last_35_ = lean_array_get(v___x_28_, v_lvls_31_, v___x_34_);
lean_dec(v___x_34_);
v___x_36_ = lean_array_pop(v_lvls_31_);
v___x_37_ = lean_array_get_size(v___x_36_);
v___x_38_ = lean_nat_dec_lt(v___x_29_, v___x_37_);
if (v___x_38_ == 0)
{
lean_dec_ref(v___x_36_);
return v_last_35_;
}
else
{
size_t v___x_39_; size_t v___x_40_; lean_object* v___x_41_; 
v___x_39_ = lean_usize_of_nat(v___x_37_);
v___x_40_ = ((size_t)0ULL);
v___x_41_ = l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_spec__0(v___x_36_, v___x_39_, v___x_40_, v_last_35_);
lean_dec_ref(v___x_36_);
return v___x_41_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0(lean_object* v_msg_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_){
_start:
{
lean_object* v___f_49_; lean_object* v___x_1280__overap_50_; lean_object* v___x_51_; 
v___f_49_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___closed__0));
v___x_1280__overap_50_ = lean_panic_fn_borrowed(v___f_49_, v_msg_43_);
lean_inc(v___y_47_);
lean_inc_ref(v___y_46_);
lean_inc(v___y_45_);
lean_inc_ref(v___y_44_);
v___x_51_ = lean_apply_5(v___x_1280__overap_50_, v___y_44_, v___y_45_, v___y_46_, v___y_47_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_51_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_51_);
lean_dec_ref(v___x_51_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___boxed(lean_object* v_msg_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0(v_msg_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg(lean_object* v_a_59_, lean_object* v_b_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v_array_66_; lean_object* v_start_67_; lean_object* v_stop_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_85_; 
v_array_66_ = lean_ctor_get(v_a_59_, 0);
v_start_67_ = lean_ctor_get(v_a_59_, 1);
v_stop_68_ = lean_ctor_get(v_a_59_, 2);
v_isSharedCheck_85_ = !lean_is_exclusive(v_a_59_);
if (v_isSharedCheck_85_ == 0)
{
v___x_70_ = v_a_59_;
v_isShared_71_ = v_isSharedCheck_85_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_stop_68_);
lean_inc(v_start_67_);
lean_inc(v_array_66_);
lean_dec(v_a_59_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_85_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
uint8_t v___x_72_; 
v___x_72_ = lean_nat_dec_lt(v_start_67_, v_stop_68_);
if (v___x_72_ == 0)
{
uint8_t v_tag_73_; 
lean_del_object(v___x_70_);
lean_dec(v_stop_68_);
lean_dec(v_start_67_);
lean_dec_ref(v_array_66_);
v_tag_73_ = 0;
struct lean_results_1 _res = {v_b_60_, v_tag_73_};
return _res;
}
else
{
lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_77_; 
v___x_74_ = lean_unsigned_to_nat(1u);
v___x_75_ = lean_nat_add(v_start_67_, v___x_74_);
lean_inc_ref(v_array_66_);
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 1, v___x_75_);
v___x_77_ = v___x_70_;
goto v_reusejp_76_;
}
else
{
lean_object* v_reuseFailAlloc_84_; 
v_reuseFailAlloc_84_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_84_, 0, v_array_66_);
lean_ctor_set(v_reuseFailAlloc_84_, 1, v___x_75_);
lean_ctor_set(v_reuseFailAlloc_84_, 2, v_stop_68_);
v___x_77_ = v_reuseFailAlloc_84_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
lean_object* v___x_78_; lean_object* v___y_79_; uint8_t v___y_80_; 
v___x_78_ = lean_array_fget(v_array_66_, v_start_67_);
lean_dec(v_start_67_);
lean_dec_ref(v_array_66_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_78_, v___y_61_, v___y_62_, v___y_63_, v___y_64_);
v___y_79_ = _res.v0;
v___y_80_ = _res.v1;
}
if (v___y_80_ == 0)
{
lean_object* v___x_81_; 
v___x_81_ = l_Lean_mkLevelMax_x27(v_b_60_, v___y_79_);
v_a_59_ = v___x_77_;
v_b_60_ = v___x_81_;
goto _start;
}
else
{
lean_dec_ref(v___x_77_);
lean_dec(v_b_60_);
struct lean_results_1 _res = {v___y_79_, v___y_80_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg___boxed(lean_object* v_a_86_, lean_object* v_b_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
lean_object* v_res_93_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg(v_a_86_, v_b_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_);
v_res_93_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_93_, 0, _res.v0);
}
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
lean_dec(v___y_89_);
lean_dec_ref(v___y_88_);
return v_res_93_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
v___x_97_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__2));
v___x_98_ = lean_unsigned_to_nat(2u);
v___x_99_ = lean_unsigned_to_nat(33u);
v___x_100_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__1));
v___x_101_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_102_ = l_mkPanicMessageWithDecl(v___x_101_, v___x_100_, v___x_99_, v___x_98_, v___x_97_);
return v___x_102_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels(lean_object* v_es_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; uint8_t v___x_111_; 
v___x_109_ = lean_unsigned_to_nat(0u);
v___x_110_ = lean_array_get_size(v_es_103_);
v___x_111_ = lean_nat_dec_lt(v___x_109_, v___x_110_);
if (v___x_111_ == 0)
{
lean_object* v___x_112_; 
lean_dec_ref(v_es_103_);
v___x_112_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3);
return l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0(v___x_112_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
}
else
{
lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___y_117_; uint8_t v___y_118_; 
v___x_115_ = l_Lean_instInhabitedExpr;
v___x_116_ = lean_array_get_borrowed(v___x_115_, v_es_103_, v___x_109_);
lean_inc(v___x_116_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_116_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
v___y_117_ = _res.v0;
v___y_118_ = _res.v1;
}
if (v___y_118_ == 0)
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___y_121_; uint8_t v___y_122_; 
v___x_119_ = lean_unsigned_to_nat(1u);
v___x_120_ = l_Array_toSubarray___redArg(v_es_103_, v___x_119_, v___x_110_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg(v___x_120_, v___y_117_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
v___y_121_ = _res.v0;
v___y_122_ = _res.v1;
}
if (v___y_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v_tag_125_; 
v___x_123_ = l_Lean_Level_normalize(v___y_121_);
lean_dec(v___y_121_);
v___x_124_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax(v___x_123_);
v_tag_125_ = 0;
struct lean_results_1 _res = {v___x_124_, v_tag_125_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_121_, v___y_122_};
return _res;
}
}
else
{
lean_dec_ref(v_es_103_);
struct lean_results_1 _res = {v___y_117_, v___y_118_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___boxed(lean_object* v_es_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_){
_start:
{
lean_object* v_res_132_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels(v_es_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_);
v_res_132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_132_, 0, _res.v0);
}
lean_dec(v_a_130_);
lean_dec_ref(v_a_129_);
lean_dec(v_a_128_);
lean_dec_ref(v_a_127_);
return v_res_132_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1(lean_object* v_inst_133_, lean_object* v_R_134_, lean_object* v_a_135_, lean_object* v_b_136_, lean_object* v_c_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg(v_a_135_, v_b_136_, v___y_138_, v___y_139_, v___y_140_, v___y_141_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___boxed(lean_object* v_inst_145_, lean_object* v_R_146_, lean_object* v_a_147_, lean_object* v_b_148_, lean_object* v_c_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1(v_inst_145_, v_R_146_, v_a_147_, v_b_148_, v_c_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
return v_res_155_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift(lean_object* v_r_159_, lean_object* v_t_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_){
_start:
{
lean_object* v___y_166_; uint8_t v___y_167_; 
lean_inc_ref(v_t_160_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_t_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_);
v___y_166_ = _res.v0;
v___y_167_ = _res.v1;
}
if (v___y_167_ == 0)
{
lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v_tag_174_; 
v___x_168_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1));
v___x_169_ = lean_box(0);
v___x_170_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_170_, 0, v___y_166_);
lean_ctor_set(v___x_170_, 1, v___x_169_);
v___x_171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_171_, 0, v_r_159_);
lean_ctor_set(v___x_171_, 1, v___x_170_);
v___x_172_ = l_Lean_mkConst(v___x_168_, v___x_171_);
v___x_173_ = l_Lean_Expr_app___override(v___x_172_, v_t_160_);
v_tag_174_ = 0;
struct lean_results_1 _res = {v___x_173_, v_tag_174_};
return _res;
}
else
{
uint8_t v_tag_175_; 
lean_dec_ref(v_t_160_);
lean_dec(v_r_159_);
v_tag_175_ = 1;
struct lean_results_1 _res = {v___y_166_, v_tag_175_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___boxed(lean_object* v_r_176_, lean_object* v_t_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_){
_start:
{
lean_object* v_res_183_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift(v_r_176_, v_t_177_, v_a_178_, v_a_179_, v_a_180_, v_a_181_);
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
lean_dec(v_a_181_);
lean_dec_ref(v_a_180_);
lean_dec(v_a_179_);
lean_dec_ref(v_a_178_);
return v_res_183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0(lean_object* v_msgData_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v___x_190_; lean_object* v_env_191_; uint8_t v___x_192_; lean_object* v_env_193_; lean_object* v___x_194_; lean_object* v_toCold_195_; lean_object* v_mctx_196_; lean_object* v_lctx_197_; lean_object* v_options_198_; lean_object* v___x_199_; lean_object* v___x_200_; uint8_t v_tag_201_; 
v___x_190_ = lean_st_ref_get(v___y_188_);
v_env_191_ = lean_ctor_get(v___x_190_, 0);
lean_inc_ref(v_env_191_);
lean_dec(v___x_190_);
v___x_192_ = 0;
v_env_193_ = l_Lean_Environment_setRecordingDeps(v_env_191_, v___x_192_);
v___x_194_ = lean_st_ref_get(v___y_186_);
v_toCold_195_ = lean_ctor_get(v___y_187_, 0);
v_mctx_196_ = lean_ctor_get(v___x_194_, 0);
lean_inc_ref(v_mctx_196_);
lean_dec(v___x_194_);
v_lctx_197_ = lean_ctor_get(v___y_185_, 2);
v_options_198_ = lean_ctor_get(v_toCold_195_, 2);
lean_inc_ref(v_options_198_);
lean_inc_ref(v_lctx_197_);
v___x_199_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_199_, 0, v_env_193_);
lean_ctor_set(v___x_199_, 1, v_mctx_196_);
lean_ctor_set(v___x_199_, 2, v_lctx_197_);
lean_ctor_set(v___x_199_, 3, v_options_198_);
v___x_200_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
lean_ctor_set(v___x_200_, 1, v_msgData_184_);
v_tag_201_ = 0;
struct lean_results_1 _res = {v___x_200_, v_tag_201_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0___boxed(lean_object* v_msgData_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_){
_start:
{
lean_object* v_res_208_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0(v_msgData_202_, v___y_203_, v___y_204_, v___y_205_, v___y_206_);
v_res_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_208_, 0, _res.v0);
}
lean_dec(v___y_206_);
lean_dec_ref(v___y_205_);
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
return v_res_208_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(lean_object* v_msg_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v_ref_215_; lean_object* v___y_216_; uint8_t v___y_217_; lean_object* v___x_218_; uint8_t v_tag_219_; 
v_ref_215_ = lean_ctor_get(v___y_212_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0(v_msg_209_, v___y_210_, v___y_211_, v___y_212_, v___y_213_);
v___y_216_ = _res.v0;
v___y_217_ = _res.v1;
}
lean_inc(v_ref_215_);
v___x_218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_218_, 0, v_ref_215_);
lean_ctor_set(v___x_218_, 1, v___y_216_);
v_tag_219_ = 1;
struct lean_results_1 _res = {v___x_218_, v_tag_219_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg___boxed(lean_object* v_msg_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_){
_start:
{
lean_object* v_res_226_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v_msg_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_);
v_res_226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_226_, 0, _res.v0);
}
lean_dec(v___y_224_);
lean_dec_ref(v___y_223_);
lean_dec(v___y_222_);
lean_dec_ref(v___y_221_);
return v_res_226_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__1(void){
_start:
{
lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_228_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__0));
v___x_229_ = l_Lean_stringToMessageData(v___x_228_);
return v___x_229_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp(lean_object* v_t_234_, lean_object* v_k_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v___x_241_; 
v___x_241_ = lean_whnf(v_t_234_, v_a_236_, v_a_237_, v_a_238_, v_a_239_);
if (lean_ptr_tag(v___x_241_) == 0)
{
lean_object* v_a_242_; lean_object* v___x_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v_a_242_ = lean_ctor_get(v___x_241_, 0);
lean_inc(v_a_242_);
lean_dec_ref_known(v___x_241_, 1);
v___x_243_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1));
v___x_244_ = lean_unsigned_to_nat(1u);
v___x_245_ = l_Lean_Expr_isAppOfArity(v_a_242_, v___x_243_, v___x_244_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; 
lean_dec_ref(v_k_235_);
v___x_246_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__1, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__1);
v___x_247_ = l_Lean_MessageData_ofExpr(v_a_242_);
v___x_248_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_248_, 0, v___x_246_);
lean_ctor_set(v___x_248_, 1, v___x_247_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v___x_248_, v_a_236_, v_a_237_, v_a_238_, v_a_239_);
}
else
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = l_Lean_Expr_appArg_x21(v_a_242_);
lean_inc(v_a_239_);
lean_inc_ref(v_a_238_);
lean_inc(v_a_237_);
lean_inc_ref(v_a_236_);
lean_inc_ref(v___x_251_);
v___x_252_ = lean_apply_6(v_k_235_, v___x_251_, v_a_236_, v_a_237_, v_a_238_, v_a_239_, lean_box(0));
if (lean_ptr_tag(v___x_252_) == 0)
{
lean_object* v_a_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v_tag_259_; 
v_a_253_ = lean_ctor_get(v___x_252_, 0);
lean_inc(v_a_253_);
lean_dec_ref_known(v___x_252_, 1);
v___x_254_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__3));
v___x_255_ = l_Lean_Expr_appFn_x21(v_a_242_);
lean_dec(v_a_242_);
v___x_256_ = l_Lean_Expr_constLevels_x21(v___x_255_);
lean_dec_ref(v___x_255_);
v___x_257_ = l_Lean_mkConst(v___x_254_, v___x_256_);
v___x_258_ = l_Lean_mkAppB(v___x_257_, v___x_251_, v_a_253_);
v_tag_259_ = 0;
struct lean_results_1 _res = {v___x_258_, v_tag_259_};
return _res;
}
else
{
lean_dec_ref(v___x_251_);
lean_dec(v_a_242_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_252_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_252_);
lean_dec_ref(v___x_252_);
return _res;
}
}
}
else
{
lean_dec_ref(v_k_235_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_241_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_241_);
lean_dec_ref(v___x_241_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___boxed(lean_object* v_t_260_, lean_object* v_k_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp(v_t_260_, v_k_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v_a_265_);
lean_dec_ref(v_a_264_);
lean_dec(v_a_263_);
lean_dec_ref(v_a_262_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0(lean_object* v_00_u03b1_268_, lean_object* v_msg_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v_msg_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___boxed(lean_object* v_00_u03b1_277_, lean_object* v_msg_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_){
_start:
{
lean_object* v_res_284_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0(v_00_u03b1_277_, v_msg_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
lean_dec(v___y_282_);
lean_dec_ref(v___y_281_);
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
return v_res_284_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__1(void){
_start:
{
lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_286_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__0));
v___x_287_ = l_Lean_stringToMessageData(v___x_286_);
return v___x_287_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown(lean_object* v_e_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v___x_298_; 
lean_inc_ref(v_e_292_);
v___x_298_ = lean_infer_type(v_e_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
if (lean_ptr_tag(v___x_298_) == 0)
{
lean_object* v_a_299_; lean_object* v___x_300_; 
v_a_299_ = lean_ctor_get(v___x_298_, 0);
lean_inc(v_a_299_);
lean_dec_ref_known(v___x_298_, 1);
v___x_300_ = lean_whnf(v_a_299_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
if (lean_ptr_tag(v___x_300_) == 0)
{
lean_object* v_a_301_; lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v_a_301_ = lean_ctor_get(v___x_300_, 0);
lean_inc(v_a_301_);
lean_dec_ref_known(v___x_300_, 1);
v___x_302_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1));
v___x_303_ = lean_unsigned_to_nat(1u);
v___x_304_ = l_Lean_Expr_isAppOfArity(v_a_301_, v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
lean_dec_ref(v_e_292_);
v___x_305_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__1, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__1);
v___x_306_ = l_Lean_MessageData_ofExpr(v_a_301_);
v___x_307_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_307_, 0, v___x_305_);
lean_ctor_set(v___x_307_, 1, v___x_306_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v___x_307_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
}
else
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; uint8_t v_tag_316_; 
v___x_310_ = l_Lean_Expr_appArg_x21(v_a_301_);
v___x_311_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__3));
v___x_312_ = l_Lean_Expr_appFn_x21(v_a_301_);
lean_dec(v_a_301_);
v___x_313_ = l_Lean_Expr_constLevels_x21(v___x_312_);
lean_dec_ref(v___x_312_);
v___x_314_ = l_Lean_mkConst(v___x_311_, v___x_313_);
v___x_315_ = l_Lean_mkAppB(v___x_314_, v___x_310_, v_e_292_);
v_tag_316_ = 0;
struct lean_results_1 _res = {v___x_315_, v_tag_316_};
return _res;
}
}
else
{
lean_dec_ref(v_e_292_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_300_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_300_);
lean_dec_ref(v___x_300_);
return _res;
}
}
else
{
lean_dec_ref(v_e_292_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_298_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_298_);
lean_dec_ref(v___x_298_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___boxed(lean_object* v_e_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v_res_323_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown(v_e_317_, v_a_318_, v_a_319_, v_a_320_, v_a_321_);
v_res_323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_323_, 0, _res.v0);
}
lean_dec(v_a_321_);
lean_dec_ref(v_a_320_);
lean_dec(v_a_319_);
lean_dec_ref(v_a_318_);
return v_res_323_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0(lean_object* v_a_324_, size_t v_sz_325_, size_t v_i_326_, lean_object* v_bs_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_){
_start:
{
uint8_t v___x_333_; 
v___x_333_ = lean_usize_dec_lt(v_i_326_, v_sz_325_);
if (v___x_333_ == 0)
{
uint8_t v_tag_334_; 
lean_dec(v_a_324_);
v_tag_334_ = 0;
struct lean_results_1 _res = {v_bs_327_, v_tag_334_};
return _res;
}
else
{
lean_object* v_v_335_; lean_object* v___x_336_; lean_object* v_bs_x27_337_; lean_object* v___y_338_; uint8_t v___y_339_; 
v_v_335_ = lean_array_uget(v_bs_327_, v_i_326_);
v___x_336_ = lean_unsigned_to_nat(0u);
v_bs_x27_337_ = lean_array_uset(v_bs_327_, v_i_326_, v___x_336_);
lean_inc(v_a_324_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift(v_a_324_, v_v_335_, v___y_328_, v___y_329_, v___y_330_, v___y_331_);
v___y_338_ = _res.v0;
v___y_339_ = _res.v1;
}
if (v___y_339_ == 0)
{
size_t v___x_340_; size_t v___x_341_; lean_object* v___x_342_; 
v___x_340_ = ((size_t)1ULL);
v___x_341_ = lean_usize_add(v_i_326_, v___x_340_);
v___x_342_ = lean_array_uset(v_bs_x27_337_, v_i_326_, v___y_338_);
v_i_326_ = v___x_341_;
v_bs_327_ = v___x_342_;
goto _start;
}
else
{
uint8_t v_tag_345_; 
lean_dec_ref(v_bs_x27_337_);
lean_dec(v_a_324_);
v_tag_345_ = 1;
struct lean_results_1 _res = {v___y_338_, v_tag_345_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0___boxed(lean_object* v_a_346_, lean_object* v_sz_347_, lean_object* v_i_348_, lean_object* v_bs_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_){
_start:
{
size_t v_sz_boxed_355_; size_t v_i_boxed_356_; lean_object* v_res_357_; 
v_sz_boxed_355_ = lean_unbox_usize(v_sz_347_);
lean_dec(v_sz_347_);
v_i_boxed_356_ = lean_unbox_usize(v_i_348_);
lean_dec(v_i_348_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0(v_a_346_, v_sz_boxed_355_, v_i_boxed_356_, v_bs_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_);
v_res_357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_357_, 0, _res.v0);
}
lean_dec(v___y_353_);
lean_dec_ref(v___y_352_);
lean_dec(v___y_351_);
lean_dec_ref(v___y_350_);
return v_res_357_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0(void){
_start:
{
lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_358_ = lean_unsigned_to_nat(1u);
v___x_359_ = l_Lean_Level_ofNat(v___x_358_);
return v___x_359_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting(lean_object* v_n_360_, lean_object* v_es_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_){
_start:
{
lean_object* v___y_367_; uint8_t v___y_368_; 
lean_inc_ref(v_es_361_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels(v_es_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_);
v___y_367_ = _res.v0;
v___y_368_ = _res.v1;
}
if (v___y_368_ == 0)
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; size_t v_sz_373_; size_t v___x_374_; lean_object* v___y_375_; uint8_t v___y_376_; 
v___x_369_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0);
lean_inc(v___y_367_);
v___x_370_ = l_Lean_mkLevelMax_x27(v___y_367_, v___x_369_);
v___x_371_ = l_Lean_Level_normalize(v___x_370_);
lean_dec(v___x_370_);
v___x_372_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax(v___x_371_);
v_sz_373_ = lean_array_size(v_es_361_);
v___x_374_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0(v___y_367_, v_sz_373_, v___x_374_, v_es_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_);
v___y_375_ = _res.v0;
v___y_376_ = _res.v1;
}
if (v___y_376_ == 0)
{
lean_object* v___x_377_; lean_object* v___y_378_; uint8_t v___y_379_; 
v___x_377_ = l_Lean_Expr_sort___override(v___x_372_);
{
struct lean_results_1 _res = l_Lean_mkNatLookupTable(v_n_360_, v___x_377_, v___y_375_, v_a_362_, v_a_363_, v_a_364_, v_a_365_);
v___y_378_ = _res.v0;
v___y_379_ = _res.v1;
}
lean_dec(v___y_375_);
struct lean_results_1 _res = {v___y_378_, v___y_379_};
return _res;
}
else
{
uint8_t v_tag_380_; 
lean_dec(v___x_372_);
lean_dec_ref(v_n_360_);
v_tag_380_ = 1;
struct lean_results_1 _res = {v___y_375_, v_tag_380_};
return _res;
}
}
else
{
uint8_t v_tag_381_; 
lean_dec_ref(v_es_361_);
lean_dec_ref(v_n_360_);
v_tag_381_ = 1;
struct lean_results_1 _res = {v___y_367_, v_tag_381_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___boxed(lean_object* v_n_382_, lean_object* v_es_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_){
_start:
{
lean_object* v_res_389_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting(v_n_382_, v_es_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_);
v_res_389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_389_, 0, _res.v0);
}
lean_dec(v_a_387_);
lean_dec_ref(v_a_386_);
lean_dec(v_a_385_);
lean_dec_ref(v_a_384_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName(lean_object* v_indName_391_){
_start:
{
lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_392_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName___closed__0));
v___x_393_ = l_Lean_Name_str___override(v_indName_391_, v___x_392_);
return v___x_393_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorElimName(lean_object* v_indName_395_){
_start:
{
lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_396_ = ((lean_object*)(l_Lean_mkCtorElimName___closed__0));
v___x_397_ = l_Lean_Name_str___override(v_indName_395_, v___x_396_);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_asPrivateAs(lean_object* v_n1_398_, lean_object* v_n2_399_){
_start:
{
lean_object* v___x_400_; 
v___x_400_ = l_Lean_privatePrefix_x3f(v_n2_399_);
if (!lean_is_scalar(v___x_400_))
{
lean_object* v_val_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v_val_402_ = lean_ctor_get(v___x_400_, 0);
lean_inc(v_val_402_);
lean_dec_ref_known(v___x_400_, 1);
v___x_403_ = l_Lean_privateToUserName(v_n1_398_);
v___x_404_ = l_Lean_Name_appendCore(v_val_402_, v___x_403_);
lean_dec(v_val_402_);
return v___x_404_;
}
else
{
lean_object* v___x_401_; 
v___x_401_ = l_Lean_privateToUserName(v_n1_398_);
return v___x_401_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstructorElimName(lean_object* v_indName_406_, lean_object* v_conName_407_){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_408_ = ((lean_object*)(l_Lean_mkConstructorElimName___closed__0));
v___x_409_ = l_Lean_Name_str___override(v_conName_407_, v___x_408_);
v___x_410_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_asPrivateAs(v___x_409_, v_indName_406_);
return v___x_410_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0(lean_object* v_k_411_, lean_object* v_b_412_, lean_object* v_c_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_){
_start:
{
lean_object* v___x_419_; 
lean_inc(v___y_417_);
lean_inc_ref(v___y_416_);
lean_inc(v___y_415_);
lean_inc_ref(v___y_414_);
v___x_419_ = lean_apply_7(v_k_411_, v_b_412_, v_c_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_419_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_419_);
lean_dec_ref(v___x_419_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0___boxed(lean_object* v_k_420_, lean_object* v_b_421_, lean_object* v_c_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
lean_object* v_res_428_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0(v_k_420_, v_b_421_, v_c_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_);
v_res_428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_428_, 0, _res.v0);
}
lean_dec(v___y_426_);
lean_dec_ref(v___y_425_);
lean_dec(v___y_424_);
lean_dec_ref(v___y_423_);
return v_res_428_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(lean_object* v_type_429_, lean_object* v_k_430_, uint8_t v_cleanupAnnotations_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
lean_object* v___f_437_; uint8_t v___x_438_; lean_object* v___x_439_; lean_object* v___y_440_; uint8_t v___y_441_; 
v___f_437_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_437_, 0, v_k_430_);
v___x_438_ = 0;
v___x_439_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_438_, v___x_439_, v_type_429_, v___f_437_, v_cleanupAnnotations_431_, v___x_438_, v___y_432_, v___y_433_, v___y_434_, v___y_435_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
uint8_t v_tag_442_; 
v_tag_442_ = 0;
struct lean_results_1 _res = {v___y_440_, v_tag_442_};
return _res;
}
else
{
uint8_t v_tag_443_; 
v_tag_443_ = 1;
struct lean_results_1 _res = {v___y_440_, v_tag_443_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___boxed(lean_object* v_type_444_, lean_object* v_k_445_, lean_object* v_cleanupAnnotations_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_452_; lean_object* v_res_453_; 
v_cleanupAnnotations_boxed_452_ = lean_unbox(v_cleanupAnnotations_446_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_type_444_, v_k_445_, v_cleanupAnnotations_boxed_452_, v___y_447_, v___y_448_, v___y_449_, v___y_450_);
v_res_453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_453_, 0, _res.v0);
}
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
lean_dec(v___y_448_);
lean_dec_ref(v___y_447_);
return v_res_453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4(lean_object* v_00_u03b1_454_, lean_object* v_type_455_, lean_object* v_k_456_, uint8_t v_cleanupAnnotations_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_){
_start:
{
return l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_type_455_, v_k_456_, v_cleanupAnnotations_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___boxed(lean_object* v_00_u03b1_465_, lean_object* v_type_466_, lean_object* v_k_467_, lean_object* v_cleanupAnnotations_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_474_; lean_object* v_res_475_; 
v_cleanupAnnotations_boxed_474_ = lean_unbox(v_cleanupAnnotations_468_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4(v_00_u03b1_465_, v_type_466_, v_k_467_, v_cleanupAnnotations_boxed_474_, v___y_469_, v___y_470_, v___y_471_, v___y_472_);
v_res_475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_475_, 0, _res.v0);
}
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_469_);
return v_res_475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(lean_object* v_name_476_, lean_object* v_levelParams_477_, lean_object* v_type_478_, lean_object* v_value_479_, lean_object* v_hints_480_, lean_object* v___y_481_){
_start:
{
lean_object* v___x_483_; uint8_t v___y_485_; lean_object* v_env_493_; uint8_t v___x_494_; 
v___x_483_ = lean_st_ref_get(v___y_481_);
v_env_493_ = lean_ctor_get(v___x_483_, 0);
lean_inc_ref_n(v_env_493_, 2);
lean_dec(v___x_483_);
v___x_494_ = l_Lean_Environment_hasUnsafe(v_env_493_, v_type_478_);
if (v___x_494_ == 0)
{
uint8_t v___x_495_; 
v___x_495_ = l_Lean_Environment_hasUnsafe(v_env_493_, v_value_479_);
if (v___x_495_ == 0)
{
uint8_t v___x_496_; 
v___x_496_ = 1;
v___y_485_ = v___x_496_;
goto v___jp_484_;
}
else
{
goto v___jp_491_;
}
}
else
{
lean_dec_ref(v_env_493_);
goto v___jp_491_;
}
v___jp_484_:
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; uint8_t v_tag_490_; 
lean_inc(v_name_476_);
v___x_486_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_486_, 0, v_name_476_);
lean_ctor_set(v___x_486_, 1, v_levelParams_477_);
lean_ctor_set(v___x_486_, 2, v_type_478_);
v___x_487_ = lean_box(0);
v___x_488_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_488_, 0, v_name_476_);
lean_ctor_set(v___x_488_, 1, v___x_487_);
v___x_489_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_489_, 0, v___x_486_);
lean_ctor_set(v___x_489_, 1, v_value_479_);
lean_ctor_set(v___x_489_, 2, v_hints_480_);
lean_ctor_set(v___x_489_, 3, v___x_488_);
lean_ctor_set_uint8(v___x_489_, sizeof(void*)*4, v___y_485_);
v_tag_490_ = 0;
struct lean_results_1 _res = {v___x_489_, v_tag_490_};
return _res;
}
v___jp_491_:
{
uint8_t v___x_492_; 
v___x_492_ = 0;
v___y_485_ = v___x_492_;
goto v___jp_484_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg___boxed(lean_object* v_name_497_, lean_object* v_levelParams_498_, lean_object* v_type_499_, lean_object* v_value_500_, lean_object* v_hints_501_, lean_object* v___y_502_, lean_object* v___y_503_){
_start:
{
lean_object* v_res_504_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(v_name_497_, v_levelParams_498_, v_type_499_, v_value_500_, v_hints_501_, v___y_502_);
v_res_504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_504_, 0, _res.v0);
}
lean_dec(v___y_502_);
return v_res_504_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5(lean_object* v_name_505_, lean_object* v_levelParams_506_, lean_object* v_type_507_, lean_object* v_value_508_, lean_object* v_hints_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_){
_start:
{
return l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(v_name_505_, v_levelParams_506_, v_type_507_, v_value_508_, v_hints_509_, v___y_513_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___boxed(lean_object* v_name_517_, lean_object* v_levelParams_518_, lean_object* v_type_519_, lean_object* v_value_520_, lean_object* v_hints_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_){
_start:
{
lean_object* v_res_527_; 
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5(v_name_517_, v_levelParams_518_, v_type_519_, v_value_520_, v_hints_521_, v___y_522_, v___y_523_, v___y_524_, v___y_525_);
v_res_527_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_527_, 0, _res.v0);
}
lean_dec(v___y_525_);
lean_dec_ref(v___y_524_);
lean_dec(v___y_523_);
lean_dec_ref(v___y_522_);
return v_res_527_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_528_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_529_; lean_object* v___x_530_; 
v___x_529_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0);
v___x_530_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg(){
_start:
{
lean_object* v___x_532_; 
v___x_532_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__1);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___boxed(lean_object* v___dummy_533_){
_start:
{
lean_object* v_res_534_; 
v_res_534_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg();
return v_res_534_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0(void){
_start:
{
lean_object* v___x_535_; 
v___x_535_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg();
return v___x_535_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7(lean_object* v_00_u03b2_536_){
_start:
{
lean_object* v___x_537_; 
v___x_537_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0);
return v___x_537_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(lean_object* v_msg_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_){
_start:
{
lean_object* v___f_544_; lean_object* v___x_4121__overap_545_; lean_object* v___x_546_; 
v___f_544_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___closed__0));
v___x_4121__overap_545_ = lean_panic_fn_borrowed(v___f_544_, v_msg_538_);
lean_inc(v___y_542_);
lean_inc_ref(v___y_541_);
lean_inc(v___y_540_);
lean_inc_ref(v___y_539_);
v___x_546_ = lean_apply_5(v___x_4121__overap_545_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_546_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_546_);
lean_dec_ref(v___x_546_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9___boxed(lean_object* v_msg_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_){
_start:
{
lean_object* v_res_553_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v_msg_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_);
v_res_553_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_553_, 0, _res.v0);
}
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
return v_res_553_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1(size_t v_sz_554_, size_t v_i_555_, lean_object* v_bs_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
uint8_t v___x_562_; 
v___x_562_ = lean_usize_dec_lt(v_i_555_, v_sz_554_);
if (v___x_562_ == 0)
{
uint8_t v_tag_563_; 
v_tag_563_ = 0;
struct lean_results_1 _res = {v_bs_556_, v_tag_563_};
return _res;
}
else
{
lean_object* v_v_564_; lean_object* v___x_565_; lean_object* v_bs_x27_566_; lean_object* v___x_567_; 
v_v_564_ = lean_array_uget(v_bs_556_, v_i_555_);
v___x_565_ = lean_unsigned_to_nat(0u);
v_bs_x27_566_ = lean_array_uset(v_bs_556_, v_i_555_, v___x_565_);
v___x_567_ = lean_infer_type(v_v_564_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
if (lean_ptr_tag(v___x_567_) == 0)
{
lean_object* v_a_568_; size_t v___x_569_; size_t v___x_570_; lean_object* v___x_571_; 
v_a_568_ = lean_ctor_get(v___x_567_, 0);
lean_inc(v_a_568_);
lean_dec_ref_known(v___x_567_, 1);
v___x_569_ = ((size_t)1ULL);
v___x_570_ = lean_usize_add(v_i_555_, v___x_569_);
v___x_571_ = lean_array_uset(v_bs_x27_566_, v_i_555_, v_a_568_);
v_i_555_ = v___x_570_;
v_bs_556_ = v___x_571_;
goto _start;
}
else
{
lean_object* v_a_574_; uint8_t v_tag_575_; 
lean_dec_ref(v_bs_x27_566_);
v_a_574_ = lean_ctor_get(v___x_567_, 0);
lean_inc(v_a_574_);
lean_dec_ref_known(v___x_567_, 1);
v_tag_575_ = 1;
struct lean_results_1 _res = {v_a_574_, v_tag_575_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1___boxed(lean_object* v_sz_576_, lean_object* v_i_577_, lean_object* v_bs_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_){
_start:
{
size_t v_sz_boxed_584_; size_t v_i_boxed_585_; lean_object* v_res_586_; 
v_sz_boxed_584_ = lean_unbox_usize(v_sz_576_);
lean_dec(v_sz_576_);
v_i_boxed_585_ = lean_unbox_usize(v_i_577_);
lean_dec(v_i_577_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1(v_sz_boxed_584_, v_i_boxed_585_, v_bs_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_);
v_res_586_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_586_, 0, _res.v0);
}
lean_dec(v___y_582_);
lean_dec_ref(v___y_581_);
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
return v_res_586_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0(lean_object* v___x_587_, lean_object* v___x_588_, lean_object* v___x_589_, uint8_t v___x_590_, lean_object* v_ctorIdx_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_){
_start:
{
size_t v_sz_597_; size_t v___x_598_; lean_object* v___y_599_; uint8_t v___y_600_; 
v_sz_597_ = lean_array_size(v___x_587_);
v___x_598_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1(v_sz_597_, v___x_598_, v___x_587_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
v___y_599_ = _res.v0;
v___y_600_ = _res.v1;
}
if (v___y_600_ == 0)
{
lean_object* v___y_601_; uint8_t v___y_602_; 
lean_inc_ref(v_ctorIdx_591_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting(v_ctorIdx_591_, v___y_599_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
v___y_601_ = _res.v0;
v___y_602_ = _res.v1;
}
if (v___y_602_ == 0)
{
lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; uint8_t v___x_608_; uint8_t v___x_609_; lean_object* v___y_610_; uint8_t v___y_611_; 
v___x_603_ = lean_unsigned_to_nat(2u);
v___x_604_ = lean_mk_empty_array_with_capacity(v___x_603_);
v___x_605_ = lean_array_push(v___x_604_, v___x_588_);
v___x_606_ = lean_array_push(v___x_605_, v_ctorIdx_591_);
v___x_607_ = l_Array_append___redArg(v___x_589_, v___x_606_);
lean_dec_ref(v___x_606_);
v___x_608_ = 1;
v___x_609_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_607_, v___y_601_, v___x_590_, v___x_608_, v___x_590_, v___x_608_, v___x_609_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
lean_dec_ref(v___x_607_);
struct lean_results_1 _res = {v___y_610_, v___y_611_};
return _res;
}
else
{
lean_dec_ref(v_ctorIdx_591_);
lean_dec_ref(v___x_589_);
lean_dec_ref(v___x_588_);
struct lean_results_1 _res = {v___y_601_, v___y_602_};
return _res;
}
}
else
{
uint8_t v_tag_612_; 
lean_dec_ref(v_ctorIdx_591_);
lean_dec_ref(v___x_589_);
lean_dec_ref(v___x_588_);
v_tag_612_ = 1;
struct lean_results_1 _res = {v___y_599_, v_tag_612_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0___boxed(lean_object* v___x_613_, lean_object* v___x_614_, lean_object* v___x_615_, lean_object* v___x_616_, lean_object* v_ctorIdx_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
uint8_t v___x_6322__boxed_623_; lean_object* v_res_624_; 
v___x_6322__boxed_623_ = lean_unbox(v___x_616_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0(v___x_613_, v___x_614_, v___x_615_, v___x_6322__boxed_623_, v_ctorIdx_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
v_res_624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_624_, 0, _res.v0);
}
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
return v_res_624_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0(lean_object* v_k_625_, lean_object* v_b_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_){
_start:
{
lean_object* v___x_632_; 
lean_inc(v___y_630_);
lean_inc_ref(v___y_629_);
lean_inc(v___y_628_);
lean_inc_ref(v___y_627_);
v___x_632_ = lean_apply_6(v_k_625_, v_b_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_632_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_632_);
lean_dec_ref(v___x_632_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0___boxed(lean_object* v_k_633_, lean_object* v_b_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_){
_start:
{
lean_object* v_res_640_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0(v_k_633_, v_b_634_, v___y_635_, v___y_636_, v___y_637_, v___y_638_);
v_res_640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_640_, 0, _res.v0);
}
lean_dec(v___y_638_);
lean_dec_ref(v___y_637_);
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
return v_res_640_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg(lean_object* v_name_641_, uint8_t v_bi_642_, lean_object* v_type_643_, lean_object* v_k_644_, uint8_t v_kind_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_){
_start:
{
lean_object* v___f_651_; lean_object* v___y_652_; uint8_t v___y_653_; 
v___f_651_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_651_, 0, v_k_644_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_641_, v_bi_642_, v_type_643_, v___f_651_, v_kind_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
v___y_652_ = _res.v0;
v___y_653_ = _res.v1;
}
if (v___y_653_ == 0)
{
uint8_t v_tag_654_; 
v_tag_654_ = 0;
struct lean_results_1 _res = {v___y_652_, v_tag_654_};
return _res;
}
else
{
uint8_t v_tag_655_; 
v_tag_655_ = 1;
struct lean_results_1 _res = {v___y_652_, v_tag_655_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___boxed(lean_object* v_name_656_, lean_object* v_bi_657_, lean_object* v_type_658_, lean_object* v_k_659_, lean_object* v_kind_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_){
_start:
{
uint8_t v_bi_boxed_666_; uint8_t v_kind_boxed_667_; lean_object* v_res_668_; 
v_bi_boxed_666_ = lean_unbox(v_bi_657_);
v_kind_boxed_667_ = lean_unbox(v_kind_660_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg(v_name_656_, v_bi_boxed_666_, v_type_658_, v_k_659_, v_kind_boxed_667_, v___y_661_, v___y_662_, v___y_663_, v___y_664_);
v_res_668_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_668_, 0, _res.v0);
}
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec(v___y_662_);
lean_dec_ref(v___y_661_);
return v_res_668_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(lean_object* v_name_669_, lean_object* v_type_670_, lean_object* v_k_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_){
_start:
{
uint8_t v___x_677_; uint8_t v___x_678_; 
v___x_677_ = 0;
v___x_678_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg(v_name_669_, v___x_677_, v_type_670_, v_k_671_, v___x_678_, v___y_672_, v___y_673_, v___y_674_, v___y_675_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg___boxed(lean_object* v_name_681_, lean_object* v_type_682_, lean_object* v_k_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_){
_start:
{
lean_object* v_res_689_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v_name_681_, v_type_682_, v_k_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_);
v_res_689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_689_, 0, _res.v0);
}
lean_dec(v___y_687_);
lean_dec_ref(v___y_686_);
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
return v_res_689_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4(void){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v___x_696_ = lean_box(0);
v___x_697_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__3));
v___x_698_ = l_Lean_mkConst(v___x_697_, v___x_696_);
return v___x_698_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1(lean_object* v_val_699_, lean_object* v___x_700_, lean_object* v___x_701_, uint8_t v___x_702_, lean_object* v_xs_703_, lean_object* v_x_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_){
_start:
{
lean_object* v_numParams_710_; lean_object* v_numIndices_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___f_723_; lean_object* v___x_724_; lean_object* v___x_725_; 
v_numParams_710_ = lean_ctor_get(v_val_699_, 1);
lean_inc_n(v_numParams_710_, 2);
v_numIndices_711_ = lean_ctor_get(v_val_699_, 2);
lean_inc(v_numIndices_711_);
lean_dec_ref(v_val_699_);
lean_inc_ref(v_xs_703_);
v___x_712_ = l_Array_toSubarray___redArg(v_xs_703_, v___x_700_, v_numParams_710_);
v___x_713_ = l_Subarray_copy___redArg(v___x_712_);
v___x_714_ = lean_array_get(v___x_701_, v_xs_703_, v_numParams_710_);
v___x_715_ = lean_unsigned_to_nat(1u);
v___x_716_ = lean_nat_add(v_numParams_710_, v___x_715_);
lean_dec(v_numParams_710_);
v___x_717_ = lean_nat_add(v___x_716_, v_numIndices_711_);
lean_dec(v_numIndices_711_);
lean_dec(v___x_716_);
v___x_718_ = lean_nat_add(v___x_717_, v___x_715_);
lean_dec(v___x_717_);
v___x_719_ = lean_array_get_size(v_xs_703_);
v___x_720_ = l_Array_toSubarray___redArg(v_xs_703_, v___x_718_, v___x_719_);
v___x_721_ = l_Subarray_copy___redArg(v___x_720_);
v___x_722_ = lean_box(v___x_702_);
v___f_723_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0___boxed), 10, 4);
lean_closure_set(v___f_723_, 0, v___x_721_);
lean_closure_set(v___f_723_, 1, v___x_714_);
lean_closure_set(v___f_723_, 2, v___x_713_);
lean_closure_set(v___f_723_, 3, v___x_722_);
v___x_724_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__1));
v___x_725_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_724_, v___x_725_, v___f_723_, v___y_705_, v___y_706_, v___y_707_, v___y_708_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___boxed(lean_object* v_val_728_, lean_object* v___x_729_, lean_object* v___x_730_, lean_object* v___x_731_, lean_object* v_xs_732_, lean_object* v_x_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
uint8_t v___x_6470__boxed_739_; lean_object* v_res_740_; 
v___x_6470__boxed_739_ = lean_unbox(v___x_731_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1(v_val_728_, v___x_729_, v___x_730_, v___x_6470__boxed_739_, v_xs_732_, v_x_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
v_res_740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_740_, 0, _res.v0);
}
lean_dec(v___y_737_);
lean_dec_ref(v___y_736_);
lean_dec(v___y_735_);
lean_dec_ref(v___y_734_);
lean_dec_ref(v_x_733_);
lean_dec_ref(v___x_730_);
return v_res_740_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_741_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0);
v___x_742_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_742_, 0, v___x_741_);
return v___x_742_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg(){
_start:
{
lean_object* v___x_744_; 
v___x_744_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___closed__0);
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___boxed(lean_object* v___dummy_745_){
_start:
{
lean_object* v_res_746_; 
v_res_746_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg();
return v_res_746_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0);
v___x_748_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_748_, 0, v___x_747_);
return v___x_748_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1(void){
_start:
{
lean_object* v___x_749_; lean_object* v___x_750_; 
v___x_749_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0);
v___x_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_750_, 0, v___x_749_);
lean_ctor_set(v___x_750_, 1, v___x_749_);
return v___x_750_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_751_; 
v___x_751_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg();
return v___x_751_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__3(void){
_start:
{
lean_object* v___x_752_; lean_object* v___x_753_; 
v___x_752_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0);
v___x_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_753_, 0, v___x_752_);
lean_ctor_set(v___x_753_, 1, v___x_752_);
return v___x_753_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__4(void){
_start:
{
lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; 
v___x_754_ = lean_unsigned_to_nat(0u);
v___x_755_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0);
v___x_756_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_756_, 0, v___x_755_);
lean_ctor_set(v___x_756_, 1, v___x_755_);
lean_ctor_set(v___x_756_, 2, v___x_754_);
return v___x_756_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5(void){
_start:
{
lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_757_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0);
v___x_758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_758_, 0, v___x_757_);
lean_ctor_set(v___x_758_, 1, v___x_757_);
return v___x_758_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6(void){
_start:
{
lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
v___x_759_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0);
v___x_760_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5);
v___x_761_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__4, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__4_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__4);
v___x_762_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__3);
v___x_763_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0);
v___x_764_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2);
v___x_765_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_765_, 0, v___x_764_);
lean_ctor_set(v___x_765_, 1, v___x_763_);
lean_ctor_set(v___x_765_, 2, v___x_762_);
lean_ctor_set(v___x_765_, 3, v___x_763_);
lean_ctor_set(v___x_765_, 4, v___x_763_);
lean_ctor_set(v___x_765_, 5, v___x_763_);
lean_ctor_set(v___x_765_, 6, v___x_761_);
lean_ctor_set(v___x_765_, 7, v___x_760_);
lean_ctor_set(v___x_765_, 8, v___x_759_);
return v___x_765_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg(lean_object* v_declName_766_, uint8_t v_s_767_, lean_object* v___y_768_, lean_object* v___y_769_){
_start:
{
lean_object* v___x_771_; lean_object* v_env_772_; lean_object* v_nextMacroScope_773_; lean_object* v_ngen_774_; lean_object* v_auxDeclNGen_775_; lean_object* v_traceState_776_; lean_object* v_recordedDeps_777_; lean_object* v_messages_778_; lean_object* v_infoState_779_; lean_object* v_snapshotTasks_780_; lean_object* v___x_782_; uint8_t v_isShared_783_; uint8_t v_isSharedCheck_809_; 
v___x_771_ = lean_st_ref_take(v___y_769_);
v_env_772_ = lean_ctor_get(v___x_771_, 0);
v_nextMacroScope_773_ = lean_ctor_get(v___x_771_, 1);
v_ngen_774_ = lean_ctor_get(v___x_771_, 2);
v_auxDeclNGen_775_ = lean_ctor_get(v___x_771_, 3);
v_traceState_776_ = lean_ctor_get(v___x_771_, 4);
v_recordedDeps_777_ = lean_ctor_get(v___x_771_, 6);
v_messages_778_ = lean_ctor_get(v___x_771_, 7);
v_infoState_779_ = lean_ctor_get(v___x_771_, 8);
v_snapshotTasks_780_ = lean_ctor_get(v___x_771_, 9);
v_isSharedCheck_809_ = !lean_is_exclusive(v___x_771_);
if (v_isSharedCheck_809_ == 0)
{
lean_object* v_unused_810_; 
v_unused_810_ = lean_ctor_get(v___x_771_, 5);
lean_dec(v_unused_810_);
v___x_782_ = v___x_771_;
v_isShared_783_ = v_isSharedCheck_809_;
goto v_resetjp_781_;
}
else
{
lean_inc(v_snapshotTasks_780_);
lean_inc(v_infoState_779_);
lean_inc(v_messages_778_);
lean_inc(v_recordedDeps_777_);
lean_inc(v_traceState_776_);
lean_inc(v_auxDeclNGen_775_);
lean_inc(v_ngen_774_);
lean_inc(v_nextMacroScope_773_);
lean_inc(v_env_772_);
lean_dec(v___x_771_);
v___x_782_ = lean_box(0);
v_isShared_783_ = v_isSharedCheck_809_;
goto v_resetjp_781_;
}
v_resetjp_781_:
{
uint8_t v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_789_; 
v___x_784_ = 0;
v___x_785_ = lean_box(0);
v___x_786_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_772_, v_declName_766_, v_s_767_, v___x_784_, v___x_785_);
v___x_787_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
if (v_isShared_783_ == 0)
{
lean_ctor_set(v___x_782_, 5, v___x_787_);
lean_ctor_set(v___x_782_, 0, v___x_786_);
v___x_789_ = v___x_782_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_808_; 
v_reuseFailAlloc_808_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_808_, 0, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_808_, 1, v_nextMacroScope_773_);
lean_ctor_set(v_reuseFailAlloc_808_, 2, v_ngen_774_);
lean_ctor_set(v_reuseFailAlloc_808_, 3, v_auxDeclNGen_775_);
lean_ctor_set(v_reuseFailAlloc_808_, 4, v_traceState_776_);
lean_ctor_set(v_reuseFailAlloc_808_, 5, v___x_787_);
lean_ctor_set(v_reuseFailAlloc_808_, 6, v_recordedDeps_777_);
lean_ctor_set(v_reuseFailAlloc_808_, 7, v_messages_778_);
lean_ctor_set(v_reuseFailAlloc_808_, 8, v_infoState_779_);
lean_ctor_set(v_reuseFailAlloc_808_, 9, v_snapshotTasks_780_);
v___x_789_ = v_reuseFailAlloc_808_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v_mctx_792_; lean_object* v_zetaDeltaFVarIds_793_; lean_object* v_postponed_794_; lean_object* v_diag_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_806_; 
v___x_790_ = lean_st_ref_put(v___y_769_, v___x_789_);
v___x_791_ = lean_st_ref_take(v___y_768_);
v_mctx_792_ = lean_ctor_get(v___x_791_, 0);
v_zetaDeltaFVarIds_793_ = lean_ctor_get(v___x_791_, 2);
v_postponed_794_ = lean_ctor_get(v___x_791_, 3);
v_diag_795_ = lean_ctor_get(v___x_791_, 4);
v_isSharedCheck_806_ = !lean_is_exclusive(v___x_791_);
if (v_isSharedCheck_806_ == 0)
{
lean_object* v_unused_807_; 
v_unused_807_ = lean_ctor_get(v___x_791_, 1);
lean_dec(v_unused_807_);
v___x_797_ = v___x_791_;
v_isShared_798_ = v_isSharedCheck_806_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_diag_795_);
lean_inc(v_postponed_794_);
lean_inc(v_zetaDeltaFVarIds_793_);
lean_inc(v_mctx_792_);
lean_dec(v___x_791_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_806_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_802_; 
v___x_799_ = lean_box(0);
v___x_800_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_798_ == 0)
{
lean_ctor_set(v___x_797_, 1, v___x_800_);
v___x_802_ = v___x_797_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_mctx_792_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v___x_800_);
lean_ctor_set(v_reuseFailAlloc_805_, 2, v_zetaDeltaFVarIds_793_);
lean_ctor_set(v_reuseFailAlloc_805_, 3, v_postponed_794_);
lean_ctor_set(v_reuseFailAlloc_805_, 4, v_diag_795_);
v___x_802_ = v_reuseFailAlloc_805_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
lean_object* v___x_803_; uint8_t v_tag_804_; 
v___x_803_ = lean_st_ref_put(v___y_768_, v___x_802_);
v_tag_804_ = 0;
struct lean_results_1 _res = {v___x_799_, v_tag_804_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___boxed(lean_object* v_declName_811_, lean_object* v_s_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_){
_start:
{
uint8_t v_s_boxed_816_; lean_object* v_res_817_; 
v_s_boxed_816_ = lean_unbox(v_s_812_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg(v_declName_811_, v_s_boxed_816_, v___y_813_, v___y_814_);
v_res_817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_817_, 0, _res.v0);
}
lean_dec(v___y_814_);
lean_dec(v___y_813_);
return v_res_817_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(lean_object* v_declName_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_){
_start:
{
uint8_t v___x_824_; 
v___x_824_ = 0;
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg(v_declName_818_, v___x_824_, v___y_820_, v___y_822_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8___boxed(lean_object* v_declName_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
lean_object* v_res_833_; 
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(v_declName_827_, v___y_828_, v___y_829_, v___y_830_, v___y_831_);
v_res_833_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_833_, 0, _res.v0);
}
lean_dec(v___y_831_);
lean_dec_ref(v___y_830_);
lean_dec(v___y_829_);
lean_dec_ref(v___y_828_);
return v_res_833_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0(void){
_start:
{
lean_object* v___x_834_; lean_object* v___x_835_; 
v___x_834_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0);
v___x_835_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_835_, 0, v___x_834_);
return v___x_835_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1(void){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_836_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0);
v___x_837_ = lean_unsigned_to_nat(0u);
v___x_838_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_838_, 0, v___x_837_);
lean_ctor_set(v___x_838_, 1, v___x_837_);
lean_ctor_set(v___x_838_, 2, v___x_837_);
lean_ctor_set(v___x_838_, 3, v___x_837_);
lean_ctor_set(v___x_838_, 4, v___x_836_);
lean_ctor_set(v___x_838_, 5, v___x_836_);
lean_ctor_set(v___x_838_, 6, v___x_836_);
lean_ctor_set(v___x_838_, 7, v___x_836_);
lean_ctor_set(v___x_838_, 8, v___x_836_);
lean_ctor_set(v___x_838_, 9, v___x_836_);
lean_ctor_set(v___x_838_, 10, v___x_836_);
return v___x_838_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2(void){
_start:
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_839_ = lean_unsigned_to_nat(32u);
v___x_840_ = lean_mk_empty_array_with_capacity(v___x_839_);
v___x_841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
return v___x_841_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__3(void){
_start:
{
size_t v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_842_ = ((size_t)5ULL);
v___x_843_ = lean_unsigned_to_nat(0u);
v___x_844_ = lean_unsigned_to_nat(32u);
v___x_845_ = lean_mk_empty_array_with_capacity(v___x_844_);
v___x_846_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2);
v___x_847_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_847_, 0, v___x_846_);
lean_ctor_set(v___x_847_, 1, v___x_845_);
lean_ctor_set(v___x_847_, 2, v___x_843_);
lean_ctor_set(v___x_847_, 3, v___x_843_);
lean_ctor_set_usize(v___x_847_, 4, v___x_842_);
return v___x_847_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4(void){
_start:
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
v___x_848_ = lean_box(1);
v___x_849_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__3);
v___x_850_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0);
v___x_851_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_851_, 0, v___x_850_);
lean_ctor_set(v___x_851_, 1, v___x_849_);
lean_ctor_set(v___x_851_, 2, v___x_848_);
return v___x_851_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6(void){
_start:
{
lean_object* v___x_853_; lean_object* v___x_854_; 
v___x_853_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__5));
v___x_854_ = l_Lean_stringToMessageData(v___x_853_);
return v___x_854_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__8(void){
_start:
{
lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_856_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__7));
v___x_857_ = l_Lean_stringToMessageData(v___x_856_);
return v___x_857_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__10(void){
_start:
{
lean_object* v___x_859_; lean_object* v___x_860_; 
v___x_859_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__9));
v___x_860_ = l_Lean_stringToMessageData(v___x_859_);
return v___x_860_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__12(void){
_start:
{
lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_862_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__11));
v___x_863_ = l_Lean_stringToMessageData(v___x_862_);
return v___x_863_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__14(void){
_start:
{
lean_object* v___x_865_; lean_object* v___x_866_; 
v___x_865_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__13));
v___x_866_ = l_Lean_stringToMessageData(v___x_865_);
return v___x_866_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__16(void){
_start:
{
lean_object* v___x_868_; lean_object* v___x_869_; 
v___x_868_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__15));
v___x_869_ = l_Lean_stringToMessageData(v___x_868_);
return v___x_869_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__18(void){
_start:
{
lean_object* v___x_871_; lean_object* v___x_872_; 
v___x_871_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__17));
v___x_872_ = l_Lean_stringToMessageData(v___x_871_);
return v___x_872_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__20(void){
_start:
{
lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_874_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__19));
v___x_875_ = l_Lean_stringToMessageData(v___x_874_);
return v___x_875_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__22(void){
_start:
{
lean_object* v___x_877_; lean_object* v___x_878_; 
v___x_877_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__21));
v___x_878_ = l_Lean_stringToMessageData(v___x_877_);
return v___x_878_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__24(void){
_start:
{
lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_880_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__23));
v___x_881_ = l_Lean_stringToMessageData(v___x_880_);
return v___x_881_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__26(void){
_start:
{
lean_object* v___x_883_; lean_object* v___x_884_; 
v___x_883_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__25));
v___x_884_ = l_Lean_stringToMessageData(v___x_883_);
return v___x_884_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg(lean_object* v_msg_885_, lean_object* v_declHint_886_, lean_object* v___y_887_){
_start:
{
lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v_env_891_; uint8_t v___x_892_; 
v___x_889_ = lean_box(0);
v___x_890_ = lean_st_ref_get(v___y_887_);
v_env_891_ = lean_ctor_get(v___x_890_, 0);
lean_inc_ref(v_env_891_);
lean_dec(v___x_890_);
v___x_892_ = l_Lean_Name_isAnonymous(v_declHint_886_);
if (v___x_892_ == 0)
{
uint8_t v_isExporting_893_; 
v_isExporting_893_ = lean_ctor_get_uint8(v_env_891_, sizeof(void*)*13);
if (v_isExporting_893_ == 0)
{
uint8_t v_tag_894_; 
lean_dec_ref(v_env_891_);
lean_dec(v_declHint_886_);
v_tag_894_ = 0;
struct lean_results_1 _res = {v_msg_885_, v_tag_894_};
return _res;
}
else
{
lean_object* v___x_895_; uint8_t v___x_896_; 
lean_inc_ref(v_env_891_);
v___x_895_ = l_Lean_Environment_setExporting(v_env_891_, v___x_892_);
v___x_896_ = l_Lean_Environment_contains(v___x_895_, v_declHint_886_, v_isExporting_893_);
if (v___x_896_ == 0)
{
uint8_t v_tag_897_; 
lean_dec_ref(v___x_895_);
lean_dec_ref(v_env_891_);
lean_dec(v_declHint_886_);
v_tag_897_ = 0;
struct lean_results_1 _res = {v_msg_885_, v_tag_897_};
return _res;
}
else
{
lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v_c_903_; lean_object* v___x_904_; 
v___x_898_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1);
v___x_899_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4);
v___x_900_ = l_Lean_Options_empty;
lean_inc_ref(v___x_895_);
v___x_901_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_901_, 0, v___x_895_);
lean_ctor_set(v___x_901_, 1, v___x_898_);
lean_ctor_set(v___x_901_, 2, v___x_899_);
lean_ctor_set(v___x_901_, 3, v___x_900_);
lean_inc(v_declHint_886_);
v___x_902_ = l_Lean_MessageData_ofConstName(v_declHint_886_, v___x_892_);
v_c_903_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_903_, 0, v___x_901_);
lean_ctor_set(v_c_903_, 1, v___x_902_);
v___x_904_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_895_, v_declHint_886_);
lean_dec_ref(v___x_895_);
if (!lean_is_scalar(v___x_904_))
{
lean_object* v_val_912_; lean_object* v___x_913_; lean_object* v_modules_914_; lean_object* v_moduleNames_915_; lean_object* v_mod_916_; uint8_t v___x_929_; 
v_val_912_ = lean_ctor_get(v___x_904_, 0);
lean_inc(v_val_912_);
lean_dec_ref_known(v___x_904_, 1);
v___x_913_ = l_Lean_Environment_header(v_env_891_);
lean_dec_ref(v_env_891_);
v_modules_914_ = lean_ctor_get(v___x_913_, 3);
lean_inc_ref(v_modules_914_);
v_moduleNames_915_ = lean_ctor_get(v___x_913_, 4);
lean_inc_ref(v_moduleNames_915_);
lean_dec_ref(v___x_913_);
v_mod_916_ = lean_array_get(v___x_889_, v_moduleNames_915_, v_val_912_);
lean_dec_ref(v_moduleNames_915_);
v___x_929_ = l_Lean_isPrivateName(v_declHint_886_);
lean_dec(v_declHint_886_);
if (v___x_929_ == 0)
{
lean_object* v___x_930_; uint8_t v___x_931_; 
v___x_930_ = lean_array_get_size(v_modules_914_);
v___x_931_ = lean_nat_dec_lt(v_val_912_, v___x_930_);
if (v___x_931_ == 0)
{
lean_dec_ref(v_modules_914_);
lean_dec(v_val_912_);
goto v___jp_917_;
}
else
{
lean_object* v___x_932_; lean_object* v_toImport_933_; uint8_t v_isExported_934_; 
v___x_932_ = lean_array_fget(v_modules_914_, v_val_912_);
lean_dec(v_val_912_);
lean_dec_ref(v_modules_914_);
v_toImport_933_ = lean_ctor_get(v___x_932_, 0);
lean_inc_ref(v_toImport_933_);
lean_dec(v___x_932_);
v_isExported_934_ = lean_ctor_get_uint8(v_toImport_933_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_933_);
if (v_isExported_934_ == 0)
{
goto v___jp_917_;
}
else
{
lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; uint8_t v_tag_948_; 
v___x_935_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__16);
v___x_936_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_936_, 0, v___x_935_);
lean_ctor_set(v___x_936_, 1, v_c_903_);
v___x_937_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__18);
v___x_938_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_936_);
lean_ctor_set(v___x_938_, 1, v___x_937_);
v___x_939_ = l_Lean_MessageData_ofName(v_mod_916_);
lean_inc_ref(v___x_939_);
v___x_940_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_940_, 0, v___x_938_);
lean_ctor_set(v___x_940_, 1, v___x_939_);
v___x_941_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__20);
v___x_942_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_942_, 0, v___x_940_);
lean_ctor_set(v___x_942_, 1, v___x_941_);
v___x_943_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_943_, 0, v___x_942_);
lean_ctor_set(v___x_943_, 1, v___x_939_);
v___x_944_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__22);
v___x_945_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_945_, 0, v___x_943_);
lean_ctor_set(v___x_945_, 1, v___x_944_);
v___x_946_ = l_Lean_MessageData_note(v___x_945_);
v___x_947_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_947_, 0, v_msg_885_);
lean_ctor_set(v___x_947_, 1, v___x_946_);
v_tag_948_ = 0;
struct lean_results_1 _res = {v___x_947_, v_tag_948_};
return _res;
}
}
}
else
{
lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; uint8_t v_tag_959_; 
lean_dec_ref(v_modules_914_);
lean_dec(v_val_912_);
v___x_949_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6);
v___x_950_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_950_, 0, v___x_949_);
lean_ctor_set(v___x_950_, 1, v_c_903_);
v___x_951_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__24);
v___x_952_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_952_, 0, v___x_950_);
lean_ctor_set(v___x_952_, 1, v___x_951_);
v___x_953_ = l_Lean_MessageData_ofName(v_mod_916_);
v___x_954_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_954_, 0, v___x_952_);
lean_ctor_set(v___x_954_, 1, v___x_953_);
v___x_955_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__26);
v___x_956_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_956_, 0, v___x_954_);
lean_ctor_set(v___x_956_, 1, v___x_955_);
v___x_957_ = l_Lean_MessageData_note(v___x_956_);
v___x_958_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_958_, 0, v_msg_885_);
lean_ctor_set(v___x_958_, 1, v___x_957_);
v_tag_959_ = 0;
struct lean_results_1 _res = {v___x_958_, v_tag_959_};
return _res;
}
v___jp_917_:
{
lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; uint8_t v_tag_928_; 
v___x_918_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__10);
v___x_919_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_919_, 0, v___x_918_);
lean_ctor_set(v___x_919_, 1, v_c_903_);
v___x_920_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__12);
v___x_921_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_919_);
lean_ctor_set(v___x_921_, 1, v___x_920_);
v___x_922_ = l_Lean_MessageData_ofName(v_mod_916_);
v___x_923_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_921_);
lean_ctor_set(v___x_923_, 1, v___x_922_);
v___x_924_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__14);
v___x_925_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_925_, 0, v___x_923_);
lean_ctor_set(v___x_925_, 1, v___x_924_);
v___x_926_ = l_Lean_MessageData_note(v___x_925_);
v___x_927_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_927_, 0, v_msg_885_);
lean_ctor_set(v___x_927_, 1, v___x_926_);
v_tag_928_ = 0;
struct lean_results_1 _res = {v___x_927_, v_tag_928_};
return _res;
}
}
else
{
lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; uint8_t v_tag_911_; 
lean_dec_ref(v_env_891_);
lean_dec(v_declHint_886_);
v___x_905_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6);
v___x_906_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_906_, 0, v___x_905_);
lean_ctor_set(v___x_906_, 1, v_c_903_);
v___x_907_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__8);
v___x_908_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_906_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
v___x_909_ = l_Lean_MessageData_note(v___x_908_);
v___x_910_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_910_, 0, v_msg_885_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
v_tag_911_ = 0;
struct lean_results_1 _res = {v___x_910_, v_tag_911_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_960_; 
lean_dec_ref(v_env_891_);
lean_dec(v_declHint_886_);
v_tag_960_ = 0;
struct lean_results_1 _res = {v_msg_885_, v_tag_960_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___boxed(lean_object* v_msg_961_, lean_object* v_declHint_962_, lean_object* v___y_963_, lean_object* v___y_964_){
_start:
{
lean_object* v_res_965_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg(v_msg_961_, v_declHint_962_, v___y_963_);
v_res_965_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_965_, 0, _res.v0);
}
lean_dec(v___y_963_);
return v_res_965_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15(lean_object* v_msg_966_, lean_object* v_declHint_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_, lean_object* v___y_971_){
_start:
{
lean_object* v___y_973_; uint8_t v___y_974_; lean_object* v___x_975_; lean_object* v___x_976_; uint8_t v_tag_977_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg(v_msg_966_, v_declHint_967_, v___y_971_);
v___y_973_ = _res.v0;
v___y_974_ = _res.v1;
}
v___x_975_ = l_Lean_unknownIdentifierMessageTag;
v___x_976_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_976_, 0, v___x_975_);
lean_ctor_set(v___x_976_, 1, v___y_973_);
v_tag_977_ = 0;
struct lean_results_1 _res = {v___x_976_, v_tag_977_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15___boxed(lean_object* v_msg_978_, lean_object* v_declHint_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
lean_object* v_res_985_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15(v_msg_978_, v_declHint_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_);
v_res_985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_985_, 0, _res.v0);
}
lean_dec(v___y_983_);
lean_dec_ref(v___y_982_);
lean_dec(v___y_981_);
lean_dec_ref(v___y_980_);
return v_res_985_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg(lean_object* v_ref_986_, lean_object* v_msg_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_){
_start:
{
lean_object* v_toCold_993_; lean_object* v_currRecDepth_994_; lean_object* v_ref_995_; uint16_t v_optionFlags_996_; uint8_t v_suppressElabErrors_997_; uint8_t v_checkDeprecated_998_; uint8_t v_isRecordingDeps_999_; lean_object* v_ref_1000_; lean_object* v___x_1001_; lean_object* v___y_1002_; uint8_t v___y_1003_; 
v_toCold_993_ = lean_ctor_get(v___y_990_, 0);
v_currRecDepth_994_ = lean_ctor_get(v___y_990_, 1);
v_ref_995_ = lean_ctor_get(v___y_990_, 2);
v_optionFlags_996_ = lean_ctor_get_uint16(v___y_990_, sizeof(void*)*3);
v_suppressElabErrors_997_ = lean_ctor_get_uint8(v___y_990_, sizeof(void*)*3 + 2);
v_checkDeprecated_998_ = lean_ctor_get_uint8(v___y_990_, sizeof(void*)*3 + 3);
v_isRecordingDeps_999_ = lean_ctor_get_uint8(v___y_990_, sizeof(void*)*3 + 4);
v_ref_1000_ = l_Lean_replaceRef(v_ref_986_, v_ref_995_);
lean_inc(v_currRecDepth_994_);
lean_inc_ref(v_toCold_993_);
v___x_1001_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1001_, 0, v_toCold_993_);
lean_ctor_set(v___x_1001_, 1, v_currRecDepth_994_);
lean_ctor_set(v___x_1001_, 2, v_ref_1000_);
lean_ctor_set_uint16(v___x_1001_, sizeof(void*)*3, v_optionFlags_996_);
lean_ctor_set_uint8(v___x_1001_, sizeof(void*)*3 + 2, v_suppressElabErrors_997_);
lean_ctor_set_uint8(v___x_1001_, sizeof(void*)*3 + 3, v_checkDeprecated_998_);
lean_ctor_set_uint8(v___x_1001_, sizeof(void*)*3 + 4, v_isRecordingDeps_999_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v_msg_987_, v___y_988_, v___y_989_, v___x_1001_, v___y_991_);
v___y_1002_ = _res.v0;
v___y_1003_ = _res.v1;
}
lean_dec_ref_known(v___x_1001_, 3);
struct lean_results_1 _res = {v___y_1002_, v___y_1003_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg___boxed(lean_object* v_ref_1004_, lean_object* v_msg_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v_res_1011_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg(v_ref_1004_, v_msg_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_);
v_res_1011_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1011_, 0, _res.v0);
}
lean_dec(v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec(v___y_1007_);
lean_dec_ref(v___y_1006_);
lean_dec(v_ref_1004_);
return v_res_1011_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg(lean_object* v_ref_1012_, lean_object* v_msg_1013_, lean_object* v_declHint_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
lean_object* v___y_1020_; uint8_t v___y_1021_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15(v_msg_1013_, v_declHint_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
v___y_1020_ = _res.v0;
v___y_1021_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg(v_ref_1012_, v___y_1020_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg___boxed(lean_object* v_ref_1024_, lean_object* v_msg_1025_, lean_object* v_declHint_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
lean_object* v_res_1032_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg(v_ref_1024_, v_msg_1025_, v_declHint_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
v_res_1032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1032_, 0, _res.v0);
}
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
lean_dec(v___y_1028_);
lean_dec_ref(v___y_1027_);
lean_dec(v_ref_1024_);
return v_res_1032_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; 
v___x_1034_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__0));
v___x_1035_ = l_Lean_stringToMessageData(v___x_1034_);
return v___x_1035_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_1037_; lean_object* v___x_1038_; 
v___x_1037_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__2));
v___x_1038_ = l_Lean_stringToMessageData(v___x_1037_);
return v___x_1038_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg(lean_object* v_ref_1039_, lean_object* v_constName_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_){
_start:
{
lean_object* v___x_1046_; uint8_t v___x_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; 
v___x_1046_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1);
v___x_1047_ = 0;
lean_inc(v_constName_1040_);
v___x_1048_ = l_Lean_MessageData_ofConstName(v_constName_1040_, v___x_1047_);
v___x_1049_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1049_, 0, v___x_1046_);
lean_ctor_set(v___x_1049_, 1, v___x_1048_);
v___x_1050_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3);
v___x_1051_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1051_, 0, v___x_1049_);
lean_ctor_set(v___x_1051_, 1, v___x_1050_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg(v_ref_1039_, v___x_1051_, v_constName_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___boxed(lean_object* v_ref_1054_, lean_object* v_constName_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v_res_1061_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg(v_ref_1054_, v_constName_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_);
v_res_1061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1061_, 0, _res.v0);
}
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v_ref_1054_);
return v_res_1061_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(lean_object* v_constName_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_){
_start:
{
lean_object* v_ref_1068_; 
v_ref_1068_ = lean_ctor_get(v___y_1065_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg(v_ref_1068_, v_constName_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v_res_1077_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(v_constName_1071_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_);
v_res_1077_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1077_, 0, _res.v0);
}
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
lean_dec(v___y_1073_);
lean_dec_ref(v___y_1072_);
return v_res_1077_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(lean_object* v_constName_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_){
_start:
{
lean_object* v___x_1084_; lean_object* v_env_1085_; uint8_t v___x_1086_; lean_object* v___x_1087_; 
v___x_1084_ = lean_st_ref_get(v___y_1082_);
v_env_1085_ = lean_ctor_get(v___x_1084_, 0);
lean_inc_ref(v_env_1085_);
lean_dec(v___x_1084_);
v___x_1086_ = 0;
v___x_1087_ = l_Lean_Environment_find_x3f(v_env_1085_, v_constName_1078_, v___x_1086_);
lean_dec_ref(v_env_1085_);
if (!lean_is_scalar(v___x_1087_))
{
lean_object* v_val_1090_; uint8_t v_tag_1091_; 
lean_dec(v_constName_1078_);
v_val_1090_ = lean_ctor_get(v___x_1087_, 0);
lean_inc(v_val_1090_);
lean_dec_ref_known(v___x_1087_, 1);
v_tag_1091_ = 0;
struct lean_results_1 _res = {v_val_1090_, v_tag_1091_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(v_constName_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0___boxed(lean_object* v_constName_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
lean_object* v_res_1098_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_constName_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_);
v_res_1098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1098_, 0, _res.v0);
}
lean_dec(v___y_1096_);
lean_dec_ref(v___y_1095_);
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
return v_res_1098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(lean_object* v_constName_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
lean_object* v___x_1105_; lean_object* v_env_1106_; uint8_t v___x_1107_; lean_object* v___x_1108_; 
v___x_1105_ = lean_st_ref_get(v___y_1103_);
v_env_1106_ = lean_ctor_get(v___x_1105_, 0);
lean_inc_ref(v_env_1106_);
lean_dec(v___x_1105_);
v___x_1107_ = 0;
v___x_1108_ = l_Lean_Environment_findConstVal_x3f(v_env_1106_, v_constName_1099_, v___x_1107_);
lean_dec_ref(v_env_1106_);
if (!lean_is_scalar(v___x_1108_))
{
lean_object* v_val_1111_; uint8_t v_tag_1112_; 
lean_dec(v_constName_1099_);
v_val_1111_ = lean_ctor_get(v___x_1108_, 0);
lean_inc(v_val_1111_);
lean_dec_ref_known(v___x_1108_, 1);
v_tag_1112_ = 0;
struct lean_results_1 _res = {v_val_1111_, v_tag_1112_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(v_constName_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3___boxed(lean_object* v_constName_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v_res_1119_; 
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(v_constName_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_);
v_res_1119_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1119_, 0, _res.v0);
}
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
return v_res_1119_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2(void){
_start:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1122_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_1123_ = lean_unsigned_to_nat(60u);
v___x_1124_ = lean_unsigned_to_nat(82u);
v___x_1125_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__0));
v___x_1126_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_1127_ = l_mkPanicMessageWithDecl(v___x_1126_, v___x_1125_, v___x_1124_, v___x_1123_, v___x_1122_);
return v___x_1127_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType(lean_object* v_indName_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_){
_start:
{
lean_object* v___x_1134_; lean_object* v___y_1135_; uint8_t v___y_1136_; 
v___x_1134_ = l_Lean_instInhabitedExpr;
lean_inc(v_indName_1128_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_indName_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_);
v___y_1135_ = _res.v0;
v___y_1136_ = _res.v1;
}
if (v___y_1136_ == 0)
{
if (lean_obj_tag(v___y_1135_) == 5)
{
lean_object* v_val_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; uint8_t v___x_1140_; 
v_val_1137_ = lean_ctor_get(v___y_1135_, 0);
lean_inc_ref(v_val_1137_);
lean_dec_ref_known(v___y_1135_, 1);
v___x_1138_ = l_Lean_InductiveVal_numCtors(v_val_1137_);
v___x_1139_ = lean_unsigned_to_nat(0u);
v___x_1140_ = lean_nat_dec_eq(v___x_1138_, v___x_1139_);
lean_dec(v___x_1138_);
if (v___x_1140_ == 0)
{
lean_object* v___x_1141_; lean_object* v___f_1142_; lean_object* v___x_1143_; lean_object* v___y_1144_; uint8_t v___y_1145_; 
v___x_1141_ = lean_box(v___x_1140_);
v___f_1142_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___boxed), 11, 4);
lean_closure_set(v___f_1142_, 0, v_val_1137_);
lean_closure_set(v___f_1142_, 1, v___x_1139_);
lean_closure_set(v___f_1142_, 2, v___x_1134_);
lean_closure_set(v___f_1142_, 3, v___x_1141_);
lean_inc(v_indName_1128_);
v___x_1143_ = l_Lean_mkCasesOnName(v_indName_1128_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(v___x_1143_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_);
v___y_1144_ = _res.v0;
v___y_1145_ = _res.v1;
}
if (v___y_1145_ == 0)
{
lean_object* v_levelParams_1146_; lean_object* v_type_1147_; lean_object* v___y_1148_; uint8_t v___y_1149_; 
v_levelParams_1146_ = lean_ctor_get(v___y_1144_, 1);
lean_inc(v_levelParams_1146_);
v_type_1147_ = lean_ctor_get(v___y_1144_, 2);
lean_inc_ref(v_type_1147_);
lean_dec(v___y_1144_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_type_1147_, v___f_1142_, v___x_1140_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_);
v___y_1148_ = _res.v0;
v___y_1149_ = _res.v1;
}
if (v___y_1149_ == 0)
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName(v_indName_1128_);
lean_inc(v___y_1148_);
v___x_1151_ = lean_infer_type(v___y_1148_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_);
if (lean_ptr_tag(v___x_1151_) == 0)
{
lean_object* v_a_1152_; lean_object* v___x_1154_; uint8_t v_isShared_1155_; uint8_t v_isSharedCheck_1237_; 
v_a_1152_ = lean_ctor_get(v___x_1151_, 0);
v_isSharedCheck_1237_ = !lean_is_exclusive(v___x_1151_);
if (v_isSharedCheck_1237_ == 0)
{
v___x_1154_ = v___x_1151_;
v_isShared_1155_ = v_isSharedCheck_1237_;
goto v_resetjp_1153_;
}
else
{
lean_inc(v_a_1152_);
lean_dec(v___x_1151_);
v___x_1154_ = lean_box(0);
v_isShared_1155_ = v_isSharedCheck_1237_;
goto v_resetjp_1153_;
}
v_resetjp_1153_:
{
lean_object* v___x_1156_; lean_object* v___y_1157_; uint8_t v___y_1158_; lean_object* v___x_1160_; 
v___x_1156_ = lean_box(1);
lean_inc(v___x_1150_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(v___x_1150_, v_levelParams_1146_, v_a_1152_, v___y_1148_, v___x_1156_, v_a_1132_);
v___y_1157_ = _res.v0;
v___y_1158_ = _res.v1;
}
if (v_isShared_1155_ == 0)
{
lean_ctor_set_tag(v___x_1154_, 1);
lean_ctor_set(v___x_1154_, 0, v___y_1157_);
v___x_1160_ = v___x_1154_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v___y_1157_);
v___x_1160_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
uint8_t v___x_1161_; lean_object* v___y_1162_; uint8_t v___y_1163_; 
v___x_1161_ = 1;
{
struct lean_results_1 _res = l_Lean_addAndCompile(v___x_1160_, v___x_1161_, v___x_1140_, v_a_1131_, v_a_1132_);
v___y_1162_ = _res.v0;
v___y_1163_ = _res.v1;
}
if (v___y_1163_ == 0)
{
lean_object* v___x_1164_; lean_object* v_env_1165_; lean_object* v_nextMacroScope_1166_; lean_object* v_ngen_1167_; lean_object* v_auxDeclNGen_1168_; lean_object* v_traceState_1169_; lean_object* v_recordedDeps_1170_; lean_object* v_messages_1171_; lean_object* v_infoState_1172_; lean_object* v_snapshotTasks_1173_; lean_object* v___x_1175_; uint8_t v_isShared_1176_; uint8_t v_isSharedCheck_1234_; 
lean_dec(v___y_1162_);
v___x_1164_ = lean_st_ref_take(v_a_1132_);
v_env_1165_ = lean_ctor_get(v___x_1164_, 0);
v_nextMacroScope_1166_ = lean_ctor_get(v___x_1164_, 1);
v_ngen_1167_ = lean_ctor_get(v___x_1164_, 2);
v_auxDeclNGen_1168_ = lean_ctor_get(v___x_1164_, 3);
v_traceState_1169_ = lean_ctor_get(v___x_1164_, 4);
v_recordedDeps_1170_ = lean_ctor_get(v___x_1164_, 6);
v_messages_1171_ = lean_ctor_get(v___x_1164_, 7);
v_infoState_1172_ = lean_ctor_get(v___x_1164_, 8);
v_snapshotTasks_1173_ = lean_ctor_get(v___x_1164_, 9);
v_isSharedCheck_1234_ = !lean_is_exclusive(v___x_1164_);
if (v_isSharedCheck_1234_ == 0)
{
lean_object* v_unused_1235_; 
v_unused_1235_ = lean_ctor_get(v___x_1164_, 5);
lean_dec(v_unused_1235_);
v___x_1175_ = v___x_1164_;
v_isShared_1176_ = v_isSharedCheck_1234_;
goto v_resetjp_1174_;
}
else
{
lean_inc(v_snapshotTasks_1173_);
lean_inc(v_infoState_1172_);
lean_inc(v_messages_1171_);
lean_inc(v_recordedDeps_1170_);
lean_inc(v_traceState_1169_);
lean_inc(v_auxDeclNGen_1168_);
lean_inc(v_ngen_1167_);
lean_inc(v_nextMacroScope_1166_);
lean_inc(v_env_1165_);
lean_dec(v___x_1164_);
v___x_1175_ = lean_box(0);
v_isShared_1176_ = v_isSharedCheck_1234_;
goto v_resetjp_1174_;
}
v_resetjp_1174_:
{
lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1180_; 
lean_inc(v___x_1150_);
v___x_1177_ = l_Lean_Meta_addToCompletionBlackList(v_env_1165_, v___x_1150_);
v___x_1178_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
if (v_isShared_1176_ == 0)
{
lean_ctor_set(v___x_1175_, 5, v___x_1178_);
lean_ctor_set(v___x_1175_, 0, v___x_1177_);
v___x_1180_ = v___x_1175_;
goto v_reusejp_1179_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v___x_1177_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v_nextMacroScope_1166_);
lean_ctor_set(v_reuseFailAlloc_1233_, 2, v_ngen_1167_);
lean_ctor_set(v_reuseFailAlloc_1233_, 3, v_auxDeclNGen_1168_);
lean_ctor_set(v_reuseFailAlloc_1233_, 4, v_traceState_1169_);
lean_ctor_set(v_reuseFailAlloc_1233_, 5, v___x_1178_);
lean_ctor_set(v_reuseFailAlloc_1233_, 6, v_recordedDeps_1170_);
lean_ctor_set(v_reuseFailAlloc_1233_, 7, v_messages_1171_);
lean_ctor_set(v_reuseFailAlloc_1233_, 8, v_infoState_1172_);
lean_ctor_set(v_reuseFailAlloc_1233_, 9, v_snapshotTasks_1173_);
v___x_1180_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1179_;
}
v_reusejp_1179_:
{
lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v_mctx_1183_; lean_object* v_zetaDeltaFVarIds_1184_; lean_object* v_postponed_1185_; lean_object* v_diag_1186_; lean_object* v___x_1188_; uint8_t v_isShared_1189_; uint8_t v_isSharedCheck_1231_; 
v___x_1181_ = lean_st_ref_put(v_a_1132_, v___x_1180_);
v___x_1182_ = lean_st_ref_take(v_a_1130_);
v_mctx_1183_ = lean_ctor_get(v___x_1182_, 0);
v_zetaDeltaFVarIds_1184_ = lean_ctor_get(v___x_1182_, 2);
v_postponed_1185_ = lean_ctor_get(v___x_1182_, 3);
v_diag_1186_ = lean_ctor_get(v___x_1182_, 4);
v_isSharedCheck_1231_ = !lean_is_exclusive(v___x_1182_);
if (v_isSharedCheck_1231_ == 0)
{
lean_object* v_unused_1232_; 
v_unused_1232_ = lean_ctor_get(v___x_1182_, 1);
lean_dec(v_unused_1232_);
v___x_1188_ = v___x_1182_;
v_isShared_1189_ = v_isSharedCheck_1231_;
goto v_resetjp_1187_;
}
else
{
lean_inc(v_diag_1186_);
lean_inc(v_postponed_1185_);
lean_inc(v_zetaDeltaFVarIds_1184_);
lean_inc(v_mctx_1183_);
lean_dec(v___x_1182_);
v___x_1188_ = lean_box(0);
v_isShared_1189_ = v_isSharedCheck_1231_;
goto v_resetjp_1187_;
}
v_resetjp_1187_:
{
lean_object* v___x_1190_; lean_object* v___x_1192_; 
v___x_1190_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_1189_ == 0)
{
lean_ctor_set(v___x_1188_, 1, v___x_1190_);
v___x_1192_ = v___x_1188_;
goto v_reusejp_1191_;
}
else
{
lean_object* v_reuseFailAlloc_1230_; 
v_reuseFailAlloc_1230_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1230_, 0, v_mctx_1183_);
lean_ctor_set(v_reuseFailAlloc_1230_, 1, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1230_, 2, v_zetaDeltaFVarIds_1184_);
lean_ctor_set(v_reuseFailAlloc_1230_, 3, v_postponed_1185_);
lean_ctor_set(v_reuseFailAlloc_1230_, 4, v_diag_1186_);
v___x_1192_ = v_reuseFailAlloc_1230_;
goto v_reusejp_1191_;
}
v_reusejp_1191_:
{
lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v_env_1195_; lean_object* v_nextMacroScope_1196_; lean_object* v_ngen_1197_; lean_object* v_auxDeclNGen_1198_; lean_object* v_traceState_1199_; lean_object* v_recordedDeps_1200_; lean_object* v_messages_1201_; lean_object* v_infoState_1202_; lean_object* v_snapshotTasks_1203_; lean_object* v___x_1205_; uint8_t v_isShared_1206_; uint8_t v_isSharedCheck_1228_; 
v___x_1193_ = lean_st_ref_put(v_a_1130_, v___x_1192_);
v___x_1194_ = lean_st_ref_take(v_a_1132_);
v_env_1195_ = lean_ctor_get(v___x_1194_, 0);
v_nextMacroScope_1196_ = lean_ctor_get(v___x_1194_, 1);
v_ngen_1197_ = lean_ctor_get(v___x_1194_, 2);
v_auxDeclNGen_1198_ = lean_ctor_get(v___x_1194_, 3);
v_traceState_1199_ = lean_ctor_get(v___x_1194_, 4);
v_recordedDeps_1200_ = lean_ctor_get(v___x_1194_, 6);
v_messages_1201_ = lean_ctor_get(v___x_1194_, 7);
v_infoState_1202_ = lean_ctor_get(v___x_1194_, 8);
v_snapshotTasks_1203_ = lean_ctor_get(v___x_1194_, 9);
v_isSharedCheck_1228_ = !lean_is_exclusive(v___x_1194_);
if (v_isSharedCheck_1228_ == 0)
{
lean_object* v_unused_1229_; 
v_unused_1229_ = lean_ctor_get(v___x_1194_, 5);
lean_dec(v_unused_1229_);
v___x_1205_ = v___x_1194_;
v_isShared_1206_ = v_isSharedCheck_1228_;
goto v_resetjp_1204_;
}
else
{
lean_inc(v_snapshotTasks_1203_);
lean_inc(v_infoState_1202_);
lean_inc(v_messages_1201_);
lean_inc(v_recordedDeps_1200_);
lean_inc(v_traceState_1199_);
lean_inc(v_auxDeclNGen_1198_);
lean_inc(v_ngen_1197_);
lean_inc(v_nextMacroScope_1196_);
lean_inc(v_env_1195_);
lean_dec(v___x_1194_);
v___x_1205_ = lean_box(0);
v_isShared_1206_ = v_isSharedCheck_1228_;
goto v_resetjp_1204_;
}
v_resetjp_1204_:
{
lean_object* v___x_1207_; lean_object* v___x_1209_; 
lean_inc(v___x_1150_);
v___x_1207_ = l_Lean_addProtected(v_env_1195_, v___x_1150_);
if (v_isShared_1206_ == 0)
{
lean_ctor_set(v___x_1205_, 5, v___x_1178_);
lean_ctor_set(v___x_1205_, 0, v___x_1207_);
v___x_1209_ = v___x_1205_;
goto v_reusejp_1208_;
}
else
{
lean_object* v_reuseFailAlloc_1227_; 
v_reuseFailAlloc_1227_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1227_, 0, v___x_1207_);
lean_ctor_set(v_reuseFailAlloc_1227_, 1, v_nextMacroScope_1196_);
lean_ctor_set(v_reuseFailAlloc_1227_, 2, v_ngen_1197_);
lean_ctor_set(v_reuseFailAlloc_1227_, 3, v_auxDeclNGen_1198_);
lean_ctor_set(v_reuseFailAlloc_1227_, 4, v_traceState_1199_);
lean_ctor_set(v_reuseFailAlloc_1227_, 5, v___x_1178_);
lean_ctor_set(v_reuseFailAlloc_1227_, 6, v_recordedDeps_1200_);
lean_ctor_set(v_reuseFailAlloc_1227_, 7, v_messages_1201_);
lean_ctor_set(v_reuseFailAlloc_1227_, 8, v_infoState_1202_);
lean_ctor_set(v_reuseFailAlloc_1227_, 9, v_snapshotTasks_1203_);
v___x_1209_ = v_reuseFailAlloc_1227_;
goto v_reusejp_1208_;
}
v_reusejp_1208_:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v_mctx_1212_; lean_object* v_zetaDeltaFVarIds_1213_; lean_object* v_postponed_1214_; lean_object* v_diag_1215_; lean_object* v___x_1217_; uint8_t v_isShared_1218_; uint8_t v_isSharedCheck_1225_; 
v___x_1210_ = lean_st_ref_put(v_a_1132_, v___x_1209_);
v___x_1211_ = lean_st_ref_take(v_a_1130_);
v_mctx_1212_ = lean_ctor_get(v___x_1211_, 0);
v_zetaDeltaFVarIds_1213_ = lean_ctor_get(v___x_1211_, 2);
v_postponed_1214_ = lean_ctor_get(v___x_1211_, 3);
v_diag_1215_ = lean_ctor_get(v___x_1211_, 4);
v_isSharedCheck_1225_ = !lean_is_exclusive(v___x_1211_);
if (v_isSharedCheck_1225_ == 0)
{
lean_object* v_unused_1226_; 
v_unused_1226_ = lean_ctor_get(v___x_1211_, 1);
lean_dec(v_unused_1226_);
v___x_1217_ = v___x_1211_;
v_isShared_1218_ = v_isSharedCheck_1225_;
goto v_resetjp_1216_;
}
else
{
lean_inc(v_diag_1215_);
lean_inc(v_postponed_1214_);
lean_inc(v_zetaDeltaFVarIds_1213_);
lean_inc(v_mctx_1212_);
lean_dec(v___x_1211_);
v___x_1217_ = lean_box(0);
v_isShared_1218_ = v_isSharedCheck_1225_;
goto v_resetjp_1216_;
}
v_resetjp_1216_:
{
lean_object* v___x_1220_; 
if (v_isShared_1218_ == 0)
{
lean_ctor_set(v___x_1217_, 1, v___x_1190_);
v___x_1220_ = v___x_1217_;
goto v_reusejp_1219_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v_mctx_1212_);
lean_ctor_set(v_reuseFailAlloc_1224_, 1, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1224_, 2, v_zetaDeltaFVarIds_1213_);
lean_ctor_set(v_reuseFailAlloc_1224_, 3, v_postponed_1214_);
lean_ctor_set(v_reuseFailAlloc_1224_, 4, v_diag_1215_);
v___x_1220_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1219_;
}
v_reusejp_1219_:
{
lean_object* v___x_1221_; 
v___x_1221_ = lean_st_ref_put(v_a_1130_, v___x_1220_);
return l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(v___x_1150_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_);
}
}
}
}
}
}
}
}
}
else
{
lean_dec(v___x_1150_);
struct lean_results_1 _res = {v___y_1162_, v___y_1163_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1238_; uint8_t v_tag_1239_; 
lean_dec(v___x_1150_);
lean_dec(v___y_1148_);
lean_dec(v_levelParams_1146_);
v_a_1238_ = lean_ctor_get(v___x_1151_, 0);
lean_inc(v_a_1238_);
lean_dec_ref_known(v___x_1151_, 1);
v_tag_1239_ = 1;
struct lean_results_1 _res = {v_a_1238_, v_tag_1239_};
return _res;
}
}
else
{
uint8_t v_tag_1240_; 
lean_dec(v_levelParams_1146_);
lean_dec(v_indName_1128_);
v_tag_1240_ = 1;
struct lean_results_1 _res = {v___y_1148_, v_tag_1240_};
return _res;
}
}
else
{
uint8_t v_tag_1241_; 
lean_dec_ref(v___f_1142_);
lean_dec(v_indName_1128_);
v_tag_1241_ = 1;
struct lean_results_1 _res = {v___y_1144_, v_tag_1241_};
return _res;
}
}
else
{
lean_object* v___x_1242_; uint8_t v_tag_1243_; 
lean_dec_ref(v_val_1137_);
lean_dec(v_indName_1128_);
v___x_1242_ = lean_box(0);
v_tag_1243_ = 0;
struct lean_results_1 _res = {v___x_1242_, v_tag_1243_};
return _res;
}
}
else
{
lean_object* v___x_1244_; 
lean_dec(v___y_1135_);
lean_dec(v_indName_1128_);
v___x_1244_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2);
return l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v___x_1244_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_);
}
}
else
{
uint8_t v_tag_1247_; 
lean_dec(v_indName_1128_);
v_tag_1247_ = 1;
struct lean_results_1 _res = {v___y_1135_, v_tag_1247_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___boxed(lean_object* v_indName_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_){
_start:
{
lean_object* v_res_1254_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType(v_indName_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_);
v_res_1254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1254_, 0, _res.v0);
}
lean_dec(v_a_1252_);
lean_dec_ref(v_a_1251_);
lean_dec(v_a_1250_);
lean_dec_ref(v_a_1249_);
return v_res_1254_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3(lean_object* v_00_u03b1_1255_, lean_object* v_name_1256_, uint8_t v_bi_1257_, lean_object* v_type_1258_, lean_object* v_k_1259_, uint8_t v_kind_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg(v_name_1256_, v_bi_1257_, v_type_1258_, v_k_1259_, v_kind_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1268_, lean_object* v_name_1269_, lean_object* v_bi_1270_, lean_object* v_type_1271_, lean_object* v_k_1272_, lean_object* v_kind_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_){
_start:
{
uint8_t v_bi_boxed_1279_; uint8_t v_kind_boxed_1280_; lean_object* v_res_1281_; 
v_bi_boxed_1279_ = lean_unbox(v_bi_1270_);
v_kind_boxed_1280_ = lean_unbox(v_kind_1273_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3(v_00_u03b1_1268_, v_name_1269_, v_bi_boxed_1279_, v_type_1271_, v_k_1272_, v_kind_boxed_1280_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_);
v_res_1281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1281_, 0, _res.v0);
}
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
return v_res_1281_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2(lean_object* v_00_u03b1_1282_, lean_object* v_name_1283_, lean_object* v_type_1284_, lean_object* v_k_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v_name_1283_, v_type_1284_, v_k_1285_, v___y_1286_, v___y_1287_, v___y_1288_, v___y_1289_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___boxed(lean_object* v_00_u03b1_1293_, lean_object* v_name_1294_, lean_object* v_type_1295_, lean_object* v_k_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_){
_start:
{
lean_object* v_res_1302_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2(v_00_u03b1_1293_, v_name_1294_, v_type_1295_, v_k_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_);
v_res_1302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1302_, 0, _res.v0);
}
lean_dec(v___y_1300_);
lean_dec_ref(v___y_1299_);
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
return v_res_1302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8(lean_object* v_00_u03b2_1303_){
_start:
{
lean_object* v___x_1304_; 
v___x_1304_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2);
return v___x_1304_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6___redArg(){
_start:
{
lean_object* v___x_1306_; 
v___x_1306_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2);
return v___x_1306_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6___redArg___boxed(lean_object* v___dummy_1307_){
_start:
{
lean_object* v_res_1308_; 
v_res_1308_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6___redArg();
return v_res_1308_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6(lean_object* v_00_u03b2_1309_){
_start:
{
lean_object* v___x_1310_; 
v___x_1310_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2);
return v___x_1310_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0(lean_object* v_00_u03b1_1311_, lean_object* v_constName_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(v_constName_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1320_, lean_object* v_constName_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
lean_object* v_res_1327_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0(v_00_u03b1_1320_, v_constName_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec(v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
return v_res_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11(lean_object* v_declName_1328_, uint8_t v_s_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
return l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg(v_declName_1328_, v_s_1329_, v___y_1331_, v___y_1333_);
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___boxed(lean_object* v_declName_1337_, lean_object* v_s_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_){
_start:
{
uint8_t v_s_boxed_1344_; lean_object* v_res_1345_; 
v_s_boxed_1344_ = lean_unbox(v_s_1338_);
{
struct lean_results_1 _res = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11(v_declName_1337_, v_s_boxed_1344_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_);
v_res_1345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1345_, 0, _res.v0);
}
lean_dec(v___y_1342_);
lean_dec_ref(v___y_1341_);
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
return v_res_1345_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5(lean_object* v_00_u03b1_1346_, lean_object* v_ref_1347_, lean_object* v_constName_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg(v_ref_1347_, v_constName_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___boxed(lean_object* v_00_u03b1_1356_, lean_object* v_ref_1357_, lean_object* v_constName_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_){
_start:
{
lean_object* v_res_1364_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5(v_00_u03b1_1356_, v_ref_1357_, v_constName_1358_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_);
v_res_1364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1364_, 0, _res.v0);
}
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
lean_dec(v_ref_1357_);
return v_res_1364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13(lean_object* v_00_u03b1_1365_, lean_object* v_ref_1366_, lean_object* v_msg_1367_, lean_object* v_declHint_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg(v_ref_1366_, v_msg_1367_, v_declHint_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___boxed(lean_object* v_00_u03b1_1376_, lean_object* v_ref_1377_, lean_object* v_msg_1378_, lean_object* v_declHint_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_){
_start:
{
lean_object* v_res_1385_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13(v_00_u03b1_1376_, v_ref_1377_, v_msg_1378_, v_declHint_1379_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_);
v_res_1385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1385_, 0, _res.v0);
}
lean_dec(v___y_1383_);
lean_dec_ref(v___y_1382_);
lean_dec(v___y_1381_);
lean_dec_ref(v___y_1380_);
lean_dec(v_ref_1377_);
return v_res_1385_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16(lean_object* v_msg_1386_, lean_object* v_declHint_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg(v_msg_1386_, v_declHint_1387_, v___y_1391_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___boxed(lean_object* v_msg_1395_, lean_object* v_declHint_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
lean_object* v_res_1402_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16(v_msg_1395_, v_declHint_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
v_res_1402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1402_, 0, _res.v0);
}
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
return v_res_1402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16(lean_object* v_00_u03b1_1403_, lean_object* v_ref_1404_, lean_object* v_msg_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg(v_ref_1404_, v_msg_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___boxed(lean_object* v_00_u03b1_1413_, lean_object* v_ref_1414_, lean_object* v_msg_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v_res_1421_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16(v_00_u03b1_1413_, v_ref_1414_, v_msg_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_);
v_res_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1421_, 0, _res.v0);
}
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
lean_dec_ref(v___y_1416_);
lean_dec(v_ref_1414_);
return v_res_1421_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0(lean_object* v___x_1422_, lean_object* v_k_1423_, lean_object* v_zs_1424_, uint8_t v___x_1425_, uint8_t v___x_1426_, uint8_t v___x_1427_, lean_object* v_h_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_){
_start:
{
lean_object* v___y_1434_; uint8_t v___y_1435_; 
lean_inc_ref(v_h_1428_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqNDRec(v___x_1422_, v_k_1423_, v_h_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_);
v___y_1434_ = _res.v0;
v___y_1435_ = _res.v1;
}
if (v___y_1435_ == 0)
{
lean_object* v___y_1436_; uint8_t v___y_1437_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown(v___y_1434_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_);
v___y_1436_ = _res.v0;
v___y_1437_ = _res.v1;
}
if (v___y_1437_ == 0)
{
lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___y_1440_; uint8_t v___y_1441_; 
v___x_1438_ = l_Lean_mkAppN(v___y_1436_, v_zs_1424_);
v___x_1439_ = lean_array_push(v_zs_1424_, v_h_1428_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1439_, v___x_1438_, v___x_1425_, v___x_1426_, v___x_1425_, v___x_1426_, v___x_1427_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_);
v___y_1440_ = _res.v0;
v___y_1441_ = _res.v1;
}
lean_dec_ref(v___x_1439_);
struct lean_results_1 _res = {v___y_1440_, v___y_1441_};
return _res;
}
else
{
lean_dec_ref(v_h_1428_);
lean_dec_ref(v_zs_1424_);
struct lean_results_1 _res = {v___y_1436_, v___y_1437_};
return _res;
}
}
else
{
lean_dec_ref(v_h_1428_);
lean_dec_ref(v_zs_1424_);
struct lean_results_1 _res = {v___y_1434_, v___y_1435_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0___boxed(lean_object* v___x_1442_, lean_object* v_k_1443_, lean_object* v_zs_1444_, lean_object* v___x_1445_, lean_object* v___x_1446_, lean_object* v___x_1447_, lean_object* v_h_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_){
_start:
{
uint8_t v___x_6751__boxed_1454_; uint8_t v___x_6752__boxed_1455_; uint8_t v___x_6753__boxed_1456_; lean_object* v_res_1457_; 
v___x_6751__boxed_1454_ = lean_unbox(v___x_1445_);
v___x_6752__boxed_1455_ = lean_unbox(v___x_1446_);
v___x_6753__boxed_1456_ = lean_unbox(v___x_1447_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0(v___x_1442_, v_k_1443_, v_zs_1444_, v___x_6751__boxed_1454_, v___x_6752__boxed_1455_, v___x_6753__boxed_1456_, v_h_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_);
v_res_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1457_, 0, _res.v0);
}
lean_dec(v___y_1452_);
lean_dec_ref(v___y_1451_);
lean_dec(v___y_1450_);
lean_dec_ref(v___y_1449_);
return v_res_1457_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1(lean_object* v___x_1461_, lean_object* v_k_1462_, uint8_t v___x_1463_, uint8_t v___x_1464_, uint8_t v___x_1465_, lean_object* v___x_1466_, lean_object* v___x_1467_, lean_object* v___x_1468_, lean_object* v___x_1469_, lean_object* v_ctorIdx_1470_, lean_object* v___x_1471_, lean_object* v_zs_1472_, lean_object* v___ctorRet_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___f_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; 
v___x_1479_ = lean_box(v___x_1463_);
v___x_1480_ = lean_box(v___x_1464_);
v___x_1481_ = lean_box(v___x_1465_);
v___f_1482_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0___boxed), 12, 6);
lean_closure_set(v___f_1482_, 0, v___x_1461_);
lean_closure_set(v___f_1482_, 1, v_k_1462_);
lean_closure_set(v___f_1482_, 2, v_zs_1472_);
lean_closure_set(v___f_1482_, 3, v___x_1479_);
lean_closure_set(v___f_1482_, 4, v___x_1480_);
lean_closure_set(v___f_1482_, 5, v___x_1481_);
v___x_1483_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__1));
v___x_1484_ = l_Lean_Level_ofNat(v___x_1466_);
v___x_1485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1485_, 0, v___x_1484_);
lean_ctor_set(v___x_1485_, 1, v___x_1467_);
v___x_1486_ = l_Lean_mkConst(v___x_1483_, v___x_1485_);
v___x_1487_ = l_Lean_mkRawNatLit(v___x_1468_);
v___x_1488_ = l_Lean_mkApp3(v___x_1486_, v___x_1469_, v_ctorIdx_1470_, v___x_1487_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_1471_, v___x_1488_, v___f_1482_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_1491_ = _args[0];
lean_object* v_k_1492_ = _args[1];
lean_object* v___x_1493_ = _args[2];
lean_object* v___x_1494_ = _args[3];
lean_object* v___x_1495_ = _args[4];
lean_object* v___x_1496_ = _args[5];
lean_object* v___x_1497_ = _args[6];
lean_object* v___x_1498_ = _args[7];
lean_object* v___x_1499_ = _args[8];
lean_object* v_ctorIdx_1500_ = _args[9];
lean_object* v___x_1501_ = _args[10];
lean_object* v_zs_1502_ = _args[11];
lean_object* v___ctorRet_1503_ = _args[12];
lean_object* v___y_1504_ = _args[13];
lean_object* v___y_1505_ = _args[14];
lean_object* v___y_1506_ = _args[15];
lean_object* v___y_1507_ = _args[16];
lean_object* v___y_1508_ = _args[17];
_start:
{
uint8_t v___x_6802__boxed_1509_; uint8_t v___x_6803__boxed_1510_; uint8_t v___x_6804__boxed_1511_; lean_object* v_res_1512_; 
v___x_6802__boxed_1509_ = lean_unbox(v___x_1493_);
v___x_6803__boxed_1510_ = lean_unbox(v___x_1494_);
v___x_6804__boxed_1511_ = lean_unbox(v___x_1495_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1(v___x_1491_, v_k_1492_, v___x_6802__boxed_1509_, v___x_6803__boxed_1510_, v___x_6804__boxed_1511_, v___x_1496_, v___x_1497_, v___x_1498_, v___x_1499_, v_ctorIdx_1500_, v___x_1501_, v_zs_1502_, v___ctorRet_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
v_res_1512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1512_, 0, _res.v0);
}
lean_dec(v___y_1507_);
lean_dec_ref(v___y_1506_);
lean_dec(v___y_1505_);
lean_dec_ref(v___y_1504_);
lean_dec_ref(v___ctorRet_1503_);
lean_dec(v___x_1496_);
return v_res_1512_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg(lean_object* v___x_1516_, lean_object* v_k_1517_, lean_object* v_ctorIdx_1518_, lean_object* v_tail_1519_, lean_object* v___x_1520_, size_t v_sz_1521_, size_t v_i_1522_, lean_object* v_bs_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
uint8_t v___x_1529_; 
v___x_1529_ = lean_usize_dec_lt(v_i_1522_, v_sz_1521_);
if (v___x_1529_ == 0)
{
uint8_t v_tag_1530_; 
lean_dec(v_tail_1519_);
lean_dec_ref(v_ctorIdx_1518_);
lean_dec_ref(v_k_1517_);
lean_dec_ref(v___x_1516_);
v_tag_1530_ = 0;
struct lean_results_1 _res = {v_bs_1523_, v_tag_1530_};
return _res;
}
else
{
uint8_t v___x_1531_; uint8_t v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v_v_1537_; lean_object* v___x_1538_; lean_object* v_bs_x27_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; lean_object* v___f_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; 
v___x_1531_ = 0;
v___x_1532_ = 1;
v___x_1533_ = lean_unsigned_to_nat(1u);
v___x_1534_ = lean_box(0);
v___x_1535_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4);
v___x_1536_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1));
v_v_1537_ = lean_array_uget(v_bs_1523_, v_i_1522_);
v___x_1538_ = lean_unsigned_to_nat(0u);
v_bs_x27_1539_ = lean_array_uset(v_bs_1523_, v_i_1522_, v___x_1538_);
v___x_1540_ = lean_usize_to_nat(v_i_1522_);
v___x_1541_ = lean_box(v___x_1531_);
v___x_1542_ = lean_box(v___x_1529_);
v___x_1543_ = lean_box(v___x_1532_);
lean_inc_ref(v_ctorIdx_1518_);
lean_inc_ref(v_k_1517_);
lean_inc_ref(v___x_1516_);
v___f_1544_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___boxed), 18, 11);
lean_closure_set(v___f_1544_, 0, v___x_1516_);
lean_closure_set(v___f_1544_, 1, v_k_1517_);
lean_closure_set(v___f_1544_, 2, v___x_1541_);
lean_closure_set(v___f_1544_, 3, v___x_1542_);
lean_closure_set(v___f_1544_, 4, v___x_1543_);
lean_closure_set(v___f_1544_, 5, v___x_1533_);
lean_closure_set(v___f_1544_, 6, v___x_1534_);
lean_closure_set(v___f_1544_, 7, v___x_1540_);
lean_closure_set(v___f_1544_, 8, v___x_1535_);
lean_closure_set(v___f_1544_, 9, v_ctorIdx_1518_);
lean_closure_set(v___f_1544_, 10, v___x_1536_);
lean_inc(v_tail_1519_);
v___x_1545_ = l_Lean_mkConst(v_v_1537_, v_tail_1519_);
v___x_1546_ = l_Lean_mkAppN(v___x_1545_, v___x_1520_);
v___x_1547_ = lean_infer_type(v___x_1546_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
if (lean_ptr_tag(v___x_1547_) == 0)
{
lean_object* v_a_1548_; lean_object* v___y_1549_; uint8_t v___y_1550_; 
v_a_1548_ = lean_ctor_get(v___x_1547_, 0);
lean_inc(v_a_1548_);
lean_dec_ref_known(v___x_1547_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_a_1548_, v___f_1544_, v___x_1531_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_);
v___y_1549_ = _res.v0;
v___y_1550_ = _res.v1;
}
if (v___y_1550_ == 0)
{
size_t v___x_1551_; size_t v___x_1552_; lean_object* v___x_1553_; 
v___x_1551_ = ((size_t)1ULL);
v___x_1552_ = lean_usize_add(v_i_1522_, v___x_1551_);
v___x_1553_ = lean_array_uset(v_bs_x27_1539_, v_i_1522_, v___y_1549_);
v_i_1522_ = v___x_1552_;
v_bs_1523_ = v___x_1553_;
goto _start;
}
else
{
uint8_t v_tag_1556_; 
lean_dec_ref(v_bs_x27_1539_);
lean_dec(v_tail_1519_);
lean_dec_ref(v_ctorIdx_1518_);
lean_dec_ref(v_k_1517_);
lean_dec_ref(v___x_1516_);
v_tag_1556_ = 1;
struct lean_results_1 _res = {v___y_1549_, v_tag_1556_};
return _res;
}
}
else
{
lean_object* v_a_1557_; uint8_t v_tag_1558_; 
lean_dec_ref(v___f_1544_);
lean_dec_ref(v_bs_x27_1539_);
lean_dec(v_tail_1519_);
lean_dec_ref(v_ctorIdx_1518_);
lean_dec_ref(v_k_1517_);
lean_dec_ref(v___x_1516_);
v_a_1557_ = lean_ctor_get(v___x_1547_, 0);
lean_inc(v_a_1557_);
lean_dec_ref_known(v___x_1547_, 1);
v_tag_1558_ = 1;
struct lean_results_1 _res = {v_a_1557_, v_tag_1558_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___boxed(lean_object* v___x_1559_, lean_object* v_k_1560_, lean_object* v_ctorIdx_1561_, lean_object* v_tail_1562_, lean_object* v___x_1563_, lean_object* v_sz_1564_, lean_object* v_i_1565_, lean_object* v_bs_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_){
_start:
{
size_t v_sz_boxed_1572_; size_t v_i_boxed_1573_; lean_object* v_res_1574_; 
v_sz_boxed_1572_ = lean_unbox_usize(v_sz_1564_);
lean_dec(v_sz_1564_);
v_i_boxed_1573_ = lean_unbox_usize(v_i_1565_);
lean_dec(v_i_1565_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg(v___x_1559_, v_k_1560_, v_ctorIdx_1561_, v_tail_1562_, v___x_1563_, v_sz_boxed_1572_, v_i_boxed_1573_, v_bs_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_);
v_res_1574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1574_, 0, _res.v0);
}
lean_dec(v___y_1570_);
lean_dec_ref(v___y_1569_);
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec_ref(v___x_1563_);
return v_res_1574_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0(lean_object* v___x_1575_, lean_object* v___x_1576_, lean_object* v_a_1577_, lean_object* v_name_1578_, lean_object* v___x_1579_, lean_object* v___x_1580_, lean_object* v_ctors_1581_, lean_object* v___x_1582_, lean_object* v_ctorIdx_1583_, lean_object* v_tail_1584_, lean_object* v_h_1585_, lean_object* v_k_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_){
_start:
{
lean_object* v___x_1592_; lean_object* v___y_1593_; uint8_t v___y_1594_; 
lean_inc_ref(v___x_1575_);
v___x_1592_ = l_Lean_mkAppN(v___x_1575_, v___x_1576_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v_a_1577_, v___x_1592_, v___y_1589_, v___y_1590_);
v___y_1593_ = _res.v0;
v___y_1594_ = _res.v1;
}
if (v___y_1594_ == 0)
{
uint8_t v___x_1595_; uint8_t v___x_1596_; uint8_t v___x_1597_; lean_object* v___y_1598_; uint8_t v___y_1599_; 
v___x_1595_ = 0;
v___x_1596_ = 1;
v___x_1597_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1576_, v___y_1593_, v___x_1595_, v___x_1596_, v___x_1595_, v___x_1596_, v___x_1597_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_);
v___y_1598_ = _res.v0;
v___y_1599_ = _res.v1;
}
if (v___y_1599_ == 0)
{
lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; size_t v_sz_1605_; size_t v___x_1606_; lean_object* v___y_1607_; uint8_t v___y_1608_; 
v___x_1600_ = l_Lean_mkConst(v_name_1578_, v___x_1579_);
v___x_1601_ = l_Lean_mkAppN(v___x_1600_, v___x_1580_);
v___x_1602_ = l_Lean_Expr_app___override(v___x_1601_, v___y_1598_);
v___x_1603_ = l_Lean_mkAppN(v___x_1602_, v___x_1576_);
v___x_1604_ = lean_array_mk(v_ctors_1581_);
v_sz_1605_ = lean_array_size(v___x_1604_);
v___x_1606_ = ((size_t)0ULL);
lean_inc_ref(v_ctorIdx_1583_);
lean_inc_ref(v_k_1586_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg(v___x_1582_, v_k_1586_, v_ctorIdx_1583_, v_tail_1584_, v___x_1580_, v_sz_1605_, v___x_1606_, v___x_1604_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_);
v___y_1607_ = _res.v0;
v___y_1608_ = _res.v1;
}
if (v___y_1608_ == 0)
{
lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___y_1620_; uint8_t v___y_1621_; 
v___x_1609_ = l_Lean_mkAppN(v___x_1603_, v___y_1607_);
lean_dec(v___y_1607_);
lean_inc_ref(v_h_1585_);
v___x_1610_ = l_Lean_Expr_app___override(v___x_1609_, v_h_1585_);
v___x_1611_ = lean_unsigned_to_nat(2u);
v___x_1612_ = lean_mk_empty_array_with_capacity(v___x_1611_);
lean_inc_ref(v___x_1612_);
v___x_1613_ = lean_array_push(v___x_1612_, v___x_1575_);
v___x_1614_ = lean_array_push(v___x_1613_, v_ctorIdx_1583_);
v___x_1615_ = l_Array_append___redArg(v___x_1580_, v___x_1614_);
lean_dec_ref(v___x_1614_);
v___x_1616_ = l_Array_append___redArg(v___x_1615_, v___x_1576_);
v___x_1617_ = lean_array_push(v___x_1612_, v_h_1585_);
v___x_1618_ = lean_array_push(v___x_1617_, v_k_1586_);
v___x_1619_ = l_Array_append___redArg(v___x_1616_, v___x_1618_);
lean_dec_ref(v___x_1618_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1619_, v___x_1610_, v___x_1595_, v___x_1596_, v___x_1595_, v___x_1596_, v___x_1597_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_);
v___y_1620_ = _res.v0;
v___y_1621_ = _res.v1;
}
lean_dec_ref(v___x_1619_);
struct lean_results_1 _res = {v___y_1620_, v___y_1621_};
return _res;
}
else
{
uint8_t v_tag_1622_; 
lean_dec_ref(v___x_1603_);
lean_dec_ref(v_k_1586_);
lean_dec_ref(v_h_1585_);
lean_dec_ref(v_ctorIdx_1583_);
lean_dec_ref(v___x_1580_);
lean_dec_ref(v___x_1575_);
v_tag_1622_ = 1;
struct lean_results_1 _res = {v___y_1607_, v_tag_1622_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1586_);
lean_dec_ref(v_h_1585_);
lean_dec(v_tail_1584_);
lean_dec_ref(v_ctorIdx_1583_);
lean_dec_ref(v___x_1582_);
lean_dec(v_ctors_1581_);
lean_dec_ref(v___x_1580_);
lean_dec(v___x_1579_);
lean_dec(v_name_1578_);
lean_dec_ref(v___x_1575_);
struct lean_results_1 _res = {v___y_1598_, v___y_1599_};
return _res;
}
}
else
{
lean_dec_ref(v_k_1586_);
lean_dec_ref(v_h_1585_);
lean_dec(v_tail_1584_);
lean_dec_ref(v_ctorIdx_1583_);
lean_dec_ref(v___x_1582_);
lean_dec(v_ctors_1581_);
lean_dec_ref(v___x_1580_);
lean_dec(v___x_1579_);
lean_dec(v_name_1578_);
lean_dec_ref(v___x_1575_);
struct lean_results_1 _res = {v___y_1593_, v___y_1594_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0___boxed(lean_object** _args){
lean_object* v___x_1623_ = _args[0];
lean_object* v___x_1624_ = _args[1];
lean_object* v_a_1625_ = _args[2];
lean_object* v_name_1626_ = _args[3];
lean_object* v___x_1627_ = _args[4];
lean_object* v___x_1628_ = _args[5];
lean_object* v_ctors_1629_ = _args[6];
lean_object* v___x_1630_ = _args[7];
lean_object* v_ctorIdx_1631_ = _args[8];
lean_object* v_tail_1632_ = _args[9];
lean_object* v_h_1633_ = _args[10];
lean_object* v_k_1634_ = _args[11];
lean_object* v___y_1635_ = _args[12];
lean_object* v___y_1636_ = _args[13];
lean_object* v___y_1637_ = _args[14];
lean_object* v___y_1638_ = _args[15];
lean_object* v___y_1639_ = _args[16];
_start:
{
lean_object* v_res_1640_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0(v___x_1623_, v___x_1624_, v_a_1625_, v_name_1626_, v___x_1627_, v___x_1628_, v_ctors_1629_, v___x_1630_, v_ctorIdx_1631_, v_tail_1632_, v_h_1633_, v_k_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_);
v_res_1640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1640_, 0, _res.v0);
}
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
lean_dec_ref(v___x_1624_);
return v_res_1640_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1(lean_object* v___x_1644_, lean_object* v___x_1645_, lean_object* v_a_1646_, lean_object* v_name_1647_, lean_object* v___x_1648_, lean_object* v___x_1649_, lean_object* v_ctors_1650_, lean_object* v___x_1651_, lean_object* v_ctorIdx_1652_, lean_object* v_tail_1653_, lean_object* v___x_1654_, lean_object* v_h_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_){
_start:
{
lean_object* v___f_1661_; lean_object* v___x_1662_; 
v___f_1661_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0___boxed), 17, 11);
lean_closure_set(v___f_1661_, 0, v___x_1644_);
lean_closure_set(v___f_1661_, 1, v___x_1645_);
lean_closure_set(v___f_1661_, 2, v_a_1646_);
lean_closure_set(v___f_1661_, 3, v_name_1647_);
lean_closure_set(v___f_1661_, 4, v___x_1648_);
lean_closure_set(v___f_1661_, 5, v___x_1649_);
lean_closure_set(v___f_1661_, 6, v_ctors_1650_);
lean_closure_set(v___f_1661_, 7, v___x_1651_);
lean_closure_set(v___f_1661_, 8, v_ctorIdx_1652_);
lean_closure_set(v___f_1661_, 9, v_tail_1653_);
lean_closure_set(v___f_1661_, 10, v_h_1655_);
v___x_1662_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_1662_, v___x_1654_, v___f_1661_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___boxed(lean_object** _args){
lean_object* v___x_1665_ = _args[0];
lean_object* v___x_1666_ = _args[1];
lean_object* v_a_1667_ = _args[2];
lean_object* v_name_1668_ = _args[3];
lean_object* v___x_1669_ = _args[4];
lean_object* v___x_1670_ = _args[5];
lean_object* v_ctors_1671_ = _args[6];
lean_object* v___x_1672_ = _args[7];
lean_object* v_ctorIdx_1673_ = _args[8];
lean_object* v_tail_1674_ = _args[9];
lean_object* v___x_1675_ = _args[10];
lean_object* v_h_1676_ = _args[11];
lean_object* v___y_1677_ = _args[12];
lean_object* v___y_1678_ = _args[13];
lean_object* v___y_1679_ = _args[14];
lean_object* v___y_1680_ = _args[15];
lean_object* v___y_1681_ = _args[16];
_start:
{
lean_object* v_res_1682_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1(v___x_1665_, v___x_1666_, v_a_1667_, v_name_1668_, v___x_1669_, v___x_1670_, v_ctors_1671_, v___x_1672_, v_ctorIdx_1673_, v_tail_1674_, v___x_1675_, v_h_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
v_res_1682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1682_, 0, _res.v0);
}
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec(v___y_1678_);
lean_dec_ref(v___y_1677_);
return v_res_1682_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2(lean_object* v___x_1683_, lean_object* v___x_1684_, lean_object* v___x_1685_, lean_object* v___x_1686_, lean_object* v_indName_1687_, lean_object* v_tail_1688_, lean_object* v___x_1689_, lean_object* v_name_1690_, lean_object* v_ctors_1691_, lean_object* v_ctorIdx_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___y_1706_; uint8_t v___y_1707_; 
lean_inc(v___x_1684_);
v___x_1698_ = l_Lean_mkConst(v___x_1683_, v___x_1684_);
lean_inc_ref(v___x_1686_);
lean_inc_ref_n(v___x_1685_, 2);
v___x_1699_ = lean_array_push(v___x_1685_, v___x_1686_);
v___x_1700_ = l_Lean_mkAppN(v___x_1698_, v___x_1699_);
lean_dec_ref(v___x_1699_);
lean_inc_ref_n(v_ctorIdx_1692_, 2);
lean_inc_ref(v___x_1700_);
v___x_1701_ = l_Lean_Expr_app___override(v___x_1700_, v_ctorIdx_1692_);
v___x_1702_ = l_Lean_mkCtorIdxName(v_indName_1687_);
lean_inc(v_tail_1688_);
v___x_1703_ = l_Lean_mkConst(v___x_1702_, v_tail_1688_);
v___x_1704_ = l_Array_append___redArg(v___x_1685_, v___x_1689_);
v___x_1705_ = l_Lean_mkAppN(v___x_1703_, v___x_1704_);
lean_dec_ref(v___x_1704_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_ctorIdx_1692_, v___x_1705_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_);
v___y_1706_ = _res.v0;
v___y_1707_ = _res.v1;
}
if (v___y_1707_ == 0)
{
lean_object* v___f_1708_; lean_object* v___x_1709_; 
lean_inc(v___y_1706_);
v___f_1708_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___boxed), 17, 11);
lean_closure_set(v___f_1708_, 0, v___x_1686_);
lean_closure_set(v___f_1708_, 1, v___x_1689_);
lean_closure_set(v___f_1708_, 2, v___y_1706_);
lean_closure_set(v___f_1708_, 3, v_name_1690_);
lean_closure_set(v___f_1708_, 4, v___x_1684_);
lean_closure_set(v___f_1708_, 5, v___x_1685_);
lean_closure_set(v___f_1708_, 6, v_ctors_1691_);
lean_closure_set(v___f_1708_, 7, v___x_1700_);
lean_closure_set(v___f_1708_, 8, v_ctorIdx_1692_);
lean_closure_set(v___f_1708_, 9, v_tail_1688_);
lean_closure_set(v___f_1708_, 10, v___x_1701_);
v___x_1709_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_1709_, v___y_1706_, v___f_1708_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_);
}
else
{
lean_dec_ref(v___x_1701_);
lean_dec_ref(v___x_1700_);
lean_dec_ref(v_ctorIdx_1692_);
lean_dec(v_ctors_1691_);
lean_dec(v_name_1690_);
lean_dec_ref(v___x_1689_);
lean_dec(v_tail_1688_);
lean_dec_ref(v___x_1686_);
lean_dec_ref(v___x_1685_);
lean_dec(v___x_1684_);
struct lean_results_1 _res = {v___y_1706_, v___y_1707_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2___boxed(lean_object* v___x_1712_, lean_object* v___x_1713_, lean_object* v___x_1714_, lean_object* v___x_1715_, lean_object* v_indName_1716_, lean_object* v_tail_1717_, lean_object* v___x_1718_, lean_object* v_name_1719_, lean_object* v_ctors_1720_, lean_object* v_ctorIdx_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_){
_start:
{
lean_object* v_res_1727_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2(v___x_1712_, v___x_1713_, v___x_1714_, v___x_1715_, v_indName_1716_, v_tail_1717_, v___x_1718_, v_name_1719_, v_ctors_1720_, v_ctorIdx_1721_, v___y_1722_, v___y_1723_, v___y_1724_, v___y_1725_);
v_res_1727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1727_, 0, _res.v0);
}
lean_dec(v___y_1725_);
lean_dec_ref(v___y_1724_);
lean_dec(v___y_1723_);
lean_dec_ref(v___y_1722_);
return v_res_1727_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3(lean_object* v_val_1728_, lean_object* v___x_1729_, lean_object* v___x_1730_, lean_object* v___x_1731_, lean_object* v_indName_1732_, lean_object* v_tail_1733_, lean_object* v_name_1734_, lean_object* v___x_1735_, lean_object* v_xs_1736_, lean_object* v_x_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_){
_start:
{
lean_object* v_numParams_1743_; lean_object* v_numIndices_1744_; lean_object* v_ctors_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; lean_object* v___f_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; 
v_numParams_1743_ = lean_ctor_get(v_val_1728_, 1);
lean_inc_n(v_numParams_1743_, 2);
v_numIndices_1744_ = lean_ctor_get(v_val_1728_, 2);
lean_inc(v_numIndices_1744_);
v_ctors_1745_ = lean_ctor_get(v_val_1728_, 4);
lean_inc(v_ctors_1745_);
lean_dec_ref(v_val_1728_);
v___x_1746_ = lean_unsigned_to_nat(0u);
lean_inc_ref_n(v_xs_1736_, 2);
v___x_1747_ = l_Array_toSubarray___redArg(v_xs_1736_, v___x_1746_, v_numParams_1743_);
v___x_1748_ = l_Subarray_copy___redArg(v___x_1747_);
v___x_1749_ = lean_array_get(v___x_1729_, v_xs_1736_, v_numParams_1743_);
v___x_1750_ = lean_unsigned_to_nat(1u);
v___x_1751_ = lean_nat_add(v_numParams_1743_, v___x_1750_);
lean_dec(v_numParams_1743_);
v___x_1752_ = lean_nat_add(v___x_1751_, v_numIndices_1744_);
lean_dec(v_numIndices_1744_);
lean_inc(v___x_1752_);
v___x_1753_ = l_Array_toSubarray___redArg(v_xs_1736_, v___x_1751_, v___x_1752_);
v___x_1754_ = l_Subarray_copy___redArg(v___x_1753_);
v___x_1755_ = lean_array_get(v___x_1729_, v_xs_1736_, v___x_1752_);
lean_dec(v___x_1752_);
lean_dec_ref(v_xs_1736_);
v___x_1756_ = lean_array_push(v___x_1754_, v___x_1755_);
v___f_1757_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2___boxed), 15, 9);
lean_closure_set(v___f_1757_, 0, v___x_1730_);
lean_closure_set(v___f_1757_, 1, v___x_1731_);
lean_closure_set(v___f_1757_, 2, v___x_1748_);
lean_closure_set(v___f_1757_, 3, v___x_1749_);
lean_closure_set(v___f_1757_, 4, v_indName_1732_);
lean_closure_set(v___f_1757_, 5, v_tail_1733_);
lean_closure_set(v___f_1757_, 6, v___x_1756_);
lean_closure_set(v___f_1757_, 7, v_name_1734_);
lean_closure_set(v___f_1757_, 8, v_ctors_1745_);
v___x_1758_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__1));
v___x_1759_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__3));
v___x_1760_ = l_Lean_mkConst(v___x_1759_, v___x_1735_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_1758_, v___x_1760_, v___f_1757_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3___boxed(lean_object* v_val_1763_, lean_object* v___x_1764_, lean_object* v___x_1765_, lean_object* v___x_1766_, lean_object* v_indName_1767_, lean_object* v_tail_1768_, lean_object* v_name_1769_, lean_object* v___x_1770_, lean_object* v_xs_1771_, lean_object* v_x_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_){
_start:
{
lean_object* v_res_1778_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3(v_val_1763_, v___x_1764_, v___x_1765_, v___x_1766_, v_indName_1767_, v_tail_1768_, v_name_1769_, v___x_1770_, v_xs_1771_, v_x_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_);
v_res_1778_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1778_, 0, _res.v0);
}
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
lean_dec(v___y_1774_);
lean_dec_ref(v___y_1773_);
lean_dec_ref(v_x_1772_);
lean_dec_ref(v___x_1764_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__0(lean_object* v_a_1779_, lean_object* v_a_1780_){
_start:
{
if (!lean_is_scalar(v_a_1779_))
{
lean_object* v_head_1782_; lean_object* v_tail_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1792_; 
v_head_1782_ = lean_ctor_get(v_a_1779_, 0);
v_tail_1783_ = lean_ctor_get(v_a_1779_, 1);
v_isSharedCheck_1792_ = !lean_is_exclusive(v_a_1779_);
if (v_isSharedCheck_1792_ == 0)
{
v___x_1785_ = v_a_1779_;
v_isShared_1786_ = v_isSharedCheck_1792_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_tail_1783_);
lean_inc(v_head_1782_);
lean_dec(v_a_1779_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1792_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
lean_object* v___x_1787_; lean_object* v___x_1789_; 
v___x_1787_ = l_Lean_mkLevelParam(v_head_1782_);
if (v_isShared_1786_ == 0)
{
lean_ctor_set(v___x_1785_, 1, v_a_1780_);
lean_ctor_set(v___x_1785_, 0, v___x_1787_);
v___x_1789_ = v___x_1785_;
goto v_reusejp_1788_;
}
else
{
lean_object* v_reuseFailAlloc_1791_; 
v_reuseFailAlloc_1791_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1791_, 0, v___x_1787_);
lean_ctor_set(v_reuseFailAlloc_1791_, 1, v_a_1780_);
v___x_1789_ = v_reuseFailAlloc_1791_;
goto v_reusejp_1788_;
}
v_reusejp_1788_:
{
v_a_1779_ = v_tail_1783_;
v_a_1780_ = v___x_1789_;
goto _start;
}
}
}
else
{
lean_object* v___x_1781_; 
v___x_1781_ = l_List_reverse___redArg(v_a_1780_);
return v___x_1781_;
}
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__2(void){
_start:
{
lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; 
v___x_1795_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__1));
v___x_1796_ = lean_unsigned_to_nat(58u);
v___x_1797_ = lean_unsigned_to_nat(114u);
v___x_1798_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__0));
v___x_1799_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_1800_ = l_mkPanicMessageWithDecl(v___x_1799_, v___x_1798_, v___x_1797_, v___x_1796_, v___x_1795_);
return v___x_1800_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__3(void){
_start:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; 
v___x_1801_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_1802_ = lean_unsigned_to_nat(60u);
v___x_1803_ = lean_unsigned_to_nat(110u);
v___x_1804_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__0));
v___x_1805_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_1806_ = l_mkPanicMessageWithDecl(v___x_1805_, v___x_1804_, v___x_1803_, v___x_1802_, v___x_1801_);
return v___x_1806_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim(lean_object* v_indName_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_){
_start:
{
lean_object* v___x_1813_; lean_object* v___y_1814_; uint8_t v___y_1815_; 
v___x_1813_ = l_Lean_instInhabitedExpr;
lean_inc(v_indName_1807_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_indName_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
v___y_1814_ = _res.v0;
v___y_1815_ = _res.v1;
}
if (v___y_1815_ == 0)
{
if (lean_obj_tag(v___y_1814_) == 5)
{
lean_object* v_val_1816_; lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___y_1819_; uint8_t v___y_1820_; 
v_val_1816_ = lean_ctor_get(v___y_1814_, 0);
lean_inc_ref(v_val_1816_);
lean_dec_ref_known(v___y_1814_, 1);
lean_inc_n(v_indName_1807_, 2);
v___x_1817_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName(v_indName_1807_);
v___x_1818_ = l_Lean_mkCasesOnName(v_indName_1807_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(v___x_1818_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
v___y_1819_ = _res.v0;
v___y_1820_ = _res.v1;
}
if (v___y_1820_ == 0)
{
lean_object* v_name_1821_; lean_object* v_levelParams_1822_; lean_object* v_type_1823_; lean_object* v___x_1824_; lean_object* v___x_1825_; 
v_name_1821_ = lean_ctor_get(v___y_1819_, 0);
lean_inc(v_name_1821_);
v_levelParams_1822_ = lean_ctor_get(v___y_1819_, 1);
lean_inc_n(v_levelParams_1822_, 2);
v_type_1823_ = lean_ctor_get(v___y_1819_, 2);
lean_inc_ref(v_type_1823_);
lean_dec(v___y_1819_);
v___x_1824_ = lean_box(0);
v___x_1825_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__0(v_levelParams_1822_, v___x_1824_);
if (lean_obj_tag(v___x_1825_) == 1)
{
lean_object* v_tail_1826_; lean_object* v___f_1827_; uint8_t v___x_1828_; lean_object* v___y_1829_; uint8_t v___y_1830_; 
v_tail_1826_ = lean_ctor_get(v___x_1825_, 1);
lean_inc(v_tail_1826_);
lean_inc(v_indName_1807_);
v___f_1827_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3___boxed), 15, 8);
lean_closure_set(v___f_1827_, 0, v_val_1816_);
lean_closure_set(v___f_1827_, 1, v___x_1813_);
lean_closure_set(v___f_1827_, 2, v___x_1817_);
lean_closure_set(v___f_1827_, 3, v___x_1825_);
lean_closure_set(v___f_1827_, 4, v_indName_1807_);
lean_closure_set(v___f_1827_, 5, v_tail_1826_);
lean_closure_set(v___f_1827_, 6, v_name_1821_);
lean_closure_set(v___f_1827_, 7, v___x_1824_);
v___x_1828_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_type_1823_, v___f_1827_, v___x_1828_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
v___y_1829_ = _res.v0;
v___y_1830_ = _res.v1;
}
if (v___y_1830_ == 0)
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1831_ = l_Lean_mkCtorElimName(v_indName_1807_);
lean_inc(v___y_1829_);
v___x_1832_ = lean_infer_type(v___y_1829_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
if (lean_ptr_tag(v___x_1832_) == 0)
{
lean_object* v_a_1833_; lean_object* v___x_1835_; uint8_t v_isShared_1836_; uint8_t v_isSharedCheck_1952_; 
v_a_1833_ = lean_ctor_get(v___x_1832_, 0);
v_isSharedCheck_1952_ = !lean_is_exclusive(v___x_1832_);
if (v_isSharedCheck_1952_ == 0)
{
v___x_1835_ = v___x_1832_;
v_isShared_1836_ = v_isSharedCheck_1952_;
goto v_resetjp_1834_;
}
else
{
lean_inc(v_a_1833_);
lean_dec(v___x_1832_);
v___x_1835_ = lean_box(0);
v_isShared_1836_ = v_isSharedCheck_1952_;
goto v_resetjp_1834_;
}
v_resetjp_1834_:
{
lean_object* v___x_1837_; lean_object* v___y_1838_; uint8_t v___y_1839_; lean_object* v___x_1841_; 
v___x_1837_ = lean_box(1);
lean_inc(v___x_1831_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(v___x_1831_, v_levelParams_1822_, v_a_1833_, v___y_1829_, v___x_1837_, v_a_1811_);
v___y_1838_ = _res.v0;
v___y_1839_ = _res.v1;
}
if (v_isShared_1836_ == 0)
{
lean_ctor_set_tag(v___x_1835_, 1);
lean_ctor_set(v___x_1835_, 0, v___y_1838_);
v___x_1841_ = v___x_1835_;
goto v_reusejp_1840_;
}
else
{
lean_object* v_reuseFailAlloc_1951_; 
v_reuseFailAlloc_1951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1951_, 0, v___y_1838_);
v___x_1841_ = v_reuseFailAlloc_1951_;
goto v_reusejp_1840_;
}
v_reusejp_1840_:
{
uint8_t v___x_1842_; lean_object* v___y_1843_; uint8_t v___y_1844_; 
v___x_1842_ = 1;
{
struct lean_results_1 _res = l_Lean_addAndCompile(v___x_1841_, v___x_1842_, v___x_1828_, v_a_1810_, v_a_1811_);
v___y_1843_ = _res.v0;
v___y_1844_ = _res.v1;
}
if (v___y_1844_ == 0)
{
lean_object* v___x_1845_; lean_object* v_env_1846_; lean_object* v_nextMacroScope_1847_; lean_object* v_ngen_1848_; lean_object* v_auxDeclNGen_1849_; lean_object* v_traceState_1850_; lean_object* v_recordedDeps_1851_; lean_object* v_messages_1852_; lean_object* v_infoState_1853_; lean_object* v_snapshotTasks_1854_; lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_1949_; 
lean_dec(v___y_1843_);
v___x_1845_ = lean_st_ref_take(v_a_1811_);
v_env_1846_ = lean_ctor_get(v___x_1845_, 0);
v_nextMacroScope_1847_ = lean_ctor_get(v___x_1845_, 1);
v_ngen_1848_ = lean_ctor_get(v___x_1845_, 2);
v_auxDeclNGen_1849_ = lean_ctor_get(v___x_1845_, 3);
v_traceState_1850_ = lean_ctor_get(v___x_1845_, 4);
v_recordedDeps_1851_ = lean_ctor_get(v___x_1845_, 6);
v_messages_1852_ = lean_ctor_get(v___x_1845_, 7);
v_infoState_1853_ = lean_ctor_get(v___x_1845_, 8);
v_snapshotTasks_1854_ = lean_ctor_get(v___x_1845_, 9);
v_isSharedCheck_1949_ = !lean_is_exclusive(v___x_1845_);
if (v_isSharedCheck_1949_ == 0)
{
lean_object* v_unused_1950_; 
v_unused_1950_ = lean_ctor_get(v___x_1845_, 5);
lean_dec(v_unused_1950_);
v___x_1856_ = v___x_1845_;
v_isShared_1857_ = v_isSharedCheck_1949_;
goto v_resetjp_1855_;
}
else
{
lean_inc(v_snapshotTasks_1854_);
lean_inc(v_infoState_1853_);
lean_inc(v_messages_1852_);
lean_inc(v_recordedDeps_1851_);
lean_inc(v_traceState_1850_);
lean_inc(v_auxDeclNGen_1849_);
lean_inc(v_ngen_1848_);
lean_inc(v_nextMacroScope_1847_);
lean_inc(v_env_1846_);
lean_dec(v___x_1845_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_1949_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1861_; 
lean_inc(v___x_1831_);
v___x_1858_ = l_Lean_markAuxRecursor(v_env_1846_, v___x_1831_);
v___x_1859_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 5, v___x_1859_);
lean_ctor_set(v___x_1856_, 0, v___x_1858_);
v___x_1861_ = v___x_1856_;
goto v_reusejp_1860_;
}
else
{
lean_object* v_reuseFailAlloc_1948_; 
v_reuseFailAlloc_1948_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1948_, 0, v___x_1858_);
lean_ctor_set(v_reuseFailAlloc_1948_, 1, v_nextMacroScope_1847_);
lean_ctor_set(v_reuseFailAlloc_1948_, 2, v_ngen_1848_);
lean_ctor_set(v_reuseFailAlloc_1948_, 3, v_auxDeclNGen_1849_);
lean_ctor_set(v_reuseFailAlloc_1948_, 4, v_traceState_1850_);
lean_ctor_set(v_reuseFailAlloc_1948_, 5, v___x_1859_);
lean_ctor_set(v_reuseFailAlloc_1948_, 6, v_recordedDeps_1851_);
lean_ctor_set(v_reuseFailAlloc_1948_, 7, v_messages_1852_);
lean_ctor_set(v_reuseFailAlloc_1948_, 8, v_infoState_1853_);
lean_ctor_set(v_reuseFailAlloc_1948_, 9, v_snapshotTasks_1854_);
v___x_1861_ = v_reuseFailAlloc_1948_;
goto v_reusejp_1860_;
}
v_reusejp_1860_:
{
lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v_mctx_1864_; lean_object* v_zetaDeltaFVarIds_1865_; lean_object* v_postponed_1866_; lean_object* v_diag_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1946_; 
v___x_1862_ = lean_st_ref_put(v_a_1811_, v___x_1861_);
v___x_1863_ = lean_st_ref_take(v_a_1809_);
v_mctx_1864_ = lean_ctor_get(v___x_1863_, 0);
v_zetaDeltaFVarIds_1865_ = lean_ctor_get(v___x_1863_, 2);
v_postponed_1866_ = lean_ctor_get(v___x_1863_, 3);
v_diag_1867_ = lean_ctor_get(v___x_1863_, 4);
v_isSharedCheck_1946_ = !lean_is_exclusive(v___x_1863_);
if (v_isSharedCheck_1946_ == 0)
{
lean_object* v_unused_1947_; 
v_unused_1947_ = lean_ctor_get(v___x_1863_, 1);
lean_dec(v_unused_1947_);
v___x_1869_ = v___x_1863_;
v_isShared_1870_ = v_isSharedCheck_1946_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_diag_1867_);
lean_inc(v_postponed_1866_);
lean_inc(v_zetaDeltaFVarIds_1865_);
lean_inc(v_mctx_1864_);
lean_dec(v___x_1863_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1946_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1871_; lean_object* v___x_1873_; 
v___x_1871_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 1, v___x_1871_);
v___x_1873_ = v___x_1869_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v_mctx_1864_);
lean_ctor_set(v_reuseFailAlloc_1945_, 1, v___x_1871_);
lean_ctor_set(v_reuseFailAlloc_1945_, 2, v_zetaDeltaFVarIds_1865_);
lean_ctor_set(v_reuseFailAlloc_1945_, 3, v_postponed_1866_);
lean_ctor_set(v_reuseFailAlloc_1945_, 4, v_diag_1867_);
v___x_1873_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v_env_1876_; lean_object* v_nextMacroScope_1877_; lean_object* v_ngen_1878_; lean_object* v_auxDeclNGen_1879_; lean_object* v_traceState_1880_; lean_object* v_recordedDeps_1881_; lean_object* v_messages_1882_; lean_object* v_infoState_1883_; lean_object* v_snapshotTasks_1884_; lean_object* v___x_1886_; uint8_t v_isShared_1887_; uint8_t v_isSharedCheck_1943_; 
v___x_1874_ = lean_st_ref_put(v_a_1809_, v___x_1873_);
v___x_1875_ = lean_st_ref_take(v_a_1811_);
v_env_1876_ = lean_ctor_get(v___x_1875_, 0);
v_nextMacroScope_1877_ = lean_ctor_get(v___x_1875_, 1);
v_ngen_1878_ = lean_ctor_get(v___x_1875_, 2);
v_auxDeclNGen_1879_ = lean_ctor_get(v___x_1875_, 3);
v_traceState_1880_ = lean_ctor_get(v___x_1875_, 4);
v_recordedDeps_1881_ = lean_ctor_get(v___x_1875_, 6);
v_messages_1882_ = lean_ctor_get(v___x_1875_, 7);
v_infoState_1883_ = lean_ctor_get(v___x_1875_, 8);
v_snapshotTasks_1884_ = lean_ctor_get(v___x_1875_, 9);
v_isSharedCheck_1943_ = !lean_is_exclusive(v___x_1875_);
if (v_isSharedCheck_1943_ == 0)
{
lean_object* v_unused_1944_; 
v_unused_1944_ = lean_ctor_get(v___x_1875_, 5);
lean_dec(v_unused_1944_);
v___x_1886_ = v___x_1875_;
v_isShared_1887_ = v_isSharedCheck_1943_;
goto v_resetjp_1885_;
}
else
{
lean_inc(v_snapshotTasks_1884_);
lean_inc(v_infoState_1883_);
lean_inc(v_messages_1882_);
lean_inc(v_recordedDeps_1881_);
lean_inc(v_traceState_1880_);
lean_inc(v_auxDeclNGen_1879_);
lean_inc(v_ngen_1878_);
lean_inc(v_nextMacroScope_1877_);
lean_inc(v_env_1876_);
lean_dec(v___x_1875_);
v___x_1886_ = lean_box(0);
v_isShared_1887_ = v_isSharedCheck_1943_;
goto v_resetjp_1885_;
}
v_resetjp_1885_:
{
lean_object* v___x_1888_; lean_object* v___x_1890_; 
lean_inc(v___x_1831_);
v___x_1888_ = l_Lean_Meta_addToCompletionBlackList(v_env_1876_, v___x_1831_);
if (v_isShared_1887_ == 0)
{
lean_ctor_set(v___x_1886_, 5, v___x_1859_);
lean_ctor_set(v___x_1886_, 0, v___x_1888_);
v___x_1890_ = v___x_1886_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1942_; 
v_reuseFailAlloc_1942_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1942_, 0, v___x_1888_);
lean_ctor_set(v_reuseFailAlloc_1942_, 1, v_nextMacroScope_1877_);
lean_ctor_set(v_reuseFailAlloc_1942_, 2, v_ngen_1878_);
lean_ctor_set(v_reuseFailAlloc_1942_, 3, v_auxDeclNGen_1879_);
lean_ctor_set(v_reuseFailAlloc_1942_, 4, v_traceState_1880_);
lean_ctor_set(v_reuseFailAlloc_1942_, 5, v___x_1859_);
lean_ctor_set(v_reuseFailAlloc_1942_, 6, v_recordedDeps_1881_);
lean_ctor_set(v_reuseFailAlloc_1942_, 7, v_messages_1882_);
lean_ctor_set(v_reuseFailAlloc_1942_, 8, v_infoState_1883_);
lean_ctor_set(v_reuseFailAlloc_1942_, 9, v_snapshotTasks_1884_);
v___x_1890_ = v_reuseFailAlloc_1942_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v_mctx_1893_; lean_object* v_zetaDeltaFVarIds_1894_; lean_object* v_postponed_1895_; lean_object* v_diag_1896_; lean_object* v___x_1898_; uint8_t v_isShared_1899_; uint8_t v_isSharedCheck_1940_; 
v___x_1891_ = lean_st_ref_put(v_a_1811_, v___x_1890_);
v___x_1892_ = lean_st_ref_take(v_a_1809_);
v_mctx_1893_ = lean_ctor_get(v___x_1892_, 0);
v_zetaDeltaFVarIds_1894_ = lean_ctor_get(v___x_1892_, 2);
v_postponed_1895_ = lean_ctor_get(v___x_1892_, 3);
v_diag_1896_ = lean_ctor_get(v___x_1892_, 4);
v_isSharedCheck_1940_ = !lean_is_exclusive(v___x_1892_);
if (v_isSharedCheck_1940_ == 0)
{
lean_object* v_unused_1941_; 
v_unused_1941_ = lean_ctor_get(v___x_1892_, 1);
lean_dec(v_unused_1941_);
v___x_1898_ = v___x_1892_;
v_isShared_1899_ = v_isSharedCheck_1940_;
goto v_resetjp_1897_;
}
else
{
lean_inc(v_diag_1896_);
lean_inc(v_postponed_1895_);
lean_inc(v_zetaDeltaFVarIds_1894_);
lean_inc(v_mctx_1893_);
lean_dec(v___x_1892_);
v___x_1898_ = lean_box(0);
v_isShared_1899_ = v_isSharedCheck_1940_;
goto v_resetjp_1897_;
}
v_resetjp_1897_:
{
lean_object* v___x_1901_; 
if (v_isShared_1899_ == 0)
{
lean_ctor_set(v___x_1898_, 1, v___x_1871_);
v___x_1901_ = v___x_1898_;
goto v_reusejp_1900_;
}
else
{
lean_object* v_reuseFailAlloc_1939_; 
v_reuseFailAlloc_1939_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1939_, 0, v_mctx_1893_);
lean_ctor_set(v_reuseFailAlloc_1939_, 1, v___x_1871_);
lean_ctor_set(v_reuseFailAlloc_1939_, 2, v_zetaDeltaFVarIds_1894_);
lean_ctor_set(v_reuseFailAlloc_1939_, 3, v_postponed_1895_);
lean_ctor_set(v_reuseFailAlloc_1939_, 4, v_diag_1896_);
v___x_1901_ = v_reuseFailAlloc_1939_;
goto v_reusejp_1900_;
}
v_reusejp_1900_:
{
lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v_env_1904_; lean_object* v_nextMacroScope_1905_; lean_object* v_ngen_1906_; lean_object* v_auxDeclNGen_1907_; lean_object* v_traceState_1908_; lean_object* v_recordedDeps_1909_; lean_object* v_messages_1910_; lean_object* v_infoState_1911_; lean_object* v_snapshotTasks_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1937_; 
v___x_1902_ = lean_st_ref_put(v_a_1809_, v___x_1901_);
v___x_1903_ = lean_st_ref_take(v_a_1811_);
v_env_1904_ = lean_ctor_get(v___x_1903_, 0);
v_nextMacroScope_1905_ = lean_ctor_get(v___x_1903_, 1);
v_ngen_1906_ = lean_ctor_get(v___x_1903_, 2);
v_auxDeclNGen_1907_ = lean_ctor_get(v___x_1903_, 3);
v_traceState_1908_ = lean_ctor_get(v___x_1903_, 4);
v_recordedDeps_1909_ = lean_ctor_get(v___x_1903_, 6);
v_messages_1910_ = lean_ctor_get(v___x_1903_, 7);
v_infoState_1911_ = lean_ctor_get(v___x_1903_, 8);
v_snapshotTasks_1912_ = lean_ctor_get(v___x_1903_, 9);
v_isSharedCheck_1937_ = !lean_is_exclusive(v___x_1903_);
if (v_isSharedCheck_1937_ == 0)
{
lean_object* v_unused_1938_; 
v_unused_1938_ = lean_ctor_get(v___x_1903_, 5);
lean_dec(v_unused_1938_);
v___x_1914_ = v___x_1903_;
v_isShared_1915_ = v_isSharedCheck_1937_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_snapshotTasks_1912_);
lean_inc(v_infoState_1911_);
lean_inc(v_messages_1910_);
lean_inc(v_recordedDeps_1909_);
lean_inc(v_traceState_1908_);
lean_inc(v_auxDeclNGen_1907_);
lean_inc(v_ngen_1906_);
lean_inc(v_nextMacroScope_1905_);
lean_inc(v_env_1904_);
lean_dec(v___x_1903_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1937_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; lean_object* v___x_1918_; 
lean_inc(v___x_1831_);
v___x_1916_ = l_Lean_addProtected(v_env_1904_, v___x_1831_);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 5, v___x_1859_);
lean_ctor_set(v___x_1914_, 0, v___x_1916_);
v___x_1918_ = v___x_1914_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1936_; 
v_reuseFailAlloc_1936_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1936_, 0, v___x_1916_);
lean_ctor_set(v_reuseFailAlloc_1936_, 1, v_nextMacroScope_1905_);
lean_ctor_set(v_reuseFailAlloc_1936_, 2, v_ngen_1906_);
lean_ctor_set(v_reuseFailAlloc_1936_, 3, v_auxDeclNGen_1907_);
lean_ctor_set(v_reuseFailAlloc_1936_, 4, v_traceState_1908_);
lean_ctor_set(v_reuseFailAlloc_1936_, 5, v___x_1859_);
lean_ctor_set(v_reuseFailAlloc_1936_, 6, v_recordedDeps_1909_);
lean_ctor_set(v_reuseFailAlloc_1936_, 7, v_messages_1910_);
lean_ctor_set(v_reuseFailAlloc_1936_, 8, v_infoState_1911_);
lean_ctor_set(v_reuseFailAlloc_1936_, 9, v_snapshotTasks_1912_);
v___x_1918_ = v_reuseFailAlloc_1936_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v_mctx_1921_; lean_object* v_zetaDeltaFVarIds_1922_; lean_object* v_postponed_1923_; lean_object* v_diag_1924_; lean_object* v___x_1926_; uint8_t v_isShared_1927_; uint8_t v_isSharedCheck_1934_; 
v___x_1919_ = lean_st_ref_put(v_a_1811_, v___x_1918_);
v___x_1920_ = lean_st_ref_take(v_a_1809_);
v_mctx_1921_ = lean_ctor_get(v___x_1920_, 0);
v_zetaDeltaFVarIds_1922_ = lean_ctor_get(v___x_1920_, 2);
v_postponed_1923_ = lean_ctor_get(v___x_1920_, 3);
v_diag_1924_ = lean_ctor_get(v___x_1920_, 4);
v_isSharedCheck_1934_ = !lean_is_exclusive(v___x_1920_);
if (v_isSharedCheck_1934_ == 0)
{
lean_object* v_unused_1935_; 
v_unused_1935_ = lean_ctor_get(v___x_1920_, 1);
lean_dec(v_unused_1935_);
v___x_1926_ = v___x_1920_;
v_isShared_1927_ = v_isSharedCheck_1934_;
goto v_resetjp_1925_;
}
else
{
lean_inc(v_diag_1924_);
lean_inc(v_postponed_1923_);
lean_inc(v_zetaDeltaFVarIds_1922_);
lean_inc(v_mctx_1921_);
lean_dec(v___x_1920_);
v___x_1926_ = lean_box(0);
v_isShared_1927_ = v_isSharedCheck_1934_;
goto v_resetjp_1925_;
}
v_resetjp_1925_:
{
lean_object* v___x_1929_; 
if (v_isShared_1927_ == 0)
{
lean_ctor_set(v___x_1926_, 1, v___x_1871_);
v___x_1929_ = v___x_1926_;
goto v_reusejp_1928_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v_mctx_1921_);
lean_ctor_set(v_reuseFailAlloc_1933_, 1, v___x_1871_);
lean_ctor_set(v_reuseFailAlloc_1933_, 2, v_zetaDeltaFVarIds_1922_);
lean_ctor_set(v_reuseFailAlloc_1933_, 3, v_postponed_1923_);
lean_ctor_set(v_reuseFailAlloc_1933_, 4, v_diag_1924_);
v___x_1929_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1928_;
}
v_reusejp_1928_:
{
lean_object* v___x_1930_; 
v___x_1930_ = lean_st_ref_put(v_a_1809_, v___x_1929_);
return l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(v___x_1831_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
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
}
}
}
else
{
lean_dec(v___x_1831_);
struct lean_results_1 _res = {v___y_1843_, v___y_1844_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1953_; uint8_t v_tag_1954_; 
lean_dec(v___x_1831_);
lean_dec(v___y_1829_);
lean_dec(v_levelParams_1822_);
v_a_1953_ = lean_ctor_get(v___x_1832_, 0);
lean_inc(v_a_1953_);
lean_dec_ref_known(v___x_1832_, 1);
v_tag_1954_ = 1;
struct lean_results_1 _res = {v_a_1953_, v_tag_1954_};
return _res;
}
}
else
{
uint8_t v_tag_1955_; 
lean_dec(v_levelParams_1822_);
lean_dec(v_indName_1807_);
v_tag_1955_ = 1;
struct lean_results_1 _res = {v___y_1829_, v_tag_1955_};
return _res;
}
}
else
{
lean_object* v___x_1956_; 
lean_dec(v___x_1825_);
lean_dec_ref(v_type_1823_);
lean_dec(v_levelParams_1822_);
lean_dec(v_name_1821_);
lean_dec(v___x_1817_);
lean_dec_ref(v_val_1816_);
lean_dec(v_indName_1807_);
v___x_1956_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__2, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__2_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__2);
return l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v___x_1956_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
}
}
else
{
uint8_t v_tag_1959_; 
lean_dec(v___x_1817_);
lean_dec_ref(v_val_1816_);
lean_dec(v_indName_1807_);
v_tag_1959_ = 1;
struct lean_results_1 _res = {v___y_1819_, v_tag_1959_};
return _res;
}
}
else
{
lean_object* v___x_1960_; 
lean_dec(v___y_1814_);
lean_dec(v_indName_1807_);
v___x_1960_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__3, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__3_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__3);
return l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v___x_1960_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_);
}
}
else
{
uint8_t v_tag_1963_; 
lean_dec(v_indName_1807_);
v_tag_1963_ = 1;
struct lean_results_1 _res = {v___y_1814_, v_tag_1963_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___boxed(lean_object* v_indName_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_){
_start:
{
lean_object* v_res_1970_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim(v_indName_1964_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_);
v_res_1970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1970_, 0, _res.v0);
}
lean_dec(v_a_1968_);
lean_dec_ref(v_a_1967_);
lean_dec(v_a_1966_);
lean_dec_ref(v_a_1965_);
return v_res_1970_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1(lean_object* v___x_1971_, lean_object* v_k_1972_, lean_object* v_ctorIdx_1973_, lean_object* v_tail_1974_, lean_object* v___x_1975_, lean_object* v_as_1976_, size_t v_sz_1977_, size_t v_i_1978_, lean_object* v_bs_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg(v___x_1971_, v_k_1972_, v_ctorIdx_1973_, v_tail_1974_, v___x_1975_, v_sz_1977_, v_i_1978_, v_bs_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___boxed(lean_object* v___x_1987_, lean_object* v_k_1988_, lean_object* v_ctorIdx_1989_, lean_object* v_tail_1990_, lean_object* v___x_1991_, lean_object* v_as_1992_, lean_object* v_sz_1993_, lean_object* v_i_1994_, lean_object* v_bs_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_){
_start:
{
size_t v_sz_boxed_2001_; size_t v_i_boxed_2002_; lean_object* v_res_2003_; 
v_sz_boxed_2001_ = lean_unbox_usize(v_sz_1993_);
lean_dec(v_sz_1993_);
v_i_boxed_2002_ = lean_unbox_usize(v_i_1994_);
lean_dec(v_i_1994_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1(v___x_1987_, v_k_1988_, v_ctorIdx_1989_, v_tail_1990_, v___x_1991_, v_as_1992_, v_sz_boxed_2001_, v_i_boxed_2002_, v_bs_1995_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_);
v_res_2003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2003_, 0, _res.v0);
}
lean_dec(v___y_1999_);
lean_dec_ref(v___y_1998_);
lean_dec(v___y_1997_);
lean_dec_ref(v___y_1996_);
lean_dec_ref(v_as_1992_);
lean_dec_ref(v___x_1991_);
return v_res_2003_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1(lean_object* v___x_2004_, lean_object* v___x_2005_, lean_object* v___x_2006_, lean_object* v___x_2007_, lean_object* v___x_2008_, lean_object* v___x_2009_, lean_object* v___x_2010_, lean_object* v___f_2011_, lean_object* v___x_2012_, lean_object* v___y_2013_, uint8_t v___x_2014_, lean_object* v_h_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_){
_start:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2025_; lean_object* v___y_2026_; uint8_t v___y_2027_; 
lean_inc(v___x_2005_);
v___x_2021_ = l_Lean_mkConst(v___x_2004_, v___x_2005_);
v___x_2022_ = l_Lean_mkAppN(v___x_2021_, v___x_2006_);
lean_inc_ref(v___x_2007_);
v___x_2023_ = l_Lean_Expr_app___override(v___x_2022_, v___x_2007_);
lean_inc_ref(v___x_2008_);
v___x_2024_ = l_Lean_Expr_app___override(v___x_2023_, v___x_2008_);
v___x_2025_ = l_Lean_mkAppN(v___x_2024_, v___x_2009_);
lean_inc_ref(v_h_2015_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqSymm(v_h_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_);
v___y_2026_ = _res.v0;
v___y_2027_ = _res.v1;
}
if (v___y_2027_ == 0)
{
lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___y_2033_; uint8_t v___y_2034_; 
v___x_2028_ = l_Lean_Expr_app___override(v___x_2025_, v___y_2026_);
v___x_2029_ = l_Lean_mkConst(v___x_2010_, v___x_2005_);
lean_inc_ref(v___x_2007_);
lean_inc_ref(v___x_2006_);
v___x_2030_ = lean_array_push(v___x_2006_, v___x_2007_);
v___x_2031_ = lean_array_push(v___x_2030_, v___x_2008_);
v___x_2032_ = l_Lean_mkAppN(v___x_2029_, v___x_2031_);
lean_dec_ref(v___x_2031_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp(v___x_2032_, v___f_2011_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_);
v___y_2033_ = _res.v0;
v___y_2034_ = _res.v1;
}
if (v___y_2034_ == 0)
{
lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; uint8_t v___x_2045_; uint8_t v___x_2046_; lean_object* v___y_2047_; uint8_t v___y_2048_; 
v___x_2035_ = l_Lean_Expr_app___override(v___x_2028_, v___y_2033_);
v___x_2036_ = lean_mk_empty_array_with_capacity(v___x_2012_);
v___x_2037_ = lean_array_push(v___x_2036_, v___x_2007_);
v___x_2038_ = l_Array_append___redArg(v___x_2006_, v___x_2037_);
lean_dec_ref(v___x_2037_);
v___x_2039_ = l_Array_append___redArg(v___x_2038_, v___x_2009_);
v___x_2040_ = lean_unsigned_to_nat(2u);
v___x_2041_ = lean_mk_empty_array_with_capacity(v___x_2040_);
v___x_2042_ = lean_array_push(v___x_2041_, v_h_2015_);
v___x_2043_ = lean_array_push(v___x_2042_, v___y_2013_);
v___x_2044_ = l_Array_append___redArg(v___x_2039_, v___x_2043_);
lean_dec_ref(v___x_2043_);
v___x_2045_ = 0;
v___x_2046_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2044_, v___x_2035_, v___x_2045_, v___x_2014_, v___x_2045_, v___x_2014_, v___x_2046_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_);
v___y_2047_ = _res.v0;
v___y_2048_ = _res.v1;
}
lean_dec_ref(v___x_2044_);
struct lean_results_1 _res = {v___y_2047_, v___y_2048_};
return _res;
}
else
{
lean_dec_ref(v___x_2028_);
lean_dec_ref(v_h_2015_);
lean_dec_ref(v___y_2013_);
lean_dec_ref(v___x_2007_);
lean_dec_ref(v___x_2006_);
struct lean_results_1 _res = {v___y_2033_, v___y_2034_};
return _res;
}
}
else
{
lean_dec_ref(v___x_2025_);
lean_dec_ref(v_h_2015_);
lean_dec_ref(v___y_2013_);
lean_dec_ref(v___f_2011_);
lean_dec(v___x_2010_);
lean_dec_ref(v___x_2008_);
lean_dec_ref(v___x_2007_);
lean_dec_ref(v___x_2006_);
lean_dec(v___x_2005_);
struct lean_results_1 _res = {v___y_2026_, v___y_2027_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_2049_ = _args[0];
lean_object* v___x_2050_ = _args[1];
lean_object* v___x_2051_ = _args[2];
lean_object* v___x_2052_ = _args[3];
lean_object* v___x_2053_ = _args[4];
lean_object* v___x_2054_ = _args[5];
lean_object* v___x_2055_ = _args[6];
lean_object* v___f_2056_ = _args[7];
lean_object* v___x_2057_ = _args[8];
lean_object* v___y_2058_ = _args[9];
lean_object* v___x_2059_ = _args[10];
lean_object* v_h_2060_ = _args[11];
lean_object* v___y_2061_ = _args[12];
lean_object* v___y_2062_ = _args[13];
lean_object* v___y_2063_ = _args[14];
lean_object* v___y_2064_ = _args[15];
lean_object* v___y_2065_ = _args[16];
_start:
{
uint8_t v___x_10992__boxed_2066_; lean_object* v_res_2067_; 
v___x_10992__boxed_2066_ = lean_unbox(v___x_2059_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1(v___x_2049_, v___x_2050_, v___x_2051_, v___x_2052_, v___x_2053_, v___x_2054_, v___x_2055_, v___f_2056_, v___x_2057_, v___y_2058_, v___x_10992__boxed_2066_, v_h_2060_, v___y_2061_, v___y_2062_, v___y_2063_, v___y_2064_);
v_res_2067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2067_, 0, _res.v0);
}
lean_dec(v___y_2064_);
lean_dec_ref(v___y_2063_);
lean_dec(v___y_2062_);
lean_dec_ref(v___y_2061_);
lean_dec(v___x_2057_);
lean_dec_ref(v___x_2054_);
return v_res_2067_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0(lean_object* v___y_2068_, lean_object* v_x_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_){
_start:
{
uint8_t v_tag_2075_; 
v_tag_2075_ = 0;
struct lean_results_1 _res = {v___y_2068_, v_tag_2075_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0___boxed(lean_object* v___y_2076_, lean_object* v_x_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_){
_start:
{
lean_object* v_res_2083_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0(v___y_2076_, v_x_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_);
v_res_2083_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2083_, 0, _res.v0);
}
lean_dec(v___y_2081_);
lean_dec_ref(v___y_2080_);
lean_dec(v___y_2079_);
lean_dec_ref(v___y_2078_);
lean_dec_ref(v_x_2077_);
return v_res_2083_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2(lean_object* v___x_2084_, lean_object* v_numParams_2085_, lean_object* v___x_2086_, lean_object* v___x_2087_, lean_object* v_numIndices_2088_, lean_object* v_indName_2089_, lean_object* v_tail_2090_, lean_object* v_i_2091_, lean_object* v___x_2092_, lean_object* v___x_2093_, lean_object* v___x_2094_, uint8_t v___x_2095_, lean_object* v_xs_2096_, lean_object* v_x_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_){
_start:
{
lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v_start_2112_; lean_object* v_stop_2113_; lean_object* v___x_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; lean_object* v___y_2118_; lean_object* v___x_2132_; uint8_t v___x_2133_; 
lean_inc(v_numParams_2085_);
lean_inc_ref_n(v_xs_2096_, 2);
v___x_2103_ = l_Array_toSubarray___redArg(v_xs_2096_, v___x_2084_, v_numParams_2085_);
v___x_2104_ = lean_array_get(v___x_2086_, v_xs_2096_, v_numParams_2085_);
v___x_2105_ = lean_nat_add(v_numParams_2085_, v___x_2087_);
lean_dec(v_numParams_2085_);
v___x_2106_ = lean_nat_add(v___x_2105_, v_numIndices_2088_);
lean_inc(v___x_2106_);
v___x_2107_ = l_Array_toSubarray___redArg(v_xs_2096_, v___x_2105_, v___x_2106_);
v___x_2108_ = lean_array_get(v___x_2086_, v_xs_2096_, v___x_2106_);
v___x_2109_ = lean_nat_add(v___x_2106_, v___x_2087_);
lean_dec(v___x_2106_);
v___x_2110_ = lean_array_get_size(v_xs_2096_);
v___x_2111_ = l_Array_toSubarray___redArg(v_xs_2096_, v___x_2109_, v___x_2110_);
v_start_2112_ = lean_ctor_get(v___x_2111_, 1);
v_stop_2113_ = lean_ctor_get(v___x_2111_, 2);
v___x_2114_ = l_Subarray_copy___redArg(v___x_2103_);
v___x_2115_ = l_Subarray_copy___redArg(v___x_2107_);
v___x_2116_ = lean_array_push(v___x_2115_, v___x_2108_);
v___x_2132_ = lean_nat_sub(v_stop_2113_, v_start_2112_);
v___x_2133_ = lean_nat_dec_lt(v_i_2091_, v___x_2132_);
lean_dec(v___x_2132_);
if (v___x_2133_ == 0)
{
lean_object* v___x_2134_; 
lean_dec_ref(v___x_2111_);
v___x_2134_ = l_outOfBounds___redArg(v___x_2086_);
v___y_2118_ = v___x_2134_;
goto v___jp_2117_;
}
else
{
lean_object* v___x_2135_; 
v___x_2135_ = l_Subarray_get___redArg(v___x_2111_, v_i_2091_);
lean_dec_ref(v___x_2111_);
v___y_2118_ = v___x_2135_;
goto v___jp_2117_;
}
v___jp_2117_:
{
lean_object* v___f_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; lean_object* v___x_2124_; lean_object* v___x_2125_; lean_object* v___f_2126_; lean_object* v___y_2127_; uint8_t v___y_2128_; 
lean_inc_ref(v___y_2118_);
v___f_2119_ = lean_alloc_closure((void*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_2119_, 0, v___y_2118_);
v___x_2120_ = l_Lean_mkCtorIdxName(v_indName_2089_);
v___x_2121_ = l_Lean_mkConst(v___x_2120_, v_tail_2090_);
lean_inc_ref(v___x_2114_);
v___x_2122_ = l_Array_append___redArg(v___x_2114_, v___x_2116_);
v___x_2123_ = l_Lean_mkAppN(v___x_2121_, v___x_2122_);
lean_dec_ref(v___x_2122_);
v___x_2124_ = l_Lean_mkRawNatLit(v_i_2091_);
v___x_2125_ = lean_box(v___x_2095_);
lean_inc_ref(v___x_2124_);
v___f_2126_ = lean_alloc_closure((void*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1___boxed), 17, 11);
lean_closure_set(v___f_2126_, 0, v___x_2092_);
lean_closure_set(v___f_2126_, 1, v___x_2093_);
lean_closure_set(v___f_2126_, 2, v___x_2114_);
lean_closure_set(v___f_2126_, 3, v___x_2104_);
lean_closure_set(v___f_2126_, 4, v___x_2124_);
lean_closure_set(v___f_2126_, 5, v___x_2116_);
lean_closure_set(v___f_2126_, 6, v___x_2094_);
lean_closure_set(v___f_2126_, 7, v___f_2119_);
lean_closure_set(v___f_2126_, 8, v___x_2087_);
lean_closure_set(v___f_2126_, 9, v___y_2118_);
lean_closure_set(v___f_2126_, 10, v___x_2125_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_2123_, v___x_2124_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_);
v___y_2127_ = _res.v0;
v___y_2128_ = _res.v1;
}
if (v___y_2128_ == 0)
{
lean_object* v___x_2129_; 
v___x_2129_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1));
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_2129_, v___y_2127_, v___f_2126_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_);
}
else
{
lean_dec_ref(v___f_2126_);
struct lean_results_1 _res = {v___y_2127_, v___y_2128_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_2136_ = _args[0];
lean_object* v_numParams_2137_ = _args[1];
lean_object* v___x_2138_ = _args[2];
lean_object* v___x_2139_ = _args[3];
lean_object* v_numIndices_2140_ = _args[4];
lean_object* v_indName_2141_ = _args[5];
lean_object* v_tail_2142_ = _args[6];
lean_object* v_i_2143_ = _args[7];
lean_object* v___x_2144_ = _args[8];
lean_object* v___x_2145_ = _args[9];
lean_object* v___x_2146_ = _args[10];
lean_object* v___x_2147_ = _args[11];
lean_object* v_xs_2148_ = _args[12];
lean_object* v_x_2149_ = _args[13];
lean_object* v___y_2150_ = _args[14];
lean_object* v___y_2151_ = _args[15];
lean_object* v___y_2152_ = _args[16];
lean_object* v___y_2153_ = _args[17];
lean_object* v___y_2154_ = _args[18];
_start:
{
uint8_t v___x_11124__boxed_2155_; lean_object* v_res_2156_; 
v___x_11124__boxed_2155_ = lean_unbox(v___x_2147_);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2(v___x_2136_, v_numParams_2137_, v___x_2138_, v___x_2139_, v_numIndices_2140_, v_indName_2141_, v_tail_2142_, v_i_2143_, v___x_2144_, v___x_2145_, v___x_2146_, v___x_11124__boxed_2155_, v_xs_2148_, v_x_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_);
v_res_2156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2156_, 0, _res.v0);
}
lean_dec(v___y_2153_);
lean_dec_ref(v___y_2152_);
lean_dec(v___y_2151_);
lean_dec_ref(v___y_2150_);
lean_dec_ref(v_x_2149_);
lean_dec(v_numIndices_2140_);
lean_dec_ref(v___x_2138_);
return v_res_2156_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2158_; lean_object* v___x_2159_; 
v___x_2158_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__0));
v___x_2159_ = l_Lean_stringToMessageData(v___x_2158_);
return v___x_2159_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_2161_; lean_object* v___x_2162_; 
v___x_2161_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__2));
v___x_2162_ = l_Lean_stringToMessageData(v___x_2161_);
return v___x_2162_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_2164_; lean_object* v___x_2165_; 
v___x_2164_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__4));
v___x_2165_ = l_Lean_stringToMessageData(v___x_2164_);
return v___x_2165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg(lean_object* v_attrName_2166_, lean_object* v_declName_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_){
_start:
{
lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; uint8_t v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; 
v___x_2173_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1);
v___x_2174_ = l_Lean_MessageData_ofName(v_attrName_2166_);
v___x_2175_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2175_, 0, v___x_2173_);
lean_ctor_set(v___x_2175_, 1, v___x_2174_);
v___x_2176_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3);
v___x_2177_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2177_, 0, v___x_2175_);
lean_ctor_set(v___x_2177_, 1, v___x_2176_);
v___x_2178_ = 0;
v___x_2179_ = l_Lean_MessageData_ofConstName(v_declName_2167_, v___x_2178_);
v___x_2180_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2180_, 0, v___x_2177_);
lean_ctor_set(v___x_2180_, 1, v___x_2179_);
v___x_2181_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__5);
v___x_2182_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2182_, 0, v___x_2180_);
lean_ctor_set(v___x_2182_, 1, v___x_2181_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v___x_2182_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___boxed(lean_object* v_attrName_2185_, lean_object* v_declName_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_){
_start:
{
lean_object* v_res_2192_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg(v_attrName_2185_, v_declName_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_);
v_res_2192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2192_, 0, _res.v0);
}
lean_dec(v___y_2190_);
lean_dec_ref(v___y_2189_);
lean_dec(v___y_2188_);
lean_dec_ref(v___y_2187_);
return v_res_2192_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2194_; lean_object* v___x_2195_; 
v___x_2194_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__0));
v___x_2195_ = l_Lean_stringToMessageData(v___x_2194_);
return v___x_2195_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; 
v___x_2197_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__2));
v___x_2198_ = l_Lean_stringToMessageData(v___x_2197_);
return v___x_2198_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg(lean_object* v_attrName_2199_, lean_object* v_declName_2200_, lean_object* v_asyncPrefix_x3f_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_){
_start:
{
lean_object* v___y_2208_; 
if (!lean_is_scalar(v_asyncPrefix_x3f_2201_))
{
lean_object* v_val_2223_; lean_object* v___x_2224_; lean_object* v___x_2225_; lean_object* v___x_2226_; lean_object* v___x_2227_; lean_object* v___x_2228_; 
v_val_2223_ = lean_ctor_get(v_asyncPrefix_x3f_2201_, 0);
lean_inc(v_val_2223_);
lean_dec_ref_known(v_asyncPrefix_x3f_2201_, 1);
v___x_2224_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3);
v___x_2225_ = l_Lean_MessageData_ofName(v_val_2223_);
v___x_2226_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2226_, 0, v___x_2224_);
lean_ctor_set(v___x_2226_, 1, v___x_2225_);
v___x_2227_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3);
v___x_2228_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2228_, 0, v___x_2226_);
lean_ctor_set(v___x_2228_, 1, v___x_2227_);
v___y_2208_ = v___x_2228_;
goto v___jp_2207_;
}
else
{
lean_object* v___x_2222_; 
v___x_2222_ = l_Lean_MessageData_nil;
v___y_2208_ = v___x_2222_;
goto v___jp_2207_;
}
v___jp_2207_:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; lean_object* v___x_2213_; uint8_t v___x_2214_; lean_object* v___x_2215_; lean_object* v___x_2216_; lean_object* v___x_2217_; lean_object* v___x_2218_; lean_object* v___x_2219_; 
v___x_2209_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1);
v___x_2210_ = l_Lean_MessageData_ofName(v_attrName_2199_);
v___x_2211_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2211_, 0, v___x_2209_);
lean_ctor_set(v___x_2211_, 1, v___x_2210_);
v___x_2212_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3);
v___x_2213_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2213_, 0, v___x_2211_);
lean_ctor_set(v___x_2213_, 1, v___x_2212_);
v___x_2214_ = 0;
v___x_2215_ = l_Lean_MessageData_ofConstName(v_declName_2200_, v___x_2214_);
v___x_2216_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2216_, 0, v___x_2213_);
lean_ctor_set(v___x_2216_, 1, v___x_2215_);
v___x_2217_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1);
v___x_2218_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2218_, 0, v___x_2216_);
lean_ctor_set(v___x_2218_, 1, v___x_2217_);
v___x_2219_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2219_, 0, v___x_2218_);
lean_ctor_set(v___x_2219_, 1, v___y_2208_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v___x_2219_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___boxed(lean_object* v_attrName_2229_, lean_object* v_declName_2230_, lean_object* v_asyncPrefix_x3f_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_){
_start:
{
lean_object* v_res_2237_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg(v_attrName_2229_, v_declName_2230_, v_asyncPrefix_x3f_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
v_res_2237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2237_, 0, _res.v0);
}
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec(v___y_2233_);
lean_dec_ref(v___y_2232_);
return v_res_2237_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0___lam__0(lean_object* v_addEntryFn_2238_, lean_object* v_decl_2239_, lean_object* v_s_2240_){
_start:
{
lean_object* v_importedEntries_2241_; lean_object* v_state_2242_; lean_object* v___x_2244_; uint8_t v_isShared_2245_; uint8_t v_isSharedCheck_2250_; 
v_importedEntries_2241_ = lean_ctor_get(v_s_2240_, 0);
v_state_2242_ = lean_ctor_get(v_s_2240_, 1);
v_isSharedCheck_2250_ = !lean_is_exclusive(v_s_2240_);
if (v_isSharedCheck_2250_ == 0)
{
v___x_2244_ = v_s_2240_;
v_isShared_2245_ = v_isSharedCheck_2250_;
goto v_resetjp_2243_;
}
else
{
lean_inc(v_state_2242_);
lean_inc(v_importedEntries_2241_);
lean_dec(v_s_2240_);
v___x_2244_ = lean_box(0);
v_isShared_2245_ = v_isSharedCheck_2250_;
goto v_resetjp_2243_;
}
v_resetjp_2243_:
{
lean_object* v_state_2246_; lean_object* v___x_2248_; 
v_state_2246_ = lean_apply_2(v_addEntryFn_2238_, v_state_2242_, v_decl_2239_);
if (v_isShared_2245_ == 0)
{
lean_ctor_set(v___x_2244_, 1, v_state_2246_);
v___x_2248_ = v___x_2244_;
goto v_reusejp_2247_;
}
else
{
lean_object* v_reuseFailAlloc_2249_; 
v_reuseFailAlloc_2249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2249_, 0, v_importedEntries_2241_);
lean_ctor_set(v_reuseFailAlloc_2249_, 1, v_state_2246_);
v___x_2248_ = v_reuseFailAlloc_2249_;
goto v_reusejp_2247_;
}
v_reusejp_2247_:
{
return v___x_2248_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0(lean_object* v_attr_2251_, lean_object* v_decl_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_){
_start:
{
lean_object* v___y_2259_; lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v___y_2262_; lean_object* v___y_2263_; lean_object* v___y_2264_; lean_object* v___y_2265_; lean_object* v___y_2266_; lean_object* v___y_2267_; lean_object* v___y_2268_; lean_object* v___y_2269_; lean_object* v___y_2291_; lean_object* v___y_2292_; lean_object* v___x_2313_; lean_object* v_env_2314_; lean_object* v___y_2316_; lean_object* v___y_2317_; lean_object* v___y_2318_; lean_object* v___y_2319_; lean_object* v___x_2330_; 
v___x_2313_ = lean_st_ref_get(v___y_2256_);
v_env_2314_ = lean_ctor_get(v___x_2313_, 0);
lean_inc_ref(v_env_2314_);
lean_dec(v___x_2313_);
v___x_2330_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2314_, v_decl_2252_);
if (!lean_is_scalar(v___x_2330_))
{
lean_object* v_attr_2331_; lean_object* v_toAttributeImplCore_2332_; lean_object* v_name_2333_; 
lean_dec_ref_known(v___x_2330_, 1);
lean_dec_ref(v_env_2314_);
v_attr_2331_ = lean_ctor_get(v_attr_2251_, 0);
lean_inc_ref(v_attr_2331_);
lean_dec_ref(v_attr_2251_);
v_toAttributeImplCore_2332_ = lean_ctor_get(v_attr_2331_, 0);
lean_inc_ref(v_toAttributeImplCore_2332_);
lean_dec_ref(v_attr_2331_);
v_name_2333_ = lean_ctor_get(v_toAttributeImplCore_2332_, 1);
lean_inc(v_name_2333_);
lean_dec_ref(v_toAttributeImplCore_2332_);
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg(v_name_2333_, v_decl_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_);
}
else
{
v___y_2316_ = v___y_2253_;
v___y_2317_ = v___y_2254_;
v___y_2318_ = v___y_2255_;
v___y_2319_ = v___y_2256_;
goto v___jp_2315_;
}
v___jp_2258_:
{
lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v_mctx_2274_; lean_object* v_zetaDeltaFVarIds_2275_; lean_object* v_postponed_2276_; lean_object* v_diag_2277_; lean_object* v___x_2279_; uint8_t v_isShared_2280_; uint8_t v_isSharedCheck_2288_; 
v___x_2270_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
v___x_2271_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2271_, 0, v___y_2269_);
lean_ctor_set(v___x_2271_, 1, v___y_2260_);
lean_ctor_set(v___x_2271_, 2, v___y_2264_);
lean_ctor_set(v___x_2271_, 3, v___y_2263_);
lean_ctor_set(v___x_2271_, 4, v___y_2261_);
lean_ctor_set(v___x_2271_, 5, v___x_2270_);
lean_ctor_set(v___x_2271_, 6, v___y_2267_);
lean_ctor_set(v___x_2271_, 7, v___y_2266_);
lean_ctor_set(v___x_2271_, 8, v___y_2262_);
lean_ctor_set(v___x_2271_, 9, v___y_2259_);
v___x_2272_ = lean_st_ref_put(v___y_2265_, v___x_2271_);
v___x_2273_ = lean_st_ref_take(v___y_2268_);
v_mctx_2274_ = lean_ctor_get(v___x_2273_, 0);
v_zetaDeltaFVarIds_2275_ = lean_ctor_get(v___x_2273_, 2);
v_postponed_2276_ = lean_ctor_get(v___x_2273_, 3);
v_diag_2277_ = lean_ctor_get(v___x_2273_, 4);
v_isSharedCheck_2288_ = !lean_is_exclusive(v___x_2273_);
if (v_isSharedCheck_2288_ == 0)
{
lean_object* v_unused_2289_; 
v_unused_2289_ = lean_ctor_get(v___x_2273_, 1);
lean_dec(v_unused_2289_);
v___x_2279_ = v___x_2273_;
v_isShared_2280_ = v_isSharedCheck_2288_;
goto v_resetjp_2278_;
}
else
{
lean_inc(v_diag_2277_);
lean_inc(v_postponed_2276_);
lean_inc(v_zetaDeltaFVarIds_2275_);
lean_inc(v_mctx_2274_);
lean_dec(v___x_2273_);
v___x_2279_ = lean_box(0);
v_isShared_2280_ = v_isSharedCheck_2288_;
goto v_resetjp_2278_;
}
v_resetjp_2278_:
{
lean_object* v___x_2281_; lean_object* v___x_2282_; lean_object* v___x_2284_; 
v___x_2281_ = lean_box(0);
v___x_2282_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_2280_ == 0)
{
lean_ctor_set(v___x_2279_, 1, v___x_2282_);
v___x_2284_ = v___x_2279_;
goto v_reusejp_2283_;
}
else
{
lean_object* v_reuseFailAlloc_2287_; 
v_reuseFailAlloc_2287_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2287_, 0, v_mctx_2274_);
lean_ctor_set(v_reuseFailAlloc_2287_, 1, v___x_2282_);
lean_ctor_set(v_reuseFailAlloc_2287_, 2, v_zetaDeltaFVarIds_2275_);
lean_ctor_set(v_reuseFailAlloc_2287_, 3, v_postponed_2276_);
lean_ctor_set(v_reuseFailAlloc_2287_, 4, v_diag_2277_);
v___x_2284_ = v_reuseFailAlloc_2287_;
goto v_reusejp_2283_;
}
v_reusejp_2283_:
{
lean_object* v___x_2285_; uint8_t v_tag_2286_; 
v___x_2285_ = lean_st_ref_put(v___y_2268_, v___x_2284_);
v_tag_2286_ = 0;
struct lean_results_1 _res = {v___x_2281_, v_tag_2286_};
return _res;
}
}
}
v___jp_2290_:
{
lean_object* v___x_2293_; lean_object* v_ext_2294_; lean_object* v_toEnvExtension_2295_; lean_object* v_env_2296_; lean_object* v_nextMacroScope_2297_; lean_object* v_ngen_2298_; lean_object* v_auxDeclNGen_2299_; lean_object* v_traceState_2300_; lean_object* v_recordedDeps_2301_; lean_object* v_messages_2302_; lean_object* v_infoState_2303_; lean_object* v_snapshotTasks_2304_; lean_object* v_addEntryFn_2305_; lean_object* v_asyncMode_2306_; uint8_t v_logWrites_2307_; lean_object* v___f_2308_; uint8_t v___x_2309_; 
v___x_2293_ = lean_st_ref_take(v___y_2292_);
v_ext_2294_ = lean_ctor_get(v_attr_2251_, 1);
lean_inc_ref(v_ext_2294_);
lean_dec_ref(v_attr_2251_);
v_toEnvExtension_2295_ = lean_ctor_get(v_ext_2294_, 0);
lean_inc_ref(v_toEnvExtension_2295_);
v_env_2296_ = lean_ctor_get(v___x_2293_, 0);
lean_inc_ref(v_env_2296_);
v_nextMacroScope_2297_ = lean_ctor_get(v___x_2293_, 1);
lean_inc(v_nextMacroScope_2297_);
v_ngen_2298_ = lean_ctor_get(v___x_2293_, 2);
lean_inc_ref(v_ngen_2298_);
v_auxDeclNGen_2299_ = lean_ctor_get(v___x_2293_, 3);
lean_inc_ref(v_auxDeclNGen_2299_);
v_traceState_2300_ = lean_ctor_get(v___x_2293_, 4);
lean_inc_ref(v_traceState_2300_);
v_recordedDeps_2301_ = lean_ctor_get(v___x_2293_, 6);
lean_inc_ref(v_recordedDeps_2301_);
v_messages_2302_ = lean_ctor_get(v___x_2293_, 7);
lean_inc_ref(v_messages_2302_);
v_infoState_2303_ = lean_ctor_get(v___x_2293_, 8);
lean_inc_ref(v_infoState_2303_);
v_snapshotTasks_2304_ = lean_ctor_get(v___x_2293_, 9);
lean_inc_ref(v_snapshotTasks_2304_);
lean_dec(v___x_2293_);
v_addEntryFn_2305_ = lean_ctor_get(v_ext_2294_, 3);
lean_inc(v_addEntryFn_2305_);
lean_dec_ref(v_ext_2294_);
v_asyncMode_2306_ = lean_ctor_get(v_toEnvExtension_2295_, 2);
lean_inc(v_asyncMode_2306_);
v_logWrites_2307_ = lean_ctor_get_uint8(v_toEnvExtension_2295_, sizeof(void*)*6);
lean_inc(v_decl_2252_);
v___f_2308_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0___lam__0), 3, 2);
lean_closure_set(v___f_2308_, 0, v_addEntryFn_2305_);
lean_closure_set(v___f_2308_, 1, v_decl_2252_);
v___x_2309_ = 1;
if (v_logWrites_2307_ == 0)
{
lean_object* v___x_2310_; 
v___x_2310_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2295_, v_env_2296_, v___f_2308_, v_asyncMode_2306_, v_decl_2252_, v___x_2309_);
lean_dec(v_asyncMode_2306_);
v___y_2259_ = v_snapshotTasks_2304_;
v___y_2260_ = v_nextMacroScope_2297_;
v___y_2261_ = v_traceState_2300_;
v___y_2262_ = v_infoState_2303_;
v___y_2263_ = v_auxDeclNGen_2299_;
v___y_2264_ = v_ngen_2298_;
v___y_2265_ = v___y_2292_;
v___y_2266_ = v_messages_2302_;
v___y_2267_ = v_recordedDeps_2301_;
v___y_2268_ = v___y_2291_;
v___y_2269_ = v___x_2310_;
goto v___jp_2258_;
}
else
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
lean_inc_ref(v_toEnvExtension_2295_);
v___x_2311_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2295_, v_env_2296_);
lean_dec_ref(v_env_2296_);
v___x_2312_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2295_, v___x_2311_, v___f_2308_, v_asyncMode_2306_, v_decl_2252_, v___x_2309_);
lean_dec(v_asyncMode_2306_);
v___y_2259_ = v_snapshotTasks_2304_;
v___y_2260_ = v_nextMacroScope_2297_;
v___y_2261_ = v_traceState_2300_;
v___y_2262_ = v_infoState_2303_;
v___y_2263_ = v_auxDeclNGen_2299_;
v___y_2264_ = v_ngen_2298_;
v___y_2265_ = v___y_2292_;
v___y_2266_ = v_messages_2302_;
v___y_2267_ = v_recordedDeps_2301_;
v___y_2268_ = v___y_2291_;
v___y_2269_ = v___x_2312_;
goto v___jp_2258_;
}
}
v___jp_2315_:
{
lean_object* v_ext_2320_; lean_object* v_toEnvExtension_2321_; lean_object* v_attr_2322_; lean_object* v_asyncMode_2323_; uint8_t v___x_2324_; 
v_ext_2320_ = lean_ctor_get(v_attr_2251_, 1);
v_toEnvExtension_2321_ = lean_ctor_get(v_ext_2320_, 0);
v_attr_2322_ = lean_ctor_get(v_attr_2251_, 0);
v_asyncMode_2323_ = lean_ctor_get(v_toEnvExtension_2321_, 2);
lean_inc(v_decl_2252_);
lean_inc_ref(v_env_2314_);
v___x_2324_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2314_, v_decl_2252_, v_asyncMode_2323_);
if (v___x_2324_ == 0)
{
lean_object* v_toAttributeImplCore_2325_; lean_object* v_name_2326_; lean_object* v___x_2327_; 
lean_inc_ref(v_attr_2322_);
lean_dec_ref(v_attr_2251_);
v_toAttributeImplCore_2325_ = lean_ctor_get(v_attr_2322_, 0);
lean_inc_ref(v_toAttributeImplCore_2325_);
lean_dec_ref(v_attr_2322_);
v_name_2326_ = lean_ctor_get(v_toAttributeImplCore_2325_, 1);
lean_inc(v_name_2326_);
lean_dec_ref(v_toAttributeImplCore_2325_);
v___x_2327_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2314_);
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg(v_name_2326_, v_decl_2252_, v___x_2327_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_);
}
else
{
lean_dec_ref(v_env_2314_);
v___y_2291_ = v___y_2317_;
v___y_2292_ = v___y_2319_;
goto v___jp_2290_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0___boxed(lean_object* v_attr_2336_, lean_object* v_decl_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_){
_start:
{
lean_object* v_res_2343_; 
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0(v_attr_2336_, v_decl_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_);
v_res_2343_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2343_, 0, _res.v0);
}
lean_dec(v___y_2341_);
lean_dec_ref(v___y_2340_);
lean_dec(v___y_2339_);
lean_dec_ref(v___y_2338_);
return v_res_2343_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg(lean_object* v_val_2344_, lean_object* v_indName_2345_, lean_object* v_tail_2346_, lean_object* v___x_2347_, lean_object* v___x_2348_, lean_object* v___x_2349_, lean_object* v_a_2350_, lean_object* v_range_2351_, lean_object* v_b_2352_, lean_object* v_i_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_){
_start:
{
lean_object* v_stop_2359_; lean_object* v_step_2360_; uint8_t v___x_2361_; 
v_stop_2359_ = lean_ctor_get(v_range_2351_, 1);
v_step_2360_ = lean_ctor_get(v_range_2351_, 2);
v___x_2361_ = lean_nat_dec_lt(v_i_2353_, v_stop_2359_);
if (v___x_2361_ == 0)
{
uint8_t v_tag_2362_; 
lean_dec(v_i_2353_);
lean_dec_ref(v_a_2350_);
lean_dec(v___x_2349_);
lean_dec(v___x_2348_);
lean_dec(v___x_2347_);
lean_dec(v_tail_2346_);
lean_dec(v_indName_2345_);
lean_dec_ref(v_val_2344_);
v_tag_2362_ = 0;
struct lean_results_1 _res = {v_b_2352_, v_tag_2362_};
return _res;
}
else
{
lean_object* v_numParams_2363_; lean_object* v_numIndices_2364_; lean_object* v_ctors_2365_; lean_object* v_levelParams_2366_; lean_object* v_type_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___f_2374_; lean_object* v___x_2375_; lean_object* v___x_2376_; uint8_t v___x_2377_; lean_object* v___y_2378_; uint8_t v___y_2379_; 
v_numParams_2363_ = lean_ctor_get(v_val_2344_, 1);
v_numIndices_2364_ = lean_ctor_get(v_val_2344_, 2);
v_ctors_2365_ = lean_ctor_get(v_val_2344_, 4);
v_levelParams_2366_ = lean_ctor_get(v_a_2350_, 1);
v_type_2367_ = lean_ctor_get(v_a_2350_, 2);
v___x_2368_ = lean_unsigned_to_nat(0u);
v___x_2369_ = l_Lean_instInhabitedExpr;
v___x_2370_ = lean_unsigned_to_nat(1u);
v___x_2371_ = lean_box(0);
v___x_2372_ = lean_box(0);
v___x_2373_ = lean_box(v___x_2361_);
lean_inc(v___x_2349_);
lean_inc(v___x_2348_);
lean_inc(v___x_2347_);
lean_inc_n(v_i_2353_, 2);
lean_inc(v_tail_2346_);
lean_inc_n(v_indName_2345_, 2);
lean_inc(v_numIndices_2364_);
lean_inc(v_numParams_2363_);
v___f_2374_ = lean_alloc_closure((void*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2___boxed), 19, 12);
lean_closure_set(v___f_2374_, 0, v___x_2368_);
lean_closure_set(v___f_2374_, 1, v_numParams_2363_);
lean_closure_set(v___f_2374_, 2, v___x_2369_);
lean_closure_set(v___f_2374_, 3, v___x_2370_);
lean_closure_set(v___f_2374_, 4, v_numIndices_2364_);
lean_closure_set(v___f_2374_, 5, v_indName_2345_);
lean_closure_set(v___f_2374_, 6, v_tail_2346_);
lean_closure_set(v___f_2374_, 7, v_i_2353_);
lean_closure_set(v___f_2374_, 8, v___x_2347_);
lean_closure_set(v___f_2374_, 9, v___x_2348_);
lean_closure_set(v___f_2374_, 10, v___x_2349_);
lean_closure_set(v___f_2374_, 11, v___x_2373_);
v___x_2375_ = l_List_get_x21Internal___redArg(v___x_2371_, v_ctors_2365_, v_i_2353_);
v___x_2376_ = l_Lean_mkConstructorElimName(v_indName_2345_, v___x_2375_);
v___x_2377_ = 0;
lean_inc_ref(v_type_2367_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_type_2367_, v___f_2374_, v___x_2377_, v___y_2354_, v___y_2355_, v___y_2356_, v___y_2357_);
v___y_2378_ = _res.v0;
v___y_2379_ = _res.v1;
}
if (v___y_2379_ == 0)
{
lean_object* v___x_2380_; 
lean_inc(v___y_2378_);
v___x_2380_ = lean_infer_type(v___y_2378_, v___y_2354_, v___y_2355_, v___y_2356_, v___y_2357_);
if (lean_ptr_tag(v___x_2380_) == 0)
{
lean_object* v_a_2381_; lean_object* v___x_2383_; uint8_t v_isShared_2384_; uint8_t v_isSharedCheck_2539_; 
v_a_2381_ = lean_ctor_get(v___x_2380_, 0);
v_isSharedCheck_2539_ = !lean_is_exclusive(v___x_2380_);
if (v_isSharedCheck_2539_ == 0)
{
v___x_2383_ = v___x_2380_;
v_isShared_2384_ = v_isSharedCheck_2539_;
goto v_resetjp_2382_;
}
else
{
lean_inc(v_a_2381_);
lean_dec(v___x_2380_);
v___x_2383_ = lean_box(0);
v_isShared_2384_ = v_isSharedCheck_2539_;
goto v_resetjp_2382_;
}
v_resetjp_2382_:
{
lean_object* v___x_2385_; lean_object* v___y_2386_; uint8_t v___y_2387_; lean_object* v___x_2389_; 
v___x_2385_ = lean_box(1);
lean_inc(v_levelParams_2366_);
lean_inc(v___x_2376_);
{
struct lean_results_1 _res = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(v___x_2376_, v_levelParams_2366_, v_a_2381_, v___y_2378_, v___x_2385_, v___y_2357_);
v___y_2386_ = _res.v0;
v___y_2387_ = _res.v1;
}
if (v_isShared_2384_ == 0)
{
lean_ctor_set_tag(v___x_2383_, 1);
lean_ctor_set(v___x_2383_, 0, v___y_2386_);
v___x_2389_ = v___x_2383_;
goto v_reusejp_2388_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v___y_2386_);
v___x_2389_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2388_;
}
v_reusejp_2388_:
{
lean_object* v___y_2390_; uint8_t v___y_2391_; 
{
struct lean_results_1 _res = l_Lean_addAndCompile(v___x_2389_, v___x_2361_, v___x_2377_, v___y_2356_, v___y_2357_);
v___y_2390_ = _res.v0;
v___y_2391_ = _res.v1;
}
if (v___y_2391_ == 0)
{
lean_object* v___x_2392_; lean_object* v_env_2393_; lean_object* v_nextMacroScope_2394_; lean_object* v_ngen_2395_; lean_object* v_auxDeclNGen_2396_; lean_object* v_traceState_2397_; lean_object* v_recordedDeps_2398_; lean_object* v_messages_2399_; lean_object* v_infoState_2400_; lean_object* v_snapshotTasks_2401_; lean_object* v___x_2403_; uint8_t v_isShared_2404_; uint8_t v_isSharedCheck_2536_; 
lean_dec(v___y_2390_);
v___x_2392_ = lean_st_ref_take(v___y_2357_);
v_env_2393_ = lean_ctor_get(v___x_2392_, 0);
v_nextMacroScope_2394_ = lean_ctor_get(v___x_2392_, 1);
v_ngen_2395_ = lean_ctor_get(v___x_2392_, 2);
v_auxDeclNGen_2396_ = lean_ctor_get(v___x_2392_, 3);
v_traceState_2397_ = lean_ctor_get(v___x_2392_, 4);
v_recordedDeps_2398_ = lean_ctor_get(v___x_2392_, 6);
v_messages_2399_ = lean_ctor_get(v___x_2392_, 7);
v_infoState_2400_ = lean_ctor_get(v___x_2392_, 8);
v_snapshotTasks_2401_ = lean_ctor_get(v___x_2392_, 9);
v_isSharedCheck_2536_ = !lean_is_exclusive(v___x_2392_);
if (v_isSharedCheck_2536_ == 0)
{
lean_object* v_unused_2537_; 
v_unused_2537_ = lean_ctor_get(v___x_2392_, 5);
lean_dec(v_unused_2537_);
v___x_2403_ = v___x_2392_;
v_isShared_2404_ = v_isSharedCheck_2536_;
goto v_resetjp_2402_;
}
else
{
lean_inc(v_snapshotTasks_2401_);
lean_inc(v_infoState_2400_);
lean_inc(v_messages_2399_);
lean_inc(v_recordedDeps_2398_);
lean_inc(v_traceState_2397_);
lean_inc(v_auxDeclNGen_2396_);
lean_inc(v_ngen_2395_);
lean_inc(v_nextMacroScope_2394_);
lean_inc(v_env_2393_);
lean_dec(v___x_2392_);
v___x_2403_ = lean_box(0);
v_isShared_2404_ = v_isSharedCheck_2536_;
goto v_resetjp_2402_;
}
v_resetjp_2402_:
{
lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2408_; 
lean_inc(v___x_2376_);
v___x_2405_ = l_Lean_markAuxRecursor(v_env_2393_, v___x_2376_);
v___x_2406_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
if (v_isShared_2404_ == 0)
{
lean_ctor_set(v___x_2403_, 5, v___x_2406_);
lean_ctor_set(v___x_2403_, 0, v___x_2405_);
v___x_2408_ = v___x_2403_;
goto v_reusejp_2407_;
}
else
{
lean_object* v_reuseFailAlloc_2535_; 
v_reuseFailAlloc_2535_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2535_, 0, v___x_2405_);
lean_ctor_set(v_reuseFailAlloc_2535_, 1, v_nextMacroScope_2394_);
lean_ctor_set(v_reuseFailAlloc_2535_, 2, v_ngen_2395_);
lean_ctor_set(v_reuseFailAlloc_2535_, 3, v_auxDeclNGen_2396_);
lean_ctor_set(v_reuseFailAlloc_2535_, 4, v_traceState_2397_);
lean_ctor_set(v_reuseFailAlloc_2535_, 5, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2535_, 6, v_recordedDeps_2398_);
lean_ctor_set(v_reuseFailAlloc_2535_, 7, v_messages_2399_);
lean_ctor_set(v_reuseFailAlloc_2535_, 8, v_infoState_2400_);
lean_ctor_set(v_reuseFailAlloc_2535_, 9, v_snapshotTasks_2401_);
v___x_2408_ = v_reuseFailAlloc_2535_;
goto v_reusejp_2407_;
}
v_reusejp_2407_:
{
lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v_mctx_2411_; lean_object* v_zetaDeltaFVarIds_2412_; lean_object* v_postponed_2413_; lean_object* v_diag_2414_; lean_object* v___x_2416_; uint8_t v_isShared_2417_; uint8_t v_isSharedCheck_2533_; 
v___x_2409_ = lean_st_ref_put(v___y_2357_, v___x_2408_);
v___x_2410_ = lean_st_ref_take(v___y_2355_);
v_mctx_2411_ = lean_ctor_get(v___x_2410_, 0);
v_zetaDeltaFVarIds_2412_ = lean_ctor_get(v___x_2410_, 2);
v_postponed_2413_ = lean_ctor_get(v___x_2410_, 3);
v_diag_2414_ = lean_ctor_get(v___x_2410_, 4);
v_isSharedCheck_2533_ = !lean_is_exclusive(v___x_2410_);
if (v_isSharedCheck_2533_ == 0)
{
lean_object* v_unused_2534_; 
v_unused_2534_ = lean_ctor_get(v___x_2410_, 1);
lean_dec(v_unused_2534_);
v___x_2416_ = v___x_2410_;
v_isShared_2417_ = v_isSharedCheck_2533_;
goto v_resetjp_2415_;
}
else
{
lean_inc(v_diag_2414_);
lean_inc(v_postponed_2413_);
lean_inc(v_zetaDeltaFVarIds_2412_);
lean_inc(v_mctx_2411_);
lean_dec(v___x_2410_);
v___x_2416_ = lean_box(0);
v_isShared_2417_ = v_isSharedCheck_2533_;
goto v_resetjp_2415_;
}
v_resetjp_2415_:
{
lean_object* v___x_2418_; lean_object* v___x_2420_; 
v___x_2418_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_2417_ == 0)
{
lean_ctor_set(v___x_2416_, 1, v___x_2418_);
v___x_2420_ = v___x_2416_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2532_; 
v_reuseFailAlloc_2532_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2532_, 0, v_mctx_2411_);
lean_ctor_set(v_reuseFailAlloc_2532_, 1, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2532_, 2, v_zetaDeltaFVarIds_2412_);
lean_ctor_set(v_reuseFailAlloc_2532_, 3, v_postponed_2413_);
lean_ctor_set(v_reuseFailAlloc_2532_, 4, v_diag_2414_);
v___x_2420_ = v_reuseFailAlloc_2532_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
lean_object* v___x_2421_; lean_object* v___x_2422_; lean_object* v_env_2423_; lean_object* v_nextMacroScope_2424_; lean_object* v_ngen_2425_; lean_object* v_auxDeclNGen_2426_; lean_object* v_traceState_2427_; lean_object* v_recordedDeps_2428_; lean_object* v_messages_2429_; lean_object* v_infoState_2430_; lean_object* v_snapshotTasks_2431_; lean_object* v___x_2433_; uint8_t v_isShared_2434_; uint8_t v_isSharedCheck_2530_; 
v___x_2421_ = lean_st_ref_put(v___y_2355_, v___x_2420_);
v___x_2422_ = lean_st_ref_take(v___y_2357_);
v_env_2423_ = lean_ctor_get(v___x_2422_, 0);
v_nextMacroScope_2424_ = lean_ctor_get(v___x_2422_, 1);
v_ngen_2425_ = lean_ctor_get(v___x_2422_, 2);
v_auxDeclNGen_2426_ = lean_ctor_get(v___x_2422_, 3);
v_traceState_2427_ = lean_ctor_get(v___x_2422_, 4);
v_recordedDeps_2428_ = lean_ctor_get(v___x_2422_, 6);
v_messages_2429_ = lean_ctor_get(v___x_2422_, 7);
v_infoState_2430_ = lean_ctor_get(v___x_2422_, 8);
v_snapshotTasks_2431_ = lean_ctor_get(v___x_2422_, 9);
v_isSharedCheck_2530_ = !lean_is_exclusive(v___x_2422_);
if (v_isSharedCheck_2530_ == 0)
{
lean_object* v_unused_2531_; 
v_unused_2531_ = lean_ctor_get(v___x_2422_, 5);
lean_dec(v_unused_2531_);
v___x_2433_ = v___x_2422_;
v_isShared_2434_ = v_isSharedCheck_2530_;
goto v_resetjp_2432_;
}
else
{
lean_inc(v_snapshotTasks_2431_);
lean_inc(v_infoState_2430_);
lean_inc(v_messages_2429_);
lean_inc(v_recordedDeps_2428_);
lean_inc(v_traceState_2427_);
lean_inc(v_auxDeclNGen_2426_);
lean_inc(v_ngen_2425_);
lean_inc(v_nextMacroScope_2424_);
lean_inc(v_env_2423_);
lean_dec(v___x_2422_);
v___x_2433_ = lean_box(0);
v_isShared_2434_ = v_isSharedCheck_2530_;
goto v_resetjp_2432_;
}
v_resetjp_2432_:
{
lean_object* v___x_2435_; lean_object* v___x_2437_; 
lean_inc(v___x_2376_);
v___x_2435_ = l_Lean_markSparseCasesOn(v_env_2423_, v___x_2376_);
if (v_isShared_2434_ == 0)
{
lean_ctor_set(v___x_2433_, 5, v___x_2406_);
lean_ctor_set(v___x_2433_, 0, v___x_2435_);
v___x_2437_ = v___x_2433_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v___x_2435_);
lean_ctor_set(v_reuseFailAlloc_2529_, 1, v_nextMacroScope_2424_);
lean_ctor_set(v_reuseFailAlloc_2529_, 2, v_ngen_2425_);
lean_ctor_set(v_reuseFailAlloc_2529_, 3, v_auxDeclNGen_2426_);
lean_ctor_set(v_reuseFailAlloc_2529_, 4, v_traceState_2427_);
lean_ctor_set(v_reuseFailAlloc_2529_, 5, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2529_, 6, v_recordedDeps_2428_);
lean_ctor_set(v_reuseFailAlloc_2529_, 7, v_messages_2429_);
lean_ctor_set(v_reuseFailAlloc_2529_, 8, v_infoState_2430_);
lean_ctor_set(v_reuseFailAlloc_2529_, 9, v_snapshotTasks_2431_);
v___x_2437_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
lean_object* v___x_2438_; lean_object* v___x_2439_; lean_object* v_mctx_2440_; lean_object* v_zetaDeltaFVarIds_2441_; lean_object* v_postponed_2442_; lean_object* v_diag_2443_; lean_object* v___x_2445_; uint8_t v_isShared_2446_; uint8_t v_isSharedCheck_2527_; 
v___x_2438_ = lean_st_ref_put(v___y_2357_, v___x_2437_);
v___x_2439_ = lean_st_ref_take(v___y_2355_);
v_mctx_2440_ = lean_ctor_get(v___x_2439_, 0);
v_zetaDeltaFVarIds_2441_ = lean_ctor_get(v___x_2439_, 2);
v_postponed_2442_ = lean_ctor_get(v___x_2439_, 3);
v_diag_2443_ = lean_ctor_get(v___x_2439_, 4);
v_isSharedCheck_2527_ = !lean_is_exclusive(v___x_2439_);
if (v_isSharedCheck_2527_ == 0)
{
lean_object* v_unused_2528_; 
v_unused_2528_ = lean_ctor_get(v___x_2439_, 1);
lean_dec(v_unused_2528_);
v___x_2445_ = v___x_2439_;
v_isShared_2446_ = v_isSharedCheck_2527_;
goto v_resetjp_2444_;
}
else
{
lean_inc(v_diag_2443_);
lean_inc(v_postponed_2442_);
lean_inc(v_zetaDeltaFVarIds_2441_);
lean_inc(v_mctx_2440_);
lean_dec(v___x_2439_);
v___x_2445_ = lean_box(0);
v_isShared_2446_ = v_isSharedCheck_2527_;
goto v_resetjp_2444_;
}
v_resetjp_2444_:
{
lean_object* v___x_2448_; 
if (v_isShared_2446_ == 0)
{
lean_ctor_set(v___x_2445_, 1, v___x_2418_);
v___x_2448_ = v___x_2445_;
goto v_reusejp_2447_;
}
else
{
lean_object* v_reuseFailAlloc_2526_; 
v_reuseFailAlloc_2526_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2526_, 0, v_mctx_2440_);
lean_ctor_set(v_reuseFailAlloc_2526_, 1, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2526_, 2, v_zetaDeltaFVarIds_2441_);
lean_ctor_set(v_reuseFailAlloc_2526_, 3, v_postponed_2442_);
lean_ctor_set(v_reuseFailAlloc_2526_, 4, v_diag_2443_);
v___x_2448_ = v_reuseFailAlloc_2526_;
goto v_reusejp_2447_;
}
v_reusejp_2447_:
{
lean_object* v___x_2449_; lean_object* v___x_2450_; lean_object* v_env_2451_; lean_object* v_nextMacroScope_2452_; lean_object* v_ngen_2453_; lean_object* v_auxDeclNGen_2454_; lean_object* v_traceState_2455_; lean_object* v_recordedDeps_2456_; lean_object* v_messages_2457_; lean_object* v_infoState_2458_; lean_object* v_snapshotTasks_2459_; lean_object* v___x_2461_; uint8_t v_isShared_2462_; uint8_t v_isSharedCheck_2524_; 
v___x_2449_ = lean_st_ref_put(v___y_2355_, v___x_2448_);
v___x_2450_ = lean_st_ref_take(v___y_2357_);
v_env_2451_ = lean_ctor_get(v___x_2450_, 0);
v_nextMacroScope_2452_ = lean_ctor_get(v___x_2450_, 1);
v_ngen_2453_ = lean_ctor_get(v___x_2450_, 2);
v_auxDeclNGen_2454_ = lean_ctor_get(v___x_2450_, 3);
v_traceState_2455_ = lean_ctor_get(v___x_2450_, 4);
v_recordedDeps_2456_ = lean_ctor_get(v___x_2450_, 6);
v_messages_2457_ = lean_ctor_get(v___x_2450_, 7);
v_infoState_2458_ = lean_ctor_get(v___x_2450_, 8);
v_snapshotTasks_2459_ = lean_ctor_get(v___x_2450_, 9);
v_isSharedCheck_2524_ = !lean_is_exclusive(v___x_2450_);
if (v_isSharedCheck_2524_ == 0)
{
lean_object* v_unused_2525_; 
v_unused_2525_ = lean_ctor_get(v___x_2450_, 5);
lean_dec(v_unused_2525_);
v___x_2461_ = v___x_2450_;
v_isShared_2462_ = v_isSharedCheck_2524_;
goto v_resetjp_2460_;
}
else
{
lean_inc(v_snapshotTasks_2459_);
lean_inc(v_infoState_2458_);
lean_inc(v_messages_2457_);
lean_inc(v_recordedDeps_2456_);
lean_inc(v_traceState_2455_);
lean_inc(v_auxDeclNGen_2454_);
lean_inc(v_ngen_2453_);
lean_inc(v_nextMacroScope_2452_);
lean_inc(v_env_2451_);
lean_dec(v___x_2450_);
v___x_2461_ = lean_box(0);
v_isShared_2462_ = v_isSharedCheck_2524_;
goto v_resetjp_2460_;
}
v_resetjp_2460_:
{
lean_object* v___x_2463_; lean_object* v___x_2465_; 
lean_inc(v___x_2376_);
v___x_2463_ = l_Lean_Meta_addToCompletionBlackList(v_env_2451_, v___x_2376_);
if (v_isShared_2462_ == 0)
{
lean_ctor_set(v___x_2461_, 5, v___x_2406_);
lean_ctor_set(v___x_2461_, 0, v___x_2463_);
v___x_2465_ = v___x_2461_;
goto v_reusejp_2464_;
}
else
{
lean_object* v_reuseFailAlloc_2523_; 
v_reuseFailAlloc_2523_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2523_, 0, v___x_2463_);
lean_ctor_set(v_reuseFailAlloc_2523_, 1, v_nextMacroScope_2452_);
lean_ctor_set(v_reuseFailAlloc_2523_, 2, v_ngen_2453_);
lean_ctor_set(v_reuseFailAlloc_2523_, 3, v_auxDeclNGen_2454_);
lean_ctor_set(v_reuseFailAlloc_2523_, 4, v_traceState_2455_);
lean_ctor_set(v_reuseFailAlloc_2523_, 5, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2523_, 6, v_recordedDeps_2456_);
lean_ctor_set(v_reuseFailAlloc_2523_, 7, v_messages_2457_);
lean_ctor_set(v_reuseFailAlloc_2523_, 8, v_infoState_2458_);
lean_ctor_set(v_reuseFailAlloc_2523_, 9, v_snapshotTasks_2459_);
v___x_2465_ = v_reuseFailAlloc_2523_;
goto v_reusejp_2464_;
}
v_reusejp_2464_:
{
lean_object* v___x_2466_; lean_object* v___x_2467_; lean_object* v_mctx_2468_; lean_object* v_zetaDeltaFVarIds_2469_; lean_object* v_postponed_2470_; lean_object* v_diag_2471_; lean_object* v___x_2473_; uint8_t v_isShared_2474_; uint8_t v_isSharedCheck_2521_; 
v___x_2466_ = lean_st_ref_put(v___y_2357_, v___x_2465_);
v___x_2467_ = lean_st_ref_take(v___y_2355_);
v_mctx_2468_ = lean_ctor_get(v___x_2467_, 0);
v_zetaDeltaFVarIds_2469_ = lean_ctor_get(v___x_2467_, 2);
v_postponed_2470_ = lean_ctor_get(v___x_2467_, 3);
v_diag_2471_ = lean_ctor_get(v___x_2467_, 4);
v_isSharedCheck_2521_ = !lean_is_exclusive(v___x_2467_);
if (v_isSharedCheck_2521_ == 0)
{
lean_object* v_unused_2522_; 
v_unused_2522_ = lean_ctor_get(v___x_2467_, 1);
lean_dec(v_unused_2522_);
v___x_2473_ = v___x_2467_;
v_isShared_2474_ = v_isSharedCheck_2521_;
goto v_resetjp_2472_;
}
else
{
lean_inc(v_diag_2471_);
lean_inc(v_postponed_2470_);
lean_inc(v_zetaDeltaFVarIds_2469_);
lean_inc(v_mctx_2468_);
lean_dec(v___x_2467_);
v___x_2473_ = lean_box(0);
v_isShared_2474_ = v_isSharedCheck_2521_;
goto v_resetjp_2472_;
}
v_resetjp_2472_:
{
lean_object* v___x_2476_; 
if (v_isShared_2474_ == 0)
{
lean_ctor_set(v___x_2473_, 1, v___x_2418_);
v___x_2476_ = v___x_2473_;
goto v_reusejp_2475_;
}
else
{
lean_object* v_reuseFailAlloc_2520_; 
v_reuseFailAlloc_2520_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2520_, 0, v_mctx_2468_);
lean_ctor_set(v_reuseFailAlloc_2520_, 1, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2520_, 2, v_zetaDeltaFVarIds_2469_);
lean_ctor_set(v_reuseFailAlloc_2520_, 3, v_postponed_2470_);
lean_ctor_set(v_reuseFailAlloc_2520_, 4, v_diag_2471_);
v___x_2476_ = v_reuseFailAlloc_2520_;
goto v_reusejp_2475_;
}
v_reusejp_2475_:
{
lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v_env_2479_; lean_object* v_nextMacroScope_2480_; lean_object* v_ngen_2481_; lean_object* v_auxDeclNGen_2482_; lean_object* v_traceState_2483_; lean_object* v_recordedDeps_2484_; lean_object* v_messages_2485_; lean_object* v_infoState_2486_; lean_object* v_snapshotTasks_2487_; lean_object* v___x_2489_; uint8_t v_isShared_2490_; uint8_t v_isSharedCheck_2518_; 
v___x_2477_ = lean_st_ref_put(v___y_2355_, v___x_2476_);
v___x_2478_ = lean_st_ref_take(v___y_2357_);
v_env_2479_ = lean_ctor_get(v___x_2478_, 0);
v_nextMacroScope_2480_ = lean_ctor_get(v___x_2478_, 1);
v_ngen_2481_ = lean_ctor_get(v___x_2478_, 2);
v_auxDeclNGen_2482_ = lean_ctor_get(v___x_2478_, 3);
v_traceState_2483_ = lean_ctor_get(v___x_2478_, 4);
v_recordedDeps_2484_ = lean_ctor_get(v___x_2478_, 6);
v_messages_2485_ = lean_ctor_get(v___x_2478_, 7);
v_infoState_2486_ = lean_ctor_get(v___x_2478_, 8);
v_snapshotTasks_2487_ = lean_ctor_get(v___x_2478_, 9);
v_isSharedCheck_2518_ = !lean_is_exclusive(v___x_2478_);
if (v_isSharedCheck_2518_ == 0)
{
lean_object* v_unused_2519_; 
v_unused_2519_ = lean_ctor_get(v___x_2478_, 5);
lean_dec(v_unused_2519_);
v___x_2489_ = v___x_2478_;
v_isShared_2490_ = v_isSharedCheck_2518_;
goto v_resetjp_2488_;
}
else
{
lean_inc(v_snapshotTasks_2487_);
lean_inc(v_infoState_2486_);
lean_inc(v_messages_2485_);
lean_inc(v_recordedDeps_2484_);
lean_inc(v_traceState_2483_);
lean_inc(v_auxDeclNGen_2482_);
lean_inc(v_ngen_2481_);
lean_inc(v_nextMacroScope_2480_);
lean_inc(v_env_2479_);
lean_dec(v___x_2478_);
v___x_2489_ = lean_box(0);
v_isShared_2490_ = v_isSharedCheck_2518_;
goto v_resetjp_2488_;
}
v_resetjp_2488_:
{
lean_object* v___x_2491_; lean_object* v___x_2493_; 
lean_inc(v___x_2376_);
v___x_2491_ = l_Lean_addProtected(v_env_2479_, v___x_2376_);
if (v_isShared_2490_ == 0)
{
lean_ctor_set(v___x_2489_, 5, v___x_2406_);
lean_ctor_set(v___x_2489_, 0, v___x_2491_);
v___x_2493_ = v___x_2489_;
goto v_reusejp_2492_;
}
else
{
lean_object* v_reuseFailAlloc_2517_; 
v_reuseFailAlloc_2517_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2517_, 0, v___x_2491_);
lean_ctor_set(v_reuseFailAlloc_2517_, 1, v_nextMacroScope_2480_);
lean_ctor_set(v_reuseFailAlloc_2517_, 2, v_ngen_2481_);
lean_ctor_set(v_reuseFailAlloc_2517_, 3, v_auxDeclNGen_2482_);
lean_ctor_set(v_reuseFailAlloc_2517_, 4, v_traceState_2483_);
lean_ctor_set(v_reuseFailAlloc_2517_, 5, v___x_2406_);
lean_ctor_set(v_reuseFailAlloc_2517_, 6, v_recordedDeps_2484_);
lean_ctor_set(v_reuseFailAlloc_2517_, 7, v_messages_2485_);
lean_ctor_set(v_reuseFailAlloc_2517_, 8, v_infoState_2486_);
lean_ctor_set(v_reuseFailAlloc_2517_, 9, v_snapshotTasks_2487_);
v___x_2493_ = v_reuseFailAlloc_2517_;
goto v_reusejp_2492_;
}
v_reusejp_2492_:
{
lean_object* v___x_2494_; lean_object* v___x_2495_; lean_object* v_mctx_2496_; lean_object* v_zetaDeltaFVarIds_2497_; lean_object* v_postponed_2498_; lean_object* v_diag_2499_; lean_object* v___x_2501_; uint8_t v_isShared_2502_; uint8_t v_isSharedCheck_2515_; 
v___x_2494_ = lean_st_ref_put(v___y_2357_, v___x_2493_);
v___x_2495_ = lean_st_ref_take(v___y_2355_);
v_mctx_2496_ = lean_ctor_get(v___x_2495_, 0);
v_zetaDeltaFVarIds_2497_ = lean_ctor_get(v___x_2495_, 2);
v_postponed_2498_ = lean_ctor_get(v___x_2495_, 3);
v_diag_2499_ = lean_ctor_get(v___x_2495_, 4);
v_isSharedCheck_2515_ = !lean_is_exclusive(v___x_2495_);
if (v_isSharedCheck_2515_ == 0)
{
lean_object* v_unused_2516_; 
v_unused_2516_ = lean_ctor_get(v___x_2495_, 1);
lean_dec(v_unused_2516_);
v___x_2501_ = v___x_2495_;
v_isShared_2502_ = v_isSharedCheck_2515_;
goto v_resetjp_2500_;
}
else
{
lean_inc(v_diag_2499_);
lean_inc(v_postponed_2498_);
lean_inc(v_zetaDeltaFVarIds_2497_);
lean_inc(v_mctx_2496_);
lean_dec(v___x_2495_);
v___x_2501_ = lean_box(0);
v_isShared_2502_ = v_isSharedCheck_2515_;
goto v_resetjp_2500_;
}
v_resetjp_2500_:
{
lean_object* v___x_2504_; 
if (v_isShared_2502_ == 0)
{
lean_ctor_set(v___x_2501_, 1, v___x_2418_);
v___x_2504_ = v___x_2501_;
goto v_reusejp_2503_;
}
else
{
lean_object* v_reuseFailAlloc_2514_; 
v_reuseFailAlloc_2514_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2514_, 0, v_mctx_2496_);
lean_ctor_set(v_reuseFailAlloc_2514_, 1, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2514_, 2, v_zetaDeltaFVarIds_2497_);
lean_ctor_set(v_reuseFailAlloc_2514_, 3, v_postponed_2498_);
lean_ctor_set(v_reuseFailAlloc_2514_, 4, v_diag_2499_);
v___x_2504_ = v_reuseFailAlloc_2514_;
goto v_reusejp_2503_;
}
v_reusejp_2503_:
{
lean_object* v___x_2505_; lean_object* v___x_2506_; lean_object* v___y_2507_; uint8_t v___y_2508_; 
v___x_2505_ = lean_st_ref_put(v___y_2355_, v___x_2504_);
v___x_2506_ = l_Lean_Elab_Term_elabAsElim;
lean_inc(v___x_2376_);
{
struct lean_results_1 _res = l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0(v___x_2506_, v___x_2376_, v___y_2354_, v___y_2355_, v___y_2356_, v___y_2357_);
v___y_2507_ = _res.v0;
v___y_2508_ = _res.v1;
}
if (v___y_2508_ == 0)
{
lean_object* v___y_2509_; uint8_t v___y_2510_; lean_object* v___x_2511_; 
lean_dec(v___y_2507_);
{
struct lean_results_1 _res = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(v___x_2376_, v___y_2354_, v___y_2355_, v___y_2356_, v___y_2357_);
v___y_2509_ = _res.v0;
v___y_2510_ = _res.v1;
}
lean_dec(v___y_2509_);
v___x_2511_ = lean_nat_add(v_i_2353_, v_step_2360_);
lean_dec(v_i_2353_);
v_b_2352_ = v___x_2372_;
v_i_2353_ = v___x_2511_;
goto _start;
}
else
{
lean_dec(v___x_2376_);
lean_dec(v_i_2353_);
lean_dec_ref(v_a_2350_);
lean_dec(v___x_2349_);
lean_dec(v___x_2348_);
lean_dec(v___x_2347_);
lean_dec(v_tail_2346_);
lean_dec(v_indName_2345_);
lean_dec_ref(v_val_2344_);
struct lean_results_1 _res = {v___y_2507_, v___y_2508_};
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
}
}
}
}
}
}
}
}
else
{
lean_dec(v___x_2376_);
lean_dec(v_i_2353_);
lean_dec_ref(v_a_2350_);
lean_dec(v___x_2349_);
lean_dec(v___x_2348_);
lean_dec(v___x_2347_);
lean_dec(v_tail_2346_);
lean_dec(v_indName_2345_);
lean_dec_ref(v_val_2344_);
struct lean_results_1 _res = {v___y_2390_, v___y_2391_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2540_; uint8_t v_tag_2541_; 
lean_dec(v___y_2378_);
lean_dec(v___x_2376_);
lean_dec(v_i_2353_);
lean_dec_ref(v_a_2350_);
lean_dec(v___x_2349_);
lean_dec(v___x_2348_);
lean_dec(v___x_2347_);
lean_dec(v_tail_2346_);
lean_dec(v_indName_2345_);
lean_dec_ref(v_val_2344_);
v_a_2540_ = lean_ctor_get(v___x_2380_, 0);
lean_inc(v_a_2540_);
lean_dec_ref_known(v___x_2380_, 1);
v_tag_2541_ = 1;
struct lean_results_1 _res = {v_a_2540_, v_tag_2541_};
return _res;
}
}
else
{
uint8_t v_tag_2542_; 
lean_dec(v___x_2376_);
lean_dec(v_i_2353_);
lean_dec_ref(v_a_2350_);
lean_dec(v___x_2349_);
lean_dec(v___x_2348_);
lean_dec(v___x_2347_);
lean_dec(v_tail_2346_);
lean_dec(v_indName_2345_);
lean_dec_ref(v_val_2344_);
v_tag_2542_ = 1;
struct lean_results_1 _res = {v___y_2378_, v_tag_2542_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___boxed(lean_object* v_val_2543_, lean_object* v_indName_2544_, lean_object* v_tail_2545_, lean_object* v___x_2546_, lean_object* v___x_2547_, lean_object* v___x_2548_, lean_object* v_a_2549_, lean_object* v_range_2550_, lean_object* v_b_2551_, lean_object* v_i_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_){
_start:
{
lean_object* v_res_2558_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg(v_val_2543_, v_indName_2544_, v_tail_2545_, v___x_2546_, v___x_2547_, v___x_2548_, v_a_2549_, v_range_2550_, v_b_2551_, v_i_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_);
v_res_2558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2558_, 0, _res.v0);
}
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
lean_dec_ref(v_range_2550_);
return v_res_2558_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1(void){
_start:
{
lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; lean_object* v___x_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; 
v___x_2560_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__1));
v___x_2561_ = lean_unsigned_to_nat(58u);
v___x_2562_ = lean_unsigned_to_nat(170u);
v___x_2563_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__0));
v___x_2564_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_2565_ = l_mkPanicMessageWithDecl(v___x_2564_, v___x_2563_, v___x_2562_, v___x_2561_, v___x_2560_);
return v___x_2565_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2(void){
_start:
{
lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; 
v___x_2566_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_2567_ = lean_unsigned_to_nat(60u);
v___x_2568_ = lean_unsigned_to_nat(167u);
v___x_2569_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__0));
v___x_2570_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_2571_ = l_mkPanicMessageWithDecl(v___x_2570_, v___x_2569_, v___x_2568_, v___x_2567_, v___x_2566_);
return v___x_2571_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim(lean_object* v_indName_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_){
_start:
{
lean_object* v___y_2578_; uint8_t v___y_2579_; 
lean_inc(v_indName_2572_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_indName_2572_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
v___y_2578_ = _res.v0;
v___y_2579_ = _res.v1;
}
if (v___y_2579_ == 0)
{
if (lean_obj_tag(v___y_2578_) == 5)
{
lean_object* v_val_2580_; lean_object* v___x_2581_; lean_object* v___y_2582_; uint8_t v___y_2583_; 
v_val_2580_ = lean_ctor_get(v___y_2578_, 0);
lean_inc_ref(v_val_2580_);
lean_dec_ref_known(v___y_2578_, 1);
lean_inc(v_indName_2572_);
v___x_2581_ = l_Lean_mkCasesOnName(v_indName_2572_);
lean_inc(v___x_2581_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(v___x_2581_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
v___y_2582_ = _res.v0;
v___y_2583_ = _res.v1;
}
if (v___y_2583_ == 0)
{
lean_object* v_levelParams_2584_; lean_object* v___x_2586_; uint8_t v_isShared_2587_; uint8_t v_isSharedCheck_2609_; 
v_levelParams_2584_ = lean_ctor_get(v___y_2582_, 1);
v_isSharedCheck_2609_ = !lean_is_exclusive(v___y_2582_);
if (v_isSharedCheck_2609_ == 0)
{
lean_object* v_unused_2610_; lean_object* v_unused_2611_; 
v_unused_2610_ = lean_ctor_get(v___y_2582_, 2);
lean_dec(v_unused_2610_);
v_unused_2611_ = lean_ctor_get(v___y_2582_, 0);
lean_dec(v_unused_2611_);
v___x_2586_ = v___y_2582_;
v_isShared_2587_ = v_isSharedCheck_2609_;
goto v_resetjp_2585_;
}
else
{
lean_inc(v_levelParams_2584_);
lean_dec(v___y_2582_);
v___x_2586_ = lean_box(0);
v_isShared_2587_ = v_isSharedCheck_2609_;
goto v_resetjp_2585_;
}
v_resetjp_2585_:
{
lean_object* v___x_2588_; lean_object* v___x_2589_; 
v___x_2588_ = lean_box(0);
v___x_2589_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__0(v_levelParams_2584_, v___x_2588_);
if (lean_obj_tag(v___x_2589_) == 1)
{
lean_object* v_tail_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___y_2593_; uint8_t v___y_2594_; 
v_tail_2590_ = lean_ctor_get(v___x_2589_, 1);
lean_inc(v_tail_2590_);
lean_inc_n(v_indName_2572_, 2);
v___x_2591_ = l_Lean_mkCtorElimName(v_indName_2572_);
v___x_2592_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName(v_indName_2572_);
{
struct lean_results_1 _res = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(v___x_2581_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
v___y_2593_ = _res.v0;
v___y_2594_ = _res.v1;
}
if (v___y_2594_ == 0)
{
lean_object* v___x_2595_; lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___x_2599_; 
v___x_2595_ = lean_unsigned_to_nat(0u);
v___x_2596_ = l_Lean_InductiveVal_numCtors(v_val_2580_);
v___x_2597_ = lean_unsigned_to_nat(1u);
if (v_isShared_2587_ == 0)
{
lean_ctor_set(v___x_2586_, 2, v___x_2597_);
lean_ctor_set(v___x_2586_, 1, v___x_2596_);
lean_ctor_set(v___x_2586_, 0, v___x_2595_);
v___x_2599_ = v___x_2586_;
goto v_reusejp_2598_;
}
else
{
lean_object* v_reuseFailAlloc_2604_; 
v_reuseFailAlloc_2604_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2604_, 0, v___x_2595_);
lean_ctor_set(v_reuseFailAlloc_2604_, 1, v___x_2596_);
lean_ctor_set(v_reuseFailAlloc_2604_, 2, v___x_2597_);
v___x_2599_ = v_reuseFailAlloc_2604_;
goto v_reusejp_2598_;
}
v_reusejp_2598_:
{
lean_object* v___x_2600_; lean_object* v___y_2601_; uint8_t v___y_2602_; 
v___x_2600_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg(v_val_2580_, v_indName_2572_, v_tail_2590_, v___x_2591_, v___x_2589_, v___x_2592_, v___y_2593_, v___x_2599_, v___x_2600_, v___x_2595_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
v___y_2601_ = _res.v0;
v___y_2602_ = _res.v1;
}
lean_dec_ref(v___x_2599_);
if (v___y_2602_ == 0)
{
uint8_t v_tag_2603_; 
lean_dec(v___y_2601_);
v_tag_2603_ = 0;
struct lean_results_1 _res = {v___x_2600_, v_tag_2603_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2601_, v___y_2602_};
return _res;
}
}
}
else
{
uint8_t v_tag_2605_; 
lean_dec(v___x_2592_);
lean_dec(v___x_2591_);
lean_dec_ref_known(v___x_2589_, 2);
lean_dec(v_tail_2590_);
lean_del_object(v___x_2586_);
lean_dec_ref(v_val_2580_);
lean_dec(v_indName_2572_);
v_tag_2605_ = 1;
struct lean_results_1 _res = {v___y_2593_, v_tag_2605_};
return _res;
}
}
else
{
lean_object* v___x_2606_; 
lean_dec(v___x_2589_);
lean_del_object(v___x_2586_);
lean_dec(v___x_2581_);
lean_dec_ref(v_val_2580_);
lean_dec(v_indName_2572_);
v___x_2606_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1);
return l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v___x_2606_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
}
}
}
else
{
uint8_t v_tag_2612_; 
lean_dec(v___x_2581_);
lean_dec_ref(v_val_2580_);
lean_dec(v_indName_2572_);
v_tag_2612_ = 1;
struct lean_results_1 _res = {v___y_2582_, v_tag_2612_};
return _res;
}
}
else
{
lean_object* v___x_2613_; 
lean_dec(v___y_2578_);
lean_dec(v_indName_2572_);
v___x_2613_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2);
return l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v___x_2613_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_);
}
}
else
{
uint8_t v_tag_2616_; 
lean_dec(v_indName_2572_);
v_tag_2616_ = 1;
struct lean_results_1 _res = {v___y_2578_, v_tag_2616_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___boxed(lean_object* v_indName_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_){
_start:
{
lean_object* v_res_2623_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim(v_indName_2617_, v_a_2618_, v_a_2619_, v_a_2620_, v_a_2621_);
v_res_2623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2623_, 0, _res.v0);
}
lean_dec(v_a_2621_);
lean_dec_ref(v_a_2620_);
lean_dec(v_a_2619_);
lean_dec_ref(v_a_2618_);
return v_res_2623_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1(lean_object* v_val_2624_, lean_object* v_indName_2625_, lean_object* v_tail_2626_, lean_object* v___x_2627_, lean_object* v___x_2628_, lean_object* v___x_2629_, lean_object* v_a_2630_, lean_object* v_range_2631_, lean_object* v_b_2632_, lean_object* v_i_2633_, lean_object* v_hs_2634_, lean_object* v_hl_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_){
_start:
{
return l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg(v_val_2624_, v_indName_2625_, v_tail_2626_, v___x_2627_, v___x_2628_, v___x_2629_, v_a_2630_, v_range_2631_, v_b_2632_, v_i_2633_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___boxed(lean_object** _args){
lean_object* v_val_2643_ = _args[0];
lean_object* v_indName_2644_ = _args[1];
lean_object* v_tail_2645_ = _args[2];
lean_object* v___x_2646_ = _args[3];
lean_object* v___x_2647_ = _args[4];
lean_object* v___x_2648_ = _args[5];
lean_object* v_a_2649_ = _args[6];
lean_object* v_range_2650_ = _args[7];
lean_object* v_b_2651_ = _args[8];
lean_object* v_i_2652_ = _args[9];
lean_object* v_hs_2653_ = _args[10];
lean_object* v_hl_2654_ = _args[11];
lean_object* v___y_2655_ = _args[12];
lean_object* v___y_2656_ = _args[13];
lean_object* v___y_2657_ = _args[14];
lean_object* v___y_2658_ = _args[15];
lean_object* v___y_2659_ = _args[16];
_start:
{
lean_object* v_res_2660_; 
{
struct lean_results_1 _res = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1(v_val_2643_, v_indName_2644_, v_tail_2645_, v___x_2646_, v___x_2647_, v___x_2648_, v_a_2649_, v_range_2650_, v_b_2651_, v_i_2652_, v_hs_2653_, v_hl_2654_, v___y_2655_, v___y_2656_, v___y_2657_, v___y_2658_);
v_res_2660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2660_, 0, _res.v0);
}
lean_dec(v___y_2658_);
lean_dec_ref(v___y_2657_);
lean_dec(v___y_2656_);
lean_dec_ref(v___y_2655_);
lean_dec_ref(v_range_2650_);
return v_res_2660_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0(lean_object* v_00_u03b1_2661_, lean_object* v_attrName_2662_, lean_object* v_declName_2663_, lean_object* v_asyncPrefix_x3f_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_){
_start:
{
return l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg(v_attrName_2662_, v_declName_2663_, v_asyncPrefix_x3f_2664_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2672_, lean_object* v_attrName_2673_, lean_object* v_declName_2674_, lean_object* v_asyncPrefix_x3f_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_){
_start:
{
lean_object* v_res_2681_; 
{
struct lean_results_1 _res = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0(v_00_u03b1_2672_, v_attrName_2673_, v_declName_2674_, v_asyncPrefix_x3f_2675_, v___y_2676_, v___y_2677_, v___y_2678_, v___y_2679_);
v_res_2681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2681_, 0, _res.v0);
}
lean_dec(v___y_2679_);
lean_dec_ref(v___y_2678_);
lean_dec(v___y_2677_);
lean_dec_ref(v___y_2676_);
return v_res_2681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1(lean_object* v_00_u03b1_2682_, lean_object* v_attrName_2683_, lean_object* v_declName_2684_, lean_object* v___y_2685_, lean_object* v___y_2686_, lean_object* v___y_2687_, lean_object* v___y_2688_){
_start:
{
return l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg(v_attrName_2683_, v_declName_2684_, v___y_2685_, v___y_2686_, v___y_2687_, v___y_2688_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2692_, lean_object* v_attrName_2693_, lean_object* v_declName_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_){
_start:
{
lean_object* v_res_2700_; 
{
struct lean_results_1 _res = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1(v_00_u03b1_2692_, v_attrName_2693_, v_declName_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_);
v_res_2700_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2700_, 0, _res.v0);
}
lean_dec(v___y_2698_);
lean_dec_ref(v___y_2697_);
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
return v_res_2700_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorElim___lam__0(lean_object* v_indName_2701_, lean_object* v___y_2702_, lean_object* v___y_2703_, lean_object* v___y_2704_, lean_object* v___y_2705_){
_start:
{
lean_object* v___y_2707_; uint8_t v___y_2708_; 
lean_inc(v_indName_2701_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType(v_indName_2701_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v___y_2707_ = _res.v0;
v___y_2708_ = _res.v1;
}
if (v___y_2708_ == 0)
{
lean_object* v___y_2709_; uint8_t v___y_2710_; 
lean_dec(v___y_2707_);
lean_inc(v_indName_2701_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim(v_indName_2701_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
v___y_2709_ = _res.v0;
v___y_2710_ = _res.v1;
}
if (v___y_2710_ == 0)
{
lean_dec(v___y_2709_);
return l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim(v_indName_2701_, v___y_2702_, v___y_2703_, v___y_2704_, v___y_2705_);
}
else
{
lean_dec(v_indName_2701_);
struct lean_results_1 _res = {v___y_2709_, v___y_2710_};
return _res;
}
}
else
{
lean_dec(v_indName_2701_);
struct lean_results_1 _res = {v___y_2707_, v___y_2708_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorElim___lam__0___boxed(lean_object* v_indName_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_){
_start:
{
lean_object* v_res_2719_; 
{
struct lean_results_1 _res = l_Lean_mkCtorElim___lam__0(v_indName_2713_, v___y_2714_, v___y_2715_, v___y_2716_, v___y_2717_);
v_res_2719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2719_, 0, _res.v0);
}
lean_dec(v___y_2717_);
lean_dec_ref(v___y_2716_);
lean_dec(v___y_2715_);
lean_dec_ref(v___y_2714_);
return v_res_2719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0(lean_object* v_declName_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
lean_object* v___y_2726_; uint8_t v___y_2727_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_declName_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_);
v___y_2726_ = _res.v0;
v___y_2727_ = _res.v1;
}
if (v___y_2727_ == 0)
{
if (lean_obj_tag(v___y_2726_) == 5)
{
lean_object* v_val_2728_; uint8_t v_hasLargeElim_2729_; uint8_t v_tag_2730_; lean_object* v___x_2731_; 
v_val_2728_ = lean_ctor_get(v___y_2726_, 0);
lean_inc_ref(v_val_2728_);
lean_dec_ref_known(v___y_2726_, 1);
v_hasLargeElim_2729_ = lean_ctor_get_uint8(v_val_2728_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_2728_);
v_tag_2730_ = 0;
v___x_2731_ = lean_box(v_hasLargeElim_2729_);
struct lean_results_1 _res = {v___x_2731_, v_tag_2730_};
return _res;
}
else
{
uint8_t v___x_2732_; uint8_t v_tag_2733_; lean_object* v___x_2734_; 
lean_dec(v___y_2726_);
v___x_2732_ = 0;
v_tag_2733_ = 0;
v___x_2734_ = lean_box(v___x_2732_);
struct lean_results_1 _res = {v___x_2734_, v_tag_2733_};
return _res;
}
}
else
{
uint8_t v_tag_2735_; 
v_tag_2735_ = 1;
struct lean_results_1 _res = {v___y_2726_, v_tag_2735_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0___boxed(lean_object* v_declName_2736_, lean_object* v___y_2737_, lean_object* v___y_2738_, lean_object* v___y_2739_, lean_object* v___y_2740_, lean_object* v___y_2741_){
_start:
{
lean_object* v_res_2742_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0(v_declName_2736_, v___y_2737_, v___y_2738_, v___y_2739_, v___y_2740_);
v_res_2742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2742_, 0, _res.v0);
}
lean_dec(v___y_2740_);
lean_dec_ref(v___y_2739_);
lean_dec(v___y_2738_);
lean_dec_ref(v___y_2737_);
return v_res_2742_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0(lean_object* v___y_2743_, uint8_t v_isExporting_2744_, lean_object* v___x_2745_, lean_object* v___y_2746_, lean_object* v___x_2747_, lean_object* v_a_x3f_2748_){
_start:
{
lean_object* v___x_2750_; lean_object* v_env_2751_; lean_object* v_nextMacroScope_2752_; lean_object* v_ngen_2753_; lean_object* v_auxDeclNGen_2754_; lean_object* v_traceState_2755_; lean_object* v_recordedDeps_2756_; lean_object* v_messages_2757_; lean_object* v_infoState_2758_; lean_object* v_snapshotTasks_2759_; lean_object* v___x_2761_; uint8_t v_isShared_2762_; uint8_t v_isSharedCheck_2784_; 
v___x_2750_ = lean_st_ref_take(v___y_2743_);
v_env_2751_ = lean_ctor_get(v___x_2750_, 0);
v_nextMacroScope_2752_ = lean_ctor_get(v___x_2750_, 1);
v_ngen_2753_ = lean_ctor_get(v___x_2750_, 2);
v_auxDeclNGen_2754_ = lean_ctor_get(v___x_2750_, 3);
v_traceState_2755_ = lean_ctor_get(v___x_2750_, 4);
v_recordedDeps_2756_ = lean_ctor_get(v___x_2750_, 6);
v_messages_2757_ = lean_ctor_get(v___x_2750_, 7);
v_infoState_2758_ = lean_ctor_get(v___x_2750_, 8);
v_snapshotTasks_2759_ = lean_ctor_get(v___x_2750_, 9);
v_isSharedCheck_2784_ = !lean_is_exclusive(v___x_2750_);
if (v_isSharedCheck_2784_ == 0)
{
lean_object* v_unused_2785_; 
v_unused_2785_ = lean_ctor_get(v___x_2750_, 5);
lean_dec(v_unused_2785_);
v___x_2761_ = v___x_2750_;
v_isShared_2762_ = v_isSharedCheck_2784_;
goto v_resetjp_2760_;
}
else
{
lean_inc(v_snapshotTasks_2759_);
lean_inc(v_infoState_2758_);
lean_inc(v_messages_2757_);
lean_inc(v_recordedDeps_2756_);
lean_inc(v_traceState_2755_);
lean_inc(v_auxDeclNGen_2754_);
lean_inc(v_ngen_2753_);
lean_inc(v_nextMacroScope_2752_);
lean_inc(v_env_2751_);
lean_dec(v___x_2750_);
v___x_2761_ = lean_box(0);
v_isShared_2762_ = v_isSharedCheck_2784_;
goto v_resetjp_2760_;
}
v_resetjp_2760_:
{
lean_object* v___x_2763_; lean_object* v___x_2765_; 
v___x_2763_ = l_Lean_Environment_setExporting(v_env_2751_, v_isExporting_2744_);
if (v_isShared_2762_ == 0)
{
lean_ctor_set(v___x_2761_, 5, v___x_2745_);
lean_ctor_set(v___x_2761_, 0, v___x_2763_);
v___x_2765_ = v___x_2761_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2783_; 
v_reuseFailAlloc_2783_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2783_, 0, v___x_2763_);
lean_ctor_set(v_reuseFailAlloc_2783_, 1, v_nextMacroScope_2752_);
lean_ctor_set(v_reuseFailAlloc_2783_, 2, v_ngen_2753_);
lean_ctor_set(v_reuseFailAlloc_2783_, 3, v_auxDeclNGen_2754_);
lean_ctor_set(v_reuseFailAlloc_2783_, 4, v_traceState_2755_);
lean_ctor_set(v_reuseFailAlloc_2783_, 5, v___x_2745_);
lean_ctor_set(v_reuseFailAlloc_2783_, 6, v_recordedDeps_2756_);
lean_ctor_set(v_reuseFailAlloc_2783_, 7, v_messages_2757_);
lean_ctor_set(v_reuseFailAlloc_2783_, 8, v_infoState_2758_);
lean_ctor_set(v_reuseFailAlloc_2783_, 9, v_snapshotTasks_2759_);
v___x_2765_ = v_reuseFailAlloc_2783_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v_mctx_2768_; lean_object* v_zetaDeltaFVarIds_2769_; lean_object* v_postponed_2770_; lean_object* v_diag_2771_; lean_object* v___x_2773_; uint8_t v_isShared_2774_; uint8_t v_isSharedCheck_2781_; 
v___x_2766_ = lean_st_ref_put(v___y_2743_, v___x_2765_);
v___x_2767_ = lean_st_ref_take(v___y_2746_);
v_mctx_2768_ = lean_ctor_get(v___x_2767_, 0);
v_zetaDeltaFVarIds_2769_ = lean_ctor_get(v___x_2767_, 2);
v_postponed_2770_ = lean_ctor_get(v___x_2767_, 3);
v_diag_2771_ = lean_ctor_get(v___x_2767_, 4);
v_isSharedCheck_2781_ = !lean_is_exclusive(v___x_2767_);
if (v_isSharedCheck_2781_ == 0)
{
lean_object* v_unused_2782_; 
v_unused_2782_ = lean_ctor_get(v___x_2767_, 1);
lean_dec(v_unused_2782_);
v___x_2773_ = v___x_2767_;
v_isShared_2774_ = v_isSharedCheck_2781_;
goto v_resetjp_2772_;
}
else
{
lean_inc(v_diag_2771_);
lean_inc(v_postponed_2770_);
lean_inc(v_zetaDeltaFVarIds_2769_);
lean_inc(v_mctx_2768_);
lean_dec(v___x_2767_);
v___x_2773_ = lean_box(0);
v_isShared_2774_ = v_isSharedCheck_2781_;
goto v_resetjp_2772_;
}
v_resetjp_2772_:
{
lean_object* v___x_2775_; lean_object* v___x_2777_; 
v___x_2775_ = lean_box(0);
if (v_isShared_2774_ == 0)
{
lean_ctor_set(v___x_2773_, 1, v___x_2747_);
v___x_2777_ = v___x_2773_;
goto v_reusejp_2776_;
}
else
{
lean_object* v_reuseFailAlloc_2780_; 
v_reuseFailAlloc_2780_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2780_, 0, v_mctx_2768_);
lean_ctor_set(v_reuseFailAlloc_2780_, 1, v___x_2747_);
lean_ctor_set(v_reuseFailAlloc_2780_, 2, v_zetaDeltaFVarIds_2769_);
lean_ctor_set(v_reuseFailAlloc_2780_, 3, v_postponed_2770_);
lean_ctor_set(v_reuseFailAlloc_2780_, 4, v_diag_2771_);
v___x_2777_ = v_reuseFailAlloc_2780_;
goto v_reusejp_2776_;
}
v_reusejp_2776_:
{
lean_object* v___x_2778_; uint8_t v_tag_2779_; 
v___x_2778_ = lean_st_ref_put(v___y_2746_, v___x_2777_);
v_tag_2779_ = 0;
struct lean_results_1 _res = {v___x_2775_, v_tag_2779_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0___boxed(lean_object* v___y_2786_, lean_object* v_isExporting_2787_, lean_object* v___x_2788_, lean_object* v___y_2789_, lean_object* v___x_2790_, lean_object* v_a_x3f_2791_, lean_object* v___y_2792_){
_start:
{
uint8_t v_isExporting_boxed_2793_; lean_object* v_res_2794_; 
v_isExporting_boxed_2793_ = lean_unbox(v_isExporting_2787_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0(v___y_2786_, v_isExporting_boxed_2793_, v___x_2788_, v___y_2789_, v___x_2790_, v_a_x3f_2791_);
v_res_2794_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2794_, 0, _res.v0);
}
lean_dec(v_a_x3f_2791_);
lean_dec(v___y_2789_);
lean_dec(v___y_2786_);
return v_res_2794_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(lean_object* v_x_2795_, uint8_t v_isExporting_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_){
_start:
{
lean_object* v___x_2802_; lean_object* v_env_2803_; lean_object* v___x_2804_; uint8_t v_isModule_2805_; 
v___x_2802_ = lean_st_ref_get(v___y_2800_);
v_env_2803_ = lean_ctor_get(v___x_2802_, 0);
lean_inc_ref(v_env_2803_);
lean_dec(v___x_2802_);
v___x_2804_ = l_Lean_Environment_header(v_env_2803_);
v_isModule_2805_ = lean_ctor_get_uint8(v___x_2804_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2804_);
if (v_isModule_2805_ == 0)
{
lean_object* v___x_2806_; 
lean_dec_ref(v_env_2803_);
lean_inc(v___y_2800_);
lean_inc_ref(v___y_2799_);
lean_inc(v___y_2798_);
lean_inc_ref(v___y_2797_);
v___x_2806_ = lean_apply_5(v_x_2795_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2806_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2806_);
lean_dec_ref(v___x_2806_);
return _res;
}
else
{
uint8_t v_isExporting_2807_; 
v_isExporting_2807_ = lean_ctor_get_uint8(v_env_2803_, sizeof(void*)*13);
lean_dec_ref(v_env_2803_);
if (v_isExporting_2796_ == 0)
{
if (v_isExporting_2807_ == 0)
{
lean_object* v___x_2862_; 
lean_inc(v___y_2800_);
lean_inc_ref(v___y_2799_);
lean_inc(v___y_2798_);
lean_inc_ref(v___y_2797_);
v___x_2862_ = lean_apply_5(v_x_2795_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2862_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2862_);
lean_dec_ref(v___x_2862_);
return _res;
}
else
{
goto v___jp_2808_;
}
}
else
{
if (v_isExporting_2807_ == 0)
{
goto v___jp_2808_;
}
else
{
lean_object* v___x_2863_; 
lean_inc(v___y_2800_);
lean_inc_ref(v___y_2799_);
lean_inc(v___y_2798_);
lean_inc_ref(v___y_2797_);
v___x_2863_ = lean_apply_5(v_x_2795_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2863_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2863_);
lean_dec_ref(v___x_2863_);
return _res;
}
}
v___jp_2808_:
{
lean_object* v___x_2809_; lean_object* v_env_2810_; lean_object* v_nextMacroScope_2811_; lean_object* v_ngen_2812_; lean_object* v_auxDeclNGen_2813_; lean_object* v_traceState_2814_; lean_object* v_recordedDeps_2815_; lean_object* v_messages_2816_; lean_object* v_infoState_2817_; lean_object* v_snapshotTasks_2818_; lean_object* v___x_2820_; uint8_t v_isShared_2821_; uint8_t v_isSharedCheck_2860_; 
v___x_2809_ = lean_st_ref_take(v___y_2800_);
v_env_2810_ = lean_ctor_get(v___x_2809_, 0);
v_nextMacroScope_2811_ = lean_ctor_get(v___x_2809_, 1);
v_ngen_2812_ = lean_ctor_get(v___x_2809_, 2);
v_auxDeclNGen_2813_ = lean_ctor_get(v___x_2809_, 3);
v_traceState_2814_ = lean_ctor_get(v___x_2809_, 4);
v_recordedDeps_2815_ = lean_ctor_get(v___x_2809_, 6);
v_messages_2816_ = lean_ctor_get(v___x_2809_, 7);
v_infoState_2817_ = lean_ctor_get(v___x_2809_, 8);
v_snapshotTasks_2818_ = lean_ctor_get(v___x_2809_, 9);
v_isSharedCheck_2860_ = !lean_is_exclusive(v___x_2809_);
if (v_isSharedCheck_2860_ == 0)
{
lean_object* v_unused_2861_; 
v_unused_2861_ = lean_ctor_get(v___x_2809_, 5);
lean_dec(v_unused_2861_);
v___x_2820_ = v___x_2809_;
v_isShared_2821_ = v_isSharedCheck_2860_;
goto v_resetjp_2819_;
}
else
{
lean_inc(v_snapshotTasks_2818_);
lean_inc(v_infoState_2817_);
lean_inc(v_messages_2816_);
lean_inc(v_recordedDeps_2815_);
lean_inc(v_traceState_2814_);
lean_inc(v_auxDeclNGen_2813_);
lean_inc(v_ngen_2812_);
lean_inc(v_nextMacroScope_2811_);
lean_inc(v_env_2810_);
lean_dec(v___x_2809_);
v___x_2820_ = lean_box(0);
v_isShared_2821_ = v_isSharedCheck_2860_;
goto v_resetjp_2819_;
}
v_resetjp_2819_:
{
lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2825_; 
v___x_2822_ = l_Lean_Environment_setExporting(v_env_2810_, v_isExporting_2796_);
v___x_2823_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
if (v_isShared_2821_ == 0)
{
lean_ctor_set(v___x_2820_, 5, v___x_2823_);
lean_ctor_set(v___x_2820_, 0, v___x_2822_);
v___x_2825_ = v___x_2820_;
goto v_reusejp_2824_;
}
else
{
lean_object* v_reuseFailAlloc_2859_; 
v_reuseFailAlloc_2859_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2859_, 0, v___x_2822_);
lean_ctor_set(v_reuseFailAlloc_2859_, 1, v_nextMacroScope_2811_);
lean_ctor_set(v_reuseFailAlloc_2859_, 2, v_ngen_2812_);
lean_ctor_set(v_reuseFailAlloc_2859_, 3, v_auxDeclNGen_2813_);
lean_ctor_set(v_reuseFailAlloc_2859_, 4, v_traceState_2814_);
lean_ctor_set(v_reuseFailAlloc_2859_, 5, v___x_2823_);
lean_ctor_set(v_reuseFailAlloc_2859_, 6, v_recordedDeps_2815_);
lean_ctor_set(v_reuseFailAlloc_2859_, 7, v_messages_2816_);
lean_ctor_set(v_reuseFailAlloc_2859_, 8, v_infoState_2817_);
lean_ctor_set(v_reuseFailAlloc_2859_, 9, v_snapshotTasks_2818_);
v___x_2825_ = v_reuseFailAlloc_2859_;
goto v_reusejp_2824_;
}
v_reusejp_2824_:
{
lean_object* v___x_2826_; lean_object* v___x_2827_; lean_object* v_mctx_2828_; lean_object* v_zetaDeltaFVarIds_2829_; lean_object* v_postponed_2830_; lean_object* v_diag_2831_; lean_object* v___x_2833_; uint8_t v_isShared_2834_; uint8_t v_isSharedCheck_2857_; 
v___x_2826_ = lean_st_ref_put(v___y_2800_, v___x_2825_);
v___x_2827_ = lean_st_ref_take(v___y_2798_);
v_mctx_2828_ = lean_ctor_get(v___x_2827_, 0);
v_zetaDeltaFVarIds_2829_ = lean_ctor_get(v___x_2827_, 2);
v_postponed_2830_ = lean_ctor_get(v___x_2827_, 3);
v_diag_2831_ = lean_ctor_get(v___x_2827_, 4);
v_isSharedCheck_2857_ = !lean_is_exclusive(v___x_2827_);
if (v_isSharedCheck_2857_ == 0)
{
lean_object* v_unused_2858_; 
v_unused_2858_ = lean_ctor_get(v___x_2827_, 1);
lean_dec(v_unused_2858_);
v___x_2833_ = v___x_2827_;
v_isShared_2834_ = v_isSharedCheck_2857_;
goto v_resetjp_2832_;
}
else
{
lean_inc(v_diag_2831_);
lean_inc(v_postponed_2830_);
lean_inc(v_zetaDeltaFVarIds_2829_);
lean_inc(v_mctx_2828_);
lean_dec(v___x_2827_);
v___x_2833_ = lean_box(0);
v_isShared_2834_ = v_isSharedCheck_2857_;
goto v_resetjp_2832_;
}
v_resetjp_2832_:
{
lean_object* v___x_2835_; lean_object* v___x_2837_; 
v___x_2835_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_2834_ == 0)
{
lean_ctor_set(v___x_2833_, 1, v___x_2835_);
v___x_2837_ = v___x_2833_;
goto v_reusejp_2836_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v_mctx_2828_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v___x_2835_);
lean_ctor_set(v_reuseFailAlloc_2856_, 2, v_zetaDeltaFVarIds_2829_);
lean_ctor_set(v_reuseFailAlloc_2856_, 3, v_postponed_2830_);
lean_ctor_set(v_reuseFailAlloc_2856_, 4, v_diag_2831_);
v___x_2837_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2836_;
}
v_reusejp_2836_:
{
lean_object* v___x_2838_; lean_object* v_r_2839_; 
v___x_2838_ = lean_st_ref_put(v___y_2798_, v___x_2837_);
lean_inc(v___y_2800_);
lean_inc_ref(v___y_2799_);
lean_inc(v___y_2798_);
lean_inc_ref(v___y_2797_);
v_r_2839_ = lean_apply_5(v_x_2795_, v___y_2797_, v___y_2798_, v___y_2799_, v___y_2800_, lean_box(0));
if (lean_ptr_tag(v_r_2839_) == 0)
{
lean_object* v_a_2840_; lean_object* v___x_2842_; uint8_t v_isShared_2843_; uint8_t v_isSharedCheck_2850_; 
v_a_2840_ = lean_ctor_get(v_r_2839_, 0);
v_isSharedCheck_2850_ = !lean_is_exclusive(v_r_2839_);
if (v_isSharedCheck_2850_ == 0)
{
v___x_2842_ = v_r_2839_;
v_isShared_2843_ = v_isSharedCheck_2850_;
goto v_resetjp_2841_;
}
else
{
lean_inc(v_a_2840_);
lean_dec(v_r_2839_);
v___x_2842_ = lean_box(0);
v_isShared_2843_ = v_isSharedCheck_2850_;
goto v_resetjp_2841_;
}
v_resetjp_2841_:
{
lean_object* v___x_2845_; 
lean_inc(v_a_2840_);
if (v_isShared_2843_ == 0)
{
lean_ctor_set_tag(v___x_2842_, 1);
v___x_2845_ = v___x_2842_;
goto v_reusejp_2844_;
}
else
{
lean_object* v_reuseFailAlloc_2849_; 
v_reuseFailAlloc_2849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2849_, 0, v_a_2840_);
v___x_2845_ = v_reuseFailAlloc_2849_;
goto v_reusejp_2844_;
}
v_reusejp_2844_:
{
lean_object* v___y_2846_; uint8_t v___y_2847_; uint8_t v_tag_2848_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0(v___y_2800_, v_isExporting_2807_, v___x_2823_, v___y_2798_, v___x_2835_, v___x_2845_);
v___y_2846_ = _res.v0;
v___y_2847_ = _res.v1;
}
lean_dec_ref(v___x_2845_);
lean_dec(v___y_2846_);
v_tag_2848_ = 0;
struct lean_results_1 _res = {v_a_2840_, v_tag_2848_};
return _res;
}
}
}
else
{
lean_object* v_a_2851_; lean_object* v___x_2852_; lean_object* v___y_2853_; uint8_t v___y_2854_; uint8_t v_tag_2855_; 
v_a_2851_ = lean_ctor_get(v_r_2839_, 0);
lean_inc(v_a_2851_);
lean_dec_ref_known(v_r_2839_, 1);
v___x_2852_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0(v___y_2800_, v_isExporting_2807_, v___x_2823_, v___y_2798_, v___x_2835_, v___x_2852_);
v___y_2853_ = _res.v0;
v___y_2854_ = _res.v1;
}
lean_dec(v___y_2853_);
v_tag_2855_ = 1;
struct lean_results_1 _res = {v_a_2851_, v_tag_2855_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___boxed(lean_object* v_x_2864_, lean_object* v_isExporting_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_){
_start:
{
uint8_t v_isExporting_boxed_2871_; lean_object* v_res_2872_; 
v_isExporting_boxed_2871_ = lean_unbox(v_isExporting_2865_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(v_x_2864_, v_isExporting_boxed_2871_, v___y_2866_, v___y_2867_, v___y_2868_, v___y_2869_);
v_res_2872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2872_, 0, _res.v0);
}
lean_dec(v___y_2869_);
lean_dec_ref(v___y_2868_);
lean_dec(v___y_2867_);
lean_dec_ref(v___y_2866_);
return v_res_2872_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkCtorElim(lean_object* v_indName_2873_, lean_object* v_a_2874_, lean_object* v_a_2875_, lean_object* v_a_2876_, lean_object* v_a_2877_){
_start:
{
lean_object* v___f_2879_; lean_object* v___x_2880_; lean_object* v_env_2881_; lean_object* v___x_2882_; uint8_t v___x_2883_; uint8_t v___x_2884_; 
lean_inc_n(v_indName_2873_, 2);
v___f_2879_ = lean_alloc_closure((void*)(l_Lean_mkCtorElim___lam__0___boxed), 6, 1);
lean_closure_set(v___f_2879_, 0, v_indName_2873_);
v___x_2880_ = lean_st_ref_get(v_a_2877_);
v_env_2881_ = lean_ctor_get(v___x_2880_, 0);
lean_inc_ref(v_env_2881_);
lean_dec(v___x_2880_);
v___x_2882_ = l_Lean_mkCtorIdxName(v_indName_2873_);
v___x_2883_ = 1;
v___x_2884_ = l_Lean_Environment_contains(v_env_2881_, v___x_2882_, v___x_2883_);
lean_dec(v___x_2882_);
lean_dec_ref(v_env_2881_);
if (v___x_2884_ == 0)
{
lean_object* v___x_2885_; uint8_t v_tag_2886_; 
lean_dec_ref(v___f_2879_);
lean_dec(v_indName_2873_);
v___x_2885_ = lean_box(0);
v_tag_2886_ = 0;
struct lean_results_1 _res = {v___x_2885_, v_tag_2886_};
return _res;
}
else
{
lean_object* v___y_2887_; uint8_t v___y_2888_; 
lean_inc(v_indName_2873_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_indName_2873_, v_a_2874_, v_a_2875_, v_a_2876_, v_a_2877_);
v___y_2887_ = _res.v0;
v___y_2888_ = _res.v1;
}
if (v___y_2888_ == 0)
{
if (lean_obj_tag(v___y_2887_) == 5)
{
lean_object* v_val_2889_; lean_object* v___x_2890_; lean_object* v___x_2891_; uint8_t v___x_2892_; 
v_val_2889_ = lean_ctor_get(v___y_2887_, 0);
lean_inc_ref(v_val_2889_);
lean_dec_ref_known(v___y_2887_, 1);
v___x_2890_ = lean_unsigned_to_nat(1u);
v___x_2891_ = l_Lean_InductiveVal_numCtors(v_val_2889_);
v___x_2892_ = lean_nat_dec_lt(v___x_2890_, v___x_2891_);
lean_dec(v___x_2891_);
if (v___x_2892_ == 0)
{
lean_object* v___x_2893_; uint8_t v_tag_2894_; 
lean_dec_ref(v_val_2889_);
lean_dec_ref(v___f_2879_);
lean_dec(v_indName_2873_);
v___x_2893_ = lean_box(0);
v_tag_2894_ = 0;
struct lean_results_1 _res = {v___x_2893_, v_tag_2894_};
return _res;
}
else
{
lean_object* v_toConstantVal_2895_; lean_object* v_type_2896_; lean_object* v___y_2897_; uint8_t v___y_2898_; 
v_toConstantVal_2895_ = lean_ctor_get(v_val_2889_, 0);
lean_inc_ref(v_toConstantVal_2895_);
lean_dec_ref(v_val_2889_);
v_type_2896_ = lean_ctor_get(v_toConstantVal_2895_, 2);
lean_inc_ref(v_type_2896_);
lean_dec_ref(v_toConstantVal_2895_);
{
struct lean_results_1 _res = l_Lean_Meta_isPropFormerType(v_type_2896_, v_a_2874_, v_a_2875_, v_a_2876_, v_a_2877_);
v___y_2897_ = _res.v0;
v___y_2898_ = _res.v1;
}
if (v___y_2898_ == 0)
{
uint8_t v___x_2899_; 
v___x_2899_ = lean_unbox(v___y_2897_);
if (v___x_2899_ == 0)
{
lean_object* v___y_2900_; uint8_t v___y_2901_; 
lean_inc(v_indName_2873_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0(v_indName_2873_, v_a_2874_, v_a_2875_, v_a_2876_, v_a_2877_);
v___y_2900_ = _res.v0;
v___y_2901_ = _res.v1;
}
if (v___y_2901_ == 0)
{
uint8_t v___x_2902_; 
v___x_2902_ = lean_unbox(v___y_2900_);
if (v___x_2902_ == 0)
{
lean_object* v___x_2903_; uint8_t v_tag_2904_; 
lean_dec(v___y_2900_);
lean_dec(v___y_2897_);
lean_dec_ref(v___f_2879_);
lean_dec(v_indName_2873_);
v___x_2903_ = lean_box(0);
v_tag_2904_ = 0;
struct lean_results_1 _res = {v___x_2903_, v_tag_2904_};
return _res;
}
else
{
uint8_t v___x_2905_; 
v___x_2905_ = l_Lean_isPrivateName(v_indName_2873_);
lean_dec(v_indName_2873_);
if (v___x_2905_ == 0)
{
uint8_t v___x_2906_; 
lean_dec(v___y_2897_);
v___x_2906_ = lean_unbox(v___y_2900_);
lean_dec(v___y_2900_);
return l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(v___f_2879_, v___x_2906_, v_a_2874_, v_a_2875_, v_a_2876_, v_a_2877_);
}
else
{
uint8_t v___x_2909_; 
lean_dec(v___y_2900_);
v___x_2909_ = lean_unbox(v___y_2897_);
lean_dec(v___y_2897_);
return l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(v___f_2879_, v___x_2909_, v_a_2874_, v_a_2875_, v_a_2876_, v_a_2877_);
}
}
}
else
{
uint8_t v_tag_2912_; 
lean_dec(v___y_2897_);
lean_dec_ref(v___f_2879_);
lean_dec(v_indName_2873_);
v_tag_2912_ = 1;
struct lean_results_1 _res = {v___y_2900_, v_tag_2912_};
return _res;
}
}
else
{
lean_object* v___x_2913_; uint8_t v_tag_2914_; 
lean_dec(v___y_2897_);
lean_dec_ref(v___f_2879_);
lean_dec(v_indName_2873_);
v___x_2913_ = lean_box(0);
v_tag_2914_ = 0;
struct lean_results_1 _res = {v___x_2913_, v_tag_2914_};
return _res;
}
}
else
{
uint8_t v_tag_2915_; 
lean_dec_ref(v___f_2879_);
lean_dec(v_indName_2873_);
v_tag_2915_ = 1;
struct lean_results_1 _res = {v___y_2897_, v_tag_2915_};
return _res;
}
}
}
else
{
lean_object* v___x_2916_; uint8_t v_tag_2917_; 
lean_dec(v___y_2887_);
lean_dec_ref(v___f_2879_);
lean_dec(v_indName_2873_);
v___x_2916_ = lean_box(0);
v_tag_2917_ = 0;
struct lean_results_1 _res = {v___x_2916_, v_tag_2917_};
return _res;
}
}
else
{
uint8_t v_tag_2918_; 
lean_dec_ref(v___f_2879_);
lean_dec(v_indName_2873_);
v_tag_2918_ = 1;
struct lean_results_1 _res = {v___y_2887_, v_tag_2918_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorElim___boxed(lean_object* v_indName_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_, lean_object* v_a_2922_, lean_object* v_a_2923_, lean_object* v_a_2924_){
_start:
{
lean_object* v_res_2925_; 
{
struct lean_results_1 _res = l_Lean_mkCtorElim(v_indName_2919_, v_a_2920_, v_a_2921_, v_a_2922_, v_a_2923_);
v_res_2925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2925_, 0, _res.v0);
}
lean_dec(v_a_2923_);
lean_dec_ref(v_a_2922_);
lean_dec(v_a_2921_);
lean_dec_ref(v_a_2920_);
return v_res_2925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1(lean_object* v_00_u03b1_2926_, lean_object* v_x_2927_, uint8_t v_isExporting_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_){
_start:
{
return l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(v_x_2927_, v_isExporting_2928_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___boxed(lean_object* v_00_u03b1_2936_, lean_object* v_x_2937_, lean_object* v_isExporting_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_){
_start:
{
uint8_t v_isExporting_boxed_2944_; lean_object* v_res_2945_; 
v_isExporting_boxed_2944_ = lean_unbox(v_isExporting_2938_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1(v_00_u03b1_2936_, v_x_2937_, v_isExporting_boxed_2944_, v___y_2939_, v___y_2940_, v___y_2941_, v___y_2942_);
v_res_2945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2945_, 0, _res.v0);
}
lean_dec(v___y_2942_);
lean_dec_ref(v___y_2941_);
lean_dec(v___y_2940_);
lean_dec_ref(v___y_2939_);
return v_res_2945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object* v_stx_2948_){
_start:
{
lean_object* v___x_2949_; 
v___x_2949_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
return v___x_2949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v_stx_2950_){
_start:
{
lean_object* v_res_2951_; 
v_res_2951_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(v_stx_2950_);
lean_dec(v_stx_2950_);
return v_res_2951_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object* v_decl_2952_, lean_object* v_____r_2953_, lean_object* v___y_2954_, lean_object* v___y_2955_, lean_object* v___y_2956_, lean_object* v___y_2957_){
_start:
{
lean_object* v___y_2959_; uint8_t v___y_2960_; 
lean_inc(v_decl_2952_);
{
struct lean_results_1 _res = l_Lean_mkCtorIdx(v_decl_2952_, v___y_2954_, v___y_2955_, v___y_2956_, v___y_2957_);
v___y_2959_ = _res.v0;
v___y_2960_ = _res.v1;
}
if (v___y_2960_ == 0)
{
lean_dec(v___y_2959_);
return l_Lean_mkCtorElim(v_decl_2952_, v___y_2954_, v___y_2955_, v___y_2956_, v___y_2957_);
}
else
{
lean_dec(v_decl_2952_);
struct lean_results_1 _res = {v___y_2959_, v___y_2960_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v_decl_2963_, lean_object* v_____r_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_){
_start:
{
lean_object* v_res_2970_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(v_decl_2963_, v_____r_2964_, v___y_2965_, v___y_2966_, v___y_2967_, v___y_2968_);
v_res_2970_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2970_, 0, _res.v0);
}
lean_dec(v___y_2968_);
lean_dec_ref(v___y_2967_);
lean_dec(v___y_2966_);
lean_dec_ref(v___y_2965_);
return v_res_2970_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2972_; lean_object* v___x_2973_; 
v___x_2972_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__0));
v___x_2973_ = l_Lean_stringToMessageData(v___x_2972_);
return v___x_2973_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_2975_; lean_object* v___x_2976_; 
v___x_2975_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__2));
v___x_2976_ = l_Lean_stringToMessageData(v___x_2975_);
return v___x_2976_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg(lean_object* v_name_2980_, uint8_t v_kind_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_){
_start:
{
lean_object* v___x_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; lean_object* v___x_2990_; lean_object* v___x_2991_; lean_object* v___y_2993_; 
v___x_2987_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__1);
v___x_2988_ = l_Lean_MessageData_ofName(v_name_2980_);
v___x_2989_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2989_, 0, v___x_2987_);
lean_ctor_set(v___x_2989_, 1, v___x_2988_);
v___x_2990_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__3);
v___x_2991_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2991_, 0, v___x_2989_);
lean_ctor_set(v___x_2991_, 1, v___x_2990_);
switch(v_kind_2981_)
{
case 0:
{
lean_object* v___x_3001_; 
v___x_3001_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__4));
v___y_2993_ = v___x_3001_;
goto v___jp_2992_;
}
case 1:
{
lean_object* v___x_3002_; 
v___x_3002_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__5));
v___y_2993_ = v___x_3002_;
goto v___jp_2992_;
}
case 2:
{
lean_object* v___x_3003_; 
v___x_3003_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__6));
v___y_2993_ = v___x_3003_;
goto v___jp_2992_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2992_:
{
lean_object* v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; lean_object* v___x_2997_; lean_object* v___x_2998_; 
lean_inc_ref(v___y_2993_);
v___x_2994_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2994_, 0, v___y_2993_);
v___x_2995_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2995_, 0, v___x_2994_);
v___x_2996_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2996_, 0, v___x_2991_);
lean_ctor_set(v___x_2996_, 1, v___x_2995_);
v___x_2997_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3);
v___x_2998_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2998_, 0, v___x_2996_);
lean_ctor_set(v___x_2998_, 1, v___x_2997_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v___x_2998_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_name_3004_, lean_object* v_kind_3005_, lean_object* v___y_3006_, lean_object* v___y_3007_, lean_object* v___y_3008_, lean_object* v___y_3009_, lean_object* v___y_3010_){
_start:
{
uint8_t v_kind_boxed_3011_; lean_object* v_res_3012_; 
v_kind_boxed_3011_ = lean_unbox(v_kind_3005_);
{
struct lean_results_1 _res = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg(v_name_3004_, v_kind_boxed_3011_, v___y_3006_, v___y_3007_, v___y_3008_, v___y_3009_);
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
static uint64_t _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3019_; uint64_t v___x_3020_; 
v___x_3019_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3020_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_3019_);
return v___x_3020_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
uint64_t v___x_3021_; lean_object* v___x_3022_; lean_object* v___x_3023_; 
v___x_3021_ = lean_uint64_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3022_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3023_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3023_, 0, v___x_3022_);
lean_ctor_set_uint64(v___x_3023_, sizeof(void*)*1, v___x_3021_);
return v___x_3023_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3024_; lean_object* v___x_3025_; 
v___x_3024_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0);
v___x_3025_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3025_, 0, v___x_3024_);
return v___x_3025_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3026_; lean_object* v___x_3027_; 
v___x_3026_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3027_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3027_, 0, v___x_3026_);
lean_ctor_set(v___x_3027_, 1, v___x_3026_);
return v___x_3027_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3028_; lean_object* v___x_3029_; 
v___x_3028_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3029_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3029_, 0, v___x_3028_);
lean_ctor_set(v___x_3029_, 1, v___x_3028_);
lean_ctor_set(v___x_3029_, 2, v___x_3028_);
lean_ctor_set(v___x_3029_, 3, v___x_3028_);
lean_ctor_set(v___x_3029_, 4, v___x_3028_);
return v___x_3029_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object* v___x_3030_, lean_object* v___x_3031_, lean_object* v___x_3032_, lean_object* v_decl_3033_, lean_object* v___stx_3034_, uint8_t v_kind_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_){
_start:
{
uint8_t v___x_3039_; uint8_t v___x_3040_; uint8_t v___x_3041_; uint8_t v___x_3042_; lean_object* v___x_3043_; lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; lean_object* v___x_3047_; size_t v___x_3048_; lean_object* v___x_3049_; lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___y_3066_; 
v___x_3039_ = 0;
v___x_3040_ = l_Lean_instBEqAttributeKind_beq(v_kind_3035_, v___x_3039_);
v___x_3041_ = 1;
v___x_3042_ = 0;
v___x_3043_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3044_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3045_ = lean_unsigned_to_nat(32u);
v___x_3046_ = lean_mk_empty_array_with_capacity(v___x_3045_);
v___x_3047_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2);
v___x_3048_ = ((size_t)5ULL);
lean_inc_n(v___x_3030_, 7);
v___x_3049_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3049_, 0, v___x_3047_);
lean_ctor_set(v___x_3049_, 1, v___x_3046_);
lean_ctor_set(v___x_3049_, 2, v___x_3030_);
lean_ctor_set(v___x_3049_, 3, v___x_3030_);
lean_ctor_set_usize(v___x_3049_, 4, v___x_3048_);
v___x_3050_ = lean_box(1);
lean_inc_ref(v___x_3049_);
v___x_3051_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3051_, 0, v___x_3044_);
lean_ctor_set(v___x_3051_, 1, v___x_3049_);
lean_ctor_set(v___x_3051_, 2, v___x_3050_);
v___x_3052_ = lean_mk_empty_array_with_capacity(v___x_3030_);
v___x_3053_ = lean_box(0);
lean_inc(v___x_3031_);
v___x_3054_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3054_, 0, v___x_3043_);
lean_ctor_set(v___x_3054_, 1, v___x_3031_);
lean_ctor_set(v___x_3054_, 2, v___x_3051_);
lean_ctor_set(v___x_3054_, 3, v___x_3052_);
lean_ctor_set(v___x_3054_, 4, v___x_3053_);
lean_ctor_set(v___x_3054_, 5, v___x_3030_);
lean_ctor_set(v___x_3054_, 6, v___x_3053_);
lean_ctor_set_uint8(v___x_3054_, sizeof(void*)*7, v___x_3042_);
lean_ctor_set_uint8(v___x_3054_, sizeof(void*)*7 + 1, v___x_3042_);
lean_ctor_set_uint8(v___x_3054_, sizeof(void*)*7 + 2, v___x_3042_);
lean_ctor_set_uint8(v___x_3054_, sizeof(void*)*7 + 3, v___x_3041_);
v___x_3055_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3055_, 0, v___x_3030_);
lean_ctor_set(v___x_3055_, 1, v___x_3030_);
lean_ctor_set(v___x_3055_, 2, v___x_3030_);
lean_ctor_set(v___x_3055_, 3, v___x_3030_);
lean_ctor_set(v___x_3055_, 4, v___x_3044_);
lean_ctor_set(v___x_3055_, 5, v___x_3044_);
lean_ctor_set(v___x_3055_, 6, v___x_3044_);
lean_ctor_set(v___x_3055_, 7, v___x_3044_);
lean_ctor_set(v___x_3055_, 8, v___x_3044_);
lean_ctor_set(v___x_3055_, 9, v___x_3044_);
lean_ctor_set(v___x_3055_, 10, v___x_3044_);
v___x_3056_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2);
v___x_3057_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3058_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3058_, 0, v___x_3044_);
lean_ctor_set(v___x_3058_, 1, v___x_3044_);
lean_ctor_set(v___x_3058_, 2, v___x_3030_);
v___x_3059_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0);
v___x_3060_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5);
v___x_3061_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3061_, 0, v___x_3056_);
lean_ctor_set(v___x_3061_, 1, v___x_3044_);
lean_ctor_set(v___x_3061_, 2, v___x_3057_);
lean_ctor_set(v___x_3061_, 3, v___x_3044_);
lean_ctor_set(v___x_3061_, 4, v___x_3044_);
lean_ctor_set(v___x_3061_, 5, v___x_3044_);
lean_ctor_set(v___x_3061_, 6, v___x_3058_);
lean_ctor_set(v___x_3061_, 7, v___x_3060_);
lean_ctor_set(v___x_3061_, 8, v___x_3059_);
v___x_3062_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3063_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3063_, 0, v___x_3055_);
lean_ctor_set(v___x_3063_, 1, v___x_3061_);
lean_ctor_set(v___x_3063_, 2, v___x_3031_);
lean_ctor_set(v___x_3063_, 3, v___x_3049_);
lean_ctor_set(v___x_3063_, 4, v___x_3062_);
v___x_3064_ = lean_st_mk_ref(v___x_3063_);
if (v___x_3040_ == 0)
{
lean_object* v___y_3070_; uint8_t v___y_3071_; 
lean_dec(v_decl_3033_);
{
struct lean_results_1 _res = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg(v___x_3032_, v_kind_3035_, v___x_3054_, v___x_3064_, v___y_3036_, v___y_3037_);
v___y_3070_ = _res.v0;
v___y_3071_ = _res.v1;
}
lean_dec(v___x_3064_);
lean_dec_ref_known(v___x_3054_, 7);
struct lean_results_1 _res = {v___y_3070_, v___y_3071_};
return _res;
}
else
{
lean_object* v___x_3072_; lean_object* v___x_3073_; 
lean_dec(v___x_3032_);
v___x_3072_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(v_decl_3033_, v___x_3072_, v___x_3054_, v___x_3064_, v___y_3036_, v___y_3037_);
v___x_3073_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3073_, 0, _res.v0);
}
lean_dec_ref_known(v___x_3054_, 7);
v___y_3066_ = v___x_3073_;
goto v___jp_3065_;
}
v___jp_3065_:
{
if (lean_ptr_tag(v___y_3066_) == 0)
{
lean_object* v_a_3067_; lean_object* v___x_3068_; uint8_t v_tag_3069_; 
v_a_3067_ = lean_ctor_get(v___y_3066_, 0);
lean_inc(v_a_3067_);
lean_dec_ref_known(v___y_3066_, 1);
v___x_3068_ = lean_st_ref_get(v___x_3064_);
lean_dec(v___x_3064_);
lean_dec(v___x_3068_);
v_tag_3069_ = 0;
struct lean_results_1 _res = {v_a_3067_, v_tag_3069_};
return _res;
}
else
{
lean_dec(v___x_3064_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_3066_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_3066_);
lean_dec_ref(v___y_3066_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v___x_3074_, lean_object* v___x_3075_, lean_object* v___x_3076_, lean_object* v_decl_3077_, lean_object* v___stx_3078_, lean_object* v_kind_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_){
_start:
{
uint8_t v_kind_boxed_3083_; lean_object* v_res_3084_; 
v_kind_boxed_3083_ = lean_unbox(v_kind_3079_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(v___x_3074_, v___x_3075_, v___x_3076_, v_decl_3077_, v___stx_3078_, v_kind_boxed_3083_, v___y_3080_, v___y_3081_);
v_res_3084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3084_, 0, _res.v0);
}
lean_dec(v___y_3081_);
lean_dec_ref(v___y_3080_);
lean_dec(v___stx_3078_);
return v_res_3084_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_){
_start:
{
lean_object* v___x_3089_; lean_object* v_toCold_3090_; lean_object* v_env_3091_; lean_object* v_options_3092_; uint8_t v___x_3093_; lean_object* v_env_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; uint8_t v_tag_3101_; 
v___x_3089_ = lean_st_ref_get(v___y_3087_);
v_toCold_3090_ = lean_ctor_get(v___y_3086_, 0);
v_env_3091_ = lean_ctor_get(v___x_3089_, 0);
lean_inc_ref(v_env_3091_);
lean_dec(v___x_3089_);
v_options_3092_ = lean_ctor_get(v_toCold_3090_, 2);
v___x_3093_ = 0;
v_env_3094_ = l_Lean_Environment_setRecordingDeps(v_env_3091_, v___x_3093_);
v___x_3095_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1);
v___x_3096_ = lean_unsigned_to_nat(32u);
v___x_3097_ = lean_mk_empty_array_with_capacity(v___x_3096_);
lean_dec_ref(v___x_3097_);
v___x_3098_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4);
lean_inc_ref(v_options_3092_);
v___x_3099_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3099_, 0, v_env_3094_);
lean_ctor_set(v___x_3099_, 1, v___x_3095_);
lean_ctor_set(v___x_3099_, 2, v___x_3098_);
lean_ctor_set(v___x_3099_, 3, v_options_3092_);
v___x_3100_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_3100_, 0, v___x_3099_);
lean_ctor_set(v___x_3100_, 1, v_msgData_3085_);
v_tag_3101_ = 0;
struct lean_results_1 _res = {v___x_3100_, v_tag_3101_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_3102_, lean_object* v___y_3103_, lean_object* v___y_3104_, lean_object* v___y_3105_){
_start:
{
lean_object* v_res_3106_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0(v_msgData_3102_, v___y_3103_, v___y_3104_);
v_res_3106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3106_, 0, _res.v0);
}
lean_dec(v___y_3104_);
lean_dec_ref(v___y_3103_);
return v_res_3106_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_){
_start:
{
lean_object* v_ref_3111_; lean_object* v___y_3112_; uint8_t v___y_3113_; lean_object* v___x_3114_; uint8_t v_tag_3115_; 
v_ref_3111_ = lean_ctor_get(v___y_3108_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0(v_msg_3107_, v___y_3108_, v___y_3109_);
v___y_3112_ = _res.v0;
v___y_3113_ = _res.v1;
}
lean_inc(v_ref_3111_);
v___x_3114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3114_, 0, v_ref_3111_);
lean_ctor_set(v___x_3114_, 1, v___y_3112_);
v_tag_3115_ = 1;
struct lean_results_1 _res = {v___x_3114_, v_tag_3115_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_){
_start:
{
lean_object* v_res_3120_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg(v_msg_3116_, v___y_3117_, v___y_3118_);
v_res_3120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3120_, 0, _res.v0);
}
lean_dec(v___y_3118_);
lean_dec_ref(v___y_3117_);
return v_res_3120_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3122_; lean_object* v___x_3123_; 
v___x_3122_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3123_ = l_Lean_stringToMessageData(v___x_3122_);
return v___x_3123_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3125_; lean_object* v___x_3126_; 
v___x_3125_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3126_ = l_Lean_stringToMessageData(v___x_3125_);
return v___x_3126_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object* v___x_3127_, lean_object* v_decl_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_){
_start:
{
lean_object* v___x_3132_; lean_object* v___x_3133_; lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; 
v___x_3132_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3133_ = l_Lean_MessageData_ofName(v___x_3127_);
v___x_3134_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3134_, 0, v___x_3132_);
lean_ctor_set(v___x_3134_, 1, v___x_3133_);
v___x_3135_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3136_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3136_, 0, v___x_3134_);
lean_ctor_set(v___x_3136_, 1, v___x_3135_);
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg(v___x_3136_, v___y_3129_, v___y_3130_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v___x_3139_, lean_object* v_decl_3140_, lean_object* v___y_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_){
_start:
{
lean_object* v_res_3144_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(v___x_3139_, v_decl_3140_, v___y_3141_, v___y_3142_);
v_res_3144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3144_, 0, _res.v0);
}
lean_dec(v___y_3142_);
lean_dec_ref(v___y_3141_);
lean_dec(v_decl_3140_);
return v_res_3144_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3227_; 
v___x_3227_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__33_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
return l_Lean_registerBuiltinAttribute(v___x_3227_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v_a_3230_){
_start:
{
lean_object* v_res_3231_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_();
v_res_3231_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3231_, 0, _res.v0);
}
return v_res_3231_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_3232_, lean_object* v_msg_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg(v_msg_3233_, v___y_3234_, v___y_3235_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_3239_, lean_object* v_msg_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_){
_start:
{
lean_object* v_res_3244_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0(v_00_u03b1_3239_, v_msg_3240_, v___y_3241_, v___y_3242_);
v_res_3244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3244_, 0, _res.v0);
}
lean_dec(v___y_3242_);
lean_dec_ref(v___y_3241_);
return v_res_3244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b1_3245_, lean_object* v_name_3246_, uint8_t v_kind_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_){
_start:
{
return l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg(v_name_3246_, v_kind_3247_, v___y_3248_, v___y_3249_, v___y_3250_, v___y_3251_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___boxed(lean_object* v_00_u03b1_3255_, lean_object* v_name_3256_, lean_object* v_kind_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_){
_start:
{
uint8_t v_kind_boxed_3263_; lean_object* v_res_3264_; 
v_kind_boxed_3263_ = lean_unbox(v_kind_3257_);
{
struct lean_results_1 _res = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1(v_00_u03b1_3255_, v_name_3256_, v_kind_boxed_3263_, v___y_3258_, v___y_3259_, v___y_3260_, v___y_3261_);
v_res_3264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3264_, 0, _res.v0);
}
lean_dec(v___y_3261_);
lean_dec_ref(v___y_3260_);
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3258_);
return v_res_3264_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3267_; lean_object* v___x_3268_; 
v___x_3267_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__26_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3268_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
return l_Lean_addBuiltinDocString(v___x_3267_, v___x_3268_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v_a_3271_){
_start:
{
lean_object* v_res_3272_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_();
v_res_3272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3272_, 0, _res.v0);
}
return v_res_3272_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__0(lean_object* v_hcidx_3273_, uint8_t v___x_3274_, uint8_t v___x_3275_, lean_object* v_inst_3276_, lean_object* v_____do__lift_3277_){
_start:
{
lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; uint8_t v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; 
v___x_3278_ = lean_unsigned_to_nat(1u);
v___x_3279_ = lean_mk_empty_array_with_capacity(v___x_3278_);
v___x_3280_ = lean_array_push(v___x_3279_, v_hcidx_3273_);
v___x_3281_ = 1;
v___x_3282_ = lean_box(v___x_3274_);
v___x_3283_ = lean_box(v___x_3275_);
v___x_3284_ = lean_box(v___x_3274_);
v___x_3285_ = lean_box(v___x_3275_);
v___x_3286_ = lean_box(v___x_3281_);
v___x_3287_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_3287_, 0, v___x_3280_);
lean_closure_set(v___x_3287_, 1, v_____do__lift_3277_);
lean_closure_set(v___x_3287_, 2, v___x_3282_);
lean_closure_set(v___x_3287_, 3, v___x_3283_);
lean_closure_set(v___x_3287_, 4, v___x_3284_);
lean_closure_set(v___x_3287_, 5, v___x_3285_);
lean_closure_set(v___x_3287_, 6, v___x_3286_);
v___x_3288_ = lean_apply_2(v_inst_3276_, lean_box(0), v___x_3287_);
return v___x_3288_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__0___boxed(lean_object* v_hcidx_3289_, lean_object* v___x_3290_, lean_object* v___x_3291_, lean_object* v_inst_3292_, lean_object* v_____do__lift_3293_){
_start:
{
uint8_t v___x_227__boxed_3294_; uint8_t v___x_228__boxed_3295_; lean_object* v_res_3296_; 
v___x_227__boxed_3294_ = lean_unbox(v___x_3290_);
v___x_228__boxed_3295_ = lean_unbox(v___x_3291_);
v_res_3296_ = l_Lean_Meta_matchCtorIdxEq___redArg___lam__0(v_hcidx_3289_, v___x_227__boxed_3294_, v___x_228__boxed_3295_, v_inst_3292_, v_____do__lift_3293_);
return v_res_3296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__1(uint8_t v___x_3297_, uint8_t v___x_3298_, lean_object* v_inst_3299_, lean_object* v_ctorEqBranch_3300_, lean_object* v_toBind_3301_, lean_object* v_hcidx_3302_){
_start:
{
lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___f_3305_; lean_object* v___x_3306_; lean_object* v___x_3307_; 
v___x_3303_ = lean_box(v___x_3297_);
v___x_3304_ = lean_box(v___x_3298_);
lean_inc_ref(v_hcidx_3302_);
v___f_3305_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3305_, 0, v_hcidx_3302_);
lean_closure_set(v___f_3305_, 1, v___x_3303_);
lean_closure_set(v___f_3305_, 2, v___x_3304_);
lean_closure_set(v___f_3305_, 3, v_inst_3299_);
v___x_3306_ = lean_apply_1(v_ctorEqBranch_3300_, v_hcidx_3302_);
v___x_3307_ = lean_apply_4(v_toBind_3301_, lean_box(0), lean_box(0), v___x_3306_, v___f_3305_);
return v___x_3307_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__1___boxed(lean_object* v___x_3308_, lean_object* v___x_3309_, lean_object* v_inst_3310_, lean_object* v_ctorEqBranch_3311_, lean_object* v_toBind_3312_, lean_object* v_hcidx_3313_){
_start:
{
uint8_t v___x_261__boxed_3314_; uint8_t v___x_262__boxed_3315_; lean_object* v_res_3316_; 
v___x_261__boxed_3314_ = lean_unbox(v___x_3308_);
v___x_262__boxed_3315_ = lean_unbox(v___x_3309_);
v_res_3316_ = l_Lean_Meta_matchCtorIdxEq___redArg___lam__1(v___x_261__boxed_3314_, v___x_262__boxed_3315_, v_inst_3310_, v_ctorEqBranch_3311_, v_toBind_3312_, v_hcidx_3313_);
return v_res_3316_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__3(uint8_t v___x_3317_, uint8_t v___x_3318_, lean_object* v_inst_3319_, lean_object* v_fallbackBranch_3320_, lean_object* v_toBind_3321_, lean_object* v_hcidx_3322_){
_start:
{
lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___f_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; 
v___x_3323_ = lean_box(v___x_3317_);
v___x_3324_ = lean_box(v___x_3318_);
lean_inc_ref(v_hcidx_3322_);
v___f_3325_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3325_, 0, v_hcidx_3322_);
lean_closure_set(v___f_3325_, 1, v___x_3323_);
lean_closure_set(v___f_3325_, 2, v___x_3324_);
lean_closure_set(v___f_3325_, 3, v_inst_3319_);
v___x_3326_ = lean_apply_1(v_fallbackBranch_3320_, v_hcidx_3322_);
v___x_3327_ = lean_apply_4(v_toBind_3321_, lean_box(0), lean_box(0), v___x_3326_, v___f_3325_);
return v___x_3327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__3___boxed(lean_object* v___x_3328_, lean_object* v___x_3329_, lean_object* v_inst_3330_, lean_object* v_fallbackBranch_3331_, lean_object* v_toBind_3332_, lean_object* v_hcidx_3333_){
_start:
{
uint8_t v___x_280__boxed_3334_; uint8_t v___x_281__boxed_3335_; lean_object* v_res_3336_; 
v___x_280__boxed_3334_ = lean_unbox(v___x_3328_);
v___x_281__boxed_3335_ = lean_unbox(v___x_3329_);
v_res_3336_ = l_Lean_Meta_matchCtorIdxEq___redArg___lam__3(v___x_280__boxed_3334_, v___x_281__boxed_3335_, v_inst_3330_, v_fallbackBranch_3331_, v_toBind_3332_, v_hcidx_3333_);
return v_res_3336_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__2(lean_object* v___x_3340_, lean_object* v_resultType_3341_, lean_object* v_natEq_3342_, lean_object* v_natDecEq_3343_, lean_object* v_trueBranch_3344_, lean_object* v_falseBranch_3345_, lean_object* v_toPure_3346_, lean_object* v_____do__lift_3347_){
_start:
{
lean_object* v___x_3348_; lean_object* v___x_3349_; lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3352_; 
v___x_3348_ = ((lean_object*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__2___closed__1));
v___x_3349_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3349_, 0, v_____do__lift_3347_);
lean_ctor_set(v___x_3349_, 1, v___x_3340_);
v___x_3350_ = l_Lean_Expr_const___override(v___x_3348_, v___x_3349_);
v___x_3351_ = l_Lean_mkApp5(v___x_3350_, v_resultType_3341_, v_natEq_3342_, v_natDecEq_3343_, v_trueBranch_3344_, v_falseBranch_3345_);
v___x_3352_ = lean_apply_2(v_toPure_3346_, lean_box(0), v___x_3351_);
return v___x_3352_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__4(lean_object* v___x_3353_, lean_object* v_resultType_3354_, lean_object* v_natEq_3355_, lean_object* v_natDecEq_3356_, lean_object* v_trueBranch_3357_, lean_object* v_toPure_3358_, lean_object* v_inst_3359_, lean_object* v_toBind_3360_, lean_object* v_falseBranch_3361_){
_start:
{
lean_object* v___f_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; 
lean_inc_ref(v_resultType_3354_);
v___f_3362_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__2), 8, 7);
lean_closure_set(v___f_3362_, 0, v___x_3353_);
lean_closure_set(v___f_3362_, 1, v_resultType_3354_);
lean_closure_set(v___f_3362_, 2, v_natEq_3355_);
lean_closure_set(v___f_3362_, 3, v_natDecEq_3356_);
lean_closure_set(v___f_3362_, 4, v_trueBranch_3357_);
lean_closure_set(v___f_3362_, 5, v_falseBranch_3361_);
lean_closure_set(v___f_3362_, 6, v_toPure_3358_);
v___x_3363_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_3363_, 0, v_resultType_3354_);
v___x_3364_ = lean_apply_2(v_inst_3359_, lean_box(0), v___x_3363_);
v___x_3365_ = lean_apply_4(v_toBind_3360_, lean_box(0), lean_box(0), v___x_3364_, v___f_3362_);
return v___x_3365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__5(lean_object* v___x_3369_, lean_object* v_resultType_3370_, lean_object* v_natEq_3371_, lean_object* v_natDecEq_3372_, lean_object* v_toPure_3373_, lean_object* v_inst_3374_, lean_object* v_toBind_3375_, lean_object* v_inst_3376_, lean_object* v_inst_3377_, lean_object* v___f_3378_, lean_object* v_trueBranch_3379_){
_start:
{
lean_object* v___f_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; 
lean_inc(v_toBind_3375_);
lean_inc_ref(v_natEq_3371_);
v___f_3380_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__4), 9, 8);
lean_closure_set(v___f_3380_, 0, v___x_3369_);
lean_closure_set(v___f_3380_, 1, v_resultType_3370_);
lean_closure_set(v___f_3380_, 2, v_natEq_3371_);
lean_closure_set(v___f_3380_, 3, v_natDecEq_3372_);
lean_closure_set(v___f_3380_, 4, v_trueBranch_3379_);
lean_closure_set(v___f_3380_, 5, v_toPure_3373_);
lean_closure_set(v___f_3380_, 6, v_inst_3374_);
lean_closure_set(v___f_3380_, 7, v_toBind_3375_);
v___x_3381_ = ((lean_object*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__5___closed__1));
v___x_3382_ = l_Lean_mkNot(v_natEq_3371_);
v___x_3383_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_3376_, v_inst_3377_, v___x_3381_, v___x_3382_, v___f_3378_);
v___x_3384_ = lean_apply_4(v_toBind_3375_, lean_box(0), lean_box(0), v___x_3383_, v___f_3380_);
return v___x_3384_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0(void){
_start:
{
lean_object* v___x_3385_; lean_object* v___x_3386_; 
v___x_3385_ = lean_unsigned_to_nat(0u);
v___x_3386_ = l_Lean_mkRawNatLit(v___x_3385_);
return v___x_3386_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1(void){
_start:
{
lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; 
v___x_3387_ = lean_box(0);
v___x_3388_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0);
v___x_3389_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3389_, 0, v___x_3388_);
lean_ctor_set(v___x_3389_, 1, v___x_3387_);
return v___x_3389_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__2(void){
_start:
{
lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; 
v___x_3390_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1);
v___x_3391_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__1));
v___x_3392_ = l_Lean_Expr_const___override(v___x_3391_, v___x_3390_);
return v___x_3392_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__5(void){
_start:
{
lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; 
v___x_3397_ = lean_box(0);
v___x_3398_ = ((lean_object*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__4));
v___x_3399_ = l_Lean_Expr_const___override(v___x_3398_, v___x_3397_);
return v___x_3399_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__10(void){
_start:
{
lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; 
v___x_3406_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1);
v___x_3407_ = ((lean_object*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__9));
v___x_3408_ = l_Lean_Expr_const___override(v___x_3407_, v___x_3406_);
return v___x_3408_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__11(void){
_start:
{
lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; 
v___x_3409_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0);
v___x_3410_ = l_Lean_Nat_mkType;
v___x_3411_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__10, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__10_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__10);
v___x_3412_ = l_Lean_mkAppB(v___x_3411_, v___x_3410_, v___x_3409_);
return v___x_3412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6(lean_object* v_inst_3413_, lean_object* v_ctorEqBranch_3414_, lean_object* v_toBind_3415_, lean_object* v_fallbackBranch_3416_, lean_object* v_rhs_3417_, lean_object* v_resultType_3418_, lean_object* v_toPure_3419_, lean_object* v_inst_3420_, lean_object* v_inst_3421_, lean_object* v_cidx_3422_){
_start:
{
lean_object* v___x_3423_; uint8_t v___x_3424_; 
v___x_3423_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0);
v___x_3424_ = lean_expr_eqv(v_cidx_3422_, v___x_3423_);
if (v___x_3424_ == 0)
{
uint8_t v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___f_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___f_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v_natEq_3435_; lean_object* v___x_3436_; lean_object* v_natDecEq_3437_; lean_object* v___f_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; 
v___x_3425_ = 1;
v___x_3426_ = lean_box(v___x_3424_);
v___x_3427_ = lean_box(v___x_3425_);
lean_inc_n(v_toBind_3415_, 3);
lean_inc_n(v_inst_3413_, 2);
v___f_3428_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_3428_, 0, v___x_3426_);
lean_closure_set(v___f_3428_, 1, v___x_3427_);
lean_closure_set(v___f_3428_, 2, v_inst_3413_);
lean_closure_set(v___f_3428_, 3, v_ctorEqBranch_3414_);
lean_closure_set(v___f_3428_, 4, v_toBind_3415_);
v___x_3429_ = lean_box(v___x_3424_);
v___x_3430_ = lean_box(v___x_3425_);
v___f_3431_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_3431_, 0, v___x_3429_);
lean_closure_set(v___f_3431_, 1, v___x_3430_);
lean_closure_set(v___f_3431_, 2, v_inst_3413_);
lean_closure_set(v___f_3431_, 3, v_fallbackBranch_3416_);
lean_closure_set(v___f_3431_, 4, v_toBind_3415_);
v___x_3432_ = lean_box(0);
v___x_3433_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__2, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__2_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__2);
v___x_3434_ = l_Lean_Nat_mkType;
lean_inc_ref(v_rhs_3417_);
lean_inc_ref(v_cidx_3422_);
v_natEq_3435_ = l_Lean_mkApp3(v___x_3433_, v___x_3434_, v_cidx_3422_, v_rhs_3417_);
v___x_3436_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__5, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__5_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__5);
v_natDecEq_3437_ = l_Lean_mkAppB(v___x_3436_, v_cidx_3422_, v_rhs_3417_);
lean_inc_ref(v_inst_3421_);
lean_inc_ref(v_inst_3420_);
lean_inc_ref(v_natEq_3435_);
v___f_3438_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__5), 11, 10);
lean_closure_set(v___f_3438_, 0, v___x_3432_);
lean_closure_set(v___f_3438_, 1, v_resultType_3418_);
lean_closure_set(v___f_3438_, 2, v_natEq_3435_);
lean_closure_set(v___f_3438_, 3, v_natDecEq_3437_);
lean_closure_set(v___f_3438_, 4, v_toPure_3419_);
lean_closure_set(v___f_3438_, 5, v_inst_3413_);
lean_closure_set(v___f_3438_, 6, v_toBind_3415_);
lean_closure_set(v___f_3438_, 7, v_inst_3420_);
lean_closure_set(v___f_3438_, 8, v_inst_3421_);
lean_closure_set(v___f_3438_, 9, v___f_3431_);
v___x_3439_ = ((lean_object*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__7));
v___x_3440_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_3420_, v_inst_3421_, v___x_3439_, v_natEq_3435_, v___f_3428_);
v___x_3441_ = lean_apply_4(v_toBind_3415_, lean_box(0), lean_box(0), v___x_3440_, v___f_3438_);
return v___x_3441_;
}
else
{
lean_object* v___x_3442_; lean_object* v___x_3443_; 
lean_dec_ref(v_cidx_3422_);
lean_dec_ref(v_inst_3421_);
lean_dec_ref(v_inst_3420_);
lean_dec(v_toPure_3419_);
lean_dec_ref(v_resultType_3418_);
lean_dec_ref(v_rhs_3417_);
lean_dec(v_fallbackBranch_3416_);
lean_dec(v_toBind_3415_);
lean_dec(v_inst_3413_);
v___x_3442_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__11, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__11_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__11);
v___x_3443_ = lean_apply_1(v_ctorEqBranch_3414_, v___x_3442_);
return v___x_3443_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg(lean_object* v_inst_3444_, lean_object* v_inst_3445_, lean_object* v_inst_3446_, lean_object* v_discr_3447_, lean_object* v_rhs_3448_, lean_object* v_resultType_3449_, lean_object* v_ctorEqBranch_3450_, lean_object* v_fallbackBranch_3451_){
_start:
{
lean_object* v_toApplicative_3452_; lean_object* v_toBind_3453_; lean_object* v_toPure_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___f_3457_; lean_object* v___x_3458_; 
v_toApplicative_3452_ = lean_ctor_get(v_inst_3444_, 0);
v_toBind_3453_ = lean_ctor_get(v_inst_3444_, 1);
lean_inc_n(v_toBind_3453_, 2);
v_toPure_3454_ = lean_ctor_get(v_toApplicative_3452_, 1);
lean_inc(v_toPure_3454_);
v___x_3455_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorIdxApp___boxed), 6, 1);
lean_closure_set(v___x_3455_, 0, v_discr_3447_);
lean_inc(v_inst_3446_);
v___x_3456_ = lean_apply_2(v_inst_3446_, lean_box(0), v___x_3455_);
v___f_3457_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__6), 10, 9);
lean_closure_set(v___f_3457_, 0, v_inst_3446_);
lean_closure_set(v___f_3457_, 1, v_ctorEqBranch_3450_);
lean_closure_set(v___f_3457_, 2, v_toBind_3453_);
lean_closure_set(v___f_3457_, 3, v_fallbackBranch_3451_);
lean_closure_set(v___f_3457_, 4, v_rhs_3448_);
lean_closure_set(v___f_3457_, 5, v_resultType_3449_);
lean_closure_set(v___f_3457_, 6, v_toPure_3454_);
lean_closure_set(v___f_3457_, 7, v_inst_3445_);
lean_closure_set(v___f_3457_, 8, v_inst_3444_);
v___x_3458_ = lean_apply_4(v_toBind_3453_, lean_box(0), lean_box(0), v___x_3456_, v___f_3457_);
return v___x_3458_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq(lean_object* v_m_3459_, lean_object* v_inst_3460_, lean_object* v_inst_3461_, lean_object* v_inst_3462_, lean_object* v_inst_3463_, lean_object* v_inst_3464_, lean_object* v_discr_3465_, lean_object* v_rhs_3466_, lean_object* v_resultType_3467_, lean_object* v_ctorEqBranch_3468_, lean_object* v_fallbackBranch_3469_){
_start:
{
lean_object* v___x_3470_; 
v___x_3470_ = l_Lean_Meta_matchCtorIdxEq___redArg(v_inst_3460_, v_inst_3463_, v_inst_3464_, v_discr_3465_, v_rhs_3466_, v_resultType_3467_, v_ctorEqBranch_3468_, v_fallbackBranch_3469_);
return v___x_3470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___boxed(lean_object* v_m_3471_, lean_object* v_inst_3472_, lean_object* v_inst_3473_, lean_object* v_inst_3474_, lean_object* v_inst_3475_, lean_object* v_inst_3476_, lean_object* v_discr_3477_, lean_object* v_rhs_3478_, lean_object* v_resultType_3479_, lean_object* v_ctorEqBranch_3480_, lean_object* v_fallbackBranch_3481_){
_start:
{
lean_object* v_res_3482_; 
v_res_3482_ = l_Lean_Meta_matchCtorIdxEq(v_m_3471_, v_inst_3472_, v_inst_3473_, v_inst_3474_, v_inst_3475_, v_inst_3476_, v_discr_3477_, v_rhs_3478_, v_resultType_3479_, v_ctorEqBranch_3480_, v_fallbackBranch_3481_);
lean_dec_ref(v_inst_3474_);
lean_dec_ref(v_inst_3473_);
return v_res_3482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__0(lean_object* v_fields_3483_, uint8_t v___x_3484_, lean_object* v_inst_3485_, lean_object* v_____do__lift_3486_){
_start:
{
uint8_t v___x_3487_; uint8_t v___x_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; 
v___x_3487_ = 0;
v___x_3488_ = 1;
v___x_3489_ = lean_box(v___x_3487_);
v___x_3490_ = lean_box(v___x_3484_);
v___x_3491_ = lean_box(v___x_3487_);
v___x_3492_ = lean_box(v___x_3484_);
v___x_3493_ = lean_box(v___x_3488_);
v___x_3494_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_3494_, 0, v_fields_3483_);
lean_closure_set(v___x_3494_, 1, v_____do__lift_3486_);
lean_closure_set(v___x_3494_, 2, v___x_3489_);
lean_closure_set(v___x_3494_, 3, v___x_3490_);
lean_closure_set(v___x_3494_, 4, v___x_3491_);
lean_closure_set(v___x_3494_, 5, v___x_3492_);
lean_closure_set(v___x_3494_, 6, v___x_3493_);
v___x_3495_ = lean_apply_2(v_inst_3485_, lean_box(0), v___x_3494_);
return v___x_3495_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__0___boxed(lean_object* v_fields_3496_, lean_object* v___x_3497_, lean_object* v_inst_3498_, lean_object* v_____do__lift_3499_){
_start:
{
uint8_t v___x_1222__boxed_3500_; lean_object* v_res_3501_; 
v___x_1222__boxed_3500_ = lean_unbox(v___x_3497_);
v_res_3501_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__0(v_fields_3496_, v___x_1222__boxed_3500_, v_inst_3498_, v_____do__lift_3499_);
return v_res_3501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__1(uint8_t v___x_3502_, lean_object* v_inst_3503_, lean_object* v_targetCtor_3504_, lean_object* v_us_3505_, lean_object* v_params_3506_, lean_object* v_alt_3507_, lean_object* v_indInfo_3508_, lean_object* v_ctorInfo_3509_, lean_object* v_toBind_3510_, lean_object* v_fields_3511_, lean_object* v_tgt_3512_){
_start:
{
lean_object* v___x_3513_; lean_object* v___f_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v_ctorApp_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; 
v___x_3513_ = lean_box(v___x_3502_);
lean_inc_ref(v_fields_3511_);
v___f_3514_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3514_, 0, v_fields_3511_);
lean_closure_set(v___f_3514_, 1, v___x_3513_);
lean_closure_set(v___f_3514_, 2, v_inst_3503_);
v___x_3515_ = l_Lean_Expr_const___override(v_targetCtor_3504_, v_us_3505_);
v___x_3516_ = l_Lean_mkAppN(v___x_3515_, v_params_3506_);
v_ctorApp_3517_ = l_Lean_mkAppN(v___x_3516_, v_fields_3511_);
v___x_3518_ = l_Lean_Expr_headBeta(v_tgt_3512_);
v___x_3519_ = lean_apply_5(v_alt_3507_, v_indInfo_3508_, v_ctorInfo_3509_, v_fields_3511_, v_ctorApp_3517_, v___x_3518_);
v___x_3520_ = lean_apply_4(v_toBind_3510_, lean_box(0), lean_box(0), v___x_3519_, v___f_3514_);
return v___x_3520_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__1___boxed(lean_object* v___x_3521_, lean_object* v_inst_3522_, lean_object* v_targetCtor_3523_, lean_object* v_us_3524_, lean_object* v_params_3525_, lean_object* v_alt_3526_, lean_object* v_indInfo_3527_, lean_object* v_ctorInfo_3528_, lean_object* v_toBind_3529_, lean_object* v_fields_3530_, lean_object* v_tgt_3531_){
_start:
{
uint8_t v___x_1249__boxed_3532_; lean_object* v_res_3533_; 
v___x_1249__boxed_3532_ = lean_unbox(v___x_3521_);
v_res_3533_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__1(v___x_1249__boxed_3532_, v_inst_3522_, v_targetCtor_3523_, v_us_3524_, v_params_3525_, v_alt_3526_, v_indInfo_3527_, v_ctorInfo_3528_, v_toBind_3529_, v_fields_3530_, v_tgt_3531_);
lean_dec_ref(v_tgt_3531_);
lean_dec_ref(v_params_3525_);
return v_res_3533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__2(lean_object* v_elimApp_3534_, lean_object* v_toPure_3535_, lean_object* v_minor_3536_){
_start:
{
lean_object* v_elimApp_3537_; lean_object* v___x_3538_; 
v_elimApp_3537_ = l_Lean_Expr_app___override(v_elimApp_3534_, v_minor_3536_);
v___x_3538_ = lean_apply_2(v_toPure_3535_, lean_box(0), v_elimApp_3537_);
return v___x_3538_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_3540_; lean_object* v___x_3541_; lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3544_; lean_object* v___x_3545_; 
v___x_3540_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_3541_ = lean_unsigned_to_nat(41u);
v___x_3542_ = lean_unsigned_to_nat(326u);
v___x_3543_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0));
v___x_3544_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_3545_ = l_mkPanicMessageWithDecl(v___x_3544_, v___x_3543_, v___x_3542_, v___x_3541_, v___x_3540_);
return v___x_3545_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3(lean_object* v_toPure_3546_, lean_object* v_numFields_3547_, lean_object* v_inst_3548_, lean_object* v_inst_3549_, lean_object* v___f_3550_, lean_object* v_toBind_3551_, lean_object* v___x_3552_, lean_object* v_____r_3553_, lean_object* v_elimApp_3554_, lean_object* v_body_3555_){
_start:
{
if (lean_ptr_tag(v_body_3555_) == 7)
{
lean_object* v_binderType_3556_; lean_object* v___f_3557_; lean_object* v___x_3558_; uint8_t v___x_3559_; lean_object* v___x_3560_; lean_object* v___x_3561_; 
v_binderType_3556_ = lean_ctor_get(v_body_3555_, 1);
lean_inc_ref(v_binderType_3556_);
lean_dec_ref_known(v_body_3555_, 3);
v___f_3557_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3557_, 0, v_elimApp_3554_);
lean_closure_set(v___f_3557_, 1, v_toPure_3546_);
v___x_3558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3558_, 0, v_numFields_3547_);
v___x_3559_ = 0;
v___x_3560_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_3548_, v_inst_3549_, v_binderType_3556_, v___x_3558_, v___f_3550_, v___x_3559_, v___x_3559_);
v___x_3561_ = lean_apply_4(v_toBind_3551_, lean_box(0), lean_box(0), v___x_3560_, v___f_3557_);
return v___x_3561_;
}
else
{
lean_object* v___x_3562_; lean_object* v___x_3563_; 
lean_dec_ref(v_body_3555_);
lean_dec_ref(v_elimApp_3554_);
lean_dec(v_toBind_3551_);
lean_dec(v___f_3550_);
lean_dec_ref(v_inst_3549_);
lean_dec_ref(v_inst_3548_);
lean_dec(v_numFields_3547_);
lean_dec(v_toPure_3546_);
v___x_3562_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__1, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__1_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__1);
v___x_3563_ = l_panic___redArg(v___x_3552_, v___x_3562_);
return v___x_3563_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___boxed(lean_object* v_toPure_3564_, lean_object* v_numFields_3565_, lean_object* v_inst_3566_, lean_object* v_inst_3567_, lean_object* v___f_3568_, lean_object* v_toBind_3569_, lean_object* v___x_3570_, lean_object* v_____r_3571_, lean_object* v_elimApp_3572_, lean_object* v_body_3573_){
_start:
{
lean_object* v_res_3574_; 
v_res_3574_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3(v_toPure_3564_, v_numFields_3565_, v_inst_3566_, v_inst_3567_, v___f_3568_, v_toBind_3569_, v___x_3570_, v_____r_3571_, v_elimApp_3572_, v_body_3573_);
lean_dec(v___x_3570_);
return v_res_3574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__4(lean_object* v___f_3575_, lean_object* v_elimApp_3576_, lean_object* v_body_3577_, lean_object* v_____r_3578_){
_start:
{
lean_object* v___x_3579_; 
v___x_3579_ = lean_apply_3(v___f_3575_, v_____r_3578_, v_elimApp_3576_, v_body_3577_);
return v___x_3579_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___closed__0(void){
_start:
{
lean_object* v___x_3580_; lean_object* v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3583_; lean_object* v___x_3584_; lean_object* v___x_3585_; 
v___x_3580_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_3581_ = lean_unsigned_to_nat(47u);
v___x_3582_ = lean_unsigned_to_nat(323u);
v___x_3583_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0));
v___x_3584_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_3585_ = l_mkPanicMessageWithDecl(v___x_3584_, v___x_3583_, v___x_3582_, v___x_3581_, v___x_3580_);
return v___x_3585_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5(lean_object* v_elimApp_3586_, lean_object* v_motive_3587_, lean_object* v_vars_3588_, uint8_t v___y_3589_, lean_object* v_ctorIdxEq_3590_, lean_object* v___f_3591_, lean_object* v___x_3592_, lean_object* v_toBind_3593_, lean_object* v_body_3594_){
_start:
{
lean_object* v___x_3595_; lean_object* v_elimApp_3596_; 
v___x_3595_ = l_Lean_Expr_app___override(v_elimApp_3586_, v_motive_3587_);
v_elimApp_3596_ = l_Lean_mkAppN(v___x_3595_, v_vars_3588_);
if (v___y_3589_ == 0)
{
if (lean_ptr_tag(v_body_3594_) == 7)
{
lean_object* v_body_3597_; lean_object* v_elimApp_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; 
lean_dec(v_toBind_3593_);
v_body_3597_ = lean_ctor_get(v_body_3594_, 2);
lean_inc_ref(v_body_3597_);
lean_dec_ref_known(v_body_3594_, 3);
v_elimApp_3598_ = l_Lean_Expr_app___override(v_elimApp_3596_, v_ctorIdxEq_3590_);
v___x_3599_ = lean_box(0);
v___x_3600_ = lean_apply_3(v___f_3591_, v___x_3599_, v_elimApp_3598_, v_body_3597_);
return v___x_3600_;
}
else
{
lean_object* v___f_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; 
lean_dec_ref(v_ctorIdxEq_3590_);
v___f_3601_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__4), 4, 3);
lean_closure_set(v___f_3601_, 0, v___f_3591_);
lean_closure_set(v___f_3601_, 1, v_elimApp_3596_);
lean_closure_set(v___f_3601_, 2, v_body_3594_);
v___x_3602_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___closed__0, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___closed__0_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___closed__0);
v___x_3603_ = l_panic___redArg(v___x_3592_, v___x_3602_);
v___x_3604_ = lean_apply_4(v_toBind_3593_, lean_box(0), lean_box(0), v___x_3603_, v___f_3601_);
return v___x_3604_;
}
}
else
{
lean_object* v___x_3605_; lean_object* v___x_3606_; 
lean_dec(v_toBind_3593_);
lean_dec_ref(v_ctorIdxEq_3590_);
v___x_3605_ = lean_box(0);
v___x_3606_ = lean_apply_3(v___f_3591_, v___x_3605_, v_elimApp_3596_, v_body_3594_);
return v___x_3606_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___boxed(lean_object* v_elimApp_3607_, lean_object* v_motive_3608_, lean_object* v_vars_3609_, lean_object* v___y_3610_, lean_object* v_ctorIdxEq_3611_, lean_object* v___f_3612_, lean_object* v___x_3613_, lean_object* v_toBind_3614_, lean_object* v_body_3615_){
_start:
{
uint8_t v___y_1352__boxed_3616_; lean_object* v_res_3617_; 
v___y_1352__boxed_3616_ = lean_unbox(v___y_3610_);
v_res_3617_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5(v_elimApp_3607_, v_motive_3608_, v_vars_3609_, v___y_1352__boxed_3616_, v_ctorIdxEq_3611_, v___f_3612_, v___x_3613_, v_toBind_3614_, v_body_3615_);
lean_dec(v___x_3613_);
lean_dec_ref(v_vars_3609_);
return v_res_3617_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__6(lean_object* v_body_3618_, lean_object* v_indices_3619_, lean_object* v_discr_3620_, lean_object* v_elimApp_3621_, uint8_t v___y_3622_, lean_object* v_ctorIdxEq_3623_, lean_object* v___f_3624_, lean_object* v___x_3625_, lean_object* v_toBind_3626_, lean_object* v_inst_3627_, lean_object* v_motive_3628_){
_start:
{
lean_object* v_body_3629_; lean_object* v_vars_3630_; lean_object* v___x_3631_; lean_object* v___f_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; 
v_body_3629_ = lean_expr_instantiate1(v_body_3618_, v_motive_3628_);
v_vars_3630_ = lean_array_push(v_indices_3619_, v_discr_3620_);
v___x_3631_ = lean_box(v___y_3622_);
lean_inc(v_toBind_3626_);
lean_inc_ref(v_vars_3630_);
v___f_3632_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___boxed), 9, 8);
lean_closure_set(v___f_3632_, 0, v_elimApp_3621_);
lean_closure_set(v___f_3632_, 1, v_motive_3628_);
lean_closure_set(v___f_3632_, 2, v_vars_3630_);
lean_closure_set(v___f_3632_, 3, v___x_3631_);
lean_closure_set(v___f_3632_, 4, v_ctorIdxEq_3623_);
lean_closure_set(v___f_3632_, 5, v___f_3624_);
lean_closure_set(v___f_3632_, 6, v___x_3625_);
lean_closure_set(v___f_3632_, 7, v_toBind_3626_);
v___x_3633_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateForall___boxed), 7, 2);
lean_closure_set(v___x_3633_, 0, v_body_3629_);
lean_closure_set(v___x_3633_, 1, v_vars_3630_);
v___x_3634_ = lean_apply_2(v_inst_3627_, lean_box(0), v___x_3633_);
v___x_3635_ = lean_apply_4(v_toBind_3626_, lean_box(0), lean_box(0), v___x_3634_, v___f_3632_);
return v___x_3635_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__6___boxed(lean_object* v_body_3636_, lean_object* v_indices_3637_, lean_object* v_discr_3638_, lean_object* v_elimApp_3639_, lean_object* v___y_3640_, lean_object* v_ctorIdxEq_3641_, lean_object* v___f_3642_, lean_object* v___x_3643_, lean_object* v_toBind_3644_, lean_object* v_inst_3645_, lean_object* v_motive_3646_){
_start:
{
uint8_t v___y_1391__boxed_3647_; lean_object* v_res_3648_; 
v___y_1391__boxed_3647_ = lean_unbox(v___y_3640_);
v_res_3648_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__6(v_body_3636_, v_indices_3637_, v_discr_3638_, v_elimApp_3639_, v___y_1391__boxed_3647_, v_ctorIdxEq_3641_, v___f_3642_, v___x_3643_, v_toBind_3644_, v_inst_3645_, v_motive_3646_);
lean_dec_ref(v_body_3636_);
return v_res_3648_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___closed__0(void){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; 
v___x_3649_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_3650_ = lean_unsigned_to_nat(51u);
v___x_3651_ = lean_unsigned_to_nat(315u);
v___x_3652_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0));
v___x_3653_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_3654_ = l_mkPanicMessageWithDecl(v___x_3653_, v___x_3652_, v___x_3651_, v___x_3650_, v___x_3649_);
return v___x_3654_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7(lean_object* v_indices_3655_, lean_object* v_discr_3656_, lean_object* v_elimApp_3657_, uint8_t v___y_3658_, lean_object* v_ctorIdxEq_3659_, lean_object* v___f_3660_, lean_object* v___x_3661_, lean_object* v_toBind_3662_, lean_object* v_inst_3663_, lean_object* v_computeMotive_3664_, lean_object* v___x_3665_, lean_object* v_elimType_3666_){
_start:
{
if (lean_ptr_tag(v_elimType_3666_) == 7)
{
lean_object* v_binderType_3667_; lean_object* v_body_3668_; lean_object* v___x_3669_; lean_object* v___f_3670_; lean_object* v___x_3671_; lean_object* v___x_3672_; 
v_binderType_3667_ = lean_ctor_get(v_elimType_3666_, 1);
lean_inc_ref(v_binderType_3667_);
v_body_3668_ = lean_ctor_get(v_elimType_3666_, 2);
lean_inc_ref(v_body_3668_);
lean_dec_ref_known(v_elimType_3666_, 3);
v___x_3669_ = lean_box(v___y_3658_);
lean_inc(v_toBind_3662_);
lean_inc_ref(v_indices_3655_);
v___f_3670_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__6___boxed), 11, 10);
lean_closure_set(v___f_3670_, 0, v_body_3668_);
lean_closure_set(v___f_3670_, 1, v_indices_3655_);
lean_closure_set(v___f_3670_, 2, v_discr_3656_);
lean_closure_set(v___f_3670_, 3, v_elimApp_3657_);
lean_closure_set(v___f_3670_, 4, v___x_3669_);
lean_closure_set(v___f_3670_, 5, v_ctorIdxEq_3659_);
lean_closure_set(v___f_3670_, 6, v___f_3660_);
lean_closure_set(v___f_3670_, 7, v___x_3661_);
lean_closure_set(v___f_3670_, 8, v_toBind_3662_);
lean_closure_set(v___f_3670_, 9, v_inst_3663_);
v___x_3671_ = lean_apply_2(v_computeMotive_3664_, v_binderType_3667_, v_indices_3655_);
v___x_3672_ = lean_apply_4(v_toBind_3662_, lean_box(0), lean_box(0), v___x_3671_, v___f_3670_);
return v___x_3672_;
}
else
{
lean_object* v___x_3673_; lean_object* v___x_3674_; 
lean_dec_ref(v_elimType_3666_);
lean_dec(v_computeMotive_3664_);
lean_dec(v_inst_3663_);
lean_dec(v_toBind_3662_);
lean_dec(v___x_3661_);
lean_dec(v___f_3660_);
lean_dec_ref(v_ctorIdxEq_3659_);
lean_dec_ref(v_elimApp_3657_);
lean_dec_ref(v_discr_3656_);
lean_dec_ref(v_indices_3655_);
v___x_3673_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___closed__0, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___closed__0_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___closed__0);
v___x_3674_ = l_panic___redArg(v___x_3665_, v___x_3673_);
return v___x_3674_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___boxed(lean_object* v_indices_3675_, lean_object* v_discr_3676_, lean_object* v_elimApp_3677_, lean_object* v___y_3678_, lean_object* v_ctorIdxEq_3679_, lean_object* v___f_3680_, lean_object* v___x_3681_, lean_object* v_toBind_3682_, lean_object* v_inst_3683_, lean_object* v_computeMotive_3684_, lean_object* v___x_3685_, lean_object* v_elimType_3686_){
_start:
{
uint8_t v___y_1430__boxed_3687_; lean_object* v_res_3688_; 
v___y_1430__boxed_3687_ = lean_unbox(v___y_3678_);
v_res_3688_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7(v_indices_3675_, v_discr_3676_, v_elimApp_3677_, v___y_1430__boxed_3687_, v_ctorIdxEq_3679_, v___f_3680_, v___x_3681_, v_toBind_3682_, v_inst_3683_, v_computeMotive_3684_, v___x_3685_, v_elimType_3686_);
lean_dec(v___x_3685_);
return v_res_3688_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__8(lean_object* v_resultSort_3689_, lean_object* v_us_3690_, lean_object* v___y_3691_, lean_object* v_params_3692_, lean_object* v_indices_3693_, lean_object* v_discr_3694_, uint8_t v___y_3695_, lean_object* v_ctorIdxEq_3696_, lean_object* v___f_3697_, lean_object* v___x_3698_, lean_object* v_toBind_3699_, lean_object* v_inst_3700_, lean_object* v_computeMotive_3701_, lean_object* v___x_3702_, lean_object* v_____r_3703_){
_start:
{
lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v_elimApp_3706_; lean_object* v___x_3707_; lean_object* v___f_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; lean_object* v___x_3711_; 
v___x_3704_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3704_, 0, v_resultSort_3689_);
lean_ctor_set(v___x_3704_, 1, v_us_3690_);
v___x_3705_ = l_Lean_Expr_const___override(v___y_3691_, v___x_3704_);
v_elimApp_3706_ = l_Lean_mkAppN(v___x_3705_, v_params_3692_);
v___x_3707_ = lean_box(v___y_3695_);
lean_inc(v_inst_3700_);
lean_inc(v_toBind_3699_);
lean_inc_ref(v_elimApp_3706_);
v___f_3708_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___boxed), 12, 11);
lean_closure_set(v___f_3708_, 0, v_indices_3693_);
lean_closure_set(v___f_3708_, 1, v_discr_3694_);
lean_closure_set(v___f_3708_, 2, v_elimApp_3706_);
lean_closure_set(v___f_3708_, 3, v___x_3707_);
lean_closure_set(v___f_3708_, 4, v_ctorIdxEq_3696_);
lean_closure_set(v___f_3708_, 5, v___f_3697_);
lean_closure_set(v___f_3708_, 6, v___x_3698_);
lean_closure_set(v___f_3708_, 7, v_toBind_3699_);
lean_closure_set(v___f_3708_, 8, v_inst_3700_);
lean_closure_set(v___f_3708_, 9, v_computeMotive_3701_);
lean_closure_set(v___f_3708_, 10, v___x_3702_);
v___x_3709_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_3709_, 0, v_elimApp_3706_);
v___x_3710_ = lean_apply_2(v_inst_3700_, lean_box(0), v___x_3709_);
v___x_3711_ = lean_apply_4(v_toBind_3699_, lean_box(0), lean_box(0), v___x_3710_, v___f_3708_);
return v___x_3711_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__8___boxed(lean_object* v_resultSort_3712_, lean_object* v_us_3713_, lean_object* v___y_3714_, lean_object* v_params_3715_, lean_object* v_indices_3716_, lean_object* v_discr_3717_, lean_object* v___y_3718_, lean_object* v_ctorIdxEq_3719_, lean_object* v___f_3720_, lean_object* v___x_3721_, lean_object* v_toBind_3722_, lean_object* v_inst_3723_, lean_object* v_computeMotive_3724_, lean_object* v___x_3725_, lean_object* v_____r_3726_){
_start:
{
uint8_t v___y_1471__boxed_3727_; lean_object* v_res_3728_; 
v___y_1471__boxed_3727_ = lean_unbox(v___y_3718_);
v_res_3728_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__8(v_resultSort_3712_, v_us_3713_, v___y_3714_, v_params_3715_, v_indices_3716_, v_discr_3717_, v___y_1471__boxed_3727_, v_ctorIdxEq_3719_, v___f_3720_, v___x_3721_, v_toBind_3722_, v_inst_3723_, v_computeMotive_3724_, v___x_3725_, v_____r_3726_);
lean_dec_ref(v_params_3715_);
return v_res_3728_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__9(lean_object* v___f_3729_, lean_object* v_____r_3730_){
_start:
{
lean_object* v___x_3731_; 
v___x_3731_ = lean_apply_1(v___f_3729_, v_____r_3730_);
return v___x_3731_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__1(void){
_start:
{
lean_object* v___x_3733_; lean_object* v___x_3734_; 
v___x_3733_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__0));
v___x_3734_ = l_Lean_stringToMessageData(v___x_3733_);
return v___x_3734_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__5(void){
_start:
{
lean_object* v___x_3741_; lean_object* v___x_3742_; 
v___x_3741_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__4));
v___x_3742_ = l_Lean_stringToMessageData(v___x_3741_);
return v___x_3742_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__7(void){
_start:
{
lean_object* v___x_3744_; lean_object* v___x_3745_; 
v___x_3744_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__6));
v___x_3745_ = l_Lean_stringToMessageData(v___x_3744_);
return v___x_3745_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10(lean_object* v_levelParams_3746_, lean_object* v_name_3747_, lean_object* v_inst_3748_, lean_object* v_inst_3749_, lean_object* v_toBind_3750_, lean_object* v___f_3751_, lean_object* v___f_3752_, lean_object* v_elimVal_3753_){
_start:
{
lean_object* v_levelParams_3754_; lean_object* v___x_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; uint8_t v___x_3759_; 
v_levelParams_3754_ = lean_ctor_get(v_elimVal_3753_, 1);
v___x_3755_ = l_List_lengthTR___redArg(v_levelParams_3754_);
v___x_3756_ = l_List_lengthTR___redArg(v_levelParams_3746_);
v___x_3757_ = lean_unsigned_to_nat(1u);
v___x_3758_ = lean_nat_add(v___x_3756_, v___x_3757_);
lean_dec(v___x_3756_);
v___x_3759_ = lean_nat_dec_eq(v___x_3755_, v___x_3758_);
lean_dec(v___x_3758_);
lean_dec(v___x_3755_);
if (v___x_3759_ == 0)
{
lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3770_; lean_object* v___x_3771_; 
lean_dec(v___f_3752_);
v___x_3760_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__1, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__1_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__1);
v___x_3761_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3));
v___x_3762_ = l_Lean_MessageData_ofConstName(v___x_3761_, v___x_3759_);
v___x_3763_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3763_, 0, v___x_3760_);
lean_ctor_set(v___x_3763_, 1, v___x_3762_);
v___x_3764_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__5, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__5_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__5);
v___x_3765_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3765_, 0, v___x_3763_);
lean_ctor_set(v___x_3765_, 1, v___x_3764_);
v___x_3766_ = l_Lean_MessageData_ofConstName(v_name_3747_, v___x_3759_);
v___x_3767_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3767_, 0, v___x_3765_);
lean_ctor_set(v___x_3767_, 1, v___x_3766_);
v___x_3768_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__7, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__7_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__7);
v___x_3769_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3769_, 0, v___x_3767_);
lean_ctor_set(v___x_3769_, 1, v___x_3768_);
v___x_3770_ = l_Lean_throwError___redArg(v_inst_3748_, v_inst_3749_, v___x_3769_);
v___x_3771_ = lean_apply_4(v_toBind_3750_, lean_box(0), lean_box(0), v___x_3770_, v___f_3751_);
return v___x_3771_;
}
else
{
lean_object* v___x_3772_; lean_object* v___x_3773_; 
lean_dec(v___f_3751_);
lean_dec(v_toBind_3750_);
lean_dec_ref(v_inst_3749_);
lean_dec_ref(v_inst_3748_);
lean_dec(v_name_3747_);
v___x_3772_ = lean_box(0);
v___x_3773_ = lean_apply_1(v___f_3752_, v___x_3772_);
return v___x_3773_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___boxed(lean_object* v_levelParams_3774_, lean_object* v_name_3775_, lean_object* v_inst_3776_, lean_object* v_inst_3777_, lean_object* v_toBind_3778_, lean_object* v___f_3779_, lean_object* v___f_3780_, lean_object* v_elimVal_3781_){
_start:
{
lean_object* v_res_3782_; 
v_res_3782_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10(v_levelParams_3774_, v_name_3775_, v_inst_3776_, v_inst_3777_, v_toBind_3778_, v___f_3779_, v___f_3780_, v_elimVal_3781_);
lean_dec_ref(v_elimVal_3781_);
lean_dec(v_levelParams_3774_);
return v_res_3782_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__11(lean_object* v_args_3783_, lean_object* v_numParams_3784_, uint8_t v___x_3785_, lean_object* v_inst_3786_, lean_object* v_targetCtor_3787_, lean_object* v_us_3788_, lean_object* v_alt_3789_, lean_object* v_indInfo_3790_, lean_object* v_ctorInfo_3791_, lean_object* v_toBind_3792_, lean_object* v_toPure_3793_, lean_object* v_numFields_3794_, lean_object* v_inst_3795_, lean_object* v_inst_3796_, lean_object* v___x_3797_, lean_object* v___x_3798_, lean_object* v_discr_3799_, lean_object* v_ctorIdxEq_3800_, lean_object* v___x_3801_, lean_object* v_computeMotive_3802_, lean_object* v_levelParams_3803_, lean_object* v_name_3804_, lean_object* v_inst_3805_, lean_object* v_inst_3806_, lean_object* v_ctors_3807_, lean_object* v_resultSort_3808_){
_start:
{
lean_object* v___x_3809_; lean_object* v_params_3810_; lean_object* v___x_3811_; lean_object* v___f_3812_; lean_object* v___f_3813_; lean_object* v_indices_3814_; uint8_t v___y_3816_; lean_object* v___y_3817_; uint8_t v___y_3825_; 
v___x_3809_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_3784_);
v_params_3810_ = l_Array_extract___redArg(v_args_3783_, v___x_3809_, v_numParams_3784_);
v___x_3811_ = lean_box(v___x_3785_);
lean_inc_n(v_toBind_3792_, 2);
lean_inc_ref(v_params_3810_);
lean_inc(v_us_3788_);
lean_inc(v_targetCtor_3787_);
lean_inc(v_inst_3786_);
v___f_3812_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__1___boxed), 11, 9);
lean_closure_set(v___f_3812_, 0, v___x_3811_);
lean_closure_set(v___f_3812_, 1, v_inst_3786_);
lean_closure_set(v___f_3812_, 2, v_targetCtor_3787_);
lean_closure_set(v___f_3812_, 3, v_us_3788_);
lean_closure_set(v___f_3812_, 4, v_params_3810_);
lean_closure_set(v___f_3812_, 5, v_alt_3789_);
lean_closure_set(v___f_3812_, 6, v_indInfo_3790_);
lean_closure_set(v___f_3812_, 7, v_ctorInfo_3791_);
lean_closure_set(v___f_3812_, 8, v_toBind_3792_);
lean_inc(v___x_3797_);
lean_inc_ref(v_inst_3796_);
v___f_3813_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___boxed), 10, 7);
lean_closure_set(v___f_3813_, 0, v_toPure_3793_);
lean_closure_set(v___f_3813_, 1, v_numFields_3794_);
lean_closure_set(v___f_3813_, 2, v_inst_3795_);
lean_closure_set(v___f_3813_, 3, v_inst_3796_);
lean_closure_set(v___f_3813_, 4, v___f_3812_);
lean_closure_set(v___f_3813_, 5, v_toBind_3792_);
lean_closure_set(v___f_3813_, 6, v___x_3797_);
v_indices_3814_ = l_Array_extract___redArg(v_args_3783_, v_numParams_3784_, v___x_3798_);
if (lean_obj_tag(v_ctors_3807_) == 1)
{
lean_object* v_tail_3829_; 
v_tail_3829_ = lean_ctor_get(v_ctors_3807_, 1);
if (lean_obj_tag(v_tail_3829_) == 0)
{
if (v___x_3785_ == 0)
{
v___y_3825_ = v___x_3785_;
goto v___jp_3824_;
}
else
{
lean_object* v___x_3830_; 
lean_dec(v_targetCtor_3787_);
lean_inc(v_name_3804_);
v___x_3830_ = l_Lean_mkCasesOnName(v_name_3804_);
v___y_3816_ = v___x_3785_;
v___y_3817_ = v___x_3830_;
goto v___jp_3815_;
}
}
else
{
goto v___jp_3827_;
}
}
else
{
goto v___jp_3827_;
}
v___jp_3815_:
{
lean_object* v___x_3818_; lean_object* v___f_3819_; lean_object* v___f_3820_; lean_object* v___f_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; 
v___x_3818_ = lean_box(v___y_3816_);
lean_inc_n(v_toBind_3792_, 2);
lean_inc(v___y_3817_);
v___f_3819_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__8___boxed), 15, 14);
lean_closure_set(v___f_3819_, 0, v_resultSort_3808_);
lean_closure_set(v___f_3819_, 1, v_us_3788_);
lean_closure_set(v___f_3819_, 2, v___y_3817_);
lean_closure_set(v___f_3819_, 3, v_params_3810_);
lean_closure_set(v___f_3819_, 4, v_indices_3814_);
lean_closure_set(v___f_3819_, 5, v_discr_3799_);
lean_closure_set(v___f_3819_, 6, v___x_3818_);
lean_closure_set(v___f_3819_, 7, v_ctorIdxEq_3800_);
lean_closure_set(v___f_3819_, 8, v___f_3813_);
lean_closure_set(v___f_3819_, 9, v___x_3801_);
lean_closure_set(v___f_3819_, 10, v_toBind_3792_);
lean_closure_set(v___f_3819_, 11, v_inst_3786_);
lean_closure_set(v___f_3819_, 12, v_computeMotive_3802_);
lean_closure_set(v___f_3819_, 13, v___x_3797_);
lean_inc_ref(v___f_3819_);
v___f_3820_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__9), 2, 1);
lean_closure_set(v___f_3820_, 0, v___f_3819_);
lean_inc_ref(v_inst_3805_);
lean_inc_ref(v_inst_3796_);
v___f_3821_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___boxed), 8, 7);
lean_closure_set(v___f_3821_, 0, v_levelParams_3803_);
lean_closure_set(v___f_3821_, 1, v_name_3804_);
lean_closure_set(v___f_3821_, 2, v_inst_3796_);
lean_closure_set(v___f_3821_, 3, v_inst_3805_);
lean_closure_set(v___f_3821_, 4, v_toBind_3792_);
lean_closure_set(v___f_3821_, 5, v___f_3820_);
lean_closure_set(v___f_3821_, 6, v___f_3819_);
v___x_3822_ = l_Lean_getConstVal___redArg(v_inst_3796_, v_inst_3806_, v_inst_3805_, v___y_3817_);
v___x_3823_ = lean_apply_4(v_toBind_3792_, lean_box(0), lean_box(0), v___x_3822_, v___f_3821_);
return v___x_3823_;
}
v___jp_3824_:
{
lean_object* v___x_3826_; 
lean_inc(v_name_3804_);
v___x_3826_ = l_Lean_mkConstructorElimName(v_name_3804_, v_targetCtor_3787_);
v___y_3816_ = v___y_3825_;
v___y_3817_ = v___x_3826_;
goto v___jp_3815_;
}
v___jp_3827_:
{
uint8_t v___x_3828_; 
v___x_3828_ = 0;
v___y_3825_ = v___x_3828_;
goto v___jp_3824_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_args_3831_ = _args[0];
lean_object* v_numParams_3832_ = _args[1];
lean_object* v___x_3833_ = _args[2];
lean_object* v_inst_3834_ = _args[3];
lean_object* v_targetCtor_3835_ = _args[4];
lean_object* v_us_3836_ = _args[5];
lean_object* v_alt_3837_ = _args[6];
lean_object* v_indInfo_3838_ = _args[7];
lean_object* v_ctorInfo_3839_ = _args[8];
lean_object* v_toBind_3840_ = _args[9];
lean_object* v_toPure_3841_ = _args[10];
lean_object* v_numFields_3842_ = _args[11];
lean_object* v_inst_3843_ = _args[12];
lean_object* v_inst_3844_ = _args[13];
lean_object* v___x_3845_ = _args[14];
lean_object* v___x_3846_ = _args[15];
lean_object* v_discr_3847_ = _args[16];
lean_object* v_ctorIdxEq_3848_ = _args[17];
lean_object* v___x_3849_ = _args[18];
lean_object* v_computeMotive_3850_ = _args[19];
lean_object* v_levelParams_3851_ = _args[20];
lean_object* v_name_3852_ = _args[21];
lean_object* v_inst_3853_ = _args[22];
lean_object* v_inst_3854_ = _args[23];
lean_object* v_ctors_3855_ = _args[24];
lean_object* v_resultSort_3856_ = _args[25];
_start:
{
uint8_t v___x_1612__boxed_3857_; lean_object* v_res_3858_; 
v___x_1612__boxed_3857_ = lean_unbox(v___x_3833_);
v_res_3858_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__11(v_args_3831_, v_numParams_3832_, v___x_1612__boxed_3857_, v_inst_3834_, v_targetCtor_3835_, v_us_3836_, v_alt_3837_, v_indInfo_3838_, v_ctorInfo_3839_, v_toBind_3840_, v_toPure_3841_, v_numFields_3842_, v_inst_3843_, v_inst_3844_, v___x_3845_, v___x_3846_, v_discr_3847_, v_ctorIdxEq_3848_, v___x_3849_, v_computeMotive_3850_, v_levelParams_3851_, v_name_3852_, v_inst_3853_, v_inst_3854_, v_ctors_3855_, v_resultSort_3856_);
lean_dec(v_ctors_3855_);
lean_dec_ref(v_args_3831_);
return v_res_3858_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__1(void){
_start:
{
lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___x_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; 
v___x_3860_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__0));
v___x_3861_ = lean_unsigned_to_nat(4u);
v___x_3862_ = lean_unsigned_to_nat(298u);
v___x_3863_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0));
v___x_3864_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_3865_ = l_mkPanicMessageWithDecl(v___x_3864_, v___x_3863_, v___x_3862_, v___x_3861_, v___x_3860_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12(lean_object* v_args_3866_, lean_object* v_numParams_3867_, lean_object* v_numIndices_3868_, lean_object* v___x_3869_, lean_object* v_inst_3870_, lean_object* v_targetCtor_3871_, lean_object* v_us_3872_, lean_object* v_alt_3873_, lean_object* v_indInfo_3874_, lean_object* v_ctorInfo_3875_, lean_object* v_toBind_3876_, lean_object* v_toPure_3877_, lean_object* v_numFields_3878_, lean_object* v_inst_3879_, lean_object* v_inst_3880_, lean_object* v_discr_3881_, lean_object* v_ctorIdxEq_3882_, lean_object* v___x_3883_, lean_object* v_computeMotive_3884_, lean_object* v_levelParams_3885_, lean_object* v_name_3886_, lean_object* v_inst_3887_, lean_object* v_inst_3888_, lean_object* v_ctors_3889_, lean_object* v_resultType_3890_, lean_object* v_____r_3891_){
_start:
{
lean_object* v___x_3892_; lean_object* v___x_3893_; uint8_t v___x_3894_; 
v___x_3892_ = lean_array_get_size(v_args_3866_);
v___x_3893_ = lean_nat_add(v_numParams_3867_, v_numIndices_3868_);
v___x_3894_ = lean_nat_dec_eq(v___x_3892_, v___x_3893_);
lean_dec(v___x_3893_);
if (v___x_3894_ == 0)
{
lean_object* v___x_3895_; lean_object* v___x_3896_; 
lean_dec_ref(v_resultType_3890_);
lean_dec(v_ctors_3889_);
lean_dec_ref(v_inst_3888_);
lean_dec_ref(v_inst_3887_);
lean_dec(v_name_3886_);
lean_dec(v_levelParams_3885_);
lean_dec(v_computeMotive_3884_);
lean_dec(v___x_3883_);
lean_dec_ref(v_ctorIdxEq_3882_);
lean_dec_ref(v_discr_3881_);
lean_dec_ref(v_inst_3880_);
lean_dec_ref(v_inst_3879_);
lean_dec(v_numFields_3878_);
lean_dec(v_toPure_3877_);
lean_dec(v_toBind_3876_);
lean_dec_ref(v_ctorInfo_3875_);
lean_dec_ref(v_indInfo_3874_);
lean_dec(v_alt_3873_);
lean_dec(v_us_3872_);
lean_dec(v_targetCtor_3871_);
lean_dec(v_inst_3870_);
lean_dec(v_numParams_3867_);
lean_dec_ref(v_args_3866_);
v___x_3895_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__1, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__1_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__1);
v___x_3896_ = l_panic___redArg(v___x_3869_, v___x_3895_);
lean_dec(v___x_3869_);
return v___x_3896_;
}
else
{
lean_object* v___x_3897_; lean_object* v___f_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; 
v___x_3897_ = lean_box(v___x_3894_);
lean_inc(v_toBind_3876_);
lean_inc(v_inst_3870_);
v___f_3898_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__11___boxed), 26, 25);
lean_closure_set(v___f_3898_, 0, v_args_3866_);
lean_closure_set(v___f_3898_, 1, v_numParams_3867_);
lean_closure_set(v___f_3898_, 2, v___x_3897_);
lean_closure_set(v___f_3898_, 3, v_inst_3870_);
lean_closure_set(v___f_3898_, 4, v_targetCtor_3871_);
lean_closure_set(v___f_3898_, 5, v_us_3872_);
lean_closure_set(v___f_3898_, 6, v_alt_3873_);
lean_closure_set(v___f_3898_, 7, v_indInfo_3874_);
lean_closure_set(v___f_3898_, 8, v_ctorInfo_3875_);
lean_closure_set(v___f_3898_, 9, v_toBind_3876_);
lean_closure_set(v___f_3898_, 10, v_toPure_3877_);
lean_closure_set(v___f_3898_, 11, v_numFields_3878_);
lean_closure_set(v___f_3898_, 12, v_inst_3879_);
lean_closure_set(v___f_3898_, 13, v_inst_3880_);
lean_closure_set(v___f_3898_, 14, v___x_3869_);
lean_closure_set(v___f_3898_, 15, v___x_3892_);
lean_closure_set(v___f_3898_, 16, v_discr_3881_);
lean_closure_set(v___f_3898_, 17, v_ctorIdxEq_3882_);
lean_closure_set(v___f_3898_, 18, v___x_3883_);
lean_closure_set(v___f_3898_, 19, v_computeMotive_3884_);
lean_closure_set(v___f_3898_, 20, v_levelParams_3885_);
lean_closure_set(v___f_3898_, 21, v_name_3886_);
lean_closure_set(v___f_3898_, 22, v_inst_3887_);
lean_closure_set(v___f_3898_, 23, v_inst_3888_);
lean_closure_set(v___f_3898_, 24, v_ctors_3889_);
v___x_3899_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_3899_, 0, v_resultType_3890_);
v___x_3900_ = lean_apply_2(v_inst_3870_, lean_box(0), v___x_3899_);
v___x_3901_ = lean_apply_4(v_toBind_3876_, lean_box(0), lean_box(0), v___x_3900_, v___f_3898_);
return v___x_3901_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___boxed(lean_object** _args){
lean_object* v_args_3902_ = _args[0];
lean_object* v_numParams_3903_ = _args[1];
lean_object* v_numIndices_3904_ = _args[2];
lean_object* v___x_3905_ = _args[3];
lean_object* v_inst_3906_ = _args[4];
lean_object* v_targetCtor_3907_ = _args[5];
lean_object* v_us_3908_ = _args[6];
lean_object* v_alt_3909_ = _args[7];
lean_object* v_indInfo_3910_ = _args[8];
lean_object* v_ctorInfo_3911_ = _args[9];
lean_object* v_toBind_3912_ = _args[10];
lean_object* v_toPure_3913_ = _args[11];
lean_object* v_numFields_3914_ = _args[12];
lean_object* v_inst_3915_ = _args[13];
lean_object* v_inst_3916_ = _args[14];
lean_object* v_discr_3917_ = _args[15];
lean_object* v_ctorIdxEq_3918_ = _args[16];
lean_object* v___x_3919_ = _args[17];
lean_object* v_computeMotive_3920_ = _args[18];
lean_object* v_levelParams_3921_ = _args[19];
lean_object* v_name_3922_ = _args[20];
lean_object* v_inst_3923_ = _args[21];
lean_object* v_inst_3924_ = _args[22];
lean_object* v_ctors_3925_ = _args[23];
lean_object* v_resultType_3926_ = _args[24];
lean_object* v_____r_3927_ = _args[25];
_start:
{
lean_object* v_res_3928_; 
v_res_3928_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12(v_args_3902_, v_numParams_3903_, v_numIndices_3904_, v___x_3905_, v_inst_3906_, v_targetCtor_3907_, v_us_3908_, v_alt_3909_, v_indInfo_3910_, v_ctorInfo_3911_, v_toBind_3912_, v_toPure_3913_, v_numFields_3914_, v_inst_3915_, v_inst_3916_, v_discr_3917_, v_ctorIdxEq_3918_, v___x_3919_, v_computeMotive_3920_, v_levelParams_3921_, v_name_3922_, v_inst_3923_, v_inst_3924_, v_ctors_3925_, v_resultType_3926_, v_____r_3927_);
lean_dec(v_numIndices_3904_);
return v_res_3928_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1(void){
_start:
{
lean_object* v___x_3930_; lean_object* v___x_3931_; 
v___x_3930_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__0));
v___x_3931_ = l_Lean_stringToMessageData(v___x_3930_);
return v___x_3931_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__3(void){
_start:
{
lean_object* v___x_3933_; lean_object* v___x_3934_; 
v___x_3933_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__2));
v___x_3934_ = l_Lean_stringToMessageData(v___x_3933_);
return v___x_3934_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__5(void){
_start:
{
lean_object* v___x_3936_; lean_object* v___x_3937_; 
v___x_3936_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__4));
v___x_3937_ = l_Lean_stringToMessageData(v___x_3936_);
return v___x_3937_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__6(void){
_start:
{
uint8_t v___x_3938_; lean_object* v___x_3939_; lean_object* v___x_3940_; 
v___x_3938_ = 0;
v___x_3939_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3));
v___x_3940_ = l_Lean_MessageData_ofConstName(v___x_3939_, v___x_3938_);
return v___x_3940_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__7(void){
_start:
{
lean_object* v___x_3941_; lean_object* v___x_3942_; lean_object* v___x_3943_; 
v___x_3941_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__6, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__6_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__6);
v___x_3942_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1);
v___x_3943_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3943_, 0, v___x_3942_);
lean_ctor_set(v___x_3943_, 1, v___x_3941_);
return v___x_3943_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__9(void){
_start:
{
lean_object* v___x_3945_; lean_object* v___x_3946_; 
v___x_3945_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__8));
v___x_3946_ = l_Lean_stringToMessageData(v___x_3945_);
return v___x_3946_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__10(void){
_start:
{
lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; 
v___x_3947_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__9, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__9_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__9);
v___x_3948_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__7, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__7_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__7);
v___x_3949_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3949_, 0, v___x_3948_);
lean_ctor_set(v___x_3949_, 1, v___x_3947_);
return v___x_3949_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14(lean_object* v_indInfo_3952_, lean_object* v___x_3953_, lean_object* v_inst_3954_, lean_object* v_targetCtor_3955_, lean_object* v_alt_3956_, lean_object* v_ctorInfo_3957_, lean_object* v_toBind_3958_, lean_object* v_toPure_3959_, lean_object* v_numFields_3960_, lean_object* v_inst_3961_, lean_object* v_inst_3962_, lean_object* v_discr_3963_, lean_object* v_ctorIdxEq_3964_, lean_object* v___x_3965_, lean_object* v_computeMotive_3966_, lean_object* v_inst_3967_, lean_object* v_inst_3968_, lean_object* v_resultType_3969_, lean_object* v_type_3970_){
_start:
{
lean_object* v_fn_3972_; lean_object* v_args_3973_; lean_object* v___x_4007_; uint8_t v___x_4008_; 
v___x_4007_ = l_Lean_Expr_getAppFn(v_type_3970_);
v___x_4008_ = l_Lean_Expr_isApp(v_type_3970_);
if (v___x_4008_ == 0)
{
lean_object* v___x_4009_; 
v___x_4009_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__11));
v_fn_3972_ = v___x_4007_;
v_args_3973_ = v___x_4009_;
goto v___jp_3971_;
}
else
{
lean_object* v___x_4010_; lean_object* v___x_4011_; 
v___x_4010_ = l_Lean_Expr_getAppNumArgs(v_type_3970_);
v___x_4011_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4010_, v_type_3970_);
lean_dec(v___x_4010_);
v_fn_3972_ = v___x_4007_;
v_args_3973_ = v___x_4011_;
goto v___jp_3971_;
}
v___jp_3971_:
{
if (lean_ptr_tag(v_fn_3972_) == 4)
{
lean_object* v_toConstantVal_3974_; lean_object* v_declName_3975_; lean_object* v_us_3976_; lean_object* v_numParams_3977_; lean_object* v_numIndices_3978_; lean_object* v_ctors_3979_; lean_object* v_name_3980_; lean_object* v_levelParams_3981_; lean_object* v___f_3982_; uint8_t v___x_3983_; 
lean_dec_ref(v_type_3970_);
v_toConstantVal_3974_ = lean_ctor_get(v_indInfo_3952_, 0);
v_declName_3975_ = lean_ctor_get(v_fn_3972_, 0);
lean_inc(v_declName_3975_);
v_us_3976_ = lean_ctor_get(v_fn_3972_, 1);
lean_inc_n(v_us_3976_, 2);
lean_dec_ref_known(v_fn_3972_, 2);
v_numParams_3977_ = lean_ctor_get(v_indInfo_3952_, 1);
lean_inc_n(v_numParams_3977_, 2);
v_numIndices_3978_ = lean_ctor_get(v_indInfo_3952_, 2);
lean_inc_n(v_numIndices_3978_, 2);
v_ctors_3979_ = lean_ctor_get(v_indInfo_3952_, 4);
lean_inc_n(v_ctors_3979_, 2);
v_name_3980_ = lean_ctor_get(v_toConstantVal_3974_, 0);
lean_inc_n(v_name_3980_, 2);
v_levelParams_3981_ = lean_ctor_get(v_toConstantVal_3974_, 1);
lean_inc_n(v_levelParams_3981_, 2);
lean_inc_ref(v_resultType_3969_);
lean_inc_ref(v_inst_3968_);
lean_inc_ref(v_inst_3967_);
lean_inc(v_computeMotive_3966_);
lean_inc(v___x_3965_);
lean_inc_ref(v_ctorIdxEq_3964_);
lean_inc_ref(v_discr_3963_);
lean_inc_ref(v_inst_3962_);
lean_inc_ref(v_inst_3961_);
lean_inc(v_numFields_3960_);
lean_inc(v_toPure_3959_);
lean_inc(v_toBind_3958_);
lean_inc_ref(v_ctorInfo_3957_);
lean_inc_ref(v_indInfo_3952_);
lean_inc(v_alt_3956_);
lean_inc(v_targetCtor_3955_);
lean_inc(v_inst_3954_);
lean_inc(v___x_3953_);
lean_inc_ref(v_args_3973_);
v___f_3982_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___boxed), 26, 25);
lean_closure_set(v___f_3982_, 0, v_args_3973_);
lean_closure_set(v___f_3982_, 1, v_numParams_3977_);
lean_closure_set(v___f_3982_, 2, v_numIndices_3978_);
lean_closure_set(v___f_3982_, 3, v___x_3953_);
lean_closure_set(v___f_3982_, 4, v_inst_3954_);
lean_closure_set(v___f_3982_, 5, v_targetCtor_3955_);
lean_closure_set(v___f_3982_, 6, v_us_3976_);
lean_closure_set(v___f_3982_, 7, v_alt_3956_);
lean_closure_set(v___f_3982_, 8, v_indInfo_3952_);
lean_closure_set(v___f_3982_, 9, v_ctorInfo_3957_);
lean_closure_set(v___f_3982_, 10, v_toBind_3958_);
lean_closure_set(v___f_3982_, 11, v_toPure_3959_);
lean_closure_set(v___f_3982_, 12, v_numFields_3960_);
lean_closure_set(v___f_3982_, 13, v_inst_3961_);
lean_closure_set(v___f_3982_, 14, v_inst_3962_);
lean_closure_set(v___f_3982_, 15, v_discr_3963_);
lean_closure_set(v___f_3982_, 16, v_ctorIdxEq_3964_);
lean_closure_set(v___f_3982_, 17, v___x_3965_);
lean_closure_set(v___f_3982_, 18, v_computeMotive_3966_);
lean_closure_set(v___f_3982_, 19, v_levelParams_3981_);
lean_closure_set(v___f_3982_, 20, v_name_3980_);
lean_closure_set(v___f_3982_, 21, v_inst_3967_);
lean_closure_set(v___f_3982_, 22, v_inst_3968_);
lean_closure_set(v___f_3982_, 23, v_ctors_3979_);
lean_closure_set(v___f_3982_, 24, v_resultType_3969_);
v___x_3983_ = lean_name_eq(v_declName_3975_, v_name_3980_);
if (v___x_3983_ == 0)
{
lean_object* v___f_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; 
lean_dec(v_levelParams_3981_);
lean_dec(v_name_3980_);
lean_dec(v_ctors_3979_);
lean_dec(v_numIndices_3978_);
lean_dec(v_numParams_3977_);
lean_dec(v_us_3976_);
lean_dec_ref(v_args_3973_);
lean_dec_ref(v_resultType_3969_);
lean_dec_ref(v_inst_3968_);
lean_dec(v_computeMotive_3966_);
lean_dec(v___x_3965_);
lean_dec_ref(v_ctorIdxEq_3964_);
lean_dec_ref(v_discr_3963_);
lean_dec_ref(v_inst_3961_);
lean_dec(v_numFields_3960_);
lean_dec(v_toPure_3959_);
lean_dec_ref(v_ctorInfo_3957_);
lean_dec(v_alt_3956_);
lean_dec(v_inst_3954_);
lean_dec(v___x_3953_);
lean_dec_ref(v_indInfo_3952_);
v___f_3984_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__9), 2, 1);
lean_closure_set(v___f_3984_, 0, v___f_3982_);
v___x_3985_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1);
v___x_3986_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3));
v___x_3987_ = l_Lean_MessageData_ofConstName(v___x_3986_, v___x_3983_);
v___x_3988_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3988_, 0, v___x_3985_);
lean_ctor_set(v___x_3988_, 1, v___x_3987_);
v___x_3989_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__3, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__3_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__3);
v___x_3990_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3990_, 0, v___x_3988_);
lean_ctor_set(v___x_3990_, 1, v___x_3989_);
v___x_3991_ = l_Lean_MessageData_ofConstName(v_targetCtor_3955_, v___x_3983_);
v___x_3992_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3992_, 0, v___x_3990_);
lean_ctor_set(v___x_3992_, 1, v___x_3991_);
v___x_3993_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__5, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__5_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__5);
v___x_3994_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3994_, 0, v___x_3992_);
lean_ctor_set(v___x_3994_, 1, v___x_3993_);
v___x_3995_ = l_Lean_MessageData_ofConstName(v_declName_3975_, v___x_3983_);
v___x_3996_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3996_, 0, v___x_3994_);
lean_ctor_set(v___x_3996_, 1, v___x_3995_);
v___x_3997_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3);
v___x_3998_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3998_, 0, v___x_3996_);
lean_ctor_set(v___x_3998_, 1, v___x_3997_);
v___x_3999_ = l_Lean_throwError___redArg(v_inst_3962_, v_inst_3967_, v___x_3998_);
v___x_4000_ = lean_apply_4(v_toBind_3958_, lean_box(0), lean_box(0), v___x_3999_, v___f_3984_);
return v___x_4000_;
}
else
{
lean_object* v___x_4001_; lean_object* v___x_4002_; 
lean_dec_ref(v___f_3982_);
lean_dec(v_declName_3975_);
v___x_4001_ = lean_box(0);
v___x_4002_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12(v_args_3973_, v_numParams_3977_, v_numIndices_3978_, v___x_3953_, v_inst_3954_, v_targetCtor_3955_, v_us_3976_, v_alt_3956_, v_indInfo_3952_, v_ctorInfo_3957_, v_toBind_3958_, v_toPure_3959_, v_numFields_3960_, v_inst_3961_, v_inst_3962_, v_discr_3963_, v_ctorIdxEq_3964_, v___x_3965_, v_computeMotive_3966_, v_levelParams_3981_, v_name_3980_, v_inst_3967_, v_inst_3968_, v_ctors_3979_, v_resultType_3969_, v___x_4001_);
lean_dec(v_numIndices_3978_);
return v___x_4002_;
}
}
else
{
lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; 
lean_dec_ref(v_args_3973_);
lean_dec_ref(v_fn_3972_);
lean_dec_ref(v_resultType_3969_);
lean_dec_ref(v_inst_3968_);
lean_dec(v_computeMotive_3966_);
lean_dec(v___x_3965_);
lean_dec_ref(v_ctorIdxEq_3964_);
lean_dec_ref(v_discr_3963_);
lean_dec_ref(v_inst_3961_);
lean_dec(v_numFields_3960_);
lean_dec(v_toPure_3959_);
lean_dec(v_toBind_3958_);
lean_dec_ref(v_ctorInfo_3957_);
lean_dec(v_alt_3956_);
lean_dec(v_targetCtor_3955_);
lean_dec(v_inst_3954_);
lean_dec(v___x_3953_);
lean_dec_ref(v_indInfo_3952_);
v___x_4003_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__10, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__10_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__10);
v___x_4004_ = l_Lean_indentExpr(v_type_3970_);
v___x_4005_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4005_, 0, v___x_4003_);
lean_ctor_set(v___x_4005_, 1, v___x_4004_);
v___x_4006_ = l_Lean_throwError___redArg(v_inst_3962_, v_inst_3967_, v___x_4005_);
return v___x_4006_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___boxed(lean_object** _args){
lean_object* v_indInfo_4012_ = _args[0];
lean_object* v___x_4013_ = _args[1];
lean_object* v_inst_4014_ = _args[2];
lean_object* v_targetCtor_4015_ = _args[3];
lean_object* v_alt_4016_ = _args[4];
lean_object* v_ctorInfo_4017_ = _args[5];
lean_object* v_toBind_4018_ = _args[6];
lean_object* v_toPure_4019_ = _args[7];
lean_object* v_numFields_4020_ = _args[8];
lean_object* v_inst_4021_ = _args[9];
lean_object* v_inst_4022_ = _args[10];
lean_object* v_discr_4023_ = _args[11];
lean_object* v_ctorIdxEq_4024_ = _args[12];
lean_object* v___x_4025_ = _args[13];
lean_object* v_computeMotive_4026_ = _args[14];
lean_object* v_inst_4027_ = _args[15];
lean_object* v_inst_4028_ = _args[16];
lean_object* v_resultType_4029_ = _args[17];
lean_object* v_type_4030_ = _args[18];
_start:
{
lean_object* v_res_4031_; 
v_res_4031_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14(v_indInfo_4012_, v___x_4013_, v_inst_4014_, v_targetCtor_4015_, v_alt_4016_, v_ctorInfo_4017_, v_toBind_4018_, v_toPure_4019_, v_numFields_4020_, v_inst_4021_, v_inst_4022_, v_discr_4023_, v_ctorIdxEq_4024_, v___x_4025_, v_computeMotive_4026_, v_inst_4027_, v_inst_4028_, v_resultType_4029_, v_type_4030_);
return v_res_4031_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13(lean_object* v_inst_4032_, lean_object* v_toBind_4033_, lean_object* v___f_4034_, lean_object* v_____do__lift_4035_){
_start:
{
lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; 
v___x_4036_ = lean_alloc_closure((void*)(l_Lean_Meta_whnfD___boxed), 6, 1);
lean_closure_set(v___x_4036_, 0, v_____do__lift_4035_);
v___x_4037_ = lean_apply_2(v_inst_4032_, lean_box(0), v___x_4036_);
v___x_4038_ = lean_apply_4(v_toBind_4033_, lean_box(0), lean_box(0), v___x_4037_, v___f_4034_);
return v___x_4038_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__15(lean_object* v___x_4039_, lean_object* v_inst_4040_, lean_object* v_targetCtor_4041_, lean_object* v_alt_4042_, lean_object* v_ctorInfo_4043_, lean_object* v_toBind_4044_, lean_object* v_toPure_4045_, lean_object* v_numFields_4046_, lean_object* v_inst_4047_, lean_object* v_inst_4048_, lean_object* v_discr_4049_, lean_object* v_ctorIdxEq_4050_, lean_object* v___x_4051_, lean_object* v_computeMotive_4052_, lean_object* v_inst_4053_, lean_object* v_inst_4054_, lean_object* v_resultType_4055_, lean_object* v_indInfo_4056_){
_start:
{
lean_object* v___f_4057_; lean_object* v___f_4058_; lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; 
lean_inc_ref(v_discr_4049_);
lean_inc_n(v_toBind_4044_, 2);
lean_inc_n(v_inst_4040_, 2);
v___f_4057_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___boxed), 19, 18);
lean_closure_set(v___f_4057_, 0, v_indInfo_4056_);
lean_closure_set(v___f_4057_, 1, v___x_4039_);
lean_closure_set(v___f_4057_, 2, v_inst_4040_);
lean_closure_set(v___f_4057_, 3, v_targetCtor_4041_);
lean_closure_set(v___f_4057_, 4, v_alt_4042_);
lean_closure_set(v___f_4057_, 5, v_ctorInfo_4043_);
lean_closure_set(v___f_4057_, 6, v_toBind_4044_);
lean_closure_set(v___f_4057_, 7, v_toPure_4045_);
lean_closure_set(v___f_4057_, 8, v_numFields_4046_);
lean_closure_set(v___f_4057_, 9, v_inst_4047_);
lean_closure_set(v___f_4057_, 10, v_inst_4048_);
lean_closure_set(v___f_4057_, 11, v_discr_4049_);
lean_closure_set(v___f_4057_, 12, v_ctorIdxEq_4050_);
lean_closure_set(v___f_4057_, 13, v___x_4051_);
lean_closure_set(v___f_4057_, 14, v_computeMotive_4052_);
lean_closure_set(v___f_4057_, 15, v_inst_4053_);
lean_closure_set(v___f_4057_, 16, v_inst_4054_);
lean_closure_set(v___f_4057_, 17, v_resultType_4055_);
v___f_4058_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13), 4, 3);
lean_closure_set(v___f_4058_, 0, v_inst_4040_);
lean_closure_set(v___f_4058_, 1, v_toBind_4044_);
lean_closure_set(v___f_4058_, 2, v___f_4057_);
v___x_4059_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_4059_, 0, v_discr_4049_);
v___x_4060_ = lean_apply_2(v_inst_4040_, lean_box(0), v___x_4059_);
v___x_4061_ = lean_apply_4(v_toBind_4044_, lean_box(0), lean_box(0), v___x_4060_, v___f_4058_);
return v___x_4061_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__15___boxed(lean_object** _args){
lean_object* v___x_4062_ = _args[0];
lean_object* v_inst_4063_ = _args[1];
lean_object* v_targetCtor_4064_ = _args[2];
lean_object* v_alt_4065_ = _args[3];
lean_object* v_ctorInfo_4066_ = _args[4];
lean_object* v_toBind_4067_ = _args[5];
lean_object* v_toPure_4068_ = _args[6];
lean_object* v_numFields_4069_ = _args[7];
lean_object* v_inst_4070_ = _args[8];
lean_object* v_inst_4071_ = _args[9];
lean_object* v_discr_4072_ = _args[10];
lean_object* v_ctorIdxEq_4073_ = _args[11];
lean_object* v___x_4074_ = _args[12];
lean_object* v_computeMotive_4075_ = _args[13];
lean_object* v_inst_4076_ = _args[14];
lean_object* v_inst_4077_ = _args[15];
lean_object* v_resultType_4078_ = _args[16];
lean_object* v_indInfo_4079_ = _args[17];
_start:
{
lean_object* v_res_4080_; 
v_res_4080_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__15(v___x_4062_, v_inst_4063_, v_targetCtor_4064_, v_alt_4065_, v_ctorInfo_4066_, v_toBind_4067_, v_toPure_4068_, v_numFields_4069_, v_inst_4070_, v_inst_4071_, v_discr_4072_, v_ctorIdxEq_4073_, v___x_4074_, v_computeMotive_4075_, v_inst_4076_, v_inst_4077_, v_resultType_4078_, v_indInfo_4079_);
return v_res_4080_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__16(lean_object* v___x_4081_, lean_object* v_inst_4082_, lean_object* v_targetCtor_4083_, lean_object* v_alt_4084_, lean_object* v_toBind_4085_, lean_object* v_toPure_4086_, lean_object* v_inst_4087_, lean_object* v_inst_4088_, lean_object* v_discr_4089_, lean_object* v_ctorIdxEq_4090_, lean_object* v___x_4091_, lean_object* v_computeMotive_4092_, lean_object* v_inst_4093_, lean_object* v_inst_4094_, lean_object* v_resultType_4095_, lean_object* v_ctorInfo_4096_){
_start:
{
lean_object* v_induct_4097_; lean_object* v_numFields_4098_; lean_object* v___f_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; 
v_induct_4097_ = lean_ctor_get(v_ctorInfo_4096_, 1);
lean_inc(v_induct_4097_);
v_numFields_4098_ = lean_ctor_get(v_ctorInfo_4096_, 4);
lean_inc(v_numFields_4098_);
lean_inc_ref(v_inst_4094_);
lean_inc_ref(v_inst_4093_);
lean_inc_ref(v_inst_4088_);
lean_inc(v_toBind_4085_);
v___f_4099_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__15___boxed), 18, 17);
lean_closure_set(v___f_4099_, 0, v___x_4081_);
lean_closure_set(v___f_4099_, 1, v_inst_4082_);
lean_closure_set(v___f_4099_, 2, v_targetCtor_4083_);
lean_closure_set(v___f_4099_, 3, v_alt_4084_);
lean_closure_set(v___f_4099_, 4, v_ctorInfo_4096_);
lean_closure_set(v___f_4099_, 5, v_toBind_4085_);
lean_closure_set(v___f_4099_, 6, v_toPure_4086_);
lean_closure_set(v___f_4099_, 7, v_numFields_4098_);
lean_closure_set(v___f_4099_, 8, v_inst_4087_);
lean_closure_set(v___f_4099_, 9, v_inst_4088_);
lean_closure_set(v___f_4099_, 10, v_discr_4089_);
lean_closure_set(v___f_4099_, 11, v_ctorIdxEq_4090_);
lean_closure_set(v___f_4099_, 12, v___x_4091_);
lean_closure_set(v___f_4099_, 13, v_computeMotive_4092_);
lean_closure_set(v___f_4099_, 14, v_inst_4093_);
lean_closure_set(v___f_4099_, 15, v_inst_4094_);
lean_closure_set(v___f_4099_, 16, v_resultType_4095_);
v___x_4100_ = l_Lean_getConstInfoInduct___redArg(v_inst_4088_, v_inst_4094_, v_inst_4093_, v_induct_4097_);
v___x_4101_ = lean_apply_4(v_toBind_4085_, lean_box(0), lean_box(0), v___x_4100_, v___f_4099_);
return v___x_4101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg(lean_object* v_inst_4102_, lean_object* v_inst_4103_, lean_object* v_inst_4104_, lean_object* v_inst_4105_, lean_object* v_inst_4106_, lean_object* v_discr_4107_, lean_object* v_resultType_4108_, lean_object* v_targetCtor_4109_, lean_object* v_ctorIdxEq_4110_, lean_object* v_alt_4111_, lean_object* v_computeMotive_4112_){
_start:
{
lean_object* v_toApplicative_4113_; lean_object* v_toBind_4114_; lean_object* v_toPure_4115_; lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v___x_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___f_4121_; lean_object* v___x_4122_; 
v_toApplicative_4113_ = lean_ctor_get(v_inst_4102_, 0);
v_toBind_4114_ = lean_ctor_get(v_inst_4102_, 1);
lean_inc_n(v_toBind_4114_, 2);
v_toPure_4115_ = lean_ctor_get(v_toApplicative_4113_, 1);
lean_inc(v_toPure_4115_);
lean_inc(v_targetCtor_4109_);
lean_inc_ref(v_inst_4104_);
lean_inc_ref(v_inst_4103_);
lean_inc_ref_n(v_inst_4102_, 3);
v___x_4116_ = l_Lean_getConstInfoCtor___redArg(v_inst_4102_, v_inst_4103_, v_inst_4104_, v_targetCtor_4109_);
v___x_4117_ = l_Lean_instInhabitedExpr;
v___x_4118_ = lean_box(0);
v___x_4119_ = l_instInhabitedOfMonad___redArg(v_inst_4102_, v___x_4117_);
v___x_4120_ = l_instInhabitedOfMonad___redArg(v_inst_4102_, v___x_4118_);
v___f_4121_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__16), 16, 15);
lean_closure_set(v___f_4121_, 0, v___x_4119_);
lean_closure_set(v___f_4121_, 1, v_inst_4106_);
lean_closure_set(v___f_4121_, 2, v_targetCtor_4109_);
lean_closure_set(v___f_4121_, 3, v_alt_4111_);
lean_closure_set(v___f_4121_, 4, v_toBind_4114_);
lean_closure_set(v___f_4121_, 5, v_toPure_4115_);
lean_closure_set(v___f_4121_, 6, v_inst_4105_);
lean_closure_set(v___f_4121_, 7, v_inst_4102_);
lean_closure_set(v___f_4121_, 8, v_discr_4107_);
lean_closure_set(v___f_4121_, 9, v_ctorIdxEq_4110_);
lean_closure_set(v___f_4121_, 10, v___x_4120_);
lean_closure_set(v___f_4121_, 11, v_computeMotive_4112_);
lean_closure_set(v___f_4121_, 12, v_inst_4104_);
lean_closure_set(v___f_4121_, 13, v_inst_4103_);
lean_closure_set(v___f_4121_, 14, v_resultType_4108_);
v___x_4122_ = lean_apply_4(v_toBind_4114_, lean_box(0), lean_box(0), v___x_4116_, v___f_4121_);
return v___x_4122_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux(lean_object* v_m_4123_, lean_object* v_inst_4124_, lean_object* v_inst_4125_, lean_object* v_inst_4126_, lean_object* v_inst_4127_, lean_object* v_inst_4128_, lean_object* v_discr_4129_, lean_object* v_resultType_4130_, lean_object* v_targetCtor_4131_, lean_object* v_ctorIdxEq_4132_, lean_object* v_alt_4133_, lean_object* v_computeMotive_4134_){
_start:
{
lean_object* v___x_4135_; 
v___x_4135_ = l_Lean_Meta_mkCtorElimAppAux___redArg(v_inst_4124_, v_inst_4125_, v_inst_4126_, v_inst_4127_, v_inst_4128_, v_discr_4129_, v_resultType_4130_, v_targetCtor_4131_, v_ctorIdxEq_4132_, v_alt_4133_, v_computeMotive_4134_);
return v___x_4135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__0(lean_object* v_alt_4136_, lean_object* v_ival_4137_, lean_object* v_cval_4138_, lean_object* v_fields_4139_, lean_object* v_ctorApp_4140_, lean_object* v_x_4141_){
_start:
{
lean_object* v___x_4142_; 
v___x_4142_ = lean_apply_4(v_alt_4136_, v_ival_4137_, v_cval_4138_, v_fields_4139_, v_ctorApp_4140_);
return v___x_4142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__0___boxed(lean_object* v_alt_4143_, lean_object* v_ival_4144_, lean_object* v_cval_4145_, lean_object* v_fields_4146_, lean_object* v_ctorApp_4147_, lean_object* v_x_4148_){
_start:
{
lean_object* v_res_4149_; 
v_res_4149_ = l_Lean_Meta_mkNondepCtorElim___redArg___lam__0(v_alt_4143_, v_ival_4144_, v_cval_4145_, v_fields_4146_, v_ctorApp_4147_, v_x_4148_);
lean_dec_ref(v_x_4148_);
return v_res_4149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__1(lean_object* v_resultType_4150_, lean_object* v_inst_4151_, lean_object* v_xs_4152_, lean_object* v_x_4153_){
_start:
{
uint8_t v___x_4154_; uint8_t v___x_4155_; uint8_t v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; lean_object* v___x_4163_; 
v___x_4154_ = 0;
v___x_4155_ = 1;
v___x_4156_ = 1;
v___x_4157_ = lean_box(v___x_4154_);
v___x_4158_ = lean_box(v___x_4155_);
v___x_4159_ = lean_box(v___x_4154_);
v___x_4160_ = lean_box(v___x_4155_);
v___x_4161_ = lean_box(v___x_4156_);
v___x_4162_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_4162_, 0, v_xs_4152_);
lean_closure_set(v___x_4162_, 1, v_resultType_4150_);
lean_closure_set(v___x_4162_, 2, v___x_4157_);
lean_closure_set(v___x_4162_, 3, v___x_4158_);
lean_closure_set(v___x_4162_, 4, v___x_4159_);
lean_closure_set(v___x_4162_, 5, v___x_4160_);
lean_closure_set(v___x_4162_, 6, v___x_4161_);
v___x_4163_ = lean_apply_2(v_inst_4151_, lean_box(0), v___x_4162_);
return v___x_4163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__1___boxed(lean_object* v_resultType_4164_, lean_object* v_inst_4165_, lean_object* v_xs_4166_, lean_object* v_x_4167_){
_start:
{
lean_object* v_res_4168_; 
v_res_4168_ = l_Lean_Meta_mkNondepCtorElim___redArg___lam__1(v_resultType_4164_, v_inst_4165_, v_xs_4166_, v_x_4167_);
lean_dec_ref(v_x_4167_);
return v_res_4168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__2(lean_object* v_inst_4169_, lean_object* v_inst_4170_, lean_object* v___f_4171_, lean_object* v_motiveType_4172_, lean_object* v_x_4173_){
_start:
{
uint8_t v___x_4174_; lean_object* v___x_4175_; 
v___x_4174_ = 0;
v___x_4175_ = l_Lean_Meta_forallTelescope___redArg(v_inst_4169_, v_inst_4170_, v_motiveType_4172_, v___f_4171_, v___x_4174_);
return v___x_4175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__2___boxed(lean_object* v_inst_4176_, lean_object* v_inst_4177_, lean_object* v___f_4178_, lean_object* v_motiveType_4179_, lean_object* v_x_4180_){
_start:
{
lean_object* v_res_4181_; 
v_res_4181_ = l_Lean_Meta_mkNondepCtorElim___redArg___lam__2(v_inst_4176_, v_inst_4177_, v___f_4178_, v_motiveType_4179_, v_x_4180_);
lean_dec_ref(v_x_4180_);
return v_res_4181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg(lean_object* v_inst_4182_, lean_object* v_inst_4183_, lean_object* v_inst_4184_, lean_object* v_inst_4185_, lean_object* v_inst_4186_, lean_object* v_discr_4187_, lean_object* v_resultType_4188_, lean_object* v_targetCtor_4189_, lean_object* v_ctorIdxEq_4190_, lean_object* v_alt_4191_){
_start:
{
lean_object* v___f_4192_; lean_object* v___f_4193_; lean_object* v___f_4194_; lean_object* v___x_4195_; 
v___f_4192_ = lean_alloc_closure((void*)(l_Lean_Meta_mkNondepCtorElim___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_4192_, 0, v_alt_4191_);
lean_inc(v_inst_4186_);
lean_inc_ref(v_resultType_4188_);
v___f_4193_ = lean_alloc_closure((void*)(l_Lean_Meta_mkNondepCtorElim___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4193_, 0, v_resultType_4188_);
lean_closure_set(v___f_4193_, 1, v_inst_4186_);
lean_inc_ref(v_inst_4182_);
lean_inc_ref(v_inst_4185_);
v___f_4194_ = lean_alloc_closure((void*)(l_Lean_Meta_mkNondepCtorElim___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_4194_, 0, v_inst_4185_);
lean_closure_set(v___f_4194_, 1, v_inst_4182_);
lean_closure_set(v___f_4194_, 2, v___f_4193_);
v___x_4195_ = l_Lean_Meta_mkCtorElimAppAux___redArg(v_inst_4182_, v_inst_4183_, v_inst_4184_, v_inst_4185_, v_inst_4186_, v_discr_4187_, v_resultType_4188_, v_targetCtor_4189_, v_ctorIdxEq_4190_, v___f_4192_, v___f_4194_);
return v___x_4195_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim(lean_object* v_m_4196_, lean_object* v_inst_4197_, lean_object* v_inst_4198_, lean_object* v_inst_4199_, lean_object* v_inst_4200_, lean_object* v_inst_4201_, lean_object* v_discr_4202_, lean_object* v_resultType_4203_, lean_object* v_targetCtor_4204_, lean_object* v_ctorIdxEq_4205_, lean_object* v_alt_4206_){
_start:
{
lean_object* v___x_4207_; 
v___x_4207_ = l_Lean_Meta_mkNondepCtorElim___redArg(v_inst_4197_, v_inst_4198_, v_inst_4199_, v_inst_4200_, v_inst_4201_, v_discr_4202_, v_resultType_4203_, v_targetCtor_4204_, v_ctorIdxEq_4205_, v_alt_4206_);
return v___x_4207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim___redArg___lam__0(lean_object* v_discr_4208_, lean_object* v_resultType_4209_, lean_object* v_inst_4210_, lean_object* v_x_4211_, lean_object* v_indices_4212_){
_start:
{
lean_object* v___x_4213_; uint8_t v___x_4214_; uint8_t v___x_4215_; uint8_t v___x_4216_; lean_object* v___x_4217_; lean_object* v___x_4218_; lean_object* v___x_4219_; lean_object* v___x_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; 
v___x_4213_ = lean_array_push(v_indices_4212_, v_discr_4208_);
v___x_4214_ = 0;
v___x_4215_ = 1;
v___x_4216_ = 1;
v___x_4217_ = lean_box(v___x_4214_);
v___x_4218_ = lean_box(v___x_4215_);
v___x_4219_ = lean_box(v___x_4214_);
v___x_4220_ = lean_box(v___x_4215_);
v___x_4221_ = lean_box(v___x_4216_);
v___x_4222_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_4222_, 0, v___x_4213_);
lean_closure_set(v___x_4222_, 1, v_resultType_4209_);
lean_closure_set(v___x_4222_, 2, v___x_4217_);
lean_closure_set(v___x_4222_, 3, v___x_4218_);
lean_closure_set(v___x_4222_, 4, v___x_4219_);
lean_closure_set(v___x_4222_, 5, v___x_4220_);
lean_closure_set(v___x_4222_, 6, v___x_4221_);
v___x_4223_ = lean_apply_2(v_inst_4210_, lean_box(0), v___x_4222_);
return v___x_4223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim___redArg___lam__0___boxed(lean_object* v_discr_4224_, lean_object* v_resultType_4225_, lean_object* v_inst_4226_, lean_object* v_x_4227_, lean_object* v_indices_4228_){
_start:
{
lean_object* v_res_4229_; 
v_res_4229_ = l_Lean_Meta_mkDepCtorElim___redArg___lam__0(v_discr_4224_, v_resultType_4225_, v_inst_4226_, v_x_4227_, v_indices_4228_);
lean_dec_ref(v_x_4227_);
return v_res_4229_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim___redArg(lean_object* v_inst_4230_, lean_object* v_inst_4231_, lean_object* v_inst_4232_, lean_object* v_inst_4233_, lean_object* v_inst_4234_, lean_object* v_discr_4235_, lean_object* v_resultType_4236_, lean_object* v_targetCtor_4237_, lean_object* v_ctorIdxEq_4238_, lean_object* v_alt_4239_){
_start:
{
lean_object* v___f_4240_; lean_object* v___x_4241_; 
lean_inc(v_inst_4234_);
lean_inc_ref(v_resultType_4236_);
lean_inc_ref(v_discr_4235_);
v___f_4240_ = lean_alloc_closure((void*)(l_Lean_Meta_mkDepCtorElim___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4240_, 0, v_discr_4235_);
lean_closure_set(v___f_4240_, 1, v_resultType_4236_);
lean_closure_set(v___f_4240_, 2, v_inst_4234_);
v___x_4241_ = l_Lean_Meta_mkCtorElimAppAux___redArg(v_inst_4230_, v_inst_4231_, v_inst_4232_, v_inst_4233_, v_inst_4234_, v_discr_4235_, v_resultType_4236_, v_targetCtor_4237_, v_ctorIdxEq_4238_, v_alt_4239_, v___f_4240_);
return v___x_4241_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim(lean_object* v_m_4242_, lean_object* v_inst_4243_, lean_object* v_inst_4244_, lean_object* v_inst_4245_, lean_object* v_inst_4246_, lean_object* v_inst_4247_, lean_object* v_discr_4248_, lean_object* v_resultType_4249_, lean_object* v_targetCtor_4250_, lean_object* v_ctorIdxEq_4251_, lean_object* v_alt_4252_){
_start:
{
lean_object* v___x_4253_; 
v___x_4253_ = l_Lean_Meta_mkDepCtorElim___redArg(v_inst_4243_, v_inst_4244_, v_inst_4245_, v_inst_4246_, v_inst_4247_, v_discr_4248_, v_resultType_4249_, v_targetCtor_4250_, v_ctorIdxEq_4251_, v_alt_4252_);
return v___x_4253_;
}
}
lean_object* runtime_initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CompletionName(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_NatTable(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_App(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Constructions_CtorElim(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CompletionName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_NatTable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Constructions_CtorElim(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Basic(uint8_t builtin);
lean_object* initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* initialize_Lean_Meta_Constructions_CtorIdx(uint8_t builtin);
lean_object* initialize_Lean_Meta_CompletionName(uint8_t builtin);
lean_object* initialize_Lean_Meta_NatTable(uint8_t builtin);
lean_object* initialize_Lean_Elab_App(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Constructions_CtorElim(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Constructions_CtorIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CompletionName(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_NatTable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Constructions_CtorElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Constructions_CtorElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Constructions_CtorElim(builtin);
}
#ifdef __cplusplus
}
#endif
