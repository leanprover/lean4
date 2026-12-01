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
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_inferType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_mkEqNDRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_addBuiltinDocString(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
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
lean_object* l_Lean_Meta_mkEqSymm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Subarray_get___redArg(lean_object*, lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Environment_hasUnsafe(lean_object*, lean_object*);
lean_object* l_Lean_addAndCompile(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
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
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Expr_withAppAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_getConstInfoInduct___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_forallTelescope___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_getConstInfoCtor___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_mkLevelParam(lean_object*);
lean_object* l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkLevelMax_x27(lean_object*, lean_object*);
lean_object* l_Lean_Level_normalize(lean_object*);
lean_object* lean_array_pop(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_mkLevelMax(lean_object*, lean_object*);
lean_object* l_Lean_mkNatLookupTable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
extern lean_object* l_Lean_Nat_mkType;
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
lean_object* l_Lean_Meta_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkCtorIdxApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_Lean_Meta_withLocalDeclD___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqAttributeKind_beq(uint8_t, uint8_t);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_mkCtorIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerBuiltinAttribute(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_maxArgs(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax(lean_object*);
static const lean_closure_object l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___closed__0 = (const lean_object*)&l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Lean.Meta.Constructions.CtorElim"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "_private.Lean.Meta.Constructions.CtorElim.0.Lean.maxLevels"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "assertion violation: es.size > 0\n  "};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__2 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "PULift"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 77, 143, 37, 66, 207, 42, 107)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkCtorElimType"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___boxed(lean_object**);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "k"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(97, 52, 149, 243, 146, 99, 67, 163)}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "` because it is not from the present async context"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1;
static const lean_string_object l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " `"};
static const lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "_private.Lean.Meta.Constructions.CtorElim.0.Lean.mkConstructorElim"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__0 = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorElim___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorElim___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkCtorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Attribute `["};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "]` cannot be erased"};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 261, .m_capacity = 261, .m_length = 260, .m_data = "Generate the `.toCtorIdx` and `.ctor.elim` definitions for the given inductive.\n\nThis attribute is only meant to be used in `Init.Prelude` to build these constructions for\ntypes where we did not generate them immediately (due to `set_option genCtorIdx false`)."};
static const lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___boxed(lean_object**);
static lean_once_cell_t l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__16___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0(lean_object* v_msg_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_){
_start:
{
lean_object* v___f_49_; lean_object* v___x_1562__overap_50_; lean_object* v___x_51_; 
v___f_49_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___closed__0));
v___x_1562__overap_50_ = lean_panic_fn_borrowed(v___f_49_, v_msg_43_);
lean_inc(v___y_47_);
lean_inc_ref(v___y_46_);
lean_inc(v___y_45_);
lean_inc_ref(v___y_44_);
v___x_51_ = lean_apply_5(v___x_1562__overap_50_, v___y_44_, v___y_45_, v___y_46_, v___y_47_, lean_box(0));
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___boxed(lean_object* v_msg_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0(v_msg_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_);
lean_dec(v___y_56_);
lean_dec_ref(v___y_55_);
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg(lean_object* v_a_59_, lean_object* v_b_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_){
_start:
{
lean_object* v_array_66_; lean_object* v_start_67_; lean_object* v_stop_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_84_; 
v_array_66_ = lean_ctor_get(v_a_59_, 0);
v_start_67_ = lean_ctor_get(v_a_59_, 1);
v_stop_68_ = lean_ctor_get(v_a_59_, 2);
v_isSharedCheck_84_ = !lean_is_exclusive(v_a_59_);
if (v_isSharedCheck_84_ == 0)
{
v___x_70_ = v_a_59_;
v_isShared_71_ = v_isSharedCheck_84_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_stop_68_);
lean_inc(v_start_67_);
lean_inc(v_array_66_);
lean_dec(v_a_59_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_84_;
goto v_resetjp_69_;
}
v_resetjp_69_:
{
uint8_t v___x_72_; 
v___x_72_ = lean_nat_dec_lt(v_start_67_, v_stop_68_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; 
lean_del_object(v___x_70_);
lean_dec(v_stop_68_);
lean_dec(v_start_67_);
lean_dec_ref(v_array_66_);
v___x_73_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_73_, 0, v_b_60_);
return v___x_73_;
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
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v_array_66_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v___x_75_);
lean_ctor_set(v_reuseFailAlloc_83_, 2, v_stop_68_);
v___x_77_ = v_reuseFailAlloc_83_;
goto v_reusejp_76_;
}
v_reusejp_76_:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = lean_array_fget(v_array_66_, v_start_67_);
lean_dec(v_start_67_);
lean_dec_ref(v_array_66_);
v___x_79_ = l_Lean_Meta_getLevel(v___x_78_, v___y_61_, v___y_62_, v___y_63_, v___y_64_);
if (lean_obj_tag(v___x_79_) == 0)
{
lean_object* v_a_80_; lean_object* v___x_81_; 
v_a_80_ = lean_ctor_get(v___x_79_, 0);
lean_inc(v_a_80_);
lean_dec_ref_known(v___x_79_, 1);
v___x_81_ = l_Lean_mkLevelMax_x27(v_b_60_, v_a_80_);
v_a_59_ = v___x_77_;
v_b_60_ = v___x_81_;
goto _start;
}
else
{
lean_dec_ref(v___x_77_);
lean_dec(v_b_60_);
return v___x_79_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg___boxed(lean_object* v_a_85_, lean_object* v_b_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg(v_a_85_, v_b_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_);
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
return v_res_92_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3(void){
_start:
{
lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_96_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__2));
v___x_97_ = lean_unsigned_to_nat(2u);
v___x_98_ = lean_unsigned_to_nat(33u);
v___x_99_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__1));
v___x_100_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_101_ = l_mkPanicMessageWithDecl(v___x_100_, v___x_99_, v___x_98_, v___x_97_, v___x_96_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels(lean_object* v_es_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v___x_108_; lean_object* v___x_109_; uint8_t v___x_110_; 
v___x_108_ = lean_unsigned_to_nat(0u);
v___x_109_ = lean_array_get_size(v_es_102_);
v___x_110_ = lean_nat_dec_lt(v___x_108_, v___x_109_);
if (v___x_110_ == 0)
{
lean_object* v___x_111_; lean_object* v___x_112_; 
lean_dec_ref(v_es_102_);
v___x_111_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__3);
v___x_112_ = l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0(v___x_111_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
return v___x_112_;
}
else
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_113_ = l_Lean_instInhabitedExpr;
v___x_114_ = lean_array_get_borrowed(v___x_113_, v_es_102_, v___x_108_);
lean_inc(v___x_114_);
v___x_115_ = l_Lean_Meta_getLevel(v___x_114_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
if (lean_obj_tag(v___x_115_) == 0)
{
lean_object* v_a_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; 
v_a_116_ = lean_ctor_get(v___x_115_, 0);
lean_inc(v_a_116_);
lean_dec_ref_known(v___x_115_, 1);
v___x_117_ = lean_unsigned_to_nat(1u);
v___x_118_ = l_Array_toSubarray___redArg(v_es_102_, v___x_117_, v___x_109_);
v___x_119_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg(v___x_118_, v_a_116_, v_a_103_, v_a_104_, v_a_105_, v_a_106_);
if (lean_obj_tag(v___x_119_) == 0)
{
lean_object* v_a_120_; lean_object* v___x_122_; uint8_t v_isShared_123_; uint8_t v_isSharedCheck_129_; 
v_a_120_ = lean_ctor_get(v___x_119_, 0);
v_isSharedCheck_129_ = !lean_is_exclusive(v___x_119_);
if (v_isSharedCheck_129_ == 0)
{
v___x_122_ = v___x_119_;
v_isShared_123_ = v_isSharedCheck_129_;
goto v_resetjp_121_;
}
else
{
lean_inc(v_a_120_);
lean_dec(v___x_119_);
v___x_122_ = lean_box(0);
v_isShared_123_ = v_isSharedCheck_129_;
goto v_resetjp_121_;
}
v_resetjp_121_:
{
lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_127_; 
v___x_124_ = l_Lean_Level_normalize(v_a_120_);
lean_dec(v_a_120_);
v___x_125_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax(v___x_124_);
if (v_isShared_123_ == 0)
{
lean_ctor_set(v___x_122_, 0, v___x_125_);
v___x_127_ = v___x_122_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v___x_125_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
}
else
{
return v___x_119_;
}
}
else
{
lean_dec_ref(v_es_102_);
return v___x_115_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___boxed(lean_object* v_es_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_){
_start:
{
lean_object* v_res_136_; 
v_res_136_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels(v_es_130_, v_a_131_, v_a_132_, v_a_133_, v_a_134_);
lean_dec(v_a_134_);
lean_dec_ref(v_a_133_);
lean_dec(v_a_132_);
lean_dec_ref(v_a_131_);
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1(lean_object* v_inst_137_, lean_object* v_R_138_, lean_object* v_a_139_, lean_object* v_b_140_, lean_object* v_c_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v___x_147_; 
v___x_147_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___redArg(v_a_139_, v_b_140_, v___y_142_, v___y_143_, v___y_144_, v___y_145_);
return v___x_147_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1___boxed(lean_object* v_inst_148_, lean_object* v_R_149_, lean_object* v_a_150_, lean_object* v_b_151_, lean_object* v_c_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__1(v_inst_148_, v_R_149_, v_a_150_, v_b_151_, v_c_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift(lean_object* v_r_162_, lean_object* v_t_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
lean_object* v___x_169_; 
lean_inc_ref(v_t_163_);
v___x_169_ = l_Lean_Meta_getLevel(v_t_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_);
if (lean_obj_tag(v___x_169_) == 0)
{
lean_object* v_a_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_183_; 
v_a_170_ = lean_ctor_get(v___x_169_, 0);
v_isSharedCheck_183_ = !lean_is_exclusive(v___x_169_);
if (v_isSharedCheck_183_ == 0)
{
v___x_172_ = v___x_169_;
v_isShared_173_ = v_isSharedCheck_183_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_a_170_);
lean_dec(v___x_169_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_183_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_181_; 
v___x_174_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1));
v___x_175_ = lean_box(0);
v___x_176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_176_, 0, v_a_170_);
lean_ctor_set(v___x_176_, 1, v___x_175_);
v___x_177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_177_, 0, v_r_162_);
lean_ctor_set(v___x_177_, 1, v___x_176_);
v___x_178_ = l_Lean_mkConst(v___x_174_, v___x_177_);
v___x_179_ = l_Lean_Expr_app___override(v___x_178_, v_t_163_);
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 0, v___x_179_);
v___x_181_ = v___x_172_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v___x_179_);
v___x_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
return v___x_181_;
}
}
}
else
{
lean_object* v_a_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_191_; 
lean_dec_ref(v_t_163_);
lean_dec(v_r_162_);
v_a_184_ = lean_ctor_get(v___x_169_, 0);
v_isSharedCheck_191_ = !lean_is_exclusive(v___x_169_);
if (v_isSharedCheck_191_ == 0)
{
v___x_186_ = v___x_169_;
v_isShared_187_ = v_isSharedCheck_191_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_a_184_);
lean_dec(v___x_169_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_191_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_189_; 
if (v_isShared_187_ == 0)
{
v___x_189_ = v___x_186_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v_a_184_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___boxed(lean_object* v_r_192_, lean_object* v_t_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
v_res_199_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift(v_r_192_, v_t_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_);
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0(lean_object* v_msgData_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_){
_start:
{
lean_object* v___x_206_; lean_object* v_env_207_; uint8_t v___x_208_; lean_object* v_env_209_; lean_object* v___x_210_; lean_object* v_toCold_211_; lean_object* v_mctx_212_; lean_object* v_lctx_213_; lean_object* v_options_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_206_ = lean_st_ref_get(v___y_204_);
v_env_207_ = lean_ctor_get(v___x_206_, 0);
lean_inc_ref(v_env_207_);
lean_dec(v___x_206_);
v___x_208_ = 0;
v_env_209_ = l_Lean_Environment_setRecordingDeps(v_env_207_, v___x_208_);
v___x_210_ = lean_st_ref_get(v___y_202_);
v_toCold_211_ = lean_ctor_get(v___y_203_, 0);
v_mctx_212_ = lean_ctor_get(v___x_210_, 0);
lean_inc_ref(v_mctx_212_);
lean_dec(v___x_210_);
v_lctx_213_ = lean_ctor_get(v___y_201_, 2);
v_options_214_ = lean_ctor_get(v_toCold_211_, 2);
lean_inc_ref(v_options_214_);
lean_inc_ref(v_lctx_213_);
v___x_215_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_215_, 0, v_env_209_);
lean_ctor_set(v___x_215_, 1, v_mctx_212_);
lean_ctor_set(v___x_215_, 2, v_lctx_213_);
lean_ctor_set(v___x_215_, 3, v_options_214_);
v___x_216_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_216_, 0, v___x_215_);
lean_ctor_set(v___x_216_, 1, v_msgData_200_);
v___x_217_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_217_, 0, v___x_216_);
return v___x_217_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0___boxed(lean_object* v_msgData_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0(v_msgData_218_, v___y_219_, v___y_220_, v___y_221_, v___y_222_);
lean_dec(v___y_222_);
lean_dec_ref(v___y_221_);
lean_dec(v___y_220_);
lean_dec_ref(v___y_219_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(lean_object* v_msg_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_){
_start:
{
lean_object* v_ref_231_; lean_object* v___x_232_; lean_object* v_a_233_; lean_object* v___x_235_; uint8_t v_isShared_236_; uint8_t v_isSharedCheck_241_; 
v_ref_231_ = lean_ctor_get(v___y_228_, 2);
v___x_232_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0_spec__0(v_msg_225_, v___y_226_, v___y_227_, v___y_228_, v___y_229_);
v_a_233_ = lean_ctor_get(v___x_232_, 0);
v_isSharedCheck_241_ = !lean_is_exclusive(v___x_232_);
if (v_isSharedCheck_241_ == 0)
{
v___x_235_ = v___x_232_;
v_isShared_236_ = v_isSharedCheck_241_;
goto v_resetjp_234_;
}
else
{
lean_inc(v_a_233_);
lean_dec(v___x_232_);
v___x_235_ = lean_box(0);
v_isShared_236_ = v_isSharedCheck_241_;
goto v_resetjp_234_;
}
v_resetjp_234_:
{
lean_object* v___x_237_; lean_object* v___x_239_; 
lean_inc(v_ref_231_);
v___x_237_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_237_, 0, v_ref_231_);
lean_ctor_set(v___x_237_, 1, v_a_233_);
if (v_isShared_236_ == 0)
{
lean_ctor_set_tag(v___x_235_, 1);
lean_ctor_set(v___x_235_, 0, v___x_237_);
v___x_239_ = v___x_235_;
goto v_reusejp_238_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v___x_237_);
v___x_239_ = v_reuseFailAlloc_240_;
goto v_reusejp_238_;
}
v_reusejp_238_:
{
return v___x_239_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg___boxed(lean_object* v_msg_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v_msg_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_);
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
return v_res_248_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__1(void){
_start:
{
lean_object* v___x_250_; lean_object* v___x_251_; 
v___x_250_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__0));
v___x_251_ = l_Lean_stringToMessageData(v___x_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp(lean_object* v_t_256_, lean_object* v_k_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_){
_start:
{
lean_object* v___x_263_; 
v___x_263_ = lean_whnf(v_t_256_, v_a_258_, v_a_259_, v_a_260_, v_a_261_);
if (lean_obj_tag(v___x_263_) == 0)
{
lean_object* v_a_264_; lean_object* v___x_265_; lean_object* v___x_266_; uint8_t v___x_267_; 
v_a_264_ = lean_ctor_get(v___x_263_, 0);
lean_inc(v_a_264_);
lean_dec_ref_known(v___x_263_, 1);
v___x_265_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1));
v___x_266_ = lean_unsigned_to_nat(1u);
v___x_267_ = l_Lean_Expr_isAppOfArity(v_a_264_, v___x_265_, v___x_266_);
if (v___x_267_ == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; 
lean_dec_ref(v_k_257_);
v___x_268_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__1, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__1);
v___x_269_ = l_Lean_MessageData_ofExpr(v_a_264_);
v___x_270_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_270_, 0, v___x_268_);
lean_ctor_set(v___x_270_, 1, v___x_269_);
v___x_271_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v___x_270_, v_a_258_, v_a_259_, v_a_260_, v_a_261_);
return v___x_271_;
}
else
{
lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_272_ = l_Lean_Expr_appArg_x21(v_a_264_);
lean_inc(v_a_261_);
lean_inc_ref(v_a_260_);
lean_inc(v_a_259_);
lean_inc_ref(v_a_258_);
lean_inc_ref(v___x_272_);
v___x_273_ = lean_apply_6(v_k_257_, v___x_272_, v_a_258_, v_a_259_, v_a_260_, v_a_261_, lean_box(0));
if (lean_obj_tag(v___x_273_) == 0)
{
lean_object* v_a_274_; lean_object* v___x_276_; uint8_t v_isShared_277_; uint8_t v_isSharedCheck_286_; 
v_a_274_ = lean_ctor_get(v___x_273_, 0);
v_isSharedCheck_286_ = !lean_is_exclusive(v___x_273_);
if (v_isSharedCheck_286_ == 0)
{
v___x_276_ = v___x_273_;
v_isShared_277_ = v_isSharedCheck_286_;
goto v_resetjp_275_;
}
else
{
lean_inc(v_a_274_);
lean_dec(v___x_273_);
v___x_276_ = lean_box(0);
v_isShared_277_ = v_isSharedCheck_286_;
goto v_resetjp_275_;
}
v_resetjp_275_:
{
lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_284_; 
v___x_278_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___closed__3));
v___x_279_ = l_Lean_Expr_appFn_x21(v_a_264_);
lean_dec(v_a_264_);
v___x_280_ = l_Lean_Expr_constLevels_x21(v___x_279_);
lean_dec_ref(v___x_279_);
v___x_281_ = l_Lean_mkConst(v___x_278_, v___x_280_);
v___x_282_ = l_Lean_mkAppB(v___x_281_, v___x_272_, v_a_274_);
if (v_isShared_277_ == 0)
{
lean_ctor_set(v___x_276_, 0, v___x_282_);
v___x_284_ = v___x_276_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_282_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
}
else
{
lean_dec_ref(v___x_272_);
lean_dec(v_a_264_);
return v___x_273_;
}
}
}
else
{
lean_dec_ref(v_k_257_);
return v___x_263_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp___boxed(lean_object* v_t_287_, lean_object* v_k_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp(v_t_287_, v_k_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_);
lean_dec(v_a_292_);
lean_dec_ref(v_a_291_);
lean_dec(v_a_290_);
lean_dec_ref(v_a_289_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0(lean_object* v_00_u03b1_295_, lean_object* v_msg_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_){
_start:
{
lean_object* v___x_302_; 
v___x_302_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v_msg_296_, v___y_297_, v___y_298_, v___y_299_, v___y_300_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___boxed(lean_object* v_00_u03b1_303_, lean_object* v_msg_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_){
_start:
{
lean_object* v_res_310_; 
v_res_310_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0(v_00_u03b1_303_, v_msg_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
return v_res_310_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__1(void){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_312_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__0));
v___x_313_ = l_Lean_stringToMessageData(v___x_312_);
return v___x_313_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown(lean_object* v_e_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
lean_object* v___x_324_; 
lean_inc_ref(v_e_318_);
v___x_324_ = lean_infer_type(v_e_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
if (lean_obj_tag(v___x_324_) == 0)
{
lean_object* v_a_325_; lean_object* v___x_326_; 
v_a_325_ = lean_ctor_get(v___x_324_, 0);
lean_inc(v_a_325_);
lean_dec_ref_known(v___x_324_, 1);
v___x_326_ = lean_whnf(v_a_325_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
if (lean_obj_tag(v___x_326_) == 0)
{
lean_object* v_a_327_; lean_object* v___x_329_; uint8_t v_isShared_330_; uint8_t v_isSharedCheck_347_; 
v_a_327_ = lean_ctor_get(v___x_326_, 0);
v_isSharedCheck_347_ = !lean_is_exclusive(v___x_326_);
if (v_isSharedCheck_347_ == 0)
{
v___x_329_ = v___x_326_;
v_isShared_330_ = v_isSharedCheck_347_;
goto v_resetjp_328_;
}
else
{
lean_inc(v_a_327_);
lean_dec(v___x_326_);
v___x_329_ = lean_box(0);
v_isShared_330_ = v_isSharedCheck_347_;
goto v_resetjp_328_;
}
v_resetjp_328_:
{
lean_object* v___x_331_; lean_object* v___x_332_; uint8_t v___x_333_; 
v___x_331_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift___closed__1));
v___x_332_ = lean_unsigned_to_nat(1u);
v___x_333_ = l_Lean_Expr_isAppOfArity(v_a_327_, v___x_331_, v___x_332_);
if (v___x_333_ == 0)
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
lean_del_object(v___x_329_);
lean_dec_ref(v_e_318_);
v___x_334_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__1, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__1);
v___x_335_ = l_Lean_MessageData_ofExpr(v_a_327_);
v___x_336_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_336_, 0, v___x_334_);
lean_ctor_set(v___x_336_, 1, v___x_335_);
v___x_337_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v___x_336_, v_a_319_, v_a_320_, v_a_321_, v_a_322_);
return v___x_337_;
}
else
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_345_; 
v___x_338_ = l_Lean_Expr_appArg_x21(v_a_327_);
v___x_339_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___closed__3));
v___x_340_ = l_Lean_Expr_appFn_x21(v_a_327_);
lean_dec(v_a_327_);
v___x_341_ = l_Lean_Expr_constLevels_x21(v___x_340_);
lean_dec_ref(v___x_340_);
v___x_342_ = l_Lean_mkConst(v___x_339_, v___x_341_);
v___x_343_ = l_Lean_mkAppB(v___x_342_, v___x_338_, v_e_318_);
if (v_isShared_330_ == 0)
{
lean_ctor_set(v___x_329_, 0, v___x_343_);
v___x_345_ = v___x_329_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v___x_343_);
v___x_345_ = v_reuseFailAlloc_346_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
return v___x_345_;
}
}
}
}
else
{
lean_dec_ref(v_e_318_);
return v___x_326_;
}
}
else
{
lean_dec_ref(v_e_318_);
return v___x_324_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown___boxed(lean_object* v_e_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown(v_e_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_);
lean_dec(v_a_352_);
lean_dec_ref(v_a_351_);
lean_dec(v_a_350_);
lean_dec_ref(v_a_349_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0(lean_object* v_a_355_, size_t v_sz_356_, size_t v_i_357_, lean_object* v_bs_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
uint8_t v___x_364_; 
v___x_364_ = lean_usize_dec_lt(v_i_357_, v_sz_356_);
if (v___x_364_ == 0)
{
lean_object* v___x_365_; 
lean_dec(v_a_355_);
v___x_365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_365_, 0, v_bs_358_);
return v___x_365_;
}
else
{
lean_object* v_v_366_; lean_object* v___x_367_; lean_object* v_bs_x27_368_; lean_object* v___x_369_; 
v_v_366_ = lean_array_uget(v_bs_358_, v_i_357_);
v___x_367_ = lean_unsigned_to_nat(0u);
v_bs_x27_368_ = lean_array_uset(v_bs_358_, v_i_357_, v___x_367_);
lean_inc(v_a_355_);
v___x_369_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULift(v_a_355_, v_v_366_, v___y_359_, v___y_360_, v___y_361_, v___y_362_);
if (lean_obj_tag(v___x_369_) == 0)
{
lean_object* v_a_370_; size_t v___x_371_; size_t v___x_372_; lean_object* v___x_373_; 
v_a_370_ = lean_ctor_get(v___x_369_, 0);
lean_inc(v_a_370_);
lean_dec_ref_known(v___x_369_, 1);
v___x_371_ = ((size_t)1ULL);
v___x_372_ = lean_usize_add(v_i_357_, v___x_371_);
v___x_373_ = lean_array_uset(v_bs_x27_368_, v_i_357_, v_a_370_);
v_i_357_ = v___x_372_;
v_bs_358_ = v___x_373_;
goto _start;
}
else
{
lean_object* v_a_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_382_; 
lean_dec_ref(v_bs_x27_368_);
lean_dec(v_a_355_);
v_a_375_ = lean_ctor_get(v___x_369_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_369_);
if (v_isSharedCheck_382_ == 0)
{
v___x_377_ = v___x_369_;
v_isShared_378_ = v_isSharedCheck_382_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_a_375_);
lean_dec(v___x_369_);
v___x_377_ = lean_box(0);
v_isShared_378_ = v_isSharedCheck_382_;
goto v_resetjp_376_;
}
v_resetjp_376_:
{
lean_object* v___x_380_; 
if (v_isShared_378_ == 0)
{
v___x_380_ = v___x_377_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v_a_375_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0___boxed(lean_object* v_a_383_, lean_object* v_sz_384_, lean_object* v_i_385_, lean_object* v_bs_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
size_t v_sz_boxed_392_; size_t v_i_boxed_393_; lean_object* v_res_394_; 
v_sz_boxed_392_ = lean_unbox_usize(v_sz_384_);
lean_dec(v_sz_384_);
v_i_boxed_393_ = lean_unbox_usize(v_i_385_);
lean_dec(v_i_385_);
v_res_394_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0(v_a_383_, v_sz_boxed_392_, v_i_boxed_393_, v_bs_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
return v_res_394_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0(void){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_395_ = lean_unsigned_to_nat(1u);
v___x_396_ = l_Lean_Level_ofNat(v___x_395_);
return v___x_396_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting(lean_object* v_n_397_, lean_object* v_es_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_){
_start:
{
lean_object* v___x_404_; 
lean_inc_ref(v_es_398_);
v___x_404_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels(v_es_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
if (lean_obj_tag(v___x_404_) == 0)
{
lean_object* v_a_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; size_t v_sz_410_; size_t v___x_411_; lean_object* v___x_412_; 
v_a_405_ = lean_ctor_get(v___x_404_, 0);
lean_inc_n(v_a_405_, 2);
lean_dec_ref_known(v___x_404_, 1);
v___x_406_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0);
v___x_407_ = l_Lean_mkLevelMax_x27(v_a_405_, v___x_406_);
v___x_408_ = l_Lean_Level_normalize(v___x_407_);
lean_dec(v___x_407_);
v___x_409_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_reassocMax(v___x_408_);
v_sz_410_ = lean_array_size(v_es_398_);
v___x_411_ = ((size_t)0ULL);
v___x_412_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting_spec__0(v_a_405_, v_sz_410_, v___x_411_, v_es_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
if (lean_obj_tag(v___x_412_) == 0)
{
lean_object* v_a_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v_a_413_ = lean_ctor_get(v___x_412_, 0);
lean_inc(v_a_413_);
lean_dec_ref_known(v___x_412_, 1);
v___x_414_ = l_Lean_Expr_sort___override(v___x_409_);
v___x_415_ = l_Lean_mkNatLookupTable(v_n_397_, v___x_414_, v_a_413_, v_a_399_, v_a_400_, v_a_401_, v_a_402_);
lean_dec(v_a_413_);
return v___x_415_;
}
else
{
lean_object* v_a_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_423_; 
lean_dec(v___x_409_);
lean_dec_ref(v_n_397_);
v_a_416_ = lean_ctor_get(v___x_412_, 0);
v_isSharedCheck_423_ = !lean_is_exclusive(v___x_412_);
if (v_isSharedCheck_423_ == 0)
{
v___x_418_ = v___x_412_;
v_isShared_419_ = v_isSharedCheck_423_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_a_416_);
lean_dec(v___x_412_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_423_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v___x_421_; 
if (v_isShared_419_ == 0)
{
v___x_421_ = v___x_418_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_422_; 
v_reuseFailAlloc_422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_422_, 0, v_a_416_);
v___x_421_ = v_reuseFailAlloc_422_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
return v___x_421_;
}
}
}
}
else
{
lean_object* v_a_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_431_; 
lean_dec_ref(v_es_398_);
lean_dec_ref(v_n_397_);
v_a_424_ = lean_ctor_get(v___x_404_, 0);
v_isSharedCheck_431_ = !lean_is_exclusive(v___x_404_);
if (v_isSharedCheck_431_ == 0)
{
v___x_426_ = v___x_404_;
v_isShared_427_ = v_isSharedCheck_431_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_a_424_);
lean_dec(v___x_404_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_431_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_429_; 
if (v_isShared_427_ == 0)
{
v___x_429_ = v___x_426_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_a_424_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
return v___x_429_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___boxed(lean_object* v_n_432_, lean_object* v_es_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting(v_n_432_, v_es_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_);
lean_dec(v_a_437_);
lean_dec_ref(v_a_436_);
lean_dec(v_a_435_);
lean_dec_ref(v_a_434_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName(lean_object* v_indName_441_){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_442_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName___closed__0));
v___x_443_ = l_Lean_Name_str___override(v_indName_441_, v___x_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorElimName(lean_object* v_indName_445_){
_start:
{
lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_446_ = ((lean_object*)(l_Lean_mkCtorElimName___closed__0));
v___x_447_ = l_Lean_Name_str___override(v_indName_445_, v___x_446_);
return v___x_447_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_asPrivateAs(lean_object* v_n1_448_, lean_object* v_n2_449_){
_start:
{
lean_object* v___x_450_; 
v___x_450_ = l_Lean_privatePrefix_x3f(v_n2_449_);
if (lean_obj_tag(v___x_450_) == 0)
{
lean_object* v___x_451_; 
v___x_451_ = l_Lean_privateToUserName(v_n1_448_);
return v___x_451_;
}
else
{
lean_object* v_val_452_; lean_object* v___x_453_; lean_object* v___x_454_; 
v_val_452_ = lean_ctor_get(v___x_450_, 0);
lean_inc(v_val_452_);
lean_dec_ref_known(v___x_450_, 1);
v___x_453_ = l_Lean_privateToUserName(v_n1_448_);
v___x_454_ = l_Lean_Name_appendCore(v_val_452_, v___x_453_);
lean_dec(v_val_452_);
return v___x_454_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkConstructorElimName(lean_object* v_indName_456_, lean_object* v_conName_457_){
_start:
{
lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_458_ = ((lean_object*)(l_Lean_mkConstructorElimName___closed__0));
v___x_459_ = l_Lean_Name_str___override(v_conName_457_, v___x_458_);
v___x_460_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_asPrivateAs(v___x_459_, v_indName_456_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0(lean_object* v_k_461_, lean_object* v_b_462_, lean_object* v_c_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_){
_start:
{
lean_object* v___x_469_; 
lean_inc(v___y_467_);
lean_inc_ref(v___y_466_);
lean_inc(v___y_465_);
lean_inc_ref(v___y_464_);
v___x_469_ = lean_apply_7(v_k_461_, v_b_462_, v_c_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, lean_box(0));
return v___x_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0___boxed(lean_object* v_k_470_, lean_object* v_b_471_, lean_object* v_c_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_){
_start:
{
lean_object* v_res_478_; 
v_res_478_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0(v_k_470_, v_b_471_, v_c_472_, v___y_473_, v___y_474_, v___y_475_, v___y_476_);
lean_dec(v___y_476_);
lean_dec_ref(v___y_475_);
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
return v_res_478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(lean_object* v_type_479_, lean_object* v_k_480_, uint8_t v_cleanupAnnotations_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_){
_start:
{
lean_object* v___f_487_; uint8_t v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; 
v___f_487_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_487_, 0, v_k_480_);
v___x_488_ = 0;
v___x_489_ = lean_box(0);
v___x_490_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAuxAux(lean_box(0), v___x_488_, v___x_489_, v_type_479_, v___f_487_, v_cleanupAnnotations_481_, v___x_488_, v___y_482_, v___y_483_, v___y_484_, v___y_485_);
if (lean_obj_tag(v___x_490_) == 0)
{
lean_object* v_a_491_; lean_object* v___x_493_; uint8_t v_isShared_494_; uint8_t v_isSharedCheck_498_; 
v_a_491_ = lean_ctor_get(v___x_490_, 0);
v_isSharedCheck_498_ = !lean_is_exclusive(v___x_490_);
if (v_isSharedCheck_498_ == 0)
{
v___x_493_ = v___x_490_;
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
else
{
lean_inc(v_a_491_);
lean_dec(v___x_490_);
v___x_493_ = lean_box(0);
v_isShared_494_ = v_isSharedCheck_498_;
goto v_resetjp_492_;
}
v_resetjp_492_:
{
lean_object* v___x_496_; 
if (v_isShared_494_ == 0)
{
v___x_496_ = v___x_493_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_a_491_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
return v___x_496_;
}
}
}
else
{
lean_object* v_a_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_506_; 
v_a_499_ = lean_ctor_get(v___x_490_, 0);
v_isSharedCheck_506_ = !lean_is_exclusive(v___x_490_);
if (v_isSharedCheck_506_ == 0)
{
v___x_501_ = v___x_490_;
v_isShared_502_ = v_isSharedCheck_506_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_a_499_);
lean_dec(v___x_490_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_506_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v___x_504_; 
if (v_isShared_502_ == 0)
{
v___x_504_ = v___x_501_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v_a_499_);
v___x_504_ = v_reuseFailAlloc_505_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
return v___x_504_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg___boxed(lean_object* v_type_507_, lean_object* v_k_508_, lean_object* v_cleanupAnnotations_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_515_; lean_object* v_res_516_; 
v_cleanupAnnotations_boxed_515_ = lean_unbox(v_cleanupAnnotations_509_);
v_res_516_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_type_507_, v_k_508_, v_cleanupAnnotations_boxed_515_, v___y_510_, v___y_511_, v___y_512_, v___y_513_);
lean_dec(v___y_513_);
lean_dec_ref(v___y_512_);
lean_dec(v___y_511_);
lean_dec_ref(v___y_510_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4(lean_object* v_00_u03b1_517_, lean_object* v_type_518_, lean_object* v_k_519_, uint8_t v_cleanupAnnotations_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_type_518_, v_k_519_, v_cleanupAnnotations_520_, v___y_521_, v___y_522_, v___y_523_, v___y_524_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___boxed(lean_object* v_00_u03b1_527_, lean_object* v_type_528_, lean_object* v_k_529_, lean_object* v_cleanupAnnotations_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_536_; lean_object* v_res_537_; 
v_cleanupAnnotations_boxed_536_ = lean_unbox(v_cleanupAnnotations_530_);
v_res_537_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4(v_00_u03b1_527_, v_type_528_, v_k_529_, v_cleanupAnnotations_boxed_536_, v___y_531_, v___y_532_, v___y_533_, v___y_534_);
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(lean_object* v_name_538_, lean_object* v_levelParams_539_, lean_object* v_type_540_, lean_object* v_value_541_, lean_object* v_hints_542_, lean_object* v___y_543_){
_start:
{
lean_object* v___x_545_; uint8_t v___y_547_; lean_object* v_env_555_; uint8_t v___x_556_; 
v___x_545_ = lean_st_ref_get(v___y_543_);
v_env_555_ = lean_ctor_get(v___x_545_, 0);
lean_inc_ref_n(v_env_555_, 2);
lean_dec(v___x_545_);
v___x_556_ = l_Lean_Environment_hasUnsafe(v_env_555_, v_type_540_);
if (v___x_556_ == 0)
{
uint8_t v___x_557_; 
v___x_557_ = l_Lean_Environment_hasUnsafe(v_env_555_, v_value_541_);
if (v___x_557_ == 0)
{
uint8_t v___x_558_; 
v___x_558_ = 1;
v___y_547_ = v___x_558_;
goto v___jp_546_;
}
else
{
goto v___jp_553_;
}
}
else
{
lean_dec_ref(v_env_555_);
goto v___jp_553_;
}
v___jp_546_:
{
lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; 
lean_inc(v_name_538_);
v___x_548_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_548_, 0, v_name_538_);
lean_ctor_set(v___x_548_, 1, v_levelParams_539_);
lean_ctor_set(v___x_548_, 2, v_type_540_);
v___x_549_ = lean_box(0);
v___x_550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_550_, 0, v_name_538_);
lean_ctor_set(v___x_550_, 1, v___x_549_);
v___x_551_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v___x_551_, 0, v___x_548_);
lean_ctor_set(v___x_551_, 1, v_value_541_);
lean_ctor_set(v___x_551_, 2, v_hints_542_);
lean_ctor_set(v___x_551_, 3, v___x_550_);
lean_ctor_set_uint8(v___x_551_, sizeof(void*)*4, v___y_547_);
v___x_552_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_552_, 0, v___x_551_);
return v___x_552_;
}
v___jp_553_:
{
uint8_t v___x_554_; 
v___x_554_ = 0;
v___y_547_ = v___x_554_;
goto v___jp_546_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg___boxed(lean_object* v_name_559_, lean_object* v_levelParams_560_, lean_object* v_type_561_, lean_object* v_value_562_, lean_object* v_hints_563_, lean_object* v___y_564_, lean_object* v___y_565_){
_start:
{
lean_object* v_res_566_; 
v_res_566_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(v_name_559_, v_levelParams_560_, v_type_561_, v_value_562_, v_hints_563_, v___y_564_);
lean_dec(v___y_564_);
return v_res_566_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5(lean_object* v_name_567_, lean_object* v_levelParams_568_, lean_object* v_type_569_, lean_object* v_value_570_, lean_object* v_hints_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_){
_start:
{
lean_object* v___x_577_; 
v___x_577_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(v_name_567_, v_levelParams_568_, v_type_569_, v_value_570_, v_hints_571_, v___y_575_);
return v___x_577_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___boxed(lean_object* v_name_578_, lean_object* v_levelParams_579_, lean_object* v_type_580_, lean_object* v_value_581_, lean_object* v_hints_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v_res_588_; 
v_res_588_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5(v_name_578_, v_levelParams_579_, v_type_580_, v_value_581_, v_hints_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_);
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
return v_res_588_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_589_; 
v___x_589_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_589_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0);
v___x_591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg(){
_start:
{
lean_object* v___x_593_; 
v___x_593_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__1);
return v___x_593_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___boxed(lean_object* v___dummy_594_){
_start:
{
lean_object* v_res_595_; 
v_res_595_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg();
return v_res_595_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0(void){
_start:
{
lean_object* v___x_596_; 
v___x_596_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg();
return v___x_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7(lean_object* v_00_u03b2_597_){
_start:
{
lean_object* v___x_598_; 
v___x_598_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(lean_object* v_msg_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
lean_object* v___f_605_; lean_object* v___x_4735__overap_606_; lean_object* v___x_607_; 
v___f_605_ = ((lean_object*)(l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels_spec__0___closed__0));
v___x_4735__overap_606_ = lean_panic_fn_borrowed(v___f_605_, v_msg_599_);
lean_inc(v___y_603_);
lean_inc_ref(v___y_602_);
lean_inc(v___y_601_);
lean_inc_ref(v___y_600_);
v___x_607_ = lean_apply_5(v___x_4735__overap_606_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, lean_box(0));
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9___boxed(lean_object* v_msg_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v_msg_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_);
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1(size_t v_sz_615_, size_t v_i_616_, lean_object* v_bs_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_){
_start:
{
uint8_t v___x_623_; 
v___x_623_ = lean_usize_dec_lt(v_i_616_, v_sz_615_);
if (v___x_623_ == 0)
{
lean_object* v___x_624_; 
v___x_624_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_624_, 0, v_bs_617_);
return v___x_624_;
}
else
{
lean_object* v_v_625_; lean_object* v___x_626_; lean_object* v_bs_x27_627_; lean_object* v___x_628_; 
v_v_625_ = lean_array_uget(v_bs_617_, v_i_616_);
v___x_626_ = lean_unsigned_to_nat(0u);
v_bs_x27_627_ = lean_array_uset(v_bs_617_, v_i_616_, v___x_626_);
v___x_628_ = lean_infer_type(v_v_625_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
if (lean_obj_tag(v___x_628_) == 0)
{
lean_object* v_a_629_; size_t v___x_630_; size_t v___x_631_; lean_object* v___x_632_; 
v_a_629_ = lean_ctor_get(v___x_628_, 0);
lean_inc(v_a_629_);
lean_dec_ref_known(v___x_628_, 1);
v___x_630_ = ((size_t)1ULL);
v___x_631_ = lean_usize_add(v_i_616_, v___x_630_);
v___x_632_ = lean_array_uset(v_bs_x27_627_, v_i_616_, v_a_629_);
v_i_616_ = v___x_631_;
v_bs_617_ = v___x_632_;
goto _start;
}
else
{
lean_object* v_a_634_; lean_object* v___x_636_; uint8_t v_isShared_637_; uint8_t v_isSharedCheck_641_; 
lean_dec_ref(v_bs_x27_627_);
v_a_634_ = lean_ctor_get(v___x_628_, 0);
v_isSharedCheck_641_ = !lean_is_exclusive(v___x_628_);
if (v_isSharedCheck_641_ == 0)
{
v___x_636_ = v___x_628_;
v_isShared_637_ = v_isSharedCheck_641_;
goto v_resetjp_635_;
}
else
{
lean_inc(v_a_634_);
lean_dec(v___x_628_);
v___x_636_ = lean_box(0);
v_isShared_637_ = v_isSharedCheck_641_;
goto v_resetjp_635_;
}
v_resetjp_635_:
{
lean_object* v___x_639_; 
if (v_isShared_637_ == 0)
{
v___x_639_ = v___x_636_;
goto v_reusejp_638_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v_a_634_);
v___x_639_ = v_reuseFailAlloc_640_;
goto v_reusejp_638_;
}
v_reusejp_638_:
{
return v___x_639_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1___boxed(lean_object* v_sz_642_, lean_object* v_i_643_, lean_object* v_bs_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_){
_start:
{
size_t v_sz_boxed_650_; size_t v_i_boxed_651_; lean_object* v_res_652_; 
v_sz_boxed_650_ = lean_unbox_usize(v_sz_642_);
lean_dec(v_sz_642_);
v_i_boxed_651_ = lean_unbox_usize(v_i_643_);
lean_dec(v_i_643_);
v_res_652_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1(v_sz_boxed_650_, v_i_boxed_651_, v_bs_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0(lean_object* v___x_653_, lean_object* v___x_654_, lean_object* v___x_655_, uint8_t v___x_656_, lean_object* v_ctorIdx_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_){
_start:
{
size_t v_sz_663_; size_t v___x_664_; lean_object* v___x_665_; 
v_sz_663_ = lean_array_size(v___x_653_);
v___x_664_ = ((size_t)0ULL);
v___x_665_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__1(v_sz_663_, v___x_664_, v___x_653_, v___y_658_, v___y_659_, v___y_660_, v___y_661_);
if (lean_obj_tag(v___x_665_) == 0)
{
lean_object* v_a_666_; lean_object* v___x_667_; 
v_a_666_ = lean_ctor_get(v___x_665_, 0);
lean_inc(v_a_666_);
lean_dec_ref_known(v___x_665_, 1);
lean_inc_ref(v_ctorIdx_657_);
v___x_667_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting(v_ctorIdx_657_, v_a_666_, v___y_658_, v___y_659_, v___y_660_, v___y_661_);
if (lean_obj_tag(v___x_667_) == 0)
{
lean_object* v_a_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; uint8_t v___x_674_; uint8_t v___x_675_; lean_object* v___x_676_; 
v_a_668_ = lean_ctor_get(v___x_667_, 0);
lean_inc(v_a_668_);
lean_dec_ref_known(v___x_667_, 1);
v___x_669_ = lean_unsigned_to_nat(2u);
v___x_670_ = lean_mk_empty_array_with_capacity(v___x_669_);
v___x_671_ = lean_array_push(v___x_670_, v___x_654_);
v___x_672_ = lean_array_push(v___x_671_, v_ctorIdx_657_);
v___x_673_ = l_Array_append___redArg(v___x_655_, v___x_672_);
lean_dec_ref(v___x_672_);
v___x_674_ = 1;
v___x_675_ = 1;
v___x_676_ = l_Lean_Meta_mkLambdaFVars(v___x_673_, v_a_668_, v___x_656_, v___x_674_, v___x_656_, v___x_674_, v___x_675_, v___y_658_, v___y_659_, v___y_660_, v___y_661_);
lean_dec_ref(v___x_673_);
return v___x_676_;
}
else
{
lean_dec_ref(v_ctorIdx_657_);
lean_dec_ref(v___x_655_);
lean_dec_ref(v___x_654_);
return v___x_667_;
}
}
else
{
lean_object* v_a_677_; lean_object* v___x_679_; uint8_t v_isShared_680_; uint8_t v_isSharedCheck_684_; 
lean_dec_ref(v_ctorIdx_657_);
lean_dec_ref(v___x_655_);
lean_dec_ref(v___x_654_);
v_a_677_ = lean_ctor_get(v___x_665_, 0);
v_isSharedCheck_684_ = !lean_is_exclusive(v___x_665_);
if (v_isSharedCheck_684_ == 0)
{
v___x_679_ = v___x_665_;
v_isShared_680_ = v_isSharedCheck_684_;
goto v_resetjp_678_;
}
else
{
lean_inc(v_a_677_);
lean_dec(v___x_665_);
v___x_679_ = lean_box(0);
v_isShared_680_ = v_isSharedCheck_684_;
goto v_resetjp_678_;
}
v_resetjp_678_:
{
lean_object* v___x_682_; 
if (v_isShared_680_ == 0)
{
v___x_682_ = v___x_679_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_683_; 
v_reuseFailAlloc_683_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_683_, 0, v_a_677_);
v___x_682_ = v_reuseFailAlloc_683_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
return v___x_682_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0___boxed(lean_object* v___x_685_, lean_object* v___x_686_, lean_object* v___x_687_, lean_object* v___x_688_, lean_object* v_ctorIdx_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_){
_start:
{
uint8_t v___x_7485__boxed_695_; lean_object* v_res_696_; 
v___x_7485__boxed_695_ = lean_unbox(v___x_688_);
v_res_696_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0(v___x_685_, v___x_686_, v___x_687_, v___x_7485__boxed_695_, v_ctorIdx_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_);
lean_dec(v___y_693_);
lean_dec_ref(v___y_692_);
lean_dec(v___y_691_);
lean_dec_ref(v___y_690_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0(lean_object* v_k_697_, lean_object* v_b_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_){
_start:
{
lean_object* v___x_704_; 
lean_inc(v___y_702_);
lean_inc_ref(v___y_701_);
lean_inc(v___y_700_);
lean_inc_ref(v___y_699_);
v___x_704_ = lean_apply_6(v_k_697_, v_b_698_, v___y_699_, v___y_700_, v___y_701_, v___y_702_, lean_box(0));
return v___x_704_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0___boxed(lean_object* v_k_705_, lean_object* v_b_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_){
_start:
{
lean_object* v_res_712_; 
v_res_712_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0(v_k_705_, v_b_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
return v_res_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg(lean_object* v_name_713_, uint8_t v_bi_714_, lean_object* v_type_715_, lean_object* v_k_716_, uint8_t v_kind_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_){
_start:
{
lean_object* v___f_723_; lean_object* v___x_724_; 
v___f_723_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_723_, 0, v_k_716_);
v___x_724_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_713_, v_bi_714_, v_type_715_, v___f_723_, v_kind_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_);
if (lean_obj_tag(v___x_724_) == 0)
{
lean_object* v_a_725_; lean_object* v___x_727_; uint8_t v_isShared_728_; uint8_t v_isSharedCheck_732_; 
v_a_725_ = lean_ctor_get(v___x_724_, 0);
v_isSharedCheck_732_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_732_ == 0)
{
v___x_727_ = v___x_724_;
v_isShared_728_ = v_isSharedCheck_732_;
goto v_resetjp_726_;
}
else
{
lean_inc(v_a_725_);
lean_dec(v___x_724_);
v___x_727_ = lean_box(0);
v_isShared_728_ = v_isSharedCheck_732_;
goto v_resetjp_726_;
}
v_resetjp_726_:
{
lean_object* v___x_730_; 
if (v_isShared_728_ == 0)
{
v___x_730_ = v___x_727_;
goto v_reusejp_729_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v_a_725_);
v___x_730_ = v_reuseFailAlloc_731_;
goto v_reusejp_729_;
}
v_reusejp_729_:
{
return v___x_730_;
}
}
}
else
{
lean_object* v_a_733_; lean_object* v___x_735_; uint8_t v_isShared_736_; uint8_t v_isSharedCheck_740_; 
v_a_733_ = lean_ctor_get(v___x_724_, 0);
v_isSharedCheck_740_ = !lean_is_exclusive(v___x_724_);
if (v_isSharedCheck_740_ == 0)
{
v___x_735_ = v___x_724_;
v_isShared_736_ = v_isSharedCheck_740_;
goto v_resetjp_734_;
}
else
{
lean_inc(v_a_733_);
lean_dec(v___x_724_);
v___x_735_ = lean_box(0);
v_isShared_736_ = v_isSharedCheck_740_;
goto v_resetjp_734_;
}
v_resetjp_734_:
{
lean_object* v___x_738_; 
if (v_isShared_736_ == 0)
{
v___x_738_ = v___x_735_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_a_733_);
v___x_738_ = v_reuseFailAlloc_739_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
return v___x_738_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg___boxed(lean_object* v_name_741_, lean_object* v_bi_742_, lean_object* v_type_743_, lean_object* v_k_744_, lean_object* v_kind_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_){
_start:
{
uint8_t v_bi_boxed_751_; uint8_t v_kind_boxed_752_; lean_object* v_res_753_; 
v_bi_boxed_751_ = lean_unbox(v_bi_742_);
v_kind_boxed_752_ = lean_unbox(v_kind_745_);
v_res_753_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg(v_name_741_, v_bi_boxed_751_, v_type_743_, v_k_744_, v_kind_boxed_752_, v___y_746_, v___y_747_, v___y_748_, v___y_749_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(lean_object* v_name_754_, lean_object* v_type_755_, lean_object* v_k_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
uint8_t v___x_762_; uint8_t v___x_763_; lean_object* v___x_764_; 
v___x_762_ = 0;
v___x_763_ = 0;
v___x_764_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg(v_name_754_, v___x_762_, v_type_755_, v_k_756_, v___x_763_, v___y_757_, v___y_758_, v___y_759_, v___y_760_);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg___boxed(lean_object* v_name_765_, lean_object* v_type_766_, lean_object* v_k_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v_name_765_, v_type_766_, v_k_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
lean_dec_ref(v___y_768_);
return v_res_773_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4(void){
_start:
{
lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; 
v___x_780_ = lean_box(0);
v___x_781_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__3));
v___x_782_ = l_Lean_mkConst(v___x_781_, v___x_780_);
return v___x_782_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1(lean_object* v_val_783_, lean_object* v___x_784_, lean_object* v___x_785_, uint8_t v___x_786_, lean_object* v_xs_787_, lean_object* v_x_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_){
_start:
{
lean_object* v_numParams_794_; lean_object* v_numIndices_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___f_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
v_numParams_794_ = lean_ctor_get(v_val_783_, 1);
lean_inc_n(v_numParams_794_, 2);
v_numIndices_795_ = lean_ctor_get(v_val_783_, 2);
lean_inc(v_numIndices_795_);
lean_dec_ref(v_val_783_);
lean_inc_ref(v_xs_787_);
v___x_796_ = l_Array_toSubarray___redArg(v_xs_787_, v___x_784_, v_numParams_794_);
v___x_797_ = l_Subarray_copy___redArg(v___x_796_);
v___x_798_ = lean_array_get(v___x_785_, v_xs_787_, v_numParams_794_);
v___x_799_ = lean_unsigned_to_nat(1u);
v___x_800_ = lean_nat_add(v_numParams_794_, v___x_799_);
lean_dec(v_numParams_794_);
v___x_801_ = lean_nat_add(v___x_800_, v_numIndices_795_);
lean_dec(v_numIndices_795_);
lean_dec(v___x_800_);
v___x_802_ = lean_nat_add(v___x_801_, v___x_799_);
lean_dec(v___x_801_);
v___x_803_ = lean_array_get_size(v_xs_787_);
v___x_804_ = l_Array_toSubarray___redArg(v_xs_787_, v___x_802_, v___x_803_);
v___x_805_ = l_Subarray_copy___redArg(v___x_804_);
v___x_806_ = lean_box(v___x_786_);
v___f_807_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__0___boxed), 10, 4);
lean_closure_set(v___f_807_, 0, v___x_805_);
lean_closure_set(v___f_807_, 1, v___x_798_);
lean_closure_set(v___f_807_, 2, v___x_797_);
lean_closure_set(v___f_807_, 3, v___x_806_);
v___x_808_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__1));
v___x_809_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4);
v___x_810_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_808_, v___x_809_, v___f_807_, v___y_789_, v___y_790_, v___y_791_, v___y_792_);
return v___x_810_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___boxed(lean_object* v_val_811_, lean_object* v___x_812_, lean_object* v___x_813_, lean_object* v___x_814_, lean_object* v_xs_815_, lean_object* v_x_816_, lean_object* v___y_817_, lean_object* v___y_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
uint8_t v___x_7662__boxed_822_; lean_object* v_res_823_; 
v___x_7662__boxed_822_ = lean_unbox(v___x_814_);
v_res_823_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1(v_val_811_, v___x_812_, v___x_813_, v___x_7662__boxed_822_, v_xs_815_, v_x_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec_ref(v_x_816_);
lean_dec_ref(v___x_813_);
return v_res_823_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___closed__0(void){
_start:
{
lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_824_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0);
v___x_825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_825_, 0, v___x_824_);
return v___x_825_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg(){
_start:
{
lean_object* v___x_827_; 
v___x_827_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___closed__0);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg___boxed(lean_object* v___dummy_828_){
_start:
{
lean_object* v_res_829_; 
v_res_829_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg();
return v_res_829_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0(void){
_start:
{
lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_830_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0);
v___x_831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_831_, 0, v___x_830_);
return v___x_831_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1(void){
_start:
{
lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_832_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0);
v___x_833_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
lean_ctor_set(v___x_833_, 1, v___x_832_);
return v___x_833_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2(void){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8___redArg();
return v___x_834_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__3(void){
_start:
{
lean_object* v___x_835_; lean_object* v___x_836_; 
v___x_835_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0);
v___x_836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_836_, 0, v___x_835_);
lean_ctor_set(v___x_836_, 1, v___x_835_);
return v___x_836_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__4(void){
_start:
{
lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
v___x_837_ = lean_unsigned_to_nat(0u);
v___x_838_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0);
v___x_839_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_839_, 0, v___x_838_);
lean_ctor_set(v___x_839_, 1, v___x_838_);
lean_ctor_set(v___x_839_, 2, v___x_837_);
return v___x_839_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5(void){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_840_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0);
v___x_841_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_841_, 0, v___x_840_);
lean_ctor_set(v___x_841_, 1, v___x_840_);
return v___x_841_;
}
}
static lean_object* _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6(void){
_start:
{
lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; 
v___x_842_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0);
v___x_843_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5);
v___x_844_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__4, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__4_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__4);
v___x_845_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__3, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__3_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__3);
v___x_846_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__0);
v___x_847_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2);
v___x_848_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_848_, 0, v___x_847_);
lean_ctor_set(v___x_848_, 1, v___x_846_);
lean_ctor_set(v___x_848_, 2, v___x_845_);
lean_ctor_set(v___x_848_, 3, v___x_846_);
lean_ctor_set(v___x_848_, 4, v___x_846_);
lean_ctor_set(v___x_848_, 5, v___x_846_);
lean_ctor_set(v___x_848_, 6, v___x_844_);
lean_ctor_set(v___x_848_, 7, v___x_843_);
lean_ctor_set(v___x_848_, 8, v___x_842_);
return v___x_848_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg(lean_object* v_declName_849_, uint8_t v_s_850_, lean_object* v___y_851_, lean_object* v___y_852_){
_start:
{
lean_object* v___x_854_; lean_object* v_env_855_; lean_object* v_nextMacroScope_856_; lean_object* v_ngen_857_; lean_object* v_auxDeclNGen_858_; lean_object* v_traceState_859_; lean_object* v_recordedDeps_860_; lean_object* v_messages_861_; lean_object* v_infoState_862_; lean_object* v_snapshotTasks_863_; lean_object* v___x_865_; uint8_t v_isShared_866_; uint8_t v_isSharedCheck_892_; 
v___x_854_ = lean_st_ref_take(v___y_852_);
v_env_855_ = lean_ctor_get(v___x_854_, 0);
v_nextMacroScope_856_ = lean_ctor_get(v___x_854_, 1);
v_ngen_857_ = lean_ctor_get(v___x_854_, 2);
v_auxDeclNGen_858_ = lean_ctor_get(v___x_854_, 3);
v_traceState_859_ = lean_ctor_get(v___x_854_, 4);
v_recordedDeps_860_ = lean_ctor_get(v___x_854_, 6);
v_messages_861_ = lean_ctor_get(v___x_854_, 7);
v_infoState_862_ = lean_ctor_get(v___x_854_, 8);
v_snapshotTasks_863_ = lean_ctor_get(v___x_854_, 9);
v_isSharedCheck_892_ = !lean_is_exclusive(v___x_854_);
if (v_isSharedCheck_892_ == 0)
{
lean_object* v_unused_893_; 
v_unused_893_ = lean_ctor_get(v___x_854_, 5);
lean_dec(v_unused_893_);
v___x_865_ = v___x_854_;
v_isShared_866_ = v_isSharedCheck_892_;
goto v_resetjp_864_;
}
else
{
lean_inc(v_snapshotTasks_863_);
lean_inc(v_infoState_862_);
lean_inc(v_messages_861_);
lean_inc(v_recordedDeps_860_);
lean_inc(v_traceState_859_);
lean_inc(v_auxDeclNGen_858_);
lean_inc(v_ngen_857_);
lean_inc(v_nextMacroScope_856_);
lean_inc(v_env_855_);
lean_dec(v___x_854_);
v___x_865_ = lean_box(0);
v_isShared_866_ = v_isSharedCheck_892_;
goto v_resetjp_864_;
}
v_resetjp_864_:
{
uint8_t v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_872_; 
v___x_867_ = 0;
v___x_868_ = lean_box(0);
v___x_869_ = l___private_Lean_ReducibilityAttrs_0__Lean_setReducibilityStatusCore(v_env_855_, v_declName_849_, v_s_850_, v___x_867_, v___x_868_);
v___x_870_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
if (v_isShared_866_ == 0)
{
lean_ctor_set(v___x_865_, 5, v___x_870_);
lean_ctor_set(v___x_865_, 0, v___x_869_);
v___x_872_ = v___x_865_;
goto v_reusejp_871_;
}
else
{
lean_object* v_reuseFailAlloc_891_; 
v_reuseFailAlloc_891_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_891_, 0, v___x_869_);
lean_ctor_set(v_reuseFailAlloc_891_, 1, v_nextMacroScope_856_);
lean_ctor_set(v_reuseFailAlloc_891_, 2, v_ngen_857_);
lean_ctor_set(v_reuseFailAlloc_891_, 3, v_auxDeclNGen_858_);
lean_ctor_set(v_reuseFailAlloc_891_, 4, v_traceState_859_);
lean_ctor_set(v_reuseFailAlloc_891_, 5, v___x_870_);
lean_ctor_set(v_reuseFailAlloc_891_, 6, v_recordedDeps_860_);
lean_ctor_set(v_reuseFailAlloc_891_, 7, v_messages_861_);
lean_ctor_set(v_reuseFailAlloc_891_, 8, v_infoState_862_);
lean_ctor_set(v_reuseFailAlloc_891_, 9, v_snapshotTasks_863_);
v___x_872_ = v_reuseFailAlloc_891_;
goto v_reusejp_871_;
}
v_reusejp_871_:
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v_mctx_875_; lean_object* v_zetaDeltaFVarIds_876_; lean_object* v_postponed_877_; lean_object* v_diag_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_889_; 
v___x_873_ = lean_st_ref_put(v___y_852_, v___x_872_);
v___x_874_ = lean_st_ref_take(v___y_851_);
v_mctx_875_ = lean_ctor_get(v___x_874_, 0);
v_zetaDeltaFVarIds_876_ = lean_ctor_get(v___x_874_, 2);
v_postponed_877_ = lean_ctor_get(v___x_874_, 3);
v_diag_878_ = lean_ctor_get(v___x_874_, 4);
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_874_);
if (v_isSharedCheck_889_ == 0)
{
lean_object* v_unused_890_; 
v_unused_890_ = lean_ctor_get(v___x_874_, 1);
lean_dec(v_unused_890_);
v___x_880_ = v___x_874_;
v_isShared_881_ = v_isSharedCheck_889_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_diag_878_);
lean_inc(v_postponed_877_);
lean_inc(v_zetaDeltaFVarIds_876_);
lean_inc(v_mctx_875_);
lean_dec(v___x_874_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_889_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_885_; 
v___x_882_ = lean_box(0);
v___x_883_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_881_ == 0)
{
lean_ctor_set(v___x_880_, 1, v___x_883_);
v___x_885_ = v___x_880_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v_mctx_875_);
lean_ctor_set(v_reuseFailAlloc_888_, 1, v___x_883_);
lean_ctor_set(v_reuseFailAlloc_888_, 2, v_zetaDeltaFVarIds_876_);
lean_ctor_set(v_reuseFailAlloc_888_, 3, v_postponed_877_);
lean_ctor_set(v_reuseFailAlloc_888_, 4, v_diag_878_);
v___x_885_ = v_reuseFailAlloc_888_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_886_ = lean_st_ref_put(v___y_851_, v___x_885_);
v___x_887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_887_, 0, v___x_882_);
return v___x_887_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___boxed(lean_object* v_declName_894_, lean_object* v_s_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
uint8_t v_s_boxed_899_; lean_object* v_res_900_; 
v_s_boxed_899_ = lean_unbox(v_s_895_);
v_res_900_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg(v_declName_894_, v_s_boxed_899_, v___y_896_, v___y_897_);
lean_dec(v___y_897_);
lean_dec(v___y_896_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(lean_object* v_declName_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_){
_start:
{
uint8_t v___x_907_; lean_object* v___x_908_; 
v___x_907_ = 0;
v___x_908_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg(v_declName_901_, v___x_907_, v___y_903_, v___y_905_);
return v___x_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8___boxed(lean_object* v_declName_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_){
_start:
{
lean_object* v_res_915_; 
v_res_915_ = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(v_declName_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_);
lean_dec(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec(v___y_911_);
lean_dec_ref(v___y_910_);
return v_res_915_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0(void){
_start:
{
lean_object* v___x_916_; lean_object* v___x_917_; 
v___x_916_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0);
v___x_917_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_917_, 0, v___x_916_);
return v___x_917_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1(void){
_start:
{
lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; 
v___x_918_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0);
v___x_919_ = lean_unsigned_to_nat(0u);
v___x_920_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_920_, 0, v___x_919_);
lean_ctor_set(v___x_920_, 1, v___x_919_);
lean_ctor_set(v___x_920_, 2, v___x_919_);
lean_ctor_set(v___x_920_, 3, v___x_919_);
lean_ctor_set(v___x_920_, 4, v___x_918_);
lean_ctor_set(v___x_920_, 5, v___x_918_);
lean_ctor_set(v___x_920_, 6, v___x_918_);
lean_ctor_set(v___x_920_, 7, v___x_918_);
lean_ctor_set(v___x_920_, 8, v___x_918_);
lean_ctor_set(v___x_920_, 9, v___x_918_);
lean_ctor_set(v___x_920_, 10, v___x_918_);
return v___x_920_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2(void){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; 
v___x_921_ = lean_unsigned_to_nat(32u);
v___x_922_ = lean_mk_empty_array_with_capacity(v___x_921_);
v___x_923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_923_, 0, v___x_922_);
return v___x_923_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__3(void){
_start:
{
size_t v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; 
v___x_924_ = ((size_t)5ULL);
v___x_925_ = lean_unsigned_to_nat(0u);
v___x_926_ = lean_unsigned_to_nat(32u);
v___x_927_ = lean_mk_empty_array_with_capacity(v___x_926_);
v___x_928_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2);
v___x_929_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_929_, 0, v___x_928_);
lean_ctor_set(v___x_929_, 1, v___x_927_);
lean_ctor_set(v___x_929_, 2, v___x_925_);
lean_ctor_set(v___x_929_, 3, v___x_925_);
lean_ctor_set_usize(v___x_929_, 4, v___x_924_);
return v___x_929_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4(void){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_930_ = lean_box(1);
v___x_931_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__3);
v___x_932_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__0);
v___x_933_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
lean_ctor_set(v___x_933_, 1, v___x_931_);
lean_ctor_set(v___x_933_, 2, v___x_930_);
return v___x_933_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6(void){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_935_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__5));
v___x_936_ = l_Lean_stringToMessageData(v___x_935_);
return v___x_936_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__8(void){
_start:
{
lean_object* v___x_938_; lean_object* v___x_939_; 
v___x_938_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__7));
v___x_939_ = l_Lean_stringToMessageData(v___x_938_);
return v___x_939_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__10(void){
_start:
{
lean_object* v___x_941_; lean_object* v___x_942_; 
v___x_941_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__9));
v___x_942_ = l_Lean_stringToMessageData(v___x_941_);
return v___x_942_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__12(void){
_start:
{
lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_944_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__11));
v___x_945_ = l_Lean_stringToMessageData(v___x_944_);
return v___x_945_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__14(void){
_start:
{
lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_947_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__13));
v___x_948_ = l_Lean_stringToMessageData(v___x_947_);
return v___x_948_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__16(void){
_start:
{
lean_object* v___x_950_; lean_object* v___x_951_; 
v___x_950_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__15));
v___x_951_ = l_Lean_stringToMessageData(v___x_950_);
return v___x_951_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__18(void){
_start:
{
lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_953_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__17));
v___x_954_ = l_Lean_stringToMessageData(v___x_953_);
return v___x_954_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__20(void){
_start:
{
lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_956_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__19));
v___x_957_ = l_Lean_stringToMessageData(v___x_956_);
return v___x_957_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__22(void){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; 
v___x_959_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__21));
v___x_960_ = l_Lean_stringToMessageData(v___x_959_);
return v___x_960_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__24(void){
_start:
{
lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_962_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__23));
v___x_963_ = l_Lean_stringToMessageData(v___x_962_);
return v___x_963_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__26(void){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; 
v___x_965_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__25));
v___x_966_ = l_Lean_stringToMessageData(v___x_965_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg(lean_object* v_msg_967_, lean_object* v_declHint_968_, lean_object* v___y_969_){
_start:
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v_env_973_; uint8_t v___x_974_; 
v___x_971_ = lean_box(0);
v___x_972_ = lean_st_ref_get(v___y_969_);
v_env_973_ = lean_ctor_get(v___x_972_, 0);
lean_inc_ref(v_env_973_);
lean_dec(v___x_972_);
v___x_974_ = l_Lean_Name_isAnonymous(v_declHint_968_);
if (v___x_974_ == 0)
{
uint8_t v_isExporting_975_; 
v_isExporting_975_ = lean_ctor_get_uint8(v_env_973_, sizeof(void*)*13);
if (v_isExporting_975_ == 0)
{
lean_object* v___x_976_; 
lean_dec_ref(v_env_973_);
lean_dec(v_declHint_968_);
v___x_976_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_976_, 0, v_msg_967_);
return v___x_976_;
}
else
{
lean_object* v___x_977_; uint8_t v___x_978_; 
lean_inc_ref(v_env_973_);
v___x_977_ = l_Lean_Environment_setExporting(v_env_973_, v___x_974_);
lean_inc(v_declHint_968_);
lean_inc_ref(v___x_977_);
v___x_978_ = l_Lean_Environment_contains(v___x_977_, v_declHint_968_, v_isExporting_975_);
if (v___x_978_ == 0)
{
lean_object* v___x_979_; 
lean_dec_ref(v___x_977_);
lean_dec_ref(v_env_973_);
lean_dec(v_declHint_968_);
v___x_979_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_979_, 0, v_msg_967_);
return v___x_979_;
}
else
{
lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v_c_985_; lean_object* v___x_986_; 
v___x_980_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1);
v___x_981_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4);
v___x_982_ = l_Lean_Options_empty;
lean_inc_ref(v___x_977_);
v___x_983_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_983_, 0, v___x_977_);
lean_ctor_set(v___x_983_, 1, v___x_980_);
lean_ctor_set(v___x_983_, 2, v___x_981_);
lean_ctor_set(v___x_983_, 3, v___x_982_);
lean_inc(v_declHint_968_);
v___x_984_ = l_Lean_MessageData_ofConstName(v_declHint_968_, v___x_974_);
v_c_985_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_985_, 0, v___x_983_);
lean_ctor_set(v_c_985_, 1, v___x_984_);
v___x_986_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_977_, v_declHint_968_);
lean_dec_ref(v___x_977_);
if (lean_obj_tag(v___x_986_) == 0)
{
lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
lean_dec_ref(v_env_973_);
lean_dec(v_declHint_968_);
v___x_987_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6);
v___x_988_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_988_, 0, v___x_987_);
lean_ctor_set(v___x_988_, 1, v_c_985_);
v___x_989_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__8);
v___x_990_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_990_, 0, v___x_988_);
lean_ctor_set(v___x_990_, 1, v___x_989_);
v___x_991_ = l_Lean_MessageData_note(v___x_990_);
v___x_992_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_992_, 0, v_msg_967_);
lean_ctor_set(v___x_992_, 1, v___x_991_);
v___x_993_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
return v___x_993_;
}
else
{
lean_object* v_val_994_; lean_object* v___x_996_; uint8_t v_isShared_997_; uint8_t v_isSharedCheck_1047_; 
v_val_994_ = lean_ctor_get(v___x_986_, 0);
v_isSharedCheck_1047_ = !lean_is_exclusive(v___x_986_);
if (v_isSharedCheck_1047_ == 0)
{
v___x_996_ = v___x_986_;
v_isShared_997_ = v_isSharedCheck_1047_;
goto v_resetjp_995_;
}
else
{
lean_inc(v_val_994_);
lean_dec(v___x_986_);
v___x_996_ = lean_box(0);
v_isShared_997_ = v_isSharedCheck_1047_;
goto v_resetjp_995_;
}
v_resetjp_995_:
{
lean_object* v___x_998_; lean_object* v_modules_999_; lean_object* v_moduleNames_1000_; lean_object* v_mod_1001_; uint8_t v___x_1016_; 
v___x_998_ = l_Lean_Environment_header(v_env_973_);
lean_dec_ref(v_env_973_);
v_modules_999_ = lean_ctor_get(v___x_998_, 3);
lean_inc_ref(v_modules_999_);
v_moduleNames_1000_ = lean_ctor_get(v___x_998_, 4);
lean_inc_ref(v_moduleNames_1000_);
lean_dec_ref(v___x_998_);
v_mod_1001_ = lean_array_get(v___x_971_, v_moduleNames_1000_, v_val_994_);
lean_dec_ref(v_moduleNames_1000_);
v___x_1016_ = l_Lean_isPrivateName(v_declHint_968_);
lean_dec(v_declHint_968_);
if (v___x_1016_ == 0)
{
lean_object* v___x_1017_; uint8_t v___x_1018_; 
v___x_1017_ = lean_array_get_size(v_modules_999_);
v___x_1018_ = lean_nat_dec_lt(v_val_994_, v___x_1017_);
if (v___x_1018_ == 0)
{
lean_dec_ref(v_modules_999_);
lean_dec(v_val_994_);
goto v___jp_1002_;
}
else
{
lean_object* v___x_1019_; lean_object* v_toImport_1020_; uint8_t v_isExported_1021_; 
v___x_1019_ = lean_array_fget(v_modules_999_, v_val_994_);
lean_dec(v_val_994_);
lean_dec_ref(v_modules_999_);
v_toImport_1020_ = lean_ctor_get(v___x_1019_, 0);
lean_inc_ref(v_toImport_1020_);
lean_dec(v___x_1019_);
v_isExported_1021_ = lean_ctor_get_uint8(v_toImport_1020_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1020_);
if (v_isExported_1021_ == 0)
{
goto v___jp_1002_;
}
else
{
lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; 
lean_del_object(v___x_996_);
v___x_1022_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__16);
v___x_1023_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1023_, 0, v___x_1022_);
lean_ctor_set(v___x_1023_, 1, v_c_985_);
v___x_1024_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__18);
v___x_1025_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1025_, 0, v___x_1023_);
lean_ctor_set(v___x_1025_, 1, v___x_1024_);
v___x_1026_ = l_Lean_MessageData_ofName(v_mod_1001_);
lean_inc_ref(v___x_1026_);
v___x_1027_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1027_, 0, v___x_1025_);
lean_ctor_set(v___x_1027_, 1, v___x_1026_);
v___x_1028_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__20);
v___x_1029_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1027_);
lean_ctor_set(v___x_1029_, 1, v___x_1028_);
v___x_1030_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1029_);
lean_ctor_set(v___x_1030_, 1, v___x_1026_);
v___x_1031_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__22);
v___x_1032_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1032_, 0, v___x_1030_);
lean_ctor_set(v___x_1032_, 1, v___x_1031_);
v___x_1033_ = l_Lean_MessageData_note(v___x_1032_);
v___x_1034_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1034_, 0, v_msg_967_);
lean_ctor_set(v___x_1034_, 1, v___x_1033_);
v___x_1035_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1035_, 0, v___x_1034_);
return v___x_1035_;
}
}
}
else
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; 
lean_dec_ref(v_modules_999_);
lean_del_object(v___x_996_);
lean_dec(v_val_994_);
v___x_1036_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__6);
v___x_1037_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___x_1036_);
lean_ctor_set(v___x_1037_, 1, v_c_985_);
v___x_1038_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__24);
v___x_1039_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1039_, 0, v___x_1037_);
lean_ctor_set(v___x_1039_, 1, v___x_1038_);
v___x_1040_ = l_Lean_MessageData_ofName(v_mod_1001_);
v___x_1041_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1041_, 0, v___x_1039_);
lean_ctor_set(v___x_1041_, 1, v___x_1040_);
v___x_1042_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__26);
v___x_1043_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1043_, 0, v___x_1041_);
lean_ctor_set(v___x_1043_, 1, v___x_1042_);
v___x_1044_ = l_Lean_MessageData_note(v___x_1043_);
v___x_1045_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1045_, 0, v_msg_967_);
lean_ctor_set(v___x_1045_, 1, v___x_1044_);
v___x_1046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1046_, 0, v___x_1045_);
return v___x_1046_;
}
v___jp_1002_:
{
lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1014_; 
v___x_1003_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__10);
v___x_1004_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1004_, 0, v___x_1003_);
lean_ctor_set(v___x_1004_, 1, v_c_985_);
v___x_1005_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__12);
v___x_1006_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1006_, 0, v___x_1004_);
lean_ctor_set(v___x_1006_, 1, v___x_1005_);
v___x_1007_ = l_Lean_MessageData_ofName(v_mod_1001_);
v___x_1008_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1008_, 0, v___x_1006_);
lean_ctor_set(v___x_1008_, 1, v___x_1007_);
v___x_1009_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__14);
v___x_1010_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1008_);
lean_ctor_set(v___x_1010_, 1, v___x_1009_);
v___x_1011_ = l_Lean_MessageData_note(v___x_1010_);
v___x_1012_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1012_, 0, v_msg_967_);
lean_ctor_set(v___x_1012_, 1, v___x_1011_);
if (v_isShared_997_ == 0)
{
lean_ctor_set_tag(v___x_996_, 0);
lean_ctor_set(v___x_996_, 0, v___x_1012_);
v___x_1014_ = v___x_996_;
goto v_reusejp_1013_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v___x_1012_);
v___x_1014_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1013_;
}
v_reusejp_1013_:
{
return v___x_1014_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1048_; 
lean_dec_ref(v_env_973_);
lean_dec(v_declHint_968_);
v___x_1048_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1048_, 0, v_msg_967_);
return v___x_1048_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___boxed(lean_object* v_msg_1049_, lean_object* v_declHint_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg(v_msg_1049_, v_declHint_1050_, v___y_1051_);
lean_dec(v___y_1051_);
return v_res_1053_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15(lean_object* v_msg_1054_, lean_object* v_declHint_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_){
_start:
{
lean_object* v___x_1061_; lean_object* v_a_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1071_; 
v___x_1061_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg(v_msg_1054_, v_declHint_1055_, v___y_1059_);
v_a_1062_ = lean_ctor_get(v___x_1061_, 0);
v_isSharedCheck_1071_ = !lean_is_exclusive(v___x_1061_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1064_ = v___x_1061_;
v_isShared_1065_ = v_isSharedCheck_1071_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_a_1062_);
lean_dec(v___x_1061_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1071_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1069_; 
v___x_1066_ = l_Lean_unknownIdentifierMessageTag;
v___x_1067_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1067_, 0, v___x_1066_);
lean_ctor_set(v___x_1067_, 1, v_a_1062_);
if (v_isShared_1065_ == 0)
{
lean_ctor_set(v___x_1064_, 0, v___x_1067_);
v___x_1069_ = v___x_1064_;
goto v_reusejp_1068_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v___x_1067_);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15___boxed(lean_object* v_msg_1072_, lean_object* v_declHint_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_){
_start:
{
lean_object* v_res_1079_; 
v_res_1079_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15(v_msg_1072_, v_declHint_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
return v_res_1079_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg(lean_object* v_ref_1080_, lean_object* v_msg_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v_toCold_1087_; lean_object* v_currRecDepth_1088_; lean_object* v_ref_1089_; uint16_t v_optionFlags_1090_; uint8_t v_suppressElabErrors_1091_; uint8_t v_checkDeprecated_1092_; uint8_t v_isRecordingDeps_1093_; lean_object* v_ref_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; 
v_toCold_1087_ = lean_ctor_get(v___y_1084_, 0);
v_currRecDepth_1088_ = lean_ctor_get(v___y_1084_, 1);
v_ref_1089_ = lean_ctor_get(v___y_1084_, 2);
v_optionFlags_1090_ = lean_ctor_get_uint16(v___y_1084_, sizeof(void*)*3);
v_suppressElabErrors_1091_ = lean_ctor_get_uint8(v___y_1084_, sizeof(void*)*3 + 2);
v_checkDeprecated_1092_ = lean_ctor_get_uint8(v___y_1084_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1093_ = lean_ctor_get_uint8(v___y_1084_, sizeof(void*)*3 + 4);
v_ref_1094_ = l_Lean_replaceRef(v_ref_1080_, v_ref_1089_);
lean_inc(v_currRecDepth_1088_);
lean_inc_ref(v_toCold_1087_);
v___x_1095_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1095_, 0, v_toCold_1087_);
lean_ctor_set(v___x_1095_, 1, v_currRecDepth_1088_);
lean_ctor_set(v___x_1095_, 2, v_ref_1094_);
lean_ctor_set_uint16(v___x_1095_, sizeof(void*)*3, v_optionFlags_1090_);
lean_ctor_set_uint8(v___x_1095_, sizeof(void*)*3 + 2, v_suppressElabErrors_1091_);
lean_ctor_set_uint8(v___x_1095_, sizeof(void*)*3 + 3, v_checkDeprecated_1092_);
lean_ctor_set_uint8(v___x_1095_, sizeof(void*)*3 + 4, v_isRecordingDeps_1093_);
v___x_1096_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v_msg_1081_, v___y_1082_, v___y_1083_, v___x_1095_, v___y_1085_);
lean_dec_ref_known(v___x_1095_, 3);
return v___x_1096_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg___boxed(lean_object* v_ref_1097_, lean_object* v_msg_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_){
_start:
{
lean_object* v_res_1104_; 
v_res_1104_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg(v_ref_1097_, v_msg_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_);
lean_dec(v___y_1102_);
lean_dec_ref(v___y_1101_);
lean_dec(v___y_1100_);
lean_dec_ref(v___y_1099_);
lean_dec(v_ref_1097_);
return v_res_1104_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg(lean_object* v_ref_1105_, lean_object* v_msg_1106_, lean_object* v_declHint_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_){
_start:
{
lean_object* v___x_1113_; lean_object* v_a_1114_; lean_object* v___x_1115_; 
v___x_1113_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15(v_msg_1106_, v_declHint_1107_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_);
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
lean_inc(v_a_1114_);
lean_dec_ref(v___x_1113_);
v___x_1115_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg(v_ref_1105_, v_a_1114_, v___y_1108_, v___y_1109_, v___y_1110_, v___y_1111_);
return v___x_1115_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg___boxed(lean_object* v_ref_1116_, lean_object* v_msg_1117_, lean_object* v_declHint_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_){
_start:
{
lean_object* v_res_1124_; 
v_res_1124_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg(v_ref_1116_, v_msg_1117_, v_declHint_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_);
lean_dec(v___y_1122_);
lean_dec_ref(v___y_1121_);
lean_dec(v___y_1120_);
lean_dec_ref(v___y_1119_);
lean_dec(v_ref_1116_);
return v_res_1124_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1126_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__0));
v___x_1127_ = l_Lean_stringToMessageData(v___x_1126_);
return v___x_1127_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_1129_; lean_object* v___x_1130_; 
v___x_1129_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__2));
v___x_1130_ = l_Lean_stringToMessageData(v___x_1129_);
return v___x_1130_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg(lean_object* v_ref_1131_, lean_object* v_constName_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_){
_start:
{
lean_object* v___x_1138_; uint8_t v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; 
v___x_1138_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__1);
v___x_1139_ = 0;
lean_inc(v_constName_1132_);
v___x_1140_ = l_Lean_MessageData_ofConstName(v_constName_1132_, v___x_1139_);
v___x_1141_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1138_);
lean_ctor_set(v___x_1141_, 1, v___x_1140_);
v___x_1142_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3);
v___x_1143_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1143_, 0, v___x_1141_);
lean_ctor_set(v___x_1143_, 1, v___x_1142_);
v___x_1144_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg(v_ref_1131_, v___x_1143_, v_constName_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___boxed(lean_object* v_ref_1145_, lean_object* v_constName_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_){
_start:
{
lean_object* v_res_1152_; 
v_res_1152_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg(v_ref_1145_, v_constName_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_);
lean_dec(v___y_1150_);
lean_dec_ref(v___y_1149_);
lean_dec(v___y_1148_);
lean_dec_ref(v___y_1147_);
lean_dec(v_ref_1145_);
return v_res_1152_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(lean_object* v_constName_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v_ref_1159_; lean_object* v___x_1160_; 
v_ref_1159_ = lean_ctor_get(v___y_1156_, 2);
v___x_1160_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg(v_ref_1159_, v_constName_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_);
return v___x_1160_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(v_constName_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_);
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
lean_dec(v___y_1163_);
lean_dec_ref(v___y_1162_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(lean_object* v_constName_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_){
_start:
{
lean_object* v___x_1174_; lean_object* v_env_1175_; uint8_t v___x_1176_; lean_object* v___x_1177_; 
v___x_1174_ = lean_st_ref_get(v___y_1172_);
v_env_1175_ = lean_ctor_get(v___x_1174_, 0);
lean_inc_ref(v_env_1175_);
lean_dec(v___x_1174_);
v___x_1176_ = 0;
lean_inc(v_constName_1168_);
v___x_1177_ = l_Lean_Environment_find_x3f(v_env_1175_, v_constName_1168_, v___x_1176_);
if (lean_obj_tag(v___x_1177_) == 0)
{
lean_object* v___x_1178_; 
v___x_1178_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(v_constName_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_);
return v___x_1178_;
}
else
{
lean_object* v_val_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1186_; 
lean_dec(v_constName_1168_);
v_val_1179_ = lean_ctor_get(v___x_1177_, 0);
v_isSharedCheck_1186_ = !lean_is_exclusive(v___x_1177_);
if (v_isSharedCheck_1186_ == 0)
{
v___x_1181_ = v___x_1177_;
v_isShared_1182_ = v_isSharedCheck_1186_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_val_1179_);
lean_dec(v___x_1177_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1186_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v___x_1184_; 
if (v_isShared_1182_ == 0)
{
lean_ctor_set_tag(v___x_1181_, 0);
v___x_1184_ = v___x_1181_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1185_; 
v_reuseFailAlloc_1185_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1185_, 0, v_val_1179_);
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
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0___boxed(lean_object* v_constName_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_){
_start:
{
lean_object* v_res_1193_; 
v_res_1193_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_constName_1187_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_);
lean_dec(v___y_1191_);
lean_dec_ref(v___y_1190_);
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(lean_object* v_constName_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_){
_start:
{
lean_object* v___x_1200_; lean_object* v_env_1201_; uint8_t v___x_1202_; lean_object* v___x_1203_; 
v___x_1200_ = lean_st_ref_get(v___y_1198_);
v_env_1201_ = lean_ctor_get(v___x_1200_, 0);
lean_inc_ref(v_env_1201_);
lean_dec(v___x_1200_);
v___x_1202_ = 0;
lean_inc(v_constName_1194_);
v___x_1203_ = l_Lean_Environment_findConstVal_x3f(v_env_1201_, v_constName_1194_, v___x_1202_);
if (lean_obj_tag(v___x_1203_) == 0)
{
lean_object* v___x_1204_; 
v___x_1204_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(v_constName_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_);
return v___x_1204_;
}
else
{
lean_object* v_val_1205_; lean_object* v___x_1207_; uint8_t v_isShared_1208_; uint8_t v_isSharedCheck_1212_; 
lean_dec(v_constName_1194_);
v_val_1205_ = lean_ctor_get(v___x_1203_, 0);
v_isSharedCheck_1212_ = !lean_is_exclusive(v___x_1203_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1207_ = v___x_1203_;
v_isShared_1208_ = v_isSharedCheck_1212_;
goto v_resetjp_1206_;
}
else
{
lean_inc(v_val_1205_);
lean_dec(v___x_1203_);
v___x_1207_ = lean_box(0);
v_isShared_1208_ = v_isSharedCheck_1212_;
goto v_resetjp_1206_;
}
v_resetjp_1206_:
{
lean_object* v___x_1210_; 
if (v_isShared_1208_ == 0)
{
lean_ctor_set_tag(v___x_1207_, 0);
v___x_1210_ = v___x_1207_;
goto v_reusejp_1209_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v_val_1205_);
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
LEAN_EXPORT lean_object* l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3___boxed(lean_object* v_constName_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_){
_start:
{
lean_object* v_res_1219_; 
v_res_1219_ = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(v_constName_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec(v___y_1215_);
lean_dec_ref(v___y_1214_);
return v_res_1219_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2(void){
_start:
{
lean_object* v___x_1222_; lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v___x_1222_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_1223_ = lean_unsigned_to_nat(60u);
v___x_1224_ = lean_unsigned_to_nat(82u);
v___x_1225_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__0));
v___x_1226_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_1227_ = l_mkPanicMessageWithDecl(v___x_1226_, v___x_1225_, v___x_1224_, v___x_1223_, v___x_1222_);
return v___x_1227_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType(lean_object* v_indName_1228_, lean_object* v_a_1229_, lean_object* v_a_1230_, lean_object* v_a_1231_, lean_object* v_a_1232_){
_start:
{
lean_object* v___x_1234_; lean_object* v___x_1235_; 
v___x_1234_ = l_Lean_instInhabitedExpr;
lean_inc(v_indName_1228_);
v___x_1235_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_indName_1228_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_);
if (lean_obj_tag(v___x_1235_) == 0)
{
lean_object* v_a_1236_; lean_object* v___x_1238_; uint8_t v_isShared_1239_; uint8_t v_isSharedCheck_1369_; 
v_a_1236_ = lean_ctor_get(v___x_1235_, 0);
v_isSharedCheck_1369_ = !lean_is_exclusive(v___x_1235_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1238_ = v___x_1235_;
v_isShared_1239_ = v_isSharedCheck_1369_;
goto v_resetjp_1237_;
}
else
{
lean_inc(v_a_1236_);
lean_dec(v___x_1235_);
v___x_1238_ = lean_box(0);
v_isShared_1239_ = v_isSharedCheck_1369_;
goto v_resetjp_1237_;
}
v_resetjp_1237_:
{
if (lean_obj_tag(v_a_1236_) == 5)
{
lean_object* v_val_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; uint8_t v___x_1243_; 
v_val_1240_ = lean_ctor_get(v_a_1236_, 0);
lean_inc_ref(v_val_1240_);
lean_dec_ref_known(v_a_1236_, 1);
v___x_1241_ = l_Lean_InductiveVal_numCtors(v_val_1240_);
v___x_1242_ = lean_unsigned_to_nat(0u);
v___x_1243_ = lean_nat_dec_eq(v___x_1241_, v___x_1242_);
lean_dec(v___x_1241_);
if (v___x_1243_ == 0)
{
lean_object* v___x_1244_; lean_object* v___f_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
lean_del_object(v___x_1238_);
v___x_1244_ = lean_box(v___x_1243_);
v___f_1245_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___boxed), 11, 4);
lean_closure_set(v___f_1245_, 0, v_val_1240_);
lean_closure_set(v___f_1245_, 1, v___x_1242_);
lean_closure_set(v___f_1245_, 2, v___x_1234_);
lean_closure_set(v___f_1245_, 3, v___x_1244_);
lean_inc(v_indName_1228_);
v___x_1246_ = l_Lean_mkCasesOnName(v_indName_1228_);
v___x_1247_ = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(v___x_1246_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_);
if (lean_obj_tag(v___x_1247_) == 0)
{
lean_object* v_a_1248_; lean_object* v_levelParams_1249_; lean_object* v_type_1250_; lean_object* v___x_1251_; 
v_a_1248_ = lean_ctor_get(v___x_1247_, 0);
lean_inc(v_a_1248_);
lean_dec_ref_known(v___x_1247_, 1);
v_levelParams_1249_ = lean_ctor_get(v_a_1248_, 1);
lean_inc(v_levelParams_1249_);
v_type_1250_ = lean_ctor_get(v_a_1248_, 2);
lean_inc_ref(v_type_1250_);
lean_dec(v_a_1248_);
v___x_1251_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_type_1250_, v___f_1245_, v___x_1243_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_);
if (lean_obj_tag(v___x_1251_) == 0)
{
lean_object* v_a_1252_; lean_object* v___x_1253_; lean_object* v___x_1254_; 
v_a_1252_ = lean_ctor_get(v___x_1251_, 0);
lean_inc_n(v_a_1252_, 2);
lean_dec_ref_known(v___x_1251_, 1);
v___x_1253_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName(v_indName_1228_);
v___x_1254_ = lean_infer_type(v_a_1252_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_);
if (lean_obj_tag(v___x_1254_) == 0)
{
lean_object* v_a_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v_a_1258_; lean_object* v___x_1260_; uint8_t v_isShared_1261_; uint8_t v_isSharedCheck_1338_; 
v_a_1255_ = lean_ctor_get(v___x_1254_, 0);
lean_inc(v_a_1255_);
lean_dec_ref_known(v___x_1254_, 1);
v___x_1256_ = lean_box(1);
lean_inc(v___x_1253_);
v___x_1257_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(v___x_1253_, v_levelParams_1249_, v_a_1255_, v_a_1252_, v___x_1256_, v_a_1232_);
v_a_1258_ = lean_ctor_get(v___x_1257_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v___x_1257_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1260_ = v___x_1257_;
v_isShared_1261_ = v_isSharedCheck_1338_;
goto v_resetjp_1259_;
}
else
{
lean_inc(v_a_1258_);
lean_dec(v___x_1257_);
v___x_1260_ = lean_box(0);
v_isShared_1261_ = v_isSharedCheck_1338_;
goto v_resetjp_1259_;
}
v_resetjp_1259_:
{
lean_object* v___x_1263_; 
if (v_isShared_1261_ == 0)
{
lean_ctor_set_tag(v___x_1260_, 1);
v___x_1263_ = v___x_1260_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v_a_1258_);
v___x_1263_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
uint8_t v___x_1264_; lean_object* v___x_1265_; 
v___x_1264_ = 1;
v___x_1265_ = l_Lean_addAndCompile(v___x_1263_, v___x_1264_, v___x_1243_, v_a_1231_, v_a_1232_);
if (lean_obj_tag(v___x_1265_) == 0)
{
lean_object* v___x_1266_; lean_object* v_env_1267_; lean_object* v_nextMacroScope_1268_; lean_object* v_ngen_1269_; lean_object* v_auxDeclNGen_1270_; lean_object* v_traceState_1271_; lean_object* v_recordedDeps_1272_; lean_object* v_messages_1273_; lean_object* v_infoState_1274_; lean_object* v_snapshotTasks_1275_; lean_object* v___x_1277_; uint8_t v_isShared_1278_; uint8_t v_isSharedCheck_1335_; 
lean_dec_ref_known(v___x_1265_, 1);
v___x_1266_ = lean_st_ref_take(v_a_1232_);
v_env_1267_ = lean_ctor_get(v___x_1266_, 0);
v_nextMacroScope_1268_ = lean_ctor_get(v___x_1266_, 1);
v_ngen_1269_ = lean_ctor_get(v___x_1266_, 2);
v_auxDeclNGen_1270_ = lean_ctor_get(v___x_1266_, 3);
v_traceState_1271_ = lean_ctor_get(v___x_1266_, 4);
v_recordedDeps_1272_ = lean_ctor_get(v___x_1266_, 6);
v_messages_1273_ = lean_ctor_get(v___x_1266_, 7);
v_infoState_1274_ = lean_ctor_get(v___x_1266_, 8);
v_snapshotTasks_1275_ = lean_ctor_get(v___x_1266_, 9);
v_isSharedCheck_1335_ = !lean_is_exclusive(v___x_1266_);
if (v_isSharedCheck_1335_ == 0)
{
lean_object* v_unused_1336_; 
v_unused_1336_ = lean_ctor_get(v___x_1266_, 5);
lean_dec(v_unused_1336_);
v___x_1277_ = v___x_1266_;
v_isShared_1278_ = v_isSharedCheck_1335_;
goto v_resetjp_1276_;
}
else
{
lean_inc(v_snapshotTasks_1275_);
lean_inc(v_infoState_1274_);
lean_inc(v_messages_1273_);
lean_inc(v_recordedDeps_1272_);
lean_inc(v_traceState_1271_);
lean_inc(v_auxDeclNGen_1270_);
lean_inc(v_ngen_1269_);
lean_inc(v_nextMacroScope_1268_);
lean_inc(v_env_1267_);
lean_dec(v___x_1266_);
v___x_1277_ = lean_box(0);
v_isShared_1278_ = v_isSharedCheck_1335_;
goto v_resetjp_1276_;
}
v_resetjp_1276_:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1282_; 
lean_inc(v___x_1253_);
v___x_1279_ = l_Lean_Meta_addToCompletionBlackList(v_env_1267_, v___x_1253_);
v___x_1280_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
if (v_isShared_1278_ == 0)
{
lean_ctor_set(v___x_1277_, 5, v___x_1280_);
lean_ctor_set(v___x_1277_, 0, v___x_1279_);
v___x_1282_ = v___x_1277_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v___x_1279_);
lean_ctor_set(v_reuseFailAlloc_1334_, 1, v_nextMacroScope_1268_);
lean_ctor_set(v_reuseFailAlloc_1334_, 2, v_ngen_1269_);
lean_ctor_set(v_reuseFailAlloc_1334_, 3, v_auxDeclNGen_1270_);
lean_ctor_set(v_reuseFailAlloc_1334_, 4, v_traceState_1271_);
lean_ctor_set(v_reuseFailAlloc_1334_, 5, v___x_1280_);
lean_ctor_set(v_reuseFailAlloc_1334_, 6, v_recordedDeps_1272_);
lean_ctor_set(v_reuseFailAlloc_1334_, 7, v_messages_1273_);
lean_ctor_set(v_reuseFailAlloc_1334_, 8, v_infoState_1274_);
lean_ctor_set(v_reuseFailAlloc_1334_, 9, v_snapshotTasks_1275_);
v___x_1282_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v_mctx_1285_; lean_object* v_zetaDeltaFVarIds_1286_; lean_object* v_postponed_1287_; lean_object* v_diag_1288_; lean_object* v___x_1290_; uint8_t v_isShared_1291_; uint8_t v_isSharedCheck_1332_; 
v___x_1283_ = lean_st_ref_put(v_a_1232_, v___x_1282_);
v___x_1284_ = lean_st_ref_take(v_a_1230_);
v_mctx_1285_ = lean_ctor_get(v___x_1284_, 0);
v_zetaDeltaFVarIds_1286_ = lean_ctor_get(v___x_1284_, 2);
v_postponed_1287_ = lean_ctor_get(v___x_1284_, 3);
v_diag_1288_ = lean_ctor_get(v___x_1284_, 4);
v_isSharedCheck_1332_ = !lean_is_exclusive(v___x_1284_);
if (v_isSharedCheck_1332_ == 0)
{
lean_object* v_unused_1333_; 
v_unused_1333_ = lean_ctor_get(v___x_1284_, 1);
lean_dec(v_unused_1333_);
v___x_1290_ = v___x_1284_;
v_isShared_1291_ = v_isSharedCheck_1332_;
goto v_resetjp_1289_;
}
else
{
lean_inc(v_diag_1288_);
lean_inc(v_postponed_1287_);
lean_inc(v_zetaDeltaFVarIds_1286_);
lean_inc(v_mctx_1285_);
lean_dec(v___x_1284_);
v___x_1290_ = lean_box(0);
v_isShared_1291_ = v_isSharedCheck_1332_;
goto v_resetjp_1289_;
}
v_resetjp_1289_:
{
lean_object* v___x_1292_; lean_object* v___x_1294_; 
v___x_1292_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_1291_ == 0)
{
lean_ctor_set(v___x_1290_, 1, v___x_1292_);
v___x_1294_ = v___x_1290_;
goto v_reusejp_1293_;
}
else
{
lean_object* v_reuseFailAlloc_1331_; 
v_reuseFailAlloc_1331_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1331_, 0, v_mctx_1285_);
lean_ctor_set(v_reuseFailAlloc_1331_, 1, v___x_1292_);
lean_ctor_set(v_reuseFailAlloc_1331_, 2, v_zetaDeltaFVarIds_1286_);
lean_ctor_set(v_reuseFailAlloc_1331_, 3, v_postponed_1287_);
lean_ctor_set(v_reuseFailAlloc_1331_, 4, v_diag_1288_);
v___x_1294_ = v_reuseFailAlloc_1331_;
goto v_reusejp_1293_;
}
v_reusejp_1293_:
{
lean_object* v___x_1295_; lean_object* v___x_1296_; lean_object* v_env_1297_; lean_object* v_nextMacroScope_1298_; lean_object* v_ngen_1299_; lean_object* v_auxDeclNGen_1300_; lean_object* v_traceState_1301_; lean_object* v_recordedDeps_1302_; lean_object* v_messages_1303_; lean_object* v_infoState_1304_; lean_object* v_snapshotTasks_1305_; lean_object* v___x_1307_; uint8_t v_isShared_1308_; uint8_t v_isSharedCheck_1329_; 
v___x_1295_ = lean_st_ref_put(v_a_1230_, v___x_1294_);
v___x_1296_ = lean_st_ref_take(v_a_1232_);
v_env_1297_ = lean_ctor_get(v___x_1296_, 0);
v_nextMacroScope_1298_ = lean_ctor_get(v___x_1296_, 1);
v_ngen_1299_ = lean_ctor_get(v___x_1296_, 2);
v_auxDeclNGen_1300_ = lean_ctor_get(v___x_1296_, 3);
v_traceState_1301_ = lean_ctor_get(v___x_1296_, 4);
v_recordedDeps_1302_ = lean_ctor_get(v___x_1296_, 6);
v_messages_1303_ = lean_ctor_get(v___x_1296_, 7);
v_infoState_1304_ = lean_ctor_get(v___x_1296_, 8);
v_snapshotTasks_1305_ = lean_ctor_get(v___x_1296_, 9);
v_isSharedCheck_1329_ = !lean_is_exclusive(v___x_1296_);
if (v_isSharedCheck_1329_ == 0)
{
lean_object* v_unused_1330_; 
v_unused_1330_ = lean_ctor_get(v___x_1296_, 5);
lean_dec(v_unused_1330_);
v___x_1307_ = v___x_1296_;
v_isShared_1308_ = v_isSharedCheck_1329_;
goto v_resetjp_1306_;
}
else
{
lean_inc(v_snapshotTasks_1305_);
lean_inc(v_infoState_1304_);
lean_inc(v_messages_1303_);
lean_inc(v_recordedDeps_1302_);
lean_inc(v_traceState_1301_);
lean_inc(v_auxDeclNGen_1300_);
lean_inc(v_ngen_1299_);
lean_inc(v_nextMacroScope_1298_);
lean_inc(v_env_1297_);
lean_dec(v___x_1296_);
v___x_1307_ = lean_box(0);
v_isShared_1308_ = v_isSharedCheck_1329_;
goto v_resetjp_1306_;
}
v_resetjp_1306_:
{
lean_object* v___x_1309_; lean_object* v___x_1311_; 
lean_inc(v___x_1253_);
v___x_1309_ = l_Lean_addProtected(v_env_1297_, v___x_1253_);
if (v_isShared_1308_ == 0)
{
lean_ctor_set(v___x_1307_, 5, v___x_1280_);
lean_ctor_set(v___x_1307_, 0, v___x_1309_);
v___x_1311_ = v___x_1307_;
goto v_reusejp_1310_;
}
else
{
lean_object* v_reuseFailAlloc_1328_; 
v_reuseFailAlloc_1328_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1328_, 0, v___x_1309_);
lean_ctor_set(v_reuseFailAlloc_1328_, 1, v_nextMacroScope_1298_);
lean_ctor_set(v_reuseFailAlloc_1328_, 2, v_ngen_1299_);
lean_ctor_set(v_reuseFailAlloc_1328_, 3, v_auxDeclNGen_1300_);
lean_ctor_set(v_reuseFailAlloc_1328_, 4, v_traceState_1301_);
lean_ctor_set(v_reuseFailAlloc_1328_, 5, v___x_1280_);
lean_ctor_set(v_reuseFailAlloc_1328_, 6, v_recordedDeps_1302_);
lean_ctor_set(v_reuseFailAlloc_1328_, 7, v_messages_1303_);
lean_ctor_set(v_reuseFailAlloc_1328_, 8, v_infoState_1304_);
lean_ctor_set(v_reuseFailAlloc_1328_, 9, v_snapshotTasks_1305_);
v___x_1311_ = v_reuseFailAlloc_1328_;
goto v_reusejp_1310_;
}
v_reusejp_1310_:
{
lean_object* v___x_1312_; lean_object* v___x_1313_; lean_object* v_mctx_1314_; lean_object* v_zetaDeltaFVarIds_1315_; lean_object* v_postponed_1316_; lean_object* v_diag_1317_; lean_object* v___x_1319_; uint8_t v_isShared_1320_; uint8_t v_isSharedCheck_1326_; 
v___x_1312_ = lean_st_ref_put(v_a_1232_, v___x_1311_);
v___x_1313_ = lean_st_ref_take(v_a_1230_);
v_mctx_1314_ = lean_ctor_get(v___x_1313_, 0);
v_zetaDeltaFVarIds_1315_ = lean_ctor_get(v___x_1313_, 2);
v_postponed_1316_ = lean_ctor_get(v___x_1313_, 3);
v_diag_1317_ = lean_ctor_get(v___x_1313_, 4);
v_isSharedCheck_1326_ = !lean_is_exclusive(v___x_1313_);
if (v_isSharedCheck_1326_ == 0)
{
lean_object* v_unused_1327_; 
v_unused_1327_ = lean_ctor_get(v___x_1313_, 1);
lean_dec(v_unused_1327_);
v___x_1319_ = v___x_1313_;
v_isShared_1320_ = v_isSharedCheck_1326_;
goto v_resetjp_1318_;
}
else
{
lean_inc(v_diag_1317_);
lean_inc(v_postponed_1316_);
lean_inc(v_zetaDeltaFVarIds_1315_);
lean_inc(v_mctx_1314_);
lean_dec(v___x_1313_);
v___x_1319_ = lean_box(0);
v_isShared_1320_ = v_isSharedCheck_1326_;
goto v_resetjp_1318_;
}
v_resetjp_1318_:
{
lean_object* v___x_1322_; 
if (v_isShared_1320_ == 0)
{
lean_ctor_set(v___x_1319_, 1, v___x_1292_);
v___x_1322_ = v___x_1319_;
goto v_reusejp_1321_;
}
else
{
lean_object* v_reuseFailAlloc_1325_; 
v_reuseFailAlloc_1325_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1325_, 0, v_mctx_1314_);
lean_ctor_set(v_reuseFailAlloc_1325_, 1, v___x_1292_);
lean_ctor_set(v_reuseFailAlloc_1325_, 2, v_zetaDeltaFVarIds_1315_);
lean_ctor_set(v_reuseFailAlloc_1325_, 3, v_postponed_1316_);
lean_ctor_set(v_reuseFailAlloc_1325_, 4, v_diag_1317_);
v___x_1322_ = v_reuseFailAlloc_1325_;
goto v_reusejp_1321_;
}
v_reusejp_1321_:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; 
v___x_1323_ = lean_st_ref_put(v_a_1230_, v___x_1322_);
v___x_1324_ = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(v___x_1253_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_);
return v___x_1324_;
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
lean_dec(v___x_1253_);
return v___x_1265_;
}
}
}
}
else
{
lean_object* v_a_1339_; lean_object* v___x_1341_; uint8_t v_isShared_1342_; uint8_t v_isSharedCheck_1346_; 
lean_dec(v___x_1253_);
lean_dec(v_a_1252_);
lean_dec(v_levelParams_1249_);
v_a_1339_ = lean_ctor_get(v___x_1254_, 0);
v_isSharedCheck_1346_ = !lean_is_exclusive(v___x_1254_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1341_ = v___x_1254_;
v_isShared_1342_ = v_isSharedCheck_1346_;
goto v_resetjp_1340_;
}
else
{
lean_inc(v_a_1339_);
lean_dec(v___x_1254_);
v___x_1341_ = lean_box(0);
v_isShared_1342_ = v_isSharedCheck_1346_;
goto v_resetjp_1340_;
}
v_resetjp_1340_:
{
lean_object* v___x_1344_; 
if (v_isShared_1342_ == 0)
{
v___x_1344_ = v___x_1341_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v_a_1339_);
v___x_1344_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1343_;
}
v_reusejp_1343_:
{
return v___x_1344_;
}
}
}
}
else
{
lean_object* v_a_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1354_; 
lean_dec(v_levelParams_1249_);
lean_dec(v_indName_1228_);
v_a_1347_ = lean_ctor_get(v___x_1251_, 0);
v_isSharedCheck_1354_ = !lean_is_exclusive(v___x_1251_);
if (v_isSharedCheck_1354_ == 0)
{
v___x_1349_ = v___x_1251_;
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_a_1347_);
lean_dec(v___x_1251_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1354_;
goto v_resetjp_1348_;
}
v_resetjp_1348_:
{
lean_object* v___x_1352_; 
if (v_isShared_1350_ == 0)
{
v___x_1352_ = v___x_1349_;
goto v_reusejp_1351_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v_a_1347_);
v___x_1352_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
return v___x_1352_;
}
}
}
}
else
{
lean_object* v_a_1355_; lean_object* v___x_1357_; uint8_t v_isShared_1358_; uint8_t v_isSharedCheck_1362_; 
lean_dec_ref(v___f_1245_);
lean_dec(v_indName_1228_);
v_a_1355_ = lean_ctor_get(v___x_1247_, 0);
v_isSharedCheck_1362_ = !lean_is_exclusive(v___x_1247_);
if (v_isSharedCheck_1362_ == 0)
{
v___x_1357_ = v___x_1247_;
v_isShared_1358_ = v_isSharedCheck_1362_;
goto v_resetjp_1356_;
}
else
{
lean_inc(v_a_1355_);
lean_dec(v___x_1247_);
v___x_1357_ = lean_box(0);
v_isShared_1358_ = v_isSharedCheck_1362_;
goto v_resetjp_1356_;
}
v_resetjp_1356_:
{
lean_object* v___x_1360_; 
if (v_isShared_1358_ == 0)
{
v___x_1360_ = v___x_1357_;
goto v_reusejp_1359_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v_a_1355_);
v___x_1360_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1359_;
}
v_reusejp_1359_:
{
return v___x_1360_;
}
}
}
}
else
{
lean_object* v___x_1363_; lean_object* v___x_1365_; 
lean_dec_ref(v_val_1240_);
lean_dec(v_indName_1228_);
v___x_1363_ = lean_box(0);
if (v_isShared_1239_ == 0)
{
lean_ctor_set(v___x_1238_, 0, v___x_1363_);
v___x_1365_ = v___x_1238_;
goto v_reusejp_1364_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v___x_1363_);
v___x_1365_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1364_;
}
v_reusejp_1364_:
{
return v___x_1365_;
}
}
}
else
{
lean_object* v___x_1367_; lean_object* v___x_1368_; 
lean_del_object(v___x_1238_);
lean_dec(v_a_1236_);
lean_dec(v_indName_1228_);
v___x_1367_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__2);
v___x_1368_ = l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v___x_1367_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_);
return v___x_1368_;
}
}
}
else
{
lean_object* v_a_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1377_; 
lean_dec(v_indName_1228_);
v_a_1370_ = lean_ctor_get(v___x_1235_, 0);
v_isSharedCheck_1377_ = !lean_is_exclusive(v___x_1235_);
if (v_isSharedCheck_1377_ == 0)
{
v___x_1372_ = v___x_1235_;
v_isShared_1373_ = v_isSharedCheck_1377_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_a_1370_);
lean_dec(v___x_1235_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1377_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v___x_1375_; 
if (v_isShared_1373_ == 0)
{
v___x_1375_ = v___x_1372_;
goto v_reusejp_1374_;
}
else
{
lean_object* v_reuseFailAlloc_1376_; 
v_reuseFailAlloc_1376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1376_, 0, v_a_1370_);
v___x_1375_ = v_reuseFailAlloc_1376_;
goto v_reusejp_1374_;
}
v_reusejp_1374_:
{
return v___x_1375_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___boxed(lean_object* v_indName_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_){
_start:
{
lean_object* v_res_1384_; 
v_res_1384_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType(v_indName_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_);
lean_dec(v_a_1382_);
lean_dec_ref(v_a_1381_);
lean_dec(v_a_1380_);
lean_dec_ref(v_a_1379_);
return v_res_1384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3(lean_object* v_00_u03b1_1385_, lean_object* v_name_1386_, uint8_t v_bi_1387_, lean_object* v_type_1388_, lean_object* v_k_1389_, uint8_t v_kind_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_){
_start:
{
lean_object* v___x_1396_; 
v___x_1396_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___redArg(v_name_1386_, v_bi_1387_, v_type_1388_, v_k_1389_, v_kind_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_);
return v___x_1396_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1397_, lean_object* v_name_1398_, lean_object* v_bi_1399_, lean_object* v_type_1400_, lean_object* v_k_1401_, lean_object* v_kind_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
uint8_t v_bi_boxed_1408_; uint8_t v_kind_boxed_1409_; lean_object* v_res_1410_; 
v_bi_boxed_1408_ = lean_unbox(v_bi_1399_);
v_kind_boxed_1409_ = lean_unbox(v_kind_1402_);
v_res_1410_ = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2_spec__3(v_00_u03b1_1397_, v_name_1398_, v_bi_boxed_1408_, v_type_1400_, v_k_1401_, v_kind_boxed_1409_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_);
lean_dec(v___y_1406_);
lean_dec_ref(v___y_1405_);
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
return v_res_1410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2(lean_object* v_00_u03b1_1411_, lean_object* v_name_1412_, lean_object* v_type_1413_, lean_object* v_k_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_){
_start:
{
lean_object* v___x_1420_; 
v___x_1420_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v_name_1412_, v_type_1413_, v_k_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_);
return v___x_1420_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___boxed(lean_object* v_00_u03b1_1421_, lean_object* v_name_1422_, lean_object* v_type_1423_, lean_object* v_k_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_){
_start:
{
lean_object* v_res_1430_; 
v_res_1430_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2(v_00_u03b1_1421_, v_name_1422_, v_type_1423_, v_k_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_);
lean_dec(v___y_1428_);
lean_dec_ref(v___y_1427_);
lean_dec(v___y_1426_);
lean_dec_ref(v___y_1425_);
return v_res_1430_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6_spec__8(lean_object* v_00_u03b2_1431_){
_start:
{
lean_object* v___x_1432_; 
v___x_1432_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2);
return v___x_1432_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6___redArg(){
_start:
{
lean_object* v___x_1434_; 
v___x_1434_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6___redArg___boxed(lean_object* v___dummy_1435_){
_start:
{
lean_object* v_res_1436_; 
v_res_1436_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6___redArg();
return v_res_1436_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__6(lean_object* v_00_u03b2_1437_){
_start:
{
lean_object* v___x_1438_; 
v___x_1438_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2);
return v___x_1438_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0(lean_object* v_00_u03b1_1439_, lean_object* v_constName_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_){
_start:
{
lean_object* v___x_1446_; 
v___x_1446_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___redArg(v_constName_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_);
return v___x_1446_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1447_, lean_object* v_constName_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_){
_start:
{
lean_object* v_res_1454_; 
v_res_1454_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0(v_00_u03b1_1447_, v_constName_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_);
lean_dec(v___y_1452_);
lean_dec_ref(v___y_1451_);
lean_dec(v___y_1450_);
lean_dec_ref(v___y_1449_);
return v_res_1454_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11(lean_object* v_declName_1455_, uint8_t v_s_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_){
_start:
{
lean_object* v___x_1462_; 
v___x_1462_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg(v_declName_1455_, v_s_1456_, v___y_1458_, v___y_1460_);
return v___x_1462_;
}
}
LEAN_EXPORT lean_object* l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___boxed(lean_object* v_declName_1463_, lean_object* v_s_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_){
_start:
{
uint8_t v_s_boxed_1470_; lean_object* v_res_1471_; 
v_s_boxed_1470_ = lean_unbox(v_s_1464_);
v_res_1471_ = l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11(v_declName_1463_, v_s_boxed_1470_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
lean_dec(v___y_1468_);
lean_dec_ref(v___y_1467_);
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
return v_res_1471_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5(lean_object* v_00_u03b1_1472_, lean_object* v_ref_1473_, lean_object* v_constName_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_){
_start:
{
lean_object* v___x_1480_; 
v___x_1480_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg(v_ref_1473_, v_constName_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___boxed(lean_object* v_00_u03b1_1481_, lean_object* v_ref_1482_, lean_object* v_constName_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_){
_start:
{
lean_object* v_res_1489_; 
v_res_1489_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5(v_00_u03b1_1481_, v_ref_1482_, v_constName_1483_, v___y_1484_, v___y_1485_, v___y_1486_, v___y_1487_);
lean_dec(v___y_1487_);
lean_dec_ref(v___y_1486_);
lean_dec(v___y_1485_);
lean_dec_ref(v___y_1484_);
lean_dec(v_ref_1482_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13(lean_object* v_00_u03b1_1490_, lean_object* v_ref_1491_, lean_object* v_msg_1492_, lean_object* v_declHint_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
lean_object* v___x_1499_; 
v___x_1499_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___redArg(v_ref_1491_, v_msg_1492_, v_declHint_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_);
return v___x_1499_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13___boxed(lean_object* v_00_u03b1_1500_, lean_object* v_ref_1501_, lean_object* v_msg_1502_, lean_object* v_declHint_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_){
_start:
{
lean_object* v_res_1509_; 
v_res_1509_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13(v_00_u03b1_1500_, v_ref_1501_, v_msg_1502_, v_declHint_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_);
lean_dec(v___y_1507_);
lean_dec_ref(v___y_1506_);
lean_dec(v___y_1505_);
lean_dec_ref(v___y_1504_);
lean_dec(v_ref_1501_);
return v_res_1509_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16(lean_object* v_msg_1510_, lean_object* v_declHint_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
lean_object* v___x_1517_; 
v___x_1517_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg(v_msg_1510_, v_declHint_1511_, v___y_1515_);
return v___x_1517_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___boxed(lean_object* v_msg_1518_, lean_object* v_declHint_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_){
_start:
{
lean_object* v_res_1525_; 
v_res_1525_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16(v_msg_1518_, v_declHint_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
lean_dec(v___y_1523_);
lean_dec_ref(v___y_1522_);
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
return v_res_1525_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16(lean_object* v_00_u03b1_1526_, lean_object* v_ref_1527_, lean_object* v_msg_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_){
_start:
{
lean_object* v___x_1534_; 
v___x_1534_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___redArg(v_ref_1527_, v_msg_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_);
return v___x_1534_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16___boxed(lean_object* v_00_u03b1_1535_, lean_object* v_ref_1536_, lean_object* v_msg_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_){
_start:
{
lean_object* v_res_1543_; 
v_res_1543_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__16(v_00_u03b1_1535_, v_ref_1536_, v_msg_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_);
lean_dec(v___y_1541_);
lean_dec_ref(v___y_1540_);
lean_dec(v___y_1539_);
lean_dec_ref(v___y_1538_);
lean_dec(v_ref_1536_);
return v_res_1543_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0(lean_object* v___x_1544_, lean_object* v_k_1545_, lean_object* v_zs_1546_, uint8_t v___x_1547_, uint8_t v___x_1548_, uint8_t v___x_1549_, lean_object* v_h_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_){
_start:
{
lean_object* v___x_1556_; 
lean_inc_ref(v_h_1550_);
v___x_1556_ = l_Lean_Meta_mkEqNDRec(v___x_1544_, v_k_1545_, v_h_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_);
if (lean_obj_tag(v___x_1556_) == 0)
{
lean_object* v_a_1557_; lean_object* v___x_1558_; 
v_a_1557_ = lean_ctor_get(v___x_1556_, 0);
lean_inc(v_a_1557_);
lean_dec_ref_known(v___x_1556_, 1);
v___x_1558_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkPULiftDown(v_a_1557_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_);
if (lean_obj_tag(v___x_1558_) == 0)
{
lean_object* v_a_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; 
v_a_1559_ = lean_ctor_get(v___x_1558_, 0);
lean_inc(v_a_1559_);
lean_dec_ref_known(v___x_1558_, 1);
v___x_1560_ = l_Lean_mkAppN(v_a_1559_, v_zs_1546_);
v___x_1561_ = lean_array_push(v_zs_1546_, v_h_1550_);
v___x_1562_ = l_Lean_Meta_mkLambdaFVars(v___x_1561_, v___x_1560_, v___x_1547_, v___x_1548_, v___x_1547_, v___x_1548_, v___x_1549_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_);
lean_dec_ref(v___x_1561_);
return v___x_1562_;
}
else
{
lean_dec_ref(v_h_1550_);
lean_dec_ref(v_zs_1546_);
return v___x_1558_;
}
}
else
{
lean_dec_ref(v_h_1550_);
lean_dec_ref(v_zs_1546_);
return v___x_1556_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0___boxed(lean_object* v___x_1563_, lean_object* v_k_1564_, lean_object* v_zs_1565_, lean_object* v___x_1566_, lean_object* v___x_1567_, lean_object* v___x_1568_, lean_object* v_h_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_){
_start:
{
uint8_t v___x_6825__boxed_1575_; uint8_t v___x_6826__boxed_1576_; uint8_t v___x_6827__boxed_1577_; lean_object* v_res_1578_; 
v___x_6825__boxed_1575_ = lean_unbox(v___x_1566_);
v___x_6826__boxed_1576_ = lean_unbox(v___x_1567_);
v___x_6827__boxed_1577_ = lean_unbox(v___x_1568_);
v_res_1578_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0(v___x_1563_, v_k_1564_, v_zs_1565_, v___x_6825__boxed_1575_, v___x_6826__boxed_1576_, v___x_6827__boxed_1577_, v_h_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_);
lean_dec(v___y_1573_);
lean_dec_ref(v___y_1572_);
lean_dec(v___y_1571_);
lean_dec_ref(v___y_1570_);
return v_res_1578_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1(lean_object* v___x_1582_, lean_object* v_k_1583_, uint8_t v___x_1584_, uint8_t v___x_1585_, uint8_t v___x_1586_, lean_object* v___x_1587_, lean_object* v___x_1588_, lean_object* v___x_1589_, lean_object* v___x_1590_, lean_object* v_ctorIdx_1591_, lean_object* v___x_1592_, lean_object* v_zs_1593_, lean_object* v___ctorRet_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_){
_start:
{
lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___f_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; 
v___x_1600_ = lean_box(v___x_1584_);
v___x_1601_ = lean_box(v___x_1585_);
v___x_1602_ = lean_box(v___x_1586_);
v___f_1603_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__0___boxed), 12, 6);
lean_closure_set(v___f_1603_, 0, v___x_1582_);
lean_closure_set(v___f_1603_, 1, v_k_1583_);
lean_closure_set(v___f_1603_, 2, v_zs_1593_);
lean_closure_set(v___f_1603_, 3, v___x_1600_);
lean_closure_set(v___f_1603_, 4, v___x_1601_);
lean_closure_set(v___f_1603_, 5, v___x_1602_);
v___x_1604_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__1));
v___x_1605_ = l_Lean_Level_ofNat(v___x_1587_);
v___x_1606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1605_);
lean_ctor_set(v___x_1606_, 1, v___x_1588_);
v___x_1607_ = l_Lean_mkConst(v___x_1604_, v___x_1606_);
v___x_1608_ = l_Lean_mkRawNatLit(v___x_1589_);
v___x_1609_ = l_Lean_mkApp3(v___x_1607_, v___x_1590_, v_ctorIdx_1591_, v___x_1608_);
v___x_1610_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_1592_, v___x_1609_, v___f_1603_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_);
return v___x_1610_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_1611_ = _args[0];
lean_object* v_k_1612_ = _args[1];
lean_object* v___x_1613_ = _args[2];
lean_object* v___x_1614_ = _args[3];
lean_object* v___x_1615_ = _args[4];
lean_object* v___x_1616_ = _args[5];
lean_object* v___x_1617_ = _args[6];
lean_object* v___x_1618_ = _args[7];
lean_object* v___x_1619_ = _args[8];
lean_object* v_ctorIdx_1620_ = _args[9];
lean_object* v___x_1621_ = _args[10];
lean_object* v_zs_1622_ = _args[11];
lean_object* v___ctorRet_1623_ = _args[12];
lean_object* v___y_1624_ = _args[13];
lean_object* v___y_1625_ = _args[14];
lean_object* v___y_1626_ = _args[15];
lean_object* v___y_1627_ = _args[16];
lean_object* v___y_1628_ = _args[17];
_start:
{
uint8_t v___x_6874__boxed_1629_; uint8_t v___x_6875__boxed_1630_; uint8_t v___x_6876__boxed_1631_; lean_object* v_res_1632_; 
v___x_6874__boxed_1629_ = lean_unbox(v___x_1613_);
v___x_6875__boxed_1630_ = lean_unbox(v___x_1614_);
v___x_6876__boxed_1631_ = lean_unbox(v___x_1615_);
v_res_1632_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1(v___x_1611_, v_k_1612_, v___x_6874__boxed_1629_, v___x_6875__boxed_1630_, v___x_6876__boxed_1631_, v___x_1616_, v___x_1617_, v___x_1618_, v___x_1619_, v_ctorIdx_1620_, v___x_1621_, v_zs_1622_, v___ctorRet_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_);
lean_dec(v___y_1627_);
lean_dec_ref(v___y_1626_);
lean_dec(v___y_1625_);
lean_dec_ref(v___y_1624_);
lean_dec_ref(v___ctorRet_1623_);
lean_dec(v___x_1616_);
return v_res_1632_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg(lean_object* v___x_1636_, lean_object* v_k_1637_, lean_object* v_ctorIdx_1638_, lean_object* v_tail_1639_, lean_object* v___x_1640_, size_t v_sz_1641_, size_t v_i_1642_, lean_object* v_bs_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_){
_start:
{
uint8_t v___x_1649_; 
v___x_1649_ = lean_usize_dec_lt(v_i_1642_, v_sz_1641_);
if (v___x_1649_ == 0)
{
lean_object* v___x_1650_; 
lean_dec(v_tail_1639_);
lean_dec_ref(v_ctorIdx_1638_);
lean_dec_ref(v_k_1637_);
lean_dec_ref(v___x_1636_);
v___x_1650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1650_, 0, v_bs_1643_);
return v___x_1650_;
}
else
{
uint8_t v___x_1651_; uint8_t v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v_v_1657_; lean_object* v___x_1658_; lean_object* v_bs_x27_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___f_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; 
v___x_1651_ = 0;
v___x_1652_ = 1;
v___x_1653_ = lean_unsigned_to_nat(1u);
v___x_1654_ = lean_box(0);
v___x_1655_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__4);
v___x_1656_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1));
v_v_1657_ = lean_array_uget(v_bs_1643_, v_i_1642_);
v___x_1658_ = lean_unsigned_to_nat(0u);
v_bs_x27_1659_ = lean_array_uset(v_bs_1643_, v_i_1642_, v___x_1658_);
v___x_1660_ = lean_usize_to_nat(v_i_1642_);
v___x_1661_ = lean_box(v___x_1651_);
v___x_1662_ = lean_box(v___x_1649_);
v___x_1663_ = lean_box(v___x_1652_);
lean_inc_ref(v_ctorIdx_1638_);
lean_inc_ref(v_k_1637_);
lean_inc_ref(v___x_1636_);
v___f_1664_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___boxed), 18, 11);
lean_closure_set(v___f_1664_, 0, v___x_1636_);
lean_closure_set(v___f_1664_, 1, v_k_1637_);
lean_closure_set(v___f_1664_, 2, v___x_1661_);
lean_closure_set(v___f_1664_, 3, v___x_1662_);
lean_closure_set(v___f_1664_, 4, v___x_1663_);
lean_closure_set(v___f_1664_, 5, v___x_1653_);
lean_closure_set(v___f_1664_, 6, v___x_1654_);
lean_closure_set(v___f_1664_, 7, v___x_1660_);
lean_closure_set(v___f_1664_, 8, v___x_1655_);
lean_closure_set(v___f_1664_, 9, v_ctorIdx_1638_);
lean_closure_set(v___f_1664_, 10, v___x_1656_);
lean_inc(v_tail_1639_);
v___x_1665_ = l_Lean_mkConst(v_v_1657_, v_tail_1639_);
v___x_1666_ = l_Lean_mkAppN(v___x_1665_, v___x_1640_);
v___x_1667_ = lean_infer_type(v___x_1666_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_);
if (lean_obj_tag(v___x_1667_) == 0)
{
lean_object* v_a_1668_; lean_object* v___x_1669_; 
v_a_1668_ = lean_ctor_get(v___x_1667_, 0);
lean_inc(v_a_1668_);
lean_dec_ref_known(v___x_1667_, 1);
v___x_1669_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_a_1668_, v___f_1664_, v___x_1651_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_);
if (lean_obj_tag(v___x_1669_) == 0)
{
lean_object* v_a_1670_; size_t v___x_1671_; size_t v___x_1672_; lean_object* v___x_1673_; 
v_a_1670_ = lean_ctor_get(v___x_1669_, 0);
lean_inc(v_a_1670_);
lean_dec_ref_known(v___x_1669_, 1);
v___x_1671_ = ((size_t)1ULL);
v___x_1672_ = lean_usize_add(v_i_1642_, v___x_1671_);
v___x_1673_ = lean_array_uset(v_bs_x27_1659_, v_i_1642_, v_a_1670_);
v_i_1642_ = v___x_1672_;
v_bs_1643_ = v___x_1673_;
goto _start;
}
else
{
lean_object* v_a_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1682_; 
lean_dec_ref(v_bs_x27_1659_);
lean_dec(v_tail_1639_);
lean_dec_ref(v_ctorIdx_1638_);
lean_dec_ref(v_k_1637_);
lean_dec_ref(v___x_1636_);
v_a_1675_ = lean_ctor_get(v___x_1669_, 0);
v_isSharedCheck_1682_ = !lean_is_exclusive(v___x_1669_);
if (v_isSharedCheck_1682_ == 0)
{
v___x_1677_ = v___x_1669_;
v_isShared_1678_ = v_isSharedCheck_1682_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_a_1675_);
lean_dec(v___x_1669_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1682_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v___x_1680_; 
if (v_isShared_1678_ == 0)
{
v___x_1680_ = v___x_1677_;
goto v_reusejp_1679_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v_a_1675_);
v___x_1680_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1679_;
}
v_reusejp_1679_:
{
return v___x_1680_;
}
}
}
}
else
{
lean_object* v_a_1683_; lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1690_; 
lean_dec_ref(v___f_1664_);
lean_dec_ref(v_bs_x27_1659_);
lean_dec(v_tail_1639_);
lean_dec_ref(v_ctorIdx_1638_);
lean_dec_ref(v_k_1637_);
lean_dec_ref(v___x_1636_);
v_a_1683_ = lean_ctor_get(v___x_1667_, 0);
v_isSharedCheck_1690_ = !lean_is_exclusive(v___x_1667_);
if (v_isSharedCheck_1690_ == 0)
{
v___x_1685_ = v___x_1667_;
v_isShared_1686_ = v_isSharedCheck_1690_;
goto v_resetjp_1684_;
}
else
{
lean_inc(v_a_1683_);
lean_dec(v___x_1667_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1690_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
lean_object* v___x_1688_; 
if (v_isShared_1686_ == 0)
{
v___x_1688_ = v___x_1685_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v_a_1683_);
v___x_1688_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
return v___x_1688_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___boxed(lean_object* v___x_1691_, lean_object* v_k_1692_, lean_object* v_ctorIdx_1693_, lean_object* v_tail_1694_, lean_object* v___x_1695_, lean_object* v_sz_1696_, lean_object* v_i_1697_, lean_object* v_bs_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_){
_start:
{
size_t v_sz_boxed_1704_; size_t v_i_boxed_1705_; lean_object* v_res_1706_; 
v_sz_boxed_1704_ = lean_unbox_usize(v_sz_1696_);
lean_dec(v_sz_1696_);
v_i_boxed_1705_ = lean_unbox_usize(v_i_1697_);
lean_dec(v_i_1697_);
v_res_1706_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg(v___x_1691_, v_k_1692_, v_ctorIdx_1693_, v_tail_1694_, v___x_1695_, v_sz_boxed_1704_, v_i_boxed_1705_, v_bs_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_);
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
lean_dec(v___y_1700_);
lean_dec_ref(v___y_1699_);
lean_dec_ref(v___x_1695_);
return v_res_1706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0(lean_object* v___x_1707_, lean_object* v___x_1708_, lean_object* v_a_1709_, lean_object* v_name_1710_, lean_object* v___x_1711_, lean_object* v___x_1712_, lean_object* v_ctors_1713_, lean_object* v___x_1714_, lean_object* v_ctorIdx_1715_, lean_object* v_tail_1716_, lean_object* v_h_1717_, lean_object* v_k_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_){
_start:
{
lean_object* v___x_1724_; lean_object* v___x_1725_; 
lean_inc_ref(v___x_1707_);
v___x_1724_ = l_Lean_mkAppN(v___x_1707_, v___x_1708_);
v___x_1725_ = l_Lean_mkArrow(v_a_1709_, v___x_1724_, v___y_1721_, v___y_1722_);
if (lean_obj_tag(v___x_1725_) == 0)
{
lean_object* v_a_1726_; uint8_t v___x_1727_; uint8_t v___x_1728_; uint8_t v___x_1729_; lean_object* v___x_1730_; 
v_a_1726_ = lean_ctor_get(v___x_1725_, 0);
lean_inc(v_a_1726_);
lean_dec_ref_known(v___x_1725_, 1);
v___x_1727_ = 0;
v___x_1728_ = 1;
v___x_1729_ = 1;
v___x_1730_ = l_Lean_Meta_mkLambdaFVars(v___x_1708_, v_a_1726_, v___x_1727_, v___x_1728_, v___x_1727_, v___x_1728_, v___x_1729_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_);
if (lean_obj_tag(v___x_1730_) == 0)
{
lean_object* v_a_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; size_t v_sz_1737_; size_t v___x_1738_; lean_object* v___x_1739_; 
v_a_1731_ = lean_ctor_get(v___x_1730_, 0);
lean_inc(v_a_1731_);
lean_dec_ref_known(v___x_1730_, 1);
v___x_1732_ = l_Lean_mkConst(v_name_1710_, v___x_1711_);
v___x_1733_ = l_Lean_mkAppN(v___x_1732_, v___x_1712_);
v___x_1734_ = l_Lean_Expr_app___override(v___x_1733_, v_a_1731_);
v___x_1735_ = l_Lean_mkAppN(v___x_1734_, v___x_1708_);
v___x_1736_ = lean_array_mk(v_ctors_1713_);
v_sz_1737_ = lean_array_size(v___x_1736_);
v___x_1738_ = ((size_t)0ULL);
lean_inc_ref(v_ctorIdx_1715_);
lean_inc_ref(v_k_1718_);
v___x_1739_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg(v___x_1714_, v_k_1718_, v_ctorIdx_1715_, v_tail_1716_, v___x_1712_, v_sz_1737_, v___x_1738_, v___x_1736_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_);
if (lean_obj_tag(v___x_1739_) == 0)
{
lean_object* v_a_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v_a_1740_ = lean_ctor_get(v___x_1739_, 0);
lean_inc(v_a_1740_);
lean_dec_ref_known(v___x_1739_, 1);
v___x_1741_ = l_Lean_mkAppN(v___x_1735_, v_a_1740_);
lean_dec(v_a_1740_);
lean_inc_ref(v_h_1717_);
v___x_1742_ = l_Lean_Expr_app___override(v___x_1741_, v_h_1717_);
v___x_1743_ = lean_unsigned_to_nat(2u);
v___x_1744_ = lean_mk_empty_array_with_capacity(v___x_1743_);
lean_inc_ref(v___x_1744_);
v___x_1745_ = lean_array_push(v___x_1744_, v___x_1707_);
v___x_1746_ = lean_array_push(v___x_1745_, v_ctorIdx_1715_);
v___x_1747_ = l_Array_append___redArg(v___x_1712_, v___x_1746_);
lean_dec_ref(v___x_1746_);
v___x_1748_ = l_Array_append___redArg(v___x_1747_, v___x_1708_);
v___x_1749_ = lean_array_push(v___x_1744_, v_h_1717_);
v___x_1750_ = lean_array_push(v___x_1749_, v_k_1718_);
v___x_1751_ = l_Array_append___redArg(v___x_1748_, v___x_1750_);
lean_dec_ref(v___x_1750_);
v___x_1752_ = l_Lean_Meta_mkLambdaFVars(v___x_1751_, v___x_1742_, v___x_1727_, v___x_1728_, v___x_1727_, v___x_1728_, v___x_1729_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_);
lean_dec_ref(v___x_1751_);
return v___x_1752_;
}
else
{
lean_object* v_a_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1760_; 
lean_dec_ref(v___x_1735_);
lean_dec_ref(v_k_1718_);
lean_dec_ref(v_h_1717_);
lean_dec_ref(v_ctorIdx_1715_);
lean_dec_ref(v___x_1712_);
lean_dec_ref(v___x_1707_);
v_a_1753_ = lean_ctor_get(v___x_1739_, 0);
v_isSharedCheck_1760_ = !lean_is_exclusive(v___x_1739_);
if (v_isSharedCheck_1760_ == 0)
{
v___x_1755_ = v___x_1739_;
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_a_1753_);
lean_dec(v___x_1739_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1758_; 
if (v_isShared_1756_ == 0)
{
v___x_1758_ = v___x_1755_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1759_; 
v_reuseFailAlloc_1759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1759_, 0, v_a_1753_);
v___x_1758_ = v_reuseFailAlloc_1759_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
return v___x_1758_;
}
}
}
}
else
{
lean_dec_ref(v_k_1718_);
lean_dec_ref(v_h_1717_);
lean_dec(v_tail_1716_);
lean_dec_ref(v_ctorIdx_1715_);
lean_dec_ref(v___x_1714_);
lean_dec(v_ctors_1713_);
lean_dec_ref(v___x_1712_);
lean_dec(v___x_1711_);
lean_dec(v_name_1710_);
lean_dec_ref(v___x_1707_);
return v___x_1730_;
}
}
else
{
lean_dec_ref(v_k_1718_);
lean_dec_ref(v_h_1717_);
lean_dec(v_tail_1716_);
lean_dec_ref(v_ctorIdx_1715_);
lean_dec_ref(v___x_1714_);
lean_dec(v_ctors_1713_);
lean_dec_ref(v___x_1712_);
lean_dec(v___x_1711_);
lean_dec(v_name_1710_);
lean_dec_ref(v___x_1707_);
return v___x_1725_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0___boxed(lean_object** _args){
lean_object* v___x_1761_ = _args[0];
lean_object* v___x_1762_ = _args[1];
lean_object* v_a_1763_ = _args[2];
lean_object* v_name_1764_ = _args[3];
lean_object* v___x_1765_ = _args[4];
lean_object* v___x_1766_ = _args[5];
lean_object* v_ctors_1767_ = _args[6];
lean_object* v___x_1768_ = _args[7];
lean_object* v_ctorIdx_1769_ = _args[8];
lean_object* v_tail_1770_ = _args[9];
lean_object* v_h_1771_ = _args[10];
lean_object* v_k_1772_ = _args[11];
lean_object* v___y_1773_ = _args[12];
lean_object* v___y_1774_ = _args[13];
lean_object* v___y_1775_ = _args[14];
lean_object* v___y_1776_ = _args[15];
lean_object* v___y_1777_ = _args[16];
_start:
{
lean_object* v_res_1778_; 
v_res_1778_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0(v___x_1761_, v___x_1762_, v_a_1763_, v_name_1764_, v___x_1765_, v___x_1766_, v_ctors_1767_, v___x_1768_, v_ctorIdx_1769_, v_tail_1770_, v_h_1771_, v_k_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_);
lean_dec(v___y_1776_);
lean_dec_ref(v___y_1775_);
lean_dec(v___y_1774_);
lean_dec_ref(v___y_1773_);
lean_dec_ref(v___x_1762_);
return v_res_1778_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1(lean_object* v___x_1782_, lean_object* v___x_1783_, lean_object* v_a_1784_, lean_object* v_name_1785_, lean_object* v___x_1786_, lean_object* v___x_1787_, lean_object* v_ctors_1788_, lean_object* v___x_1789_, lean_object* v_ctorIdx_1790_, lean_object* v_tail_1791_, lean_object* v___x_1792_, lean_object* v_h_1793_, lean_object* v___y_1794_, lean_object* v___y_1795_, lean_object* v___y_1796_, lean_object* v___y_1797_){
_start:
{
lean_object* v___f_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___f_1799_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__0___boxed), 17, 11);
lean_closure_set(v___f_1799_, 0, v___x_1782_);
lean_closure_set(v___f_1799_, 1, v___x_1783_);
lean_closure_set(v___f_1799_, 2, v_a_1784_);
lean_closure_set(v___f_1799_, 3, v_name_1785_);
lean_closure_set(v___f_1799_, 4, v___x_1786_);
lean_closure_set(v___f_1799_, 5, v___x_1787_);
lean_closure_set(v___f_1799_, 6, v_ctors_1788_);
lean_closure_set(v___f_1799_, 7, v___x_1789_);
lean_closure_set(v___f_1799_, 8, v_ctorIdx_1790_);
lean_closure_set(v___f_1799_, 9, v_tail_1791_);
lean_closure_set(v___f_1799_, 10, v_h_1793_);
v___x_1800_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___closed__1));
v___x_1801_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_1800_, v___x_1792_, v___f_1799_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_);
return v___x_1801_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___boxed(lean_object** _args){
lean_object* v___x_1802_ = _args[0];
lean_object* v___x_1803_ = _args[1];
lean_object* v_a_1804_ = _args[2];
lean_object* v_name_1805_ = _args[3];
lean_object* v___x_1806_ = _args[4];
lean_object* v___x_1807_ = _args[5];
lean_object* v_ctors_1808_ = _args[6];
lean_object* v___x_1809_ = _args[7];
lean_object* v_ctorIdx_1810_ = _args[8];
lean_object* v_tail_1811_ = _args[9];
lean_object* v___x_1812_ = _args[10];
lean_object* v_h_1813_ = _args[11];
lean_object* v___y_1814_ = _args[12];
lean_object* v___y_1815_ = _args[13];
lean_object* v___y_1816_ = _args[14];
lean_object* v___y_1817_ = _args[15];
lean_object* v___y_1818_ = _args[16];
_start:
{
lean_object* v_res_1819_; 
v_res_1819_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1(v___x_1802_, v___x_1803_, v_a_1804_, v_name_1805_, v___x_1806_, v___x_1807_, v_ctors_1808_, v___x_1809_, v_ctorIdx_1810_, v_tail_1811_, v___x_1812_, v_h_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_);
lean_dec(v___y_1817_);
lean_dec_ref(v___y_1816_);
lean_dec(v___y_1815_);
lean_dec_ref(v___y_1814_);
return v_res_1819_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2(lean_object* v___x_1820_, lean_object* v___x_1821_, lean_object* v___x_1822_, lean_object* v___x_1823_, lean_object* v_indName_1824_, lean_object* v_tail_1825_, lean_object* v___x_1826_, lean_object* v_name_1827_, lean_object* v_ctors_1828_, lean_object* v_ctorIdx_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_){
_start:
{
lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; 
lean_inc(v___x_1821_);
v___x_1835_ = l_Lean_mkConst(v___x_1820_, v___x_1821_);
lean_inc_ref(v___x_1823_);
lean_inc_ref_n(v___x_1822_, 2);
v___x_1836_ = lean_array_push(v___x_1822_, v___x_1823_);
v___x_1837_ = l_Lean_mkAppN(v___x_1835_, v___x_1836_);
lean_dec_ref(v___x_1836_);
lean_inc_ref_n(v_ctorIdx_1829_, 2);
lean_inc_ref(v___x_1837_);
v___x_1838_ = l_Lean_Expr_app___override(v___x_1837_, v_ctorIdx_1829_);
v___x_1839_ = l_Lean_mkCtorIdxName(v_indName_1824_);
lean_inc(v_tail_1825_);
v___x_1840_ = l_Lean_mkConst(v___x_1839_, v_tail_1825_);
v___x_1841_ = l_Array_append___redArg(v___x_1822_, v___x_1826_);
v___x_1842_ = l_Lean_mkAppN(v___x_1840_, v___x_1841_);
lean_dec_ref(v___x_1841_);
v___x_1843_ = l_Lean_Meta_mkEq(v_ctorIdx_1829_, v___x_1842_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
if (lean_obj_tag(v___x_1843_) == 0)
{
lean_object* v_a_1844_; lean_object* v___f_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
v_a_1844_ = lean_ctor_get(v___x_1843_, 0);
lean_inc_n(v_a_1844_, 2);
lean_dec_ref_known(v___x_1843_, 1);
v___f_1845_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__1___boxed), 17, 11);
lean_closure_set(v___f_1845_, 0, v___x_1823_);
lean_closure_set(v___f_1845_, 1, v___x_1826_);
lean_closure_set(v___f_1845_, 2, v_a_1844_);
lean_closure_set(v___f_1845_, 3, v_name_1827_);
lean_closure_set(v___f_1845_, 4, v___x_1821_);
lean_closure_set(v___f_1845_, 5, v___x_1822_);
lean_closure_set(v___f_1845_, 6, v_ctors_1828_);
lean_closure_set(v___f_1845_, 7, v___x_1837_);
lean_closure_set(v___f_1845_, 8, v_ctorIdx_1829_);
lean_closure_set(v___f_1845_, 9, v_tail_1825_);
lean_closure_set(v___f_1845_, 10, v___x_1838_);
v___x_1846_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1));
v___x_1847_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_1846_, v_a_1844_, v___f_1845_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
return v___x_1847_;
}
else
{
lean_dec_ref(v___x_1838_);
lean_dec_ref(v___x_1837_);
lean_dec_ref(v_ctorIdx_1829_);
lean_dec(v_ctors_1828_);
lean_dec(v_name_1827_);
lean_dec_ref(v___x_1826_);
lean_dec(v_tail_1825_);
lean_dec_ref(v___x_1823_);
lean_dec_ref(v___x_1822_);
lean_dec(v___x_1821_);
return v___x_1843_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2___boxed(lean_object* v___x_1848_, lean_object* v___x_1849_, lean_object* v___x_1850_, lean_object* v___x_1851_, lean_object* v_indName_1852_, lean_object* v_tail_1853_, lean_object* v___x_1854_, lean_object* v_name_1855_, lean_object* v_ctors_1856_, lean_object* v_ctorIdx_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_){
_start:
{
lean_object* v_res_1863_; 
v_res_1863_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2(v___x_1848_, v___x_1849_, v___x_1850_, v___x_1851_, v_indName_1852_, v_tail_1853_, v___x_1854_, v_name_1855_, v_ctors_1856_, v_ctorIdx_1857_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_);
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
lean_dec(v___y_1859_);
lean_dec_ref(v___y_1858_);
return v_res_1863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3(lean_object* v_val_1864_, lean_object* v___x_1865_, lean_object* v___x_1866_, lean_object* v___x_1867_, lean_object* v_indName_1868_, lean_object* v_tail_1869_, lean_object* v_name_1870_, lean_object* v___x_1871_, lean_object* v_xs_1872_, lean_object* v_x_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
lean_object* v_numParams_1879_; lean_object* v_numIndices_1880_; lean_object* v_ctors_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___x_1891_; lean_object* v___x_1892_; lean_object* v___f_1893_; lean_object* v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v___x_1897_; 
v_numParams_1879_ = lean_ctor_get(v_val_1864_, 1);
lean_inc_n(v_numParams_1879_, 2);
v_numIndices_1880_ = lean_ctor_get(v_val_1864_, 2);
lean_inc(v_numIndices_1880_);
v_ctors_1881_ = lean_ctor_get(v_val_1864_, 4);
lean_inc(v_ctors_1881_);
lean_dec_ref(v_val_1864_);
v___x_1882_ = lean_unsigned_to_nat(0u);
lean_inc_ref_n(v_xs_1872_, 2);
v___x_1883_ = l_Array_toSubarray___redArg(v_xs_1872_, v___x_1882_, v_numParams_1879_);
v___x_1884_ = l_Subarray_copy___redArg(v___x_1883_);
v___x_1885_ = lean_array_get(v___x_1865_, v_xs_1872_, v_numParams_1879_);
v___x_1886_ = lean_unsigned_to_nat(1u);
v___x_1887_ = lean_nat_add(v_numParams_1879_, v___x_1886_);
lean_dec(v_numParams_1879_);
v___x_1888_ = lean_nat_add(v___x_1887_, v_numIndices_1880_);
lean_dec(v_numIndices_1880_);
lean_inc(v___x_1888_);
v___x_1889_ = l_Array_toSubarray___redArg(v_xs_1872_, v___x_1887_, v___x_1888_);
v___x_1890_ = l_Subarray_copy___redArg(v___x_1889_);
v___x_1891_ = lean_array_get(v___x_1865_, v_xs_1872_, v___x_1888_);
lean_dec(v___x_1888_);
lean_dec_ref(v_xs_1872_);
v___x_1892_ = lean_array_push(v___x_1890_, v___x_1891_);
v___f_1893_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__2___boxed), 15, 9);
lean_closure_set(v___f_1893_, 0, v___x_1866_);
lean_closure_set(v___f_1893_, 1, v___x_1867_);
lean_closure_set(v___f_1893_, 2, v___x_1884_);
lean_closure_set(v___f_1893_, 3, v___x_1885_);
lean_closure_set(v___f_1893_, 4, v_indName_1868_);
lean_closure_set(v___f_1893_, 5, v_tail_1869_);
lean_closure_set(v___f_1893_, 6, v___x_1892_);
lean_closure_set(v___f_1893_, 7, v_name_1870_);
lean_closure_set(v___f_1893_, 8, v_ctors_1881_);
v___x_1894_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__1));
v___x_1895_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___lam__1___closed__3));
v___x_1896_ = l_Lean_mkConst(v___x_1895_, v___x_1871_);
v___x_1897_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_1894_, v___x_1896_, v___f_1893_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_);
return v___x_1897_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3___boxed(lean_object* v_val_1898_, lean_object* v___x_1899_, lean_object* v___x_1900_, lean_object* v___x_1901_, lean_object* v_indName_1902_, lean_object* v_tail_1903_, lean_object* v_name_1904_, lean_object* v___x_1905_, lean_object* v_xs_1906_, lean_object* v_x_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_){
_start:
{
lean_object* v_res_1913_; 
v_res_1913_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3(v_val_1898_, v___x_1899_, v___x_1900_, v___x_1901_, v_indName_1902_, v_tail_1903_, v_name_1904_, v___x_1905_, v_xs_1906_, v_x_1907_, v___y_1908_, v___y_1909_, v___y_1910_, v___y_1911_);
lean_dec(v___y_1911_);
lean_dec_ref(v___y_1910_);
lean_dec(v___y_1909_);
lean_dec_ref(v___y_1908_);
lean_dec_ref(v_x_1907_);
lean_dec_ref(v___x_1899_);
return v_res_1913_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__0(lean_object* v_a_1914_, lean_object* v_a_1915_){
_start:
{
if (lean_obj_tag(v_a_1914_) == 0)
{
lean_object* v___x_1916_; 
v___x_1916_ = l_List_reverse___redArg(v_a_1915_);
return v___x_1916_;
}
else
{
lean_object* v_head_1917_; lean_object* v_tail_1918_; lean_object* v___x_1920_; uint8_t v_isShared_1921_; uint8_t v_isSharedCheck_1927_; 
v_head_1917_ = lean_ctor_get(v_a_1914_, 0);
v_tail_1918_ = lean_ctor_get(v_a_1914_, 1);
v_isSharedCheck_1927_ = !lean_is_exclusive(v_a_1914_);
if (v_isSharedCheck_1927_ == 0)
{
v___x_1920_ = v_a_1914_;
v_isShared_1921_ = v_isSharedCheck_1927_;
goto v_resetjp_1919_;
}
else
{
lean_inc(v_tail_1918_);
lean_inc(v_head_1917_);
lean_dec(v_a_1914_);
v___x_1920_ = lean_box(0);
v_isShared_1921_ = v_isSharedCheck_1927_;
goto v_resetjp_1919_;
}
v_resetjp_1919_:
{
lean_object* v___x_1922_; lean_object* v___x_1924_; 
v___x_1922_ = l_Lean_mkLevelParam(v_head_1917_);
if (v_isShared_1921_ == 0)
{
lean_ctor_set(v___x_1920_, 1, v_a_1915_);
lean_ctor_set(v___x_1920_, 0, v___x_1922_);
v___x_1924_ = v___x_1920_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v___x_1922_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v_a_1915_);
v___x_1924_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
v_a_1914_ = v_tail_1918_;
v_a_1915_ = v___x_1924_;
goto _start;
}
}
}
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__2(void){
_start:
{
lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; 
v___x_1930_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__1));
v___x_1931_ = lean_unsigned_to_nat(58u);
v___x_1932_ = lean_unsigned_to_nat(114u);
v___x_1933_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__0));
v___x_1934_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_1935_ = l_mkPanicMessageWithDecl(v___x_1934_, v___x_1933_, v___x_1932_, v___x_1931_, v___x_1930_);
return v___x_1935_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__3(void){
_start:
{
lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; 
v___x_1936_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_1937_ = lean_unsigned_to_nat(60u);
v___x_1938_ = lean_unsigned_to_nat(110u);
v___x_1939_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__0));
v___x_1940_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_1941_ = l_mkPanicMessageWithDecl(v___x_1940_, v___x_1939_, v___x_1938_, v___x_1937_, v___x_1936_);
return v___x_1941_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim(lean_object* v_indName_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_){
_start:
{
lean_object* v___x_1948_; lean_object* v___x_1949_; 
v___x_1948_ = l_Lean_instInhabitedExpr;
lean_inc(v_indName_1942_);
v___x_1949_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_indName_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_);
if (lean_obj_tag(v___x_1949_) == 0)
{
lean_object* v_a_1950_; 
v_a_1950_ = lean_ctor_get(v___x_1949_, 0);
lean_inc(v_a_1950_);
lean_dec_ref_known(v___x_1949_, 1);
if (lean_obj_tag(v_a_1950_) == 5)
{
lean_object* v_val_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; 
v_val_1951_ = lean_ctor_get(v_a_1950_, 0);
lean_inc_ref(v_val_1951_);
lean_dec_ref_known(v_a_1950_, 1);
lean_inc_n(v_indName_1942_, 2);
v___x_1952_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName(v_indName_1942_);
v___x_1953_ = l_Lean_mkCasesOnName(v_indName_1942_);
v___x_1954_ = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(v___x_1953_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_);
if (lean_obj_tag(v___x_1954_) == 0)
{
lean_object* v_a_1955_; lean_object* v_name_1956_; lean_object* v_levelParams_1957_; lean_object* v_type_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; 
v_a_1955_ = lean_ctor_get(v___x_1954_, 0);
lean_inc(v_a_1955_);
lean_dec_ref_known(v___x_1954_, 1);
v_name_1956_ = lean_ctor_get(v_a_1955_, 0);
lean_inc(v_name_1956_);
v_levelParams_1957_ = lean_ctor_get(v_a_1955_, 1);
lean_inc_n(v_levelParams_1957_, 2);
v_type_1958_ = lean_ctor_get(v_a_1955_, 2);
lean_inc_ref(v_type_1958_);
lean_dec(v_a_1955_);
v___x_1959_ = lean_box(0);
v___x_1960_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__0(v_levelParams_1957_, v___x_1959_);
if (lean_obj_tag(v___x_1960_) == 1)
{
lean_object* v_tail_1961_; lean_object* v___f_1962_; uint8_t v___x_1963_; lean_object* v___x_1964_; 
v_tail_1961_ = lean_ctor_get(v___x_1960_, 1);
lean_inc(v_tail_1961_);
lean_inc(v_indName_1942_);
v___f_1962_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___lam__3___boxed), 15, 8);
lean_closure_set(v___f_1962_, 0, v_val_1951_);
lean_closure_set(v___f_1962_, 1, v___x_1948_);
lean_closure_set(v___f_1962_, 2, v___x_1952_);
lean_closure_set(v___f_1962_, 3, v___x_1960_);
lean_closure_set(v___f_1962_, 4, v_indName_1942_);
lean_closure_set(v___f_1962_, 5, v_tail_1961_);
lean_closure_set(v___f_1962_, 6, v_name_1956_);
lean_closure_set(v___f_1962_, 7, v___x_1959_);
v___x_1963_ = 0;
v___x_1964_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_type_1958_, v___f_1962_, v___x_1963_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_);
if (lean_obj_tag(v___x_1964_) == 0)
{
lean_object* v_a_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; 
v_a_1965_ = lean_ctor_get(v___x_1964_, 0);
lean_inc_n(v_a_1965_, 2);
lean_dec_ref_known(v___x_1964_, 1);
v___x_1966_ = l_Lean_mkCtorElimName(v_indName_1942_);
v___x_1967_ = lean_infer_type(v_a_1965_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_);
if (lean_obj_tag(v___x_1967_) == 0)
{
lean_object* v_a_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v_a_1971_; lean_object* v___x_1973_; uint8_t v_isShared_1974_; uint8_t v_isSharedCheck_2085_; 
v_a_1968_ = lean_ctor_get(v___x_1967_, 0);
lean_inc(v_a_1968_);
lean_dec_ref_known(v___x_1967_, 1);
v___x_1969_ = lean_box(1);
lean_inc(v___x_1966_);
v___x_1970_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(v___x_1966_, v_levelParams_1957_, v_a_1968_, v_a_1965_, v___x_1969_, v_a_1946_);
v_a_1971_ = lean_ctor_get(v___x_1970_, 0);
v_isSharedCheck_2085_ = !lean_is_exclusive(v___x_1970_);
if (v_isSharedCheck_2085_ == 0)
{
v___x_1973_ = v___x_1970_;
v_isShared_1974_ = v_isSharedCheck_2085_;
goto v_resetjp_1972_;
}
else
{
lean_inc(v_a_1971_);
lean_dec(v___x_1970_);
v___x_1973_ = lean_box(0);
v_isShared_1974_ = v_isSharedCheck_2085_;
goto v_resetjp_1972_;
}
v_resetjp_1972_:
{
lean_object* v___x_1976_; 
if (v_isShared_1974_ == 0)
{
lean_ctor_set_tag(v___x_1973_, 1);
v___x_1976_ = v___x_1973_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_2084_; 
v_reuseFailAlloc_2084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2084_, 0, v_a_1971_);
v___x_1976_ = v_reuseFailAlloc_2084_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
uint8_t v___x_1977_; lean_object* v___x_1978_; 
v___x_1977_ = 1;
v___x_1978_ = l_Lean_addAndCompile(v___x_1976_, v___x_1977_, v___x_1963_, v_a_1945_, v_a_1946_);
if (lean_obj_tag(v___x_1978_) == 0)
{
lean_object* v___x_1979_; lean_object* v_env_1980_; lean_object* v_nextMacroScope_1981_; lean_object* v_ngen_1982_; lean_object* v_auxDeclNGen_1983_; lean_object* v_traceState_1984_; lean_object* v_recordedDeps_1985_; lean_object* v_messages_1986_; lean_object* v_infoState_1987_; lean_object* v_snapshotTasks_1988_; lean_object* v___x_1990_; uint8_t v_isShared_1991_; uint8_t v_isSharedCheck_2082_; 
lean_dec_ref_known(v___x_1978_, 1);
v___x_1979_ = lean_st_ref_take(v_a_1946_);
v_env_1980_ = lean_ctor_get(v___x_1979_, 0);
v_nextMacroScope_1981_ = lean_ctor_get(v___x_1979_, 1);
v_ngen_1982_ = lean_ctor_get(v___x_1979_, 2);
v_auxDeclNGen_1983_ = lean_ctor_get(v___x_1979_, 3);
v_traceState_1984_ = lean_ctor_get(v___x_1979_, 4);
v_recordedDeps_1985_ = lean_ctor_get(v___x_1979_, 6);
v_messages_1986_ = lean_ctor_get(v___x_1979_, 7);
v_infoState_1987_ = lean_ctor_get(v___x_1979_, 8);
v_snapshotTasks_1988_ = lean_ctor_get(v___x_1979_, 9);
v_isSharedCheck_2082_ = !lean_is_exclusive(v___x_1979_);
if (v_isSharedCheck_2082_ == 0)
{
lean_object* v_unused_2083_; 
v_unused_2083_ = lean_ctor_get(v___x_1979_, 5);
lean_dec(v_unused_2083_);
v___x_1990_ = v___x_1979_;
v_isShared_1991_ = v_isSharedCheck_2082_;
goto v_resetjp_1989_;
}
else
{
lean_inc(v_snapshotTasks_1988_);
lean_inc(v_infoState_1987_);
lean_inc(v_messages_1986_);
lean_inc(v_recordedDeps_1985_);
lean_inc(v_traceState_1984_);
lean_inc(v_auxDeclNGen_1983_);
lean_inc(v_ngen_1982_);
lean_inc(v_nextMacroScope_1981_);
lean_inc(v_env_1980_);
lean_dec(v___x_1979_);
v___x_1990_ = lean_box(0);
v_isShared_1991_ = v_isSharedCheck_2082_;
goto v_resetjp_1989_;
}
v_resetjp_1989_:
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1995_; 
lean_inc(v___x_1966_);
v___x_1992_ = l_Lean_markAuxRecursor(v_env_1980_, v___x_1966_);
v___x_1993_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
if (v_isShared_1991_ == 0)
{
lean_ctor_set(v___x_1990_, 5, v___x_1993_);
lean_ctor_set(v___x_1990_, 0, v___x_1992_);
v___x_1995_ = v___x_1990_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_2081_; 
v_reuseFailAlloc_2081_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2081_, 0, v___x_1992_);
lean_ctor_set(v_reuseFailAlloc_2081_, 1, v_nextMacroScope_1981_);
lean_ctor_set(v_reuseFailAlloc_2081_, 2, v_ngen_1982_);
lean_ctor_set(v_reuseFailAlloc_2081_, 3, v_auxDeclNGen_1983_);
lean_ctor_set(v_reuseFailAlloc_2081_, 4, v_traceState_1984_);
lean_ctor_set(v_reuseFailAlloc_2081_, 5, v___x_1993_);
lean_ctor_set(v_reuseFailAlloc_2081_, 6, v_recordedDeps_1985_);
lean_ctor_set(v_reuseFailAlloc_2081_, 7, v_messages_1986_);
lean_ctor_set(v_reuseFailAlloc_2081_, 8, v_infoState_1987_);
lean_ctor_set(v_reuseFailAlloc_2081_, 9, v_snapshotTasks_1988_);
v___x_1995_ = v_reuseFailAlloc_2081_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v_mctx_1998_; lean_object* v_zetaDeltaFVarIds_1999_; lean_object* v_postponed_2000_; lean_object* v_diag_2001_; lean_object* v___x_2003_; uint8_t v_isShared_2004_; uint8_t v_isSharedCheck_2079_; 
v___x_1996_ = lean_st_ref_put(v_a_1946_, v___x_1995_);
v___x_1997_ = lean_st_ref_take(v_a_1944_);
v_mctx_1998_ = lean_ctor_get(v___x_1997_, 0);
v_zetaDeltaFVarIds_1999_ = lean_ctor_get(v___x_1997_, 2);
v_postponed_2000_ = lean_ctor_get(v___x_1997_, 3);
v_diag_2001_ = lean_ctor_get(v___x_1997_, 4);
v_isSharedCheck_2079_ = !lean_is_exclusive(v___x_1997_);
if (v_isSharedCheck_2079_ == 0)
{
lean_object* v_unused_2080_; 
v_unused_2080_ = lean_ctor_get(v___x_1997_, 1);
lean_dec(v_unused_2080_);
v___x_2003_ = v___x_1997_;
v_isShared_2004_ = v_isSharedCheck_2079_;
goto v_resetjp_2002_;
}
else
{
lean_inc(v_diag_2001_);
lean_inc(v_postponed_2000_);
lean_inc(v_zetaDeltaFVarIds_1999_);
lean_inc(v_mctx_1998_);
lean_dec(v___x_1997_);
v___x_2003_ = lean_box(0);
v_isShared_2004_ = v_isSharedCheck_2079_;
goto v_resetjp_2002_;
}
v_resetjp_2002_:
{
lean_object* v___x_2005_; lean_object* v___x_2007_; 
v___x_2005_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_2004_ == 0)
{
lean_ctor_set(v___x_2003_, 1, v___x_2005_);
v___x_2007_ = v___x_2003_;
goto v_reusejp_2006_;
}
else
{
lean_object* v_reuseFailAlloc_2078_; 
v_reuseFailAlloc_2078_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2078_, 0, v_mctx_1998_);
lean_ctor_set(v_reuseFailAlloc_2078_, 1, v___x_2005_);
lean_ctor_set(v_reuseFailAlloc_2078_, 2, v_zetaDeltaFVarIds_1999_);
lean_ctor_set(v_reuseFailAlloc_2078_, 3, v_postponed_2000_);
lean_ctor_set(v_reuseFailAlloc_2078_, 4, v_diag_2001_);
v___x_2007_ = v_reuseFailAlloc_2078_;
goto v_reusejp_2006_;
}
v_reusejp_2006_:
{
lean_object* v___x_2008_; lean_object* v___x_2009_; lean_object* v_env_2010_; lean_object* v_nextMacroScope_2011_; lean_object* v_ngen_2012_; lean_object* v_auxDeclNGen_2013_; lean_object* v_traceState_2014_; lean_object* v_recordedDeps_2015_; lean_object* v_messages_2016_; lean_object* v_infoState_2017_; lean_object* v_snapshotTasks_2018_; lean_object* v___x_2020_; uint8_t v_isShared_2021_; uint8_t v_isSharedCheck_2076_; 
v___x_2008_ = lean_st_ref_put(v_a_1944_, v___x_2007_);
v___x_2009_ = lean_st_ref_take(v_a_1946_);
v_env_2010_ = lean_ctor_get(v___x_2009_, 0);
v_nextMacroScope_2011_ = lean_ctor_get(v___x_2009_, 1);
v_ngen_2012_ = lean_ctor_get(v___x_2009_, 2);
v_auxDeclNGen_2013_ = lean_ctor_get(v___x_2009_, 3);
v_traceState_2014_ = lean_ctor_get(v___x_2009_, 4);
v_recordedDeps_2015_ = lean_ctor_get(v___x_2009_, 6);
v_messages_2016_ = lean_ctor_get(v___x_2009_, 7);
v_infoState_2017_ = lean_ctor_get(v___x_2009_, 8);
v_snapshotTasks_2018_ = lean_ctor_get(v___x_2009_, 9);
v_isSharedCheck_2076_ = !lean_is_exclusive(v___x_2009_);
if (v_isSharedCheck_2076_ == 0)
{
lean_object* v_unused_2077_; 
v_unused_2077_ = lean_ctor_get(v___x_2009_, 5);
lean_dec(v_unused_2077_);
v___x_2020_ = v___x_2009_;
v_isShared_2021_ = v_isSharedCheck_2076_;
goto v_resetjp_2019_;
}
else
{
lean_inc(v_snapshotTasks_2018_);
lean_inc(v_infoState_2017_);
lean_inc(v_messages_2016_);
lean_inc(v_recordedDeps_2015_);
lean_inc(v_traceState_2014_);
lean_inc(v_auxDeclNGen_2013_);
lean_inc(v_ngen_2012_);
lean_inc(v_nextMacroScope_2011_);
lean_inc(v_env_2010_);
lean_dec(v___x_2009_);
v___x_2020_ = lean_box(0);
v_isShared_2021_ = v_isSharedCheck_2076_;
goto v_resetjp_2019_;
}
v_resetjp_2019_:
{
lean_object* v___x_2022_; lean_object* v___x_2024_; 
lean_inc(v___x_1966_);
v___x_2022_ = l_Lean_Meta_addToCompletionBlackList(v_env_2010_, v___x_1966_);
if (v_isShared_2021_ == 0)
{
lean_ctor_set(v___x_2020_, 5, v___x_1993_);
lean_ctor_set(v___x_2020_, 0, v___x_2022_);
v___x_2024_ = v___x_2020_;
goto v_reusejp_2023_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v___x_2022_);
lean_ctor_set(v_reuseFailAlloc_2075_, 1, v_nextMacroScope_2011_);
lean_ctor_set(v_reuseFailAlloc_2075_, 2, v_ngen_2012_);
lean_ctor_set(v_reuseFailAlloc_2075_, 3, v_auxDeclNGen_2013_);
lean_ctor_set(v_reuseFailAlloc_2075_, 4, v_traceState_2014_);
lean_ctor_set(v_reuseFailAlloc_2075_, 5, v___x_1993_);
lean_ctor_set(v_reuseFailAlloc_2075_, 6, v_recordedDeps_2015_);
lean_ctor_set(v_reuseFailAlloc_2075_, 7, v_messages_2016_);
lean_ctor_set(v_reuseFailAlloc_2075_, 8, v_infoState_2017_);
lean_ctor_set(v_reuseFailAlloc_2075_, 9, v_snapshotTasks_2018_);
v___x_2024_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2023_;
}
v_reusejp_2023_:
{
lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v_mctx_2027_; lean_object* v_zetaDeltaFVarIds_2028_; lean_object* v_postponed_2029_; lean_object* v_diag_2030_; lean_object* v___x_2032_; uint8_t v_isShared_2033_; uint8_t v_isSharedCheck_2073_; 
v___x_2025_ = lean_st_ref_put(v_a_1946_, v___x_2024_);
v___x_2026_ = lean_st_ref_take(v_a_1944_);
v_mctx_2027_ = lean_ctor_get(v___x_2026_, 0);
v_zetaDeltaFVarIds_2028_ = lean_ctor_get(v___x_2026_, 2);
v_postponed_2029_ = lean_ctor_get(v___x_2026_, 3);
v_diag_2030_ = lean_ctor_get(v___x_2026_, 4);
v_isSharedCheck_2073_ = !lean_is_exclusive(v___x_2026_);
if (v_isSharedCheck_2073_ == 0)
{
lean_object* v_unused_2074_; 
v_unused_2074_ = lean_ctor_get(v___x_2026_, 1);
lean_dec(v_unused_2074_);
v___x_2032_ = v___x_2026_;
v_isShared_2033_ = v_isSharedCheck_2073_;
goto v_resetjp_2031_;
}
else
{
lean_inc(v_diag_2030_);
lean_inc(v_postponed_2029_);
lean_inc(v_zetaDeltaFVarIds_2028_);
lean_inc(v_mctx_2027_);
lean_dec(v___x_2026_);
v___x_2032_ = lean_box(0);
v_isShared_2033_ = v_isSharedCheck_2073_;
goto v_resetjp_2031_;
}
v_resetjp_2031_:
{
lean_object* v___x_2035_; 
if (v_isShared_2033_ == 0)
{
lean_ctor_set(v___x_2032_, 1, v___x_2005_);
v___x_2035_ = v___x_2032_;
goto v_reusejp_2034_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v_mctx_2027_);
lean_ctor_set(v_reuseFailAlloc_2072_, 1, v___x_2005_);
lean_ctor_set(v_reuseFailAlloc_2072_, 2, v_zetaDeltaFVarIds_2028_);
lean_ctor_set(v_reuseFailAlloc_2072_, 3, v_postponed_2029_);
lean_ctor_set(v_reuseFailAlloc_2072_, 4, v_diag_2030_);
v___x_2035_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2034_;
}
v_reusejp_2034_:
{
lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v_env_2038_; lean_object* v_nextMacroScope_2039_; lean_object* v_ngen_2040_; lean_object* v_auxDeclNGen_2041_; lean_object* v_traceState_2042_; lean_object* v_recordedDeps_2043_; lean_object* v_messages_2044_; lean_object* v_infoState_2045_; lean_object* v_snapshotTasks_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2070_; 
v___x_2036_ = lean_st_ref_put(v_a_1944_, v___x_2035_);
v___x_2037_ = lean_st_ref_take(v_a_1946_);
v_env_2038_ = lean_ctor_get(v___x_2037_, 0);
v_nextMacroScope_2039_ = lean_ctor_get(v___x_2037_, 1);
v_ngen_2040_ = lean_ctor_get(v___x_2037_, 2);
v_auxDeclNGen_2041_ = lean_ctor_get(v___x_2037_, 3);
v_traceState_2042_ = lean_ctor_get(v___x_2037_, 4);
v_recordedDeps_2043_ = lean_ctor_get(v___x_2037_, 6);
v_messages_2044_ = lean_ctor_get(v___x_2037_, 7);
v_infoState_2045_ = lean_ctor_get(v___x_2037_, 8);
v_snapshotTasks_2046_ = lean_ctor_get(v___x_2037_, 9);
v_isSharedCheck_2070_ = !lean_is_exclusive(v___x_2037_);
if (v_isSharedCheck_2070_ == 0)
{
lean_object* v_unused_2071_; 
v_unused_2071_ = lean_ctor_get(v___x_2037_, 5);
lean_dec(v_unused_2071_);
v___x_2048_ = v___x_2037_;
v_isShared_2049_ = v_isSharedCheck_2070_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_snapshotTasks_2046_);
lean_inc(v_infoState_2045_);
lean_inc(v_messages_2044_);
lean_inc(v_recordedDeps_2043_);
lean_inc(v_traceState_2042_);
lean_inc(v_auxDeclNGen_2041_);
lean_inc(v_ngen_2040_);
lean_inc(v_nextMacroScope_2039_);
lean_inc(v_env_2038_);
lean_dec(v___x_2037_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2070_;
goto v_resetjp_2047_;
}
v_resetjp_2047_:
{
lean_object* v___x_2050_; lean_object* v___x_2052_; 
lean_inc(v___x_1966_);
v___x_2050_ = l_Lean_addProtected(v_env_2038_, v___x_1966_);
if (v_isShared_2049_ == 0)
{
lean_ctor_set(v___x_2048_, 5, v___x_1993_);
lean_ctor_set(v___x_2048_, 0, v___x_2050_);
v___x_2052_ = v___x_2048_;
goto v_reusejp_2051_;
}
else
{
lean_object* v_reuseFailAlloc_2069_; 
v_reuseFailAlloc_2069_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2069_, 0, v___x_2050_);
lean_ctor_set(v_reuseFailAlloc_2069_, 1, v_nextMacroScope_2039_);
lean_ctor_set(v_reuseFailAlloc_2069_, 2, v_ngen_2040_);
lean_ctor_set(v_reuseFailAlloc_2069_, 3, v_auxDeclNGen_2041_);
lean_ctor_set(v_reuseFailAlloc_2069_, 4, v_traceState_2042_);
lean_ctor_set(v_reuseFailAlloc_2069_, 5, v___x_1993_);
lean_ctor_set(v_reuseFailAlloc_2069_, 6, v_recordedDeps_2043_);
lean_ctor_set(v_reuseFailAlloc_2069_, 7, v_messages_2044_);
lean_ctor_set(v_reuseFailAlloc_2069_, 8, v_infoState_2045_);
lean_ctor_set(v_reuseFailAlloc_2069_, 9, v_snapshotTasks_2046_);
v___x_2052_ = v_reuseFailAlloc_2069_;
goto v_reusejp_2051_;
}
v_reusejp_2051_:
{
lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v_mctx_2055_; lean_object* v_zetaDeltaFVarIds_2056_; lean_object* v_postponed_2057_; lean_object* v_diag_2058_; lean_object* v___x_2060_; uint8_t v_isShared_2061_; uint8_t v_isSharedCheck_2067_; 
v___x_2053_ = lean_st_ref_put(v_a_1946_, v___x_2052_);
v___x_2054_ = lean_st_ref_take(v_a_1944_);
v_mctx_2055_ = lean_ctor_get(v___x_2054_, 0);
v_zetaDeltaFVarIds_2056_ = lean_ctor_get(v___x_2054_, 2);
v_postponed_2057_ = lean_ctor_get(v___x_2054_, 3);
v_diag_2058_ = lean_ctor_get(v___x_2054_, 4);
v_isSharedCheck_2067_ = !lean_is_exclusive(v___x_2054_);
if (v_isSharedCheck_2067_ == 0)
{
lean_object* v_unused_2068_; 
v_unused_2068_ = lean_ctor_get(v___x_2054_, 1);
lean_dec(v_unused_2068_);
v___x_2060_ = v___x_2054_;
v_isShared_2061_ = v_isSharedCheck_2067_;
goto v_resetjp_2059_;
}
else
{
lean_inc(v_diag_2058_);
lean_inc(v_postponed_2057_);
lean_inc(v_zetaDeltaFVarIds_2056_);
lean_inc(v_mctx_2055_);
lean_dec(v___x_2054_);
v___x_2060_ = lean_box(0);
v_isShared_2061_ = v_isSharedCheck_2067_;
goto v_resetjp_2059_;
}
v_resetjp_2059_:
{
lean_object* v___x_2063_; 
if (v_isShared_2061_ == 0)
{
lean_ctor_set(v___x_2060_, 1, v___x_2005_);
v___x_2063_ = v___x_2060_;
goto v_reusejp_2062_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v_mctx_2055_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v___x_2005_);
lean_ctor_set(v_reuseFailAlloc_2066_, 2, v_zetaDeltaFVarIds_2056_);
lean_ctor_set(v_reuseFailAlloc_2066_, 3, v_postponed_2057_);
lean_ctor_set(v_reuseFailAlloc_2066_, 4, v_diag_2058_);
v___x_2063_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2062_;
}
v_reusejp_2062_:
{
lean_object* v___x_2064_; lean_object* v___x_2065_; 
v___x_2064_ = lean_st_ref_put(v_a_1944_, v___x_2063_);
v___x_2065_ = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(v___x_1966_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_);
return v___x_2065_;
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
lean_dec(v___x_1966_);
return v___x_1978_;
}
}
}
}
else
{
lean_object* v_a_2086_; lean_object* v___x_2088_; uint8_t v_isShared_2089_; uint8_t v_isSharedCheck_2093_; 
lean_dec(v___x_1966_);
lean_dec(v_a_1965_);
lean_dec(v_levelParams_1957_);
v_a_2086_ = lean_ctor_get(v___x_1967_, 0);
v_isSharedCheck_2093_ = !lean_is_exclusive(v___x_1967_);
if (v_isSharedCheck_2093_ == 0)
{
v___x_2088_ = v___x_1967_;
v_isShared_2089_ = v_isSharedCheck_2093_;
goto v_resetjp_2087_;
}
else
{
lean_inc(v_a_2086_);
lean_dec(v___x_1967_);
v___x_2088_ = lean_box(0);
v_isShared_2089_ = v_isSharedCheck_2093_;
goto v_resetjp_2087_;
}
v_resetjp_2087_:
{
lean_object* v___x_2091_; 
if (v_isShared_2089_ == 0)
{
v___x_2091_ = v___x_2088_;
goto v_reusejp_2090_;
}
else
{
lean_object* v_reuseFailAlloc_2092_; 
v_reuseFailAlloc_2092_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2092_, 0, v_a_2086_);
v___x_2091_ = v_reuseFailAlloc_2092_;
goto v_reusejp_2090_;
}
v_reusejp_2090_:
{
return v___x_2091_;
}
}
}
}
else
{
lean_object* v_a_2094_; lean_object* v___x_2096_; uint8_t v_isShared_2097_; uint8_t v_isSharedCheck_2101_; 
lean_dec(v_levelParams_1957_);
lean_dec(v_indName_1942_);
v_a_2094_ = lean_ctor_get(v___x_1964_, 0);
v_isSharedCheck_2101_ = !lean_is_exclusive(v___x_1964_);
if (v_isSharedCheck_2101_ == 0)
{
v___x_2096_ = v___x_1964_;
v_isShared_2097_ = v_isSharedCheck_2101_;
goto v_resetjp_2095_;
}
else
{
lean_inc(v_a_2094_);
lean_dec(v___x_1964_);
v___x_2096_ = lean_box(0);
v_isShared_2097_ = v_isSharedCheck_2101_;
goto v_resetjp_2095_;
}
v_resetjp_2095_:
{
lean_object* v___x_2099_; 
if (v_isShared_2097_ == 0)
{
v___x_2099_ = v___x_2096_;
goto v_reusejp_2098_;
}
else
{
lean_object* v_reuseFailAlloc_2100_; 
v_reuseFailAlloc_2100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2100_, 0, v_a_2094_);
v___x_2099_ = v_reuseFailAlloc_2100_;
goto v_reusejp_2098_;
}
v_reusejp_2098_:
{
return v___x_2099_;
}
}
}
}
else
{
lean_object* v___x_2102_; lean_object* v___x_2103_; 
lean_dec(v___x_1960_);
lean_dec_ref(v_type_1958_);
lean_dec(v_levelParams_1957_);
lean_dec(v_name_1956_);
lean_dec(v___x_1952_);
lean_dec_ref(v_val_1951_);
lean_dec(v_indName_1942_);
v___x_2102_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__2, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__2_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__2);
v___x_2103_ = l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v___x_2102_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_);
return v___x_2103_;
}
}
else
{
lean_object* v_a_2104_; lean_object* v___x_2106_; uint8_t v_isShared_2107_; uint8_t v_isSharedCheck_2111_; 
lean_dec(v___x_1952_);
lean_dec_ref(v_val_1951_);
lean_dec(v_indName_1942_);
v_a_2104_ = lean_ctor_get(v___x_1954_, 0);
v_isSharedCheck_2111_ = !lean_is_exclusive(v___x_1954_);
if (v_isSharedCheck_2111_ == 0)
{
v___x_2106_ = v___x_1954_;
v_isShared_2107_ = v_isSharedCheck_2111_;
goto v_resetjp_2105_;
}
else
{
lean_inc(v_a_2104_);
lean_dec(v___x_1954_);
v___x_2106_ = lean_box(0);
v_isShared_2107_ = v_isSharedCheck_2111_;
goto v_resetjp_2105_;
}
v_resetjp_2105_:
{
lean_object* v___x_2109_; 
if (v_isShared_2107_ == 0)
{
v___x_2109_ = v___x_2106_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2110_; 
v_reuseFailAlloc_2110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2110_, 0, v_a_2104_);
v___x_2109_ = v_reuseFailAlloc_2110_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
return v___x_2109_;
}
}
}
}
else
{
lean_object* v___x_2112_; lean_object* v___x_2113_; 
lean_dec(v_a_1950_);
lean_dec(v_indName_1942_);
v___x_2112_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__3, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__3_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__3);
v___x_2113_ = l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v___x_2112_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_);
return v___x_2113_;
}
}
else
{
lean_object* v_a_2114_; lean_object* v___x_2116_; uint8_t v_isShared_2117_; uint8_t v_isSharedCheck_2121_; 
lean_dec(v_indName_1942_);
v_a_2114_ = lean_ctor_get(v___x_1949_, 0);
v_isSharedCheck_2121_ = !lean_is_exclusive(v___x_1949_);
if (v_isSharedCheck_2121_ == 0)
{
v___x_2116_ = v___x_1949_;
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
else
{
lean_inc(v_a_2114_);
lean_dec(v___x_1949_);
v___x_2116_ = lean_box(0);
v_isShared_2117_ = v_isSharedCheck_2121_;
goto v_resetjp_2115_;
}
v_resetjp_2115_:
{
lean_object* v___x_2119_; 
if (v_isShared_2117_ == 0)
{
v___x_2119_ = v___x_2116_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2120_; 
v_reuseFailAlloc_2120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2120_, 0, v_a_2114_);
v___x_2119_ = v_reuseFailAlloc_2120_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
return v___x_2119_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___boxed(lean_object* v_indName_2122_, lean_object* v_a_2123_, lean_object* v_a_2124_, lean_object* v_a_2125_, lean_object* v_a_2126_, lean_object* v_a_2127_){
_start:
{
lean_object* v_res_2128_; 
v_res_2128_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim(v_indName_2122_, v_a_2123_, v_a_2124_, v_a_2125_, v_a_2126_);
lean_dec(v_a_2126_);
lean_dec_ref(v_a_2125_);
lean_dec(v_a_2124_);
lean_dec_ref(v_a_2123_);
return v_res_2128_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1(lean_object* v___x_2129_, lean_object* v_k_2130_, lean_object* v_ctorIdx_2131_, lean_object* v_tail_2132_, lean_object* v___x_2133_, lean_object* v_as_2134_, size_t v_sz_2135_, size_t v_i_2136_, lean_object* v_bs_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_){
_start:
{
lean_object* v___x_2143_; 
v___x_2143_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg(v___x_2129_, v_k_2130_, v_ctorIdx_2131_, v_tail_2132_, v___x_2133_, v_sz_2135_, v_i_2136_, v_bs_2137_, v___y_2138_, v___y_2139_, v___y_2140_, v___y_2141_);
return v___x_2143_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___boxed(lean_object* v___x_2144_, lean_object* v_k_2145_, lean_object* v_ctorIdx_2146_, lean_object* v_tail_2147_, lean_object* v___x_2148_, lean_object* v_as_2149_, lean_object* v_sz_2150_, lean_object* v_i_2151_, lean_object* v_bs_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
size_t v_sz_boxed_2158_; size_t v_i_boxed_2159_; lean_object* v_res_2160_; 
v_sz_boxed_2158_ = lean_unbox_usize(v_sz_2150_);
lean_dec(v_sz_2150_);
v_i_boxed_2159_ = lean_unbox_usize(v_i_2151_);
lean_dec(v_i_2151_);
v_res_2160_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1(v___x_2144_, v_k_2145_, v_ctorIdx_2146_, v_tail_2147_, v___x_2148_, v_as_2149_, v_sz_boxed_2158_, v_i_boxed_2159_, v_bs_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
lean_dec(v___y_2154_);
lean_dec_ref(v___y_2153_);
lean_dec_ref(v_as_2149_);
lean_dec_ref(v___x_2148_);
return v_res_2160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1(lean_object* v___x_2161_, lean_object* v___x_2162_, lean_object* v___x_2163_, lean_object* v___x_2164_, lean_object* v___x_2165_, lean_object* v___x_2166_, lean_object* v___x_2167_, lean_object* v___f_2168_, lean_object* v___x_2169_, lean_object* v___y_2170_, uint8_t v___x_2171_, lean_object* v_h_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_){
_start:
{
lean_object* v___x_2178_; lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; 
lean_inc(v___x_2162_);
v___x_2178_ = l_Lean_mkConst(v___x_2161_, v___x_2162_);
v___x_2179_ = l_Lean_mkAppN(v___x_2178_, v___x_2163_);
lean_inc_ref(v___x_2164_);
v___x_2180_ = l_Lean_Expr_app___override(v___x_2179_, v___x_2164_);
lean_inc_ref(v___x_2165_);
v___x_2181_ = l_Lean_Expr_app___override(v___x_2180_, v___x_2165_);
v___x_2182_ = l_Lean_mkAppN(v___x_2181_, v___x_2166_);
lean_inc_ref(v_h_2172_);
v___x_2183_ = l_Lean_Meta_mkEqSymm(v_h_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_);
if (lean_obj_tag(v___x_2183_) == 0)
{
lean_object* v_a_2184_; lean_object* v___x_2185_; lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; 
v_a_2184_ = lean_ctor_get(v___x_2183_, 0);
lean_inc(v_a_2184_);
lean_dec_ref_known(v___x_2183_, 1);
v___x_2185_ = l_Lean_Expr_app___override(v___x_2182_, v_a_2184_);
v___x_2186_ = l_Lean_mkConst(v___x_2167_, v___x_2162_);
lean_inc_ref(v___x_2164_);
lean_inc_ref(v___x_2163_);
v___x_2187_ = lean_array_push(v___x_2163_, v___x_2164_);
v___x_2188_ = lean_array_push(v___x_2187_, v___x_2165_);
v___x_2189_ = l_Lean_mkAppN(v___x_2186_, v___x_2188_);
lean_dec_ref(v___x_2188_);
v___x_2190_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp(v___x_2189_, v___f_2168_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_);
if (lean_obj_tag(v___x_2190_) == 0)
{
lean_object* v_a_2191_; lean_object* v___x_2192_; lean_object* v___x_2193_; lean_object* v___x_2194_; lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; lean_object* v___x_2201_; uint8_t v___x_2202_; uint8_t v___x_2203_; lean_object* v___x_2204_; 
v_a_2191_ = lean_ctor_get(v___x_2190_, 0);
lean_inc(v_a_2191_);
lean_dec_ref_known(v___x_2190_, 1);
v___x_2192_ = l_Lean_Expr_app___override(v___x_2185_, v_a_2191_);
v___x_2193_ = lean_mk_empty_array_with_capacity(v___x_2169_);
v___x_2194_ = lean_array_push(v___x_2193_, v___x_2164_);
v___x_2195_ = l_Array_append___redArg(v___x_2163_, v___x_2194_);
lean_dec_ref(v___x_2194_);
v___x_2196_ = l_Array_append___redArg(v___x_2195_, v___x_2166_);
v___x_2197_ = lean_unsigned_to_nat(2u);
v___x_2198_ = lean_mk_empty_array_with_capacity(v___x_2197_);
v___x_2199_ = lean_array_push(v___x_2198_, v_h_2172_);
v___x_2200_ = lean_array_push(v___x_2199_, v___y_2170_);
v___x_2201_ = l_Array_append___redArg(v___x_2196_, v___x_2200_);
lean_dec_ref(v___x_2200_);
v___x_2202_ = 0;
v___x_2203_ = 1;
v___x_2204_ = l_Lean_Meta_mkLambdaFVars(v___x_2201_, v___x_2192_, v___x_2202_, v___x_2171_, v___x_2202_, v___x_2171_, v___x_2203_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_);
lean_dec_ref(v___x_2201_);
return v___x_2204_;
}
else
{
lean_dec_ref(v___x_2185_);
lean_dec_ref(v_h_2172_);
lean_dec_ref(v___y_2170_);
lean_dec_ref(v___x_2164_);
lean_dec_ref(v___x_2163_);
return v___x_2190_;
}
}
else
{
lean_dec_ref(v___x_2182_);
lean_dec_ref(v_h_2172_);
lean_dec_ref(v___y_2170_);
lean_dec_ref(v___f_2168_);
lean_dec(v___x_2167_);
lean_dec_ref(v___x_2165_);
lean_dec_ref(v___x_2164_);
lean_dec_ref(v___x_2163_);
lean_dec(v___x_2162_);
return v___x_2183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1___boxed(lean_object** _args){
lean_object* v___x_2205_ = _args[0];
lean_object* v___x_2206_ = _args[1];
lean_object* v___x_2207_ = _args[2];
lean_object* v___x_2208_ = _args[3];
lean_object* v___x_2209_ = _args[4];
lean_object* v___x_2210_ = _args[5];
lean_object* v___x_2211_ = _args[6];
lean_object* v___f_2212_ = _args[7];
lean_object* v___x_2213_ = _args[8];
lean_object* v___y_2214_ = _args[9];
lean_object* v___x_2215_ = _args[10];
lean_object* v_h_2216_ = _args[11];
lean_object* v___y_2217_ = _args[12];
lean_object* v___y_2218_ = _args[13];
lean_object* v___y_2219_ = _args[14];
lean_object* v___y_2220_ = _args[15];
lean_object* v___y_2221_ = _args[16];
_start:
{
uint8_t v___x_11418__boxed_2222_; lean_object* v_res_2223_; 
v___x_11418__boxed_2222_ = lean_unbox(v___x_2215_);
v_res_2223_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1(v___x_2205_, v___x_2206_, v___x_2207_, v___x_2208_, v___x_2209_, v___x_2210_, v___x_2211_, v___f_2212_, v___x_2213_, v___y_2214_, v___x_11418__boxed_2222_, v_h_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_);
lean_dec(v___y_2220_);
lean_dec_ref(v___y_2219_);
lean_dec(v___y_2218_);
lean_dec_ref(v___y_2217_);
lean_dec(v___x_2213_);
lean_dec_ref(v___x_2210_);
return v_res_2223_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0(lean_object* v___y_2224_, lean_object* v_x_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_){
_start:
{
lean_object* v___x_2231_; 
v___x_2231_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2231_, 0, v___y_2224_);
return v___x_2231_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0___boxed(lean_object* v___y_2232_, lean_object* v_x_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_){
_start:
{
lean_object* v_res_2239_; 
v_res_2239_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0(v___y_2232_, v_x_2233_, v___y_2234_, v___y_2235_, v___y_2236_, v___y_2237_);
lean_dec(v___y_2237_);
lean_dec_ref(v___y_2236_);
lean_dec(v___y_2235_);
lean_dec_ref(v___y_2234_);
lean_dec_ref(v_x_2233_);
return v_res_2239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2(lean_object* v___x_2240_, lean_object* v_numParams_2241_, lean_object* v___x_2242_, lean_object* v___x_2243_, lean_object* v_numIndices_2244_, lean_object* v_indName_2245_, lean_object* v_tail_2246_, lean_object* v_i_2247_, lean_object* v___x_2248_, lean_object* v___x_2249_, lean_object* v___x_2250_, uint8_t v___x_2251_, lean_object* v_xs_2252_, lean_object* v_x_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_){
_start:
{
lean_object* v___x_2259_; lean_object* v___x_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___x_2266_; lean_object* v___x_2267_; lean_object* v_start_2268_; lean_object* v_stop_2269_; lean_object* v___x_2270_; lean_object* v___x_2271_; lean_object* v___x_2272_; lean_object* v___y_2274_; lean_object* v___x_2287_; uint8_t v___x_2288_; 
lean_inc(v_numParams_2241_);
lean_inc_ref_n(v_xs_2252_, 2);
v___x_2259_ = l_Array_toSubarray___redArg(v_xs_2252_, v___x_2240_, v_numParams_2241_);
v___x_2260_ = lean_array_get(v___x_2242_, v_xs_2252_, v_numParams_2241_);
v___x_2261_ = lean_nat_add(v_numParams_2241_, v___x_2243_);
lean_dec(v_numParams_2241_);
v___x_2262_ = lean_nat_add(v___x_2261_, v_numIndices_2244_);
lean_inc(v___x_2262_);
v___x_2263_ = l_Array_toSubarray___redArg(v_xs_2252_, v___x_2261_, v___x_2262_);
v___x_2264_ = lean_array_get(v___x_2242_, v_xs_2252_, v___x_2262_);
v___x_2265_ = lean_nat_add(v___x_2262_, v___x_2243_);
lean_dec(v___x_2262_);
v___x_2266_ = lean_array_get_size(v_xs_2252_);
v___x_2267_ = l_Array_toSubarray___redArg(v_xs_2252_, v___x_2265_, v___x_2266_);
v_start_2268_ = lean_ctor_get(v___x_2267_, 1);
v_stop_2269_ = lean_ctor_get(v___x_2267_, 2);
v___x_2270_ = l_Subarray_copy___redArg(v___x_2259_);
v___x_2271_ = l_Subarray_copy___redArg(v___x_2263_);
v___x_2272_ = lean_array_push(v___x_2271_, v___x_2264_);
v___x_2287_ = lean_nat_sub(v_stop_2269_, v_start_2268_);
v___x_2288_ = lean_nat_dec_lt(v_i_2247_, v___x_2287_);
lean_dec(v___x_2287_);
if (v___x_2288_ == 0)
{
lean_object* v___x_2289_; 
lean_dec_ref(v___x_2267_);
v___x_2289_ = l_outOfBounds___redArg(v___x_2242_);
v___y_2274_ = v___x_2289_;
goto v___jp_2273_;
}
else
{
lean_object* v___x_2290_; 
v___x_2290_ = l_Subarray_get___redArg(v___x_2267_, v_i_2247_);
lean_dec_ref(v___x_2267_);
v___y_2274_ = v___x_2290_;
goto v___jp_2273_;
}
v___jp_2273_:
{
lean_object* v___f_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; lean_object* v___x_2280_; lean_object* v___x_2281_; lean_object* v___f_2282_; lean_object* v___x_2283_; 
lean_inc_ref(v___y_2274_);
v___f_2275_ = lean_alloc_closure((void*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_2275_, 0, v___y_2274_);
v___x_2276_ = l_Lean_mkCtorIdxName(v_indName_2245_);
v___x_2277_ = l_Lean_mkConst(v___x_2276_, v_tail_2246_);
lean_inc_ref(v___x_2270_);
v___x_2278_ = l_Array_append___redArg(v___x_2270_, v___x_2272_);
v___x_2279_ = l_Lean_mkAppN(v___x_2277_, v___x_2278_);
lean_dec_ref(v___x_2278_);
v___x_2280_ = l_Lean_mkRawNatLit(v_i_2247_);
v___x_2281_ = lean_box(v___x_2251_);
lean_inc_ref(v___x_2280_);
v___f_2282_ = lean_alloc_closure((void*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__1___boxed), 17, 11);
lean_closure_set(v___f_2282_, 0, v___x_2248_);
lean_closure_set(v___f_2282_, 1, v___x_2249_);
lean_closure_set(v___f_2282_, 2, v___x_2270_);
lean_closure_set(v___f_2282_, 3, v___x_2260_);
lean_closure_set(v___f_2282_, 4, v___x_2280_);
lean_closure_set(v___f_2282_, 5, v___x_2272_);
lean_closure_set(v___f_2282_, 6, v___x_2250_);
lean_closure_set(v___f_2282_, 7, v___f_2275_);
lean_closure_set(v___f_2282_, 8, v___x_2243_);
lean_closure_set(v___f_2282_, 9, v___y_2274_);
lean_closure_set(v___f_2282_, 10, v___x_2281_);
v___x_2283_ = l_Lean_Meta_mkEq(v___x_2279_, v___x_2280_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_);
if (lean_obj_tag(v___x_2283_) == 0)
{
lean_object* v_a_2284_; lean_object* v___x_2285_; lean_object* v___x_2286_; 
v_a_2284_ = lean_ctor_get(v___x_2283_, 0);
lean_inc(v_a_2284_);
lean_dec_ref_known(v___x_2283_, 1);
v___x_2285_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___closed__1));
v___x_2286_ = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__2___redArg(v___x_2285_, v_a_2284_, v___f_2282_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_);
return v___x_2286_;
}
else
{
lean_dec_ref(v___f_2282_);
return v___x_2283_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2___boxed(lean_object** _args){
lean_object* v___x_2291_ = _args[0];
lean_object* v_numParams_2292_ = _args[1];
lean_object* v___x_2293_ = _args[2];
lean_object* v___x_2294_ = _args[3];
lean_object* v_numIndices_2295_ = _args[4];
lean_object* v_indName_2296_ = _args[5];
lean_object* v_tail_2297_ = _args[6];
lean_object* v_i_2298_ = _args[7];
lean_object* v___x_2299_ = _args[8];
lean_object* v___x_2300_ = _args[9];
lean_object* v___x_2301_ = _args[10];
lean_object* v___x_2302_ = _args[11];
lean_object* v_xs_2303_ = _args[12];
lean_object* v_x_2304_ = _args[13];
lean_object* v___y_2305_ = _args[14];
lean_object* v___y_2306_ = _args[15];
lean_object* v___y_2307_ = _args[16];
lean_object* v___y_2308_ = _args[17];
lean_object* v___y_2309_ = _args[18];
_start:
{
uint8_t v___x_11545__boxed_2310_; lean_object* v_res_2311_; 
v___x_11545__boxed_2310_ = lean_unbox(v___x_2302_);
v_res_2311_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2(v___x_2291_, v_numParams_2292_, v___x_2293_, v___x_2294_, v_numIndices_2295_, v_indName_2296_, v_tail_2297_, v_i_2298_, v___x_2299_, v___x_2300_, v___x_2301_, v___x_11545__boxed_2310_, v_xs_2303_, v_x_2304_, v___y_2305_, v___y_2306_, v___y_2307_, v___y_2308_);
lean_dec(v___y_2308_);
lean_dec_ref(v___y_2307_);
lean_dec(v___y_2306_);
lean_dec_ref(v___y_2305_);
lean_dec_ref(v_x_2304_);
lean_dec(v_numIndices_2295_);
lean_dec_ref(v___x_2293_);
return v_res_2311_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2313_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__0));
v___x_2314_ = l_Lean_stringToMessageData(v___x_2313_);
return v___x_2314_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_2316_; lean_object* v___x_2317_; 
v___x_2316_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__2));
v___x_2317_ = l_Lean_stringToMessageData(v___x_2316_);
return v___x_2317_;
}
}
static lean_object* _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_2319_; lean_object* v___x_2320_; 
v___x_2319_ = ((lean_object*)(l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__4));
v___x_2320_ = l_Lean_stringToMessageData(v___x_2319_);
return v___x_2320_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg(lean_object* v_attrName_2321_, lean_object* v_declName_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_){
_start:
{
lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; uint8_t v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; 
v___x_2328_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1);
v___x_2329_ = l_Lean_MessageData_ofName(v_attrName_2321_);
v___x_2330_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2330_, 0, v___x_2328_);
lean_ctor_set(v___x_2330_, 1, v___x_2329_);
v___x_2331_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3);
v___x_2332_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2332_, 0, v___x_2330_);
lean_ctor_set(v___x_2332_, 1, v___x_2331_);
v___x_2333_ = 0;
v___x_2334_ = l_Lean_MessageData_ofConstName(v_declName_2322_, v___x_2333_);
v___x_2335_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2335_, 0, v___x_2332_);
lean_ctor_set(v___x_2335_, 1, v___x_2334_);
v___x_2336_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__5, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__5_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__5);
v___x_2337_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2337_, 0, v___x_2335_);
lean_ctor_set(v___x_2337_, 1, v___x_2336_);
v___x_2338_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v___x_2337_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_);
return v___x_2338_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___boxed(lean_object* v_attrName_2339_, lean_object* v_declName_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_){
_start:
{
lean_object* v_res_2346_; 
v_res_2346_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg(v_attrName_2339_, v_declName_2340_, v___y_2341_, v___y_2342_, v___y_2343_, v___y_2344_);
lean_dec(v___y_2344_);
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2342_);
lean_dec_ref(v___y_2341_);
return v_res_2346_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_2348_; lean_object* v___x_2349_; 
v___x_2348_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__0));
v___x_2349_ = l_Lean_stringToMessageData(v___x_2348_);
return v___x_2349_;
}
}
static lean_object* _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2351_ = ((lean_object*)(l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__2));
v___x_2352_ = l_Lean_stringToMessageData(v___x_2351_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg(lean_object* v_attrName_2353_, lean_object* v_declName_2354_, lean_object* v_asyncPrefix_x3f_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_){
_start:
{
lean_object* v___y_2362_; 
if (lean_obj_tag(v_asyncPrefix_x3f_2355_) == 0)
{
lean_object* v___x_2375_; 
v___x_2375_ = l_Lean_MessageData_nil;
v___y_2362_ = v___x_2375_;
goto v___jp_2361_;
}
else
{
lean_object* v_val_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; lean_object* v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; 
v_val_2376_ = lean_ctor_get(v_asyncPrefix_x3f_2355_, 0);
lean_inc(v_val_2376_);
lean_dec_ref_known(v_asyncPrefix_x3f_2355_, 1);
v___x_2377_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__3);
v___x_2378_ = l_Lean_MessageData_ofName(v_val_2376_);
v___x_2379_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2379_, 0, v___x_2377_);
lean_ctor_set(v___x_2379_, 1, v___x_2378_);
v___x_2380_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3);
v___x_2381_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2381_, 0, v___x_2379_);
lean_ctor_set(v___x_2381_, 1, v___x_2380_);
v___y_2362_ = v___x_2381_;
goto v___jp_2361_;
}
v___jp_2361_:
{
lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; uint8_t v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; lean_object* v___x_2371_; lean_object* v___x_2372_; lean_object* v___x_2373_; lean_object* v___x_2374_; 
v___x_2363_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__1);
v___x_2364_ = l_Lean_MessageData_ofName(v_attrName_2353_);
v___x_2365_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2365_, 0, v___x_2363_);
lean_ctor_set(v___x_2365_, 1, v___x_2364_);
v___x_2366_ = lean_obj_once(&l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3, &l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg___closed__3);
v___x_2367_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2367_, 0, v___x_2365_);
lean_ctor_set(v___x_2367_, 1, v___x_2366_);
v___x_2368_ = 0;
v___x_2369_ = l_Lean_MessageData_ofConstName(v_declName_2354_, v___x_2368_);
v___x_2370_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2370_, 0, v___x_2367_);
lean_ctor_set(v___x_2370_, 1, v___x_2369_);
v___x_2371_ = lean_obj_once(&l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1, &l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1_once, _init_l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___closed__1);
v___x_2372_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2372_, 0, v___x_2370_);
lean_ctor_set(v___x_2372_, 1, v___x_2371_);
v___x_2373_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2373_, 0, v___x_2372_);
lean_ctor_set(v___x_2373_, 1, v___y_2362_);
v___x_2374_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v___x_2373_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_);
return v___x_2374_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg___boxed(lean_object* v_attrName_2382_, lean_object* v_declName_2383_, lean_object* v_asyncPrefix_x3f_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_){
_start:
{
lean_object* v_res_2390_; 
v_res_2390_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg(v_attrName_2382_, v_declName_2383_, v_asyncPrefix_x3f_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_);
lean_dec(v___y_2388_);
lean_dec_ref(v___y_2387_);
lean_dec(v___y_2386_);
lean_dec_ref(v___y_2385_);
return v_res_2390_;
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0___lam__0(lean_object* v_addEntryFn_2391_, lean_object* v_decl_2392_, lean_object* v_s_2393_){
_start:
{
lean_object* v_importedEntries_2394_; lean_object* v_state_2395_; lean_object* v___x_2397_; uint8_t v_isShared_2398_; uint8_t v_isSharedCheck_2403_; 
v_importedEntries_2394_ = lean_ctor_get(v_s_2393_, 0);
v_state_2395_ = lean_ctor_get(v_s_2393_, 1);
v_isSharedCheck_2403_ = !lean_is_exclusive(v_s_2393_);
if (v_isSharedCheck_2403_ == 0)
{
v___x_2397_ = v_s_2393_;
v_isShared_2398_ = v_isSharedCheck_2403_;
goto v_resetjp_2396_;
}
else
{
lean_inc(v_state_2395_);
lean_inc(v_importedEntries_2394_);
lean_dec(v_s_2393_);
v___x_2397_ = lean_box(0);
v_isShared_2398_ = v_isSharedCheck_2403_;
goto v_resetjp_2396_;
}
v_resetjp_2396_:
{
lean_object* v_state_2399_; lean_object* v___x_2401_; 
v_state_2399_ = lean_apply_2(v_addEntryFn_2391_, v_state_2395_, v_decl_2392_);
if (v_isShared_2398_ == 0)
{
lean_ctor_set(v___x_2397_, 1, v_state_2399_);
v___x_2401_ = v___x_2397_;
goto v_reusejp_2400_;
}
else
{
lean_object* v_reuseFailAlloc_2402_; 
v_reuseFailAlloc_2402_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2402_, 0, v_importedEntries_2394_);
lean_ctor_set(v_reuseFailAlloc_2402_, 1, v_state_2399_);
v___x_2401_ = v_reuseFailAlloc_2402_;
goto v_reusejp_2400_;
}
v_reusejp_2400_:
{
return v___x_2401_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0(lean_object* v_attr_2404_, lean_object* v_decl_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_){
_start:
{
lean_object* v___y_2412_; lean_object* v___y_2413_; lean_object* v___y_2414_; lean_object* v___y_2415_; lean_object* v___y_2416_; lean_object* v___y_2417_; lean_object* v___y_2418_; lean_object* v___y_2419_; lean_object* v___y_2420_; lean_object* v___y_2421_; lean_object* v___y_2422_; lean_object* v___y_2444_; lean_object* v___y_2445_; lean_object* v___x_2466_; lean_object* v_env_2467_; lean_object* v___y_2469_; lean_object* v___y_2470_; lean_object* v___y_2471_; lean_object* v___y_2472_; lean_object* v___x_2482_; 
v___x_2466_ = lean_st_ref_get(v___y_2409_);
v_env_2467_ = lean_ctor_get(v___x_2466_, 0);
lean_inc_ref(v_env_2467_);
lean_dec(v___x_2466_);
v___x_2482_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2467_, v_decl_2405_);
if (lean_obj_tag(v___x_2482_) == 0)
{
v___y_2469_ = v___y_2406_;
v___y_2470_ = v___y_2407_;
v___y_2471_ = v___y_2408_;
v___y_2472_ = v___y_2409_;
goto v___jp_2468_;
}
else
{
lean_object* v_attr_2483_; lean_object* v_toAttributeImplCore_2484_; lean_object* v_name_2485_; lean_object* v___x_2486_; 
lean_dec_ref_known(v___x_2482_, 1);
lean_dec_ref(v_env_2467_);
v_attr_2483_ = lean_ctor_get(v_attr_2404_, 0);
lean_inc_ref(v_attr_2483_);
lean_dec_ref(v_attr_2404_);
v_toAttributeImplCore_2484_ = lean_ctor_get(v_attr_2483_, 0);
lean_inc_ref(v_toAttributeImplCore_2484_);
lean_dec_ref(v_attr_2483_);
v_name_2485_ = lean_ctor_get(v_toAttributeImplCore_2484_, 1);
lean_inc(v_name_2485_);
lean_dec_ref(v_toAttributeImplCore_2484_);
v___x_2486_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg(v_name_2485_, v_decl_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_);
return v___x_2486_;
}
v___jp_2411_:
{
lean_object* v___x_2423_; lean_object* v___x_2424_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v_mctx_2427_; lean_object* v_zetaDeltaFVarIds_2428_; lean_object* v_postponed_2429_; lean_object* v_diag_2430_; lean_object* v___x_2432_; uint8_t v_isShared_2433_; uint8_t v_isSharedCheck_2441_; 
v___x_2423_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
v___x_2424_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2424_, 0, v___y_2422_);
lean_ctor_set(v___x_2424_, 1, v___y_2416_);
lean_ctor_set(v___x_2424_, 2, v___y_2419_);
lean_ctor_set(v___x_2424_, 3, v___y_2412_);
lean_ctor_set(v___x_2424_, 4, v___y_2417_);
lean_ctor_set(v___x_2424_, 5, v___x_2423_);
lean_ctor_set(v___x_2424_, 6, v___y_2421_);
lean_ctor_set(v___x_2424_, 7, v___y_2414_);
lean_ctor_set(v___x_2424_, 8, v___y_2413_);
lean_ctor_set(v___x_2424_, 9, v___y_2415_);
v___x_2425_ = lean_st_ref_put(v___y_2420_, v___x_2424_);
v___x_2426_ = lean_st_ref_take(v___y_2418_);
v_mctx_2427_ = lean_ctor_get(v___x_2426_, 0);
v_zetaDeltaFVarIds_2428_ = lean_ctor_get(v___x_2426_, 2);
v_postponed_2429_ = lean_ctor_get(v___x_2426_, 3);
v_diag_2430_ = lean_ctor_get(v___x_2426_, 4);
v_isSharedCheck_2441_ = !lean_is_exclusive(v___x_2426_);
if (v_isSharedCheck_2441_ == 0)
{
lean_object* v_unused_2442_; 
v_unused_2442_ = lean_ctor_get(v___x_2426_, 1);
lean_dec(v_unused_2442_);
v___x_2432_ = v___x_2426_;
v_isShared_2433_ = v_isSharedCheck_2441_;
goto v_resetjp_2431_;
}
else
{
lean_inc(v_diag_2430_);
lean_inc(v_postponed_2429_);
lean_inc(v_zetaDeltaFVarIds_2428_);
lean_inc(v_mctx_2427_);
lean_dec(v___x_2426_);
v___x_2432_ = lean_box(0);
v_isShared_2433_ = v_isSharedCheck_2441_;
goto v_resetjp_2431_;
}
v_resetjp_2431_:
{
lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2437_; 
v___x_2434_ = lean_box(0);
v___x_2435_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_2433_ == 0)
{
lean_ctor_set(v___x_2432_, 1, v___x_2435_);
v___x_2437_ = v___x_2432_;
goto v_reusejp_2436_;
}
else
{
lean_object* v_reuseFailAlloc_2440_; 
v_reuseFailAlloc_2440_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2440_, 0, v_mctx_2427_);
lean_ctor_set(v_reuseFailAlloc_2440_, 1, v___x_2435_);
lean_ctor_set(v_reuseFailAlloc_2440_, 2, v_zetaDeltaFVarIds_2428_);
lean_ctor_set(v_reuseFailAlloc_2440_, 3, v_postponed_2429_);
lean_ctor_set(v_reuseFailAlloc_2440_, 4, v_diag_2430_);
v___x_2437_ = v_reuseFailAlloc_2440_;
goto v_reusejp_2436_;
}
v_reusejp_2436_:
{
lean_object* v___x_2438_; lean_object* v___x_2439_; 
v___x_2438_ = lean_st_ref_put(v___y_2418_, v___x_2437_);
v___x_2439_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2439_, 0, v___x_2434_);
return v___x_2439_;
}
}
}
v___jp_2443_:
{
lean_object* v___x_2446_; lean_object* v_ext_2447_; lean_object* v_toEnvExtension_2448_; lean_object* v_env_2449_; lean_object* v_nextMacroScope_2450_; lean_object* v_ngen_2451_; lean_object* v_auxDeclNGen_2452_; lean_object* v_traceState_2453_; lean_object* v_recordedDeps_2454_; lean_object* v_messages_2455_; lean_object* v_infoState_2456_; lean_object* v_snapshotTasks_2457_; lean_object* v_addEntryFn_2458_; lean_object* v_asyncMode_2459_; uint8_t v_logWrites_2460_; lean_object* v___f_2461_; uint8_t v___x_2462_; 
v___x_2446_ = lean_st_ref_take(v___y_2445_);
v_ext_2447_ = lean_ctor_get(v_attr_2404_, 1);
lean_inc_ref(v_ext_2447_);
lean_dec_ref(v_attr_2404_);
v_toEnvExtension_2448_ = lean_ctor_get(v_ext_2447_, 0);
lean_inc_ref(v_toEnvExtension_2448_);
v_env_2449_ = lean_ctor_get(v___x_2446_, 0);
lean_inc_ref(v_env_2449_);
v_nextMacroScope_2450_ = lean_ctor_get(v___x_2446_, 1);
lean_inc(v_nextMacroScope_2450_);
v_ngen_2451_ = lean_ctor_get(v___x_2446_, 2);
lean_inc_ref(v_ngen_2451_);
v_auxDeclNGen_2452_ = lean_ctor_get(v___x_2446_, 3);
lean_inc_ref(v_auxDeclNGen_2452_);
v_traceState_2453_ = lean_ctor_get(v___x_2446_, 4);
lean_inc_ref(v_traceState_2453_);
v_recordedDeps_2454_ = lean_ctor_get(v___x_2446_, 6);
lean_inc_ref(v_recordedDeps_2454_);
v_messages_2455_ = lean_ctor_get(v___x_2446_, 7);
lean_inc_ref(v_messages_2455_);
v_infoState_2456_ = lean_ctor_get(v___x_2446_, 8);
lean_inc_ref(v_infoState_2456_);
v_snapshotTasks_2457_ = lean_ctor_get(v___x_2446_, 9);
lean_inc_ref(v_snapshotTasks_2457_);
lean_dec(v___x_2446_);
v_addEntryFn_2458_ = lean_ctor_get(v_ext_2447_, 3);
lean_inc(v_addEntryFn_2458_);
lean_dec_ref(v_ext_2447_);
v_asyncMode_2459_ = lean_ctor_get(v_toEnvExtension_2448_, 2);
lean_inc(v_asyncMode_2459_);
v_logWrites_2460_ = lean_ctor_get_uint8(v_toEnvExtension_2448_, sizeof(void*)*6);
lean_inc(v_decl_2405_);
v___f_2461_ = lean_alloc_closure((void*)(l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0___lam__0), 3, 2);
lean_closure_set(v___f_2461_, 0, v_addEntryFn_2458_);
lean_closure_set(v___f_2461_, 1, v_decl_2405_);
v___x_2462_ = 1;
if (v_logWrites_2460_ == 0)
{
lean_object* v___x_2463_; 
v___x_2463_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2448_, v_env_2449_, v___f_2461_, v_asyncMode_2459_, v_decl_2405_, v___x_2462_);
lean_dec(v_asyncMode_2459_);
v___y_2412_ = v_auxDeclNGen_2452_;
v___y_2413_ = v_infoState_2456_;
v___y_2414_ = v_messages_2455_;
v___y_2415_ = v_snapshotTasks_2457_;
v___y_2416_ = v_nextMacroScope_2450_;
v___y_2417_ = v_traceState_2453_;
v___y_2418_ = v___y_2444_;
v___y_2419_ = v_ngen_2451_;
v___y_2420_ = v___y_2445_;
v___y_2421_ = v_recordedDeps_2454_;
v___y_2422_ = v___x_2463_;
goto v___jp_2411_;
}
else
{
lean_object* v___x_2464_; lean_object* v___x_2465_; 
lean_inc_ref(v_toEnvExtension_2448_);
v___x_2464_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2448_, v_env_2449_);
lean_dec_ref(v_env_2449_);
v___x_2465_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2448_, v___x_2464_, v___f_2461_, v_asyncMode_2459_, v_decl_2405_, v___x_2462_);
lean_dec(v_asyncMode_2459_);
v___y_2412_ = v_auxDeclNGen_2452_;
v___y_2413_ = v_infoState_2456_;
v___y_2414_ = v_messages_2455_;
v___y_2415_ = v_snapshotTasks_2457_;
v___y_2416_ = v_nextMacroScope_2450_;
v___y_2417_ = v_traceState_2453_;
v___y_2418_ = v___y_2444_;
v___y_2419_ = v_ngen_2451_;
v___y_2420_ = v___y_2445_;
v___y_2421_ = v_recordedDeps_2454_;
v___y_2422_ = v___x_2465_;
goto v___jp_2411_;
}
}
v___jp_2468_:
{
lean_object* v_ext_2473_; lean_object* v_toEnvExtension_2474_; lean_object* v_attr_2475_; lean_object* v_asyncMode_2476_; uint8_t v___x_2477_; 
v_ext_2473_ = lean_ctor_get(v_attr_2404_, 1);
v_toEnvExtension_2474_ = lean_ctor_get(v_ext_2473_, 0);
v_attr_2475_ = lean_ctor_get(v_attr_2404_, 0);
v_asyncMode_2476_ = lean_ctor_get(v_toEnvExtension_2474_, 2);
lean_inc(v_decl_2405_);
lean_inc_ref(v_env_2467_);
v___x_2477_ = l_Lean_EnvExtension_asyncMayModify___redArg(v_env_2467_, v_decl_2405_, v_asyncMode_2476_);
if (v___x_2477_ == 0)
{
lean_object* v_toAttributeImplCore_2478_; lean_object* v_name_2479_; lean_object* v___x_2480_; lean_object* v___x_2481_; 
lean_inc_ref(v_attr_2475_);
lean_dec_ref(v_attr_2404_);
v_toAttributeImplCore_2478_ = lean_ctor_get(v_attr_2475_, 0);
lean_inc_ref(v_toAttributeImplCore_2478_);
lean_dec_ref(v_attr_2475_);
v_name_2479_ = lean_ctor_get(v_toAttributeImplCore_2478_, 1);
lean_inc(v_name_2479_);
lean_dec_ref(v_toAttributeImplCore_2478_);
v___x_2480_ = l_Lean_Environment_asyncPrefix_x3f(v_env_2467_);
v___x_2481_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg(v_name_2479_, v_decl_2405_, v___x_2480_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_);
return v___x_2481_;
}
else
{
lean_dec_ref(v_env_2467_);
v___y_2444_ = v___y_2470_;
v___y_2445_ = v___y_2472_;
goto v___jp_2443_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0___boxed(lean_object* v_attr_2487_, lean_object* v_decl_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_){
_start:
{
lean_object* v_res_2494_; 
v_res_2494_ = l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0(v_attr_2487_, v_decl_2488_, v___y_2489_, v___y_2490_, v___y_2491_, v___y_2492_);
lean_dec(v___y_2492_);
lean_dec_ref(v___y_2491_);
lean_dec(v___y_2490_);
lean_dec_ref(v___y_2489_);
return v_res_2494_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg(lean_object* v_val_2495_, lean_object* v_indName_2496_, lean_object* v_tail_2497_, lean_object* v___x_2498_, lean_object* v___x_2499_, lean_object* v___x_2500_, lean_object* v_a_2501_, lean_object* v_range_2502_, lean_object* v_b_2503_, lean_object* v_i_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_){
_start:
{
lean_object* v_stop_2510_; lean_object* v_step_2511_; uint8_t v___x_2512_; 
v_stop_2510_ = lean_ctor_get(v_range_2502_, 1);
v_step_2511_ = lean_ctor_get(v_range_2502_, 2);
v___x_2512_ = lean_nat_dec_lt(v_i_2504_, v_stop_2510_);
if (v___x_2512_ == 0)
{
lean_object* v___x_2513_; 
lean_dec(v_i_2504_);
lean_dec_ref(v_a_2501_);
lean_dec(v___x_2500_);
lean_dec(v___x_2499_);
lean_dec(v___x_2498_);
lean_dec(v_tail_2497_);
lean_dec(v_indName_2496_);
lean_dec_ref(v_val_2495_);
v___x_2513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2513_, 0, v_b_2503_);
return v___x_2513_;
}
else
{
lean_object* v_numParams_2514_; lean_object* v_numIndices_2515_; lean_object* v_ctors_2516_; lean_object* v_levelParams_2517_; lean_object* v_type_2518_; lean_object* v___x_2519_; lean_object* v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; lean_object* v___f_2525_; lean_object* v___x_2526_; lean_object* v___x_2527_; uint8_t v___x_2528_; lean_object* v___x_2529_; 
v_numParams_2514_ = lean_ctor_get(v_val_2495_, 1);
v_numIndices_2515_ = lean_ctor_get(v_val_2495_, 2);
v_ctors_2516_ = lean_ctor_get(v_val_2495_, 4);
v_levelParams_2517_ = lean_ctor_get(v_a_2501_, 1);
v_type_2518_ = lean_ctor_get(v_a_2501_, 2);
v___x_2519_ = lean_unsigned_to_nat(0u);
v___x_2520_ = l_Lean_instInhabitedExpr;
v___x_2521_ = lean_unsigned_to_nat(1u);
v___x_2522_ = lean_box(0);
v___x_2523_ = lean_box(0);
v___x_2524_ = lean_box(v___x_2512_);
lean_inc(v___x_2500_);
lean_inc(v___x_2499_);
lean_inc(v___x_2498_);
lean_inc_n(v_i_2504_, 2);
lean_inc(v_tail_2497_);
lean_inc_n(v_indName_2496_, 2);
lean_inc(v_numIndices_2515_);
lean_inc(v_numParams_2514_);
v___f_2525_ = lean_alloc_closure((void*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___lam__2___boxed), 19, 12);
lean_closure_set(v___f_2525_, 0, v___x_2519_);
lean_closure_set(v___f_2525_, 1, v_numParams_2514_);
lean_closure_set(v___f_2525_, 2, v___x_2520_);
lean_closure_set(v___f_2525_, 3, v___x_2521_);
lean_closure_set(v___f_2525_, 4, v_numIndices_2515_);
lean_closure_set(v___f_2525_, 5, v_indName_2496_);
lean_closure_set(v___f_2525_, 6, v_tail_2497_);
lean_closure_set(v___f_2525_, 7, v_i_2504_);
lean_closure_set(v___f_2525_, 8, v___x_2498_);
lean_closure_set(v___f_2525_, 9, v___x_2499_);
lean_closure_set(v___f_2525_, 10, v___x_2500_);
lean_closure_set(v___f_2525_, 11, v___x_2524_);
v___x_2526_ = l_List_get_x21Internal___redArg(v___x_2522_, v_ctors_2516_, v_i_2504_);
v___x_2527_ = l_Lean_mkConstructorElimName(v_indName_2496_, v___x_2526_);
v___x_2528_ = 0;
lean_inc_ref(v_type_2518_);
v___x_2529_ = l_Lean_Meta_forallTelescope___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__4___redArg(v_type_2518_, v___f_2525_, v___x_2528_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_);
if (lean_obj_tag(v___x_2529_) == 0)
{
lean_object* v_a_2530_; lean_object* v___x_2531_; 
v_a_2530_ = lean_ctor_get(v___x_2529_, 0);
lean_inc_n(v_a_2530_, 2);
lean_dec_ref_known(v___x_2529_, 1);
v___x_2531_ = lean_infer_type(v_a_2530_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_);
if (lean_obj_tag(v___x_2531_) == 0)
{
lean_object* v_a_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v_a_2535_; lean_object* v___x_2537_; uint8_t v_isShared_2538_; uint8_t v_isSharedCheck_2686_; 
v_a_2532_ = lean_ctor_get(v___x_2531_, 0);
lean_inc(v_a_2532_);
lean_dec_ref_known(v___x_2531_, 1);
v___x_2533_ = lean_box(1);
lean_inc(v_levelParams_2517_);
lean_inc(v___x_2527_);
v___x_2534_ = l_Lean_mkDefinitionValInferringUnsafe___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__5___redArg(v___x_2527_, v_levelParams_2517_, v_a_2532_, v_a_2530_, v___x_2533_, v___y_2508_);
v_a_2535_ = lean_ctor_get(v___x_2534_, 0);
v_isSharedCheck_2686_ = !lean_is_exclusive(v___x_2534_);
if (v_isSharedCheck_2686_ == 0)
{
v___x_2537_ = v___x_2534_;
v_isShared_2538_ = v_isSharedCheck_2686_;
goto v_resetjp_2536_;
}
else
{
lean_inc(v_a_2535_);
lean_dec(v___x_2534_);
v___x_2537_ = lean_box(0);
v_isShared_2538_ = v_isSharedCheck_2686_;
goto v_resetjp_2536_;
}
v_resetjp_2536_:
{
lean_object* v___x_2540_; 
if (v_isShared_2538_ == 0)
{
lean_ctor_set_tag(v___x_2537_, 1);
v___x_2540_ = v___x_2537_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v_a_2535_);
v___x_2540_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
lean_object* v___x_2541_; 
v___x_2541_ = l_Lean_addAndCompile(v___x_2540_, v___x_2512_, v___x_2528_, v___y_2507_, v___y_2508_);
if (lean_obj_tag(v___x_2541_) == 0)
{
lean_object* v___x_2542_; lean_object* v_env_2543_; lean_object* v_nextMacroScope_2544_; lean_object* v_ngen_2545_; lean_object* v_auxDeclNGen_2546_; lean_object* v_traceState_2547_; lean_object* v_recordedDeps_2548_; lean_object* v_messages_2549_; lean_object* v_infoState_2550_; lean_object* v_snapshotTasks_2551_; lean_object* v___x_2553_; uint8_t v_isShared_2554_; uint8_t v_isSharedCheck_2683_; 
lean_dec_ref_known(v___x_2541_, 1);
v___x_2542_ = lean_st_ref_take(v___y_2508_);
v_env_2543_ = lean_ctor_get(v___x_2542_, 0);
v_nextMacroScope_2544_ = lean_ctor_get(v___x_2542_, 1);
v_ngen_2545_ = lean_ctor_get(v___x_2542_, 2);
v_auxDeclNGen_2546_ = lean_ctor_get(v___x_2542_, 3);
v_traceState_2547_ = lean_ctor_get(v___x_2542_, 4);
v_recordedDeps_2548_ = lean_ctor_get(v___x_2542_, 6);
v_messages_2549_ = lean_ctor_get(v___x_2542_, 7);
v_infoState_2550_ = lean_ctor_get(v___x_2542_, 8);
v_snapshotTasks_2551_ = lean_ctor_get(v___x_2542_, 9);
v_isSharedCheck_2683_ = !lean_is_exclusive(v___x_2542_);
if (v_isSharedCheck_2683_ == 0)
{
lean_object* v_unused_2684_; 
v_unused_2684_ = lean_ctor_get(v___x_2542_, 5);
lean_dec(v_unused_2684_);
v___x_2553_ = v___x_2542_;
v_isShared_2554_ = v_isSharedCheck_2683_;
goto v_resetjp_2552_;
}
else
{
lean_inc(v_snapshotTasks_2551_);
lean_inc(v_infoState_2550_);
lean_inc(v_messages_2549_);
lean_inc(v_recordedDeps_2548_);
lean_inc(v_traceState_2547_);
lean_inc(v_auxDeclNGen_2546_);
lean_inc(v_ngen_2545_);
lean_inc(v_nextMacroScope_2544_);
lean_inc(v_env_2543_);
lean_dec(v___x_2542_);
v___x_2553_ = lean_box(0);
v_isShared_2554_ = v_isSharedCheck_2683_;
goto v_resetjp_2552_;
}
v_resetjp_2552_:
{
lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2558_; 
lean_inc(v___x_2527_);
v___x_2555_ = l_Lean_markAuxRecursor(v_env_2543_, v___x_2527_);
v___x_2556_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
if (v_isShared_2554_ == 0)
{
lean_ctor_set(v___x_2553_, 5, v___x_2556_);
lean_ctor_set(v___x_2553_, 0, v___x_2555_);
v___x_2558_ = v___x_2553_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v___x_2555_);
lean_ctor_set(v_reuseFailAlloc_2682_, 1, v_nextMacroScope_2544_);
lean_ctor_set(v_reuseFailAlloc_2682_, 2, v_ngen_2545_);
lean_ctor_set(v_reuseFailAlloc_2682_, 3, v_auxDeclNGen_2546_);
lean_ctor_set(v_reuseFailAlloc_2682_, 4, v_traceState_2547_);
lean_ctor_set(v_reuseFailAlloc_2682_, 5, v___x_2556_);
lean_ctor_set(v_reuseFailAlloc_2682_, 6, v_recordedDeps_2548_);
lean_ctor_set(v_reuseFailAlloc_2682_, 7, v_messages_2549_);
lean_ctor_set(v_reuseFailAlloc_2682_, 8, v_infoState_2550_);
lean_ctor_set(v_reuseFailAlloc_2682_, 9, v_snapshotTasks_2551_);
v___x_2558_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v_mctx_2561_; lean_object* v_zetaDeltaFVarIds_2562_; lean_object* v_postponed_2563_; lean_object* v_diag_2564_; lean_object* v___x_2566_; uint8_t v_isShared_2567_; uint8_t v_isSharedCheck_2680_; 
v___x_2559_ = lean_st_ref_put(v___y_2508_, v___x_2558_);
v___x_2560_ = lean_st_ref_take(v___y_2506_);
v_mctx_2561_ = lean_ctor_get(v___x_2560_, 0);
v_zetaDeltaFVarIds_2562_ = lean_ctor_get(v___x_2560_, 2);
v_postponed_2563_ = lean_ctor_get(v___x_2560_, 3);
v_diag_2564_ = lean_ctor_get(v___x_2560_, 4);
v_isSharedCheck_2680_ = !lean_is_exclusive(v___x_2560_);
if (v_isSharedCheck_2680_ == 0)
{
lean_object* v_unused_2681_; 
v_unused_2681_ = lean_ctor_get(v___x_2560_, 1);
lean_dec(v_unused_2681_);
v___x_2566_ = v___x_2560_;
v_isShared_2567_ = v_isSharedCheck_2680_;
goto v_resetjp_2565_;
}
else
{
lean_inc(v_diag_2564_);
lean_inc(v_postponed_2563_);
lean_inc(v_zetaDeltaFVarIds_2562_);
lean_inc(v_mctx_2561_);
lean_dec(v___x_2560_);
v___x_2566_ = lean_box(0);
v_isShared_2567_ = v_isSharedCheck_2680_;
goto v_resetjp_2565_;
}
v_resetjp_2565_:
{
lean_object* v___x_2568_; lean_object* v___x_2570_; 
v___x_2568_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_2567_ == 0)
{
lean_ctor_set(v___x_2566_, 1, v___x_2568_);
v___x_2570_ = v___x_2566_;
goto v_reusejp_2569_;
}
else
{
lean_object* v_reuseFailAlloc_2679_; 
v_reuseFailAlloc_2679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2679_, 0, v_mctx_2561_);
lean_ctor_set(v_reuseFailAlloc_2679_, 1, v___x_2568_);
lean_ctor_set(v_reuseFailAlloc_2679_, 2, v_zetaDeltaFVarIds_2562_);
lean_ctor_set(v_reuseFailAlloc_2679_, 3, v_postponed_2563_);
lean_ctor_set(v_reuseFailAlloc_2679_, 4, v_diag_2564_);
v___x_2570_ = v_reuseFailAlloc_2679_;
goto v_reusejp_2569_;
}
v_reusejp_2569_:
{
lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v_env_2573_; lean_object* v_nextMacroScope_2574_; lean_object* v_ngen_2575_; lean_object* v_auxDeclNGen_2576_; lean_object* v_traceState_2577_; lean_object* v_recordedDeps_2578_; lean_object* v_messages_2579_; lean_object* v_infoState_2580_; lean_object* v_snapshotTasks_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2677_; 
v___x_2571_ = lean_st_ref_put(v___y_2506_, v___x_2570_);
v___x_2572_ = lean_st_ref_take(v___y_2508_);
v_env_2573_ = lean_ctor_get(v___x_2572_, 0);
v_nextMacroScope_2574_ = lean_ctor_get(v___x_2572_, 1);
v_ngen_2575_ = lean_ctor_get(v___x_2572_, 2);
v_auxDeclNGen_2576_ = lean_ctor_get(v___x_2572_, 3);
v_traceState_2577_ = lean_ctor_get(v___x_2572_, 4);
v_recordedDeps_2578_ = lean_ctor_get(v___x_2572_, 6);
v_messages_2579_ = lean_ctor_get(v___x_2572_, 7);
v_infoState_2580_ = lean_ctor_get(v___x_2572_, 8);
v_snapshotTasks_2581_ = lean_ctor_get(v___x_2572_, 9);
v_isSharedCheck_2677_ = !lean_is_exclusive(v___x_2572_);
if (v_isSharedCheck_2677_ == 0)
{
lean_object* v_unused_2678_; 
v_unused_2678_ = lean_ctor_get(v___x_2572_, 5);
lean_dec(v_unused_2678_);
v___x_2583_ = v___x_2572_;
v_isShared_2584_ = v_isSharedCheck_2677_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_snapshotTasks_2581_);
lean_inc(v_infoState_2580_);
lean_inc(v_messages_2579_);
lean_inc(v_recordedDeps_2578_);
lean_inc(v_traceState_2577_);
lean_inc(v_auxDeclNGen_2576_);
lean_inc(v_ngen_2575_);
lean_inc(v_nextMacroScope_2574_);
lean_inc(v_env_2573_);
lean_dec(v___x_2572_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2677_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v___x_2585_; lean_object* v___x_2587_; 
lean_inc(v___x_2527_);
v___x_2585_ = l_Lean_markSparseCasesOn(v_env_2573_, v___x_2527_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 5, v___x_2556_);
lean_ctor_set(v___x_2583_, 0, v___x_2585_);
v___x_2587_ = v___x_2583_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2676_; 
v_reuseFailAlloc_2676_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2676_, 0, v___x_2585_);
lean_ctor_set(v_reuseFailAlloc_2676_, 1, v_nextMacroScope_2574_);
lean_ctor_set(v_reuseFailAlloc_2676_, 2, v_ngen_2575_);
lean_ctor_set(v_reuseFailAlloc_2676_, 3, v_auxDeclNGen_2576_);
lean_ctor_set(v_reuseFailAlloc_2676_, 4, v_traceState_2577_);
lean_ctor_set(v_reuseFailAlloc_2676_, 5, v___x_2556_);
lean_ctor_set(v_reuseFailAlloc_2676_, 6, v_recordedDeps_2578_);
lean_ctor_set(v_reuseFailAlloc_2676_, 7, v_messages_2579_);
lean_ctor_set(v_reuseFailAlloc_2676_, 8, v_infoState_2580_);
lean_ctor_set(v_reuseFailAlloc_2676_, 9, v_snapshotTasks_2581_);
v___x_2587_ = v_reuseFailAlloc_2676_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v_mctx_2590_; lean_object* v_zetaDeltaFVarIds_2591_; lean_object* v_postponed_2592_; lean_object* v_diag_2593_; lean_object* v___x_2595_; uint8_t v_isShared_2596_; uint8_t v_isSharedCheck_2674_; 
v___x_2588_ = lean_st_ref_put(v___y_2508_, v___x_2587_);
v___x_2589_ = lean_st_ref_take(v___y_2506_);
v_mctx_2590_ = lean_ctor_get(v___x_2589_, 0);
v_zetaDeltaFVarIds_2591_ = lean_ctor_get(v___x_2589_, 2);
v_postponed_2592_ = lean_ctor_get(v___x_2589_, 3);
v_diag_2593_ = lean_ctor_get(v___x_2589_, 4);
v_isSharedCheck_2674_ = !lean_is_exclusive(v___x_2589_);
if (v_isSharedCheck_2674_ == 0)
{
lean_object* v_unused_2675_; 
v_unused_2675_ = lean_ctor_get(v___x_2589_, 1);
lean_dec(v_unused_2675_);
v___x_2595_ = v___x_2589_;
v_isShared_2596_ = v_isSharedCheck_2674_;
goto v_resetjp_2594_;
}
else
{
lean_inc(v_diag_2593_);
lean_inc(v_postponed_2592_);
lean_inc(v_zetaDeltaFVarIds_2591_);
lean_inc(v_mctx_2590_);
lean_dec(v___x_2589_);
v___x_2595_ = lean_box(0);
v_isShared_2596_ = v_isSharedCheck_2674_;
goto v_resetjp_2594_;
}
v_resetjp_2594_:
{
lean_object* v___x_2598_; 
if (v_isShared_2596_ == 0)
{
lean_ctor_set(v___x_2595_, 1, v___x_2568_);
v___x_2598_ = v___x_2595_;
goto v_reusejp_2597_;
}
else
{
lean_object* v_reuseFailAlloc_2673_; 
v_reuseFailAlloc_2673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2673_, 0, v_mctx_2590_);
lean_ctor_set(v_reuseFailAlloc_2673_, 1, v___x_2568_);
lean_ctor_set(v_reuseFailAlloc_2673_, 2, v_zetaDeltaFVarIds_2591_);
lean_ctor_set(v_reuseFailAlloc_2673_, 3, v_postponed_2592_);
lean_ctor_set(v_reuseFailAlloc_2673_, 4, v_diag_2593_);
v___x_2598_ = v_reuseFailAlloc_2673_;
goto v_reusejp_2597_;
}
v_reusejp_2597_:
{
lean_object* v___x_2599_; lean_object* v___x_2600_; lean_object* v_env_2601_; lean_object* v_nextMacroScope_2602_; lean_object* v_ngen_2603_; lean_object* v_auxDeclNGen_2604_; lean_object* v_traceState_2605_; lean_object* v_recordedDeps_2606_; lean_object* v_messages_2607_; lean_object* v_infoState_2608_; lean_object* v_snapshotTasks_2609_; lean_object* v___x_2611_; uint8_t v_isShared_2612_; uint8_t v_isSharedCheck_2671_; 
v___x_2599_ = lean_st_ref_put(v___y_2506_, v___x_2598_);
v___x_2600_ = lean_st_ref_take(v___y_2508_);
v_env_2601_ = lean_ctor_get(v___x_2600_, 0);
v_nextMacroScope_2602_ = lean_ctor_get(v___x_2600_, 1);
v_ngen_2603_ = lean_ctor_get(v___x_2600_, 2);
v_auxDeclNGen_2604_ = lean_ctor_get(v___x_2600_, 3);
v_traceState_2605_ = lean_ctor_get(v___x_2600_, 4);
v_recordedDeps_2606_ = lean_ctor_get(v___x_2600_, 6);
v_messages_2607_ = lean_ctor_get(v___x_2600_, 7);
v_infoState_2608_ = lean_ctor_get(v___x_2600_, 8);
v_snapshotTasks_2609_ = lean_ctor_get(v___x_2600_, 9);
v_isSharedCheck_2671_ = !lean_is_exclusive(v___x_2600_);
if (v_isSharedCheck_2671_ == 0)
{
lean_object* v_unused_2672_; 
v_unused_2672_ = lean_ctor_get(v___x_2600_, 5);
lean_dec(v_unused_2672_);
v___x_2611_ = v___x_2600_;
v_isShared_2612_ = v_isSharedCheck_2671_;
goto v_resetjp_2610_;
}
else
{
lean_inc(v_snapshotTasks_2609_);
lean_inc(v_infoState_2608_);
lean_inc(v_messages_2607_);
lean_inc(v_recordedDeps_2606_);
lean_inc(v_traceState_2605_);
lean_inc(v_auxDeclNGen_2604_);
lean_inc(v_ngen_2603_);
lean_inc(v_nextMacroScope_2602_);
lean_inc(v_env_2601_);
lean_dec(v___x_2600_);
v___x_2611_ = lean_box(0);
v_isShared_2612_ = v_isSharedCheck_2671_;
goto v_resetjp_2610_;
}
v_resetjp_2610_:
{
lean_object* v___x_2613_; lean_object* v___x_2615_; 
lean_inc(v___x_2527_);
v___x_2613_ = l_Lean_Meta_addToCompletionBlackList(v_env_2601_, v___x_2527_);
if (v_isShared_2612_ == 0)
{
lean_ctor_set(v___x_2611_, 5, v___x_2556_);
lean_ctor_set(v___x_2611_, 0, v___x_2613_);
v___x_2615_ = v___x_2611_;
goto v_reusejp_2614_;
}
else
{
lean_object* v_reuseFailAlloc_2670_; 
v_reuseFailAlloc_2670_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2670_, 0, v___x_2613_);
lean_ctor_set(v_reuseFailAlloc_2670_, 1, v_nextMacroScope_2602_);
lean_ctor_set(v_reuseFailAlloc_2670_, 2, v_ngen_2603_);
lean_ctor_set(v_reuseFailAlloc_2670_, 3, v_auxDeclNGen_2604_);
lean_ctor_set(v_reuseFailAlloc_2670_, 4, v_traceState_2605_);
lean_ctor_set(v_reuseFailAlloc_2670_, 5, v___x_2556_);
lean_ctor_set(v_reuseFailAlloc_2670_, 6, v_recordedDeps_2606_);
lean_ctor_set(v_reuseFailAlloc_2670_, 7, v_messages_2607_);
lean_ctor_set(v_reuseFailAlloc_2670_, 8, v_infoState_2608_);
lean_ctor_set(v_reuseFailAlloc_2670_, 9, v_snapshotTasks_2609_);
v___x_2615_ = v_reuseFailAlloc_2670_;
goto v_reusejp_2614_;
}
v_reusejp_2614_:
{
lean_object* v___x_2616_; lean_object* v___x_2617_; lean_object* v_mctx_2618_; lean_object* v_zetaDeltaFVarIds_2619_; lean_object* v_postponed_2620_; lean_object* v_diag_2621_; lean_object* v___x_2623_; uint8_t v_isShared_2624_; uint8_t v_isSharedCheck_2668_; 
v___x_2616_ = lean_st_ref_put(v___y_2508_, v___x_2615_);
v___x_2617_ = lean_st_ref_take(v___y_2506_);
v_mctx_2618_ = lean_ctor_get(v___x_2617_, 0);
v_zetaDeltaFVarIds_2619_ = lean_ctor_get(v___x_2617_, 2);
v_postponed_2620_ = lean_ctor_get(v___x_2617_, 3);
v_diag_2621_ = lean_ctor_get(v___x_2617_, 4);
v_isSharedCheck_2668_ = !lean_is_exclusive(v___x_2617_);
if (v_isSharedCheck_2668_ == 0)
{
lean_object* v_unused_2669_; 
v_unused_2669_ = lean_ctor_get(v___x_2617_, 1);
lean_dec(v_unused_2669_);
v___x_2623_ = v___x_2617_;
v_isShared_2624_ = v_isSharedCheck_2668_;
goto v_resetjp_2622_;
}
else
{
lean_inc(v_diag_2621_);
lean_inc(v_postponed_2620_);
lean_inc(v_zetaDeltaFVarIds_2619_);
lean_inc(v_mctx_2618_);
lean_dec(v___x_2617_);
v___x_2623_ = lean_box(0);
v_isShared_2624_ = v_isSharedCheck_2668_;
goto v_resetjp_2622_;
}
v_resetjp_2622_:
{
lean_object* v___x_2626_; 
if (v_isShared_2624_ == 0)
{
lean_ctor_set(v___x_2623_, 1, v___x_2568_);
v___x_2626_ = v___x_2623_;
goto v_reusejp_2625_;
}
else
{
lean_object* v_reuseFailAlloc_2667_; 
v_reuseFailAlloc_2667_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2667_, 0, v_mctx_2618_);
lean_ctor_set(v_reuseFailAlloc_2667_, 1, v___x_2568_);
lean_ctor_set(v_reuseFailAlloc_2667_, 2, v_zetaDeltaFVarIds_2619_);
lean_ctor_set(v_reuseFailAlloc_2667_, 3, v_postponed_2620_);
lean_ctor_set(v_reuseFailAlloc_2667_, 4, v_diag_2621_);
v___x_2626_ = v_reuseFailAlloc_2667_;
goto v_reusejp_2625_;
}
v_reusejp_2625_:
{
lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v_env_2629_; lean_object* v_nextMacroScope_2630_; lean_object* v_ngen_2631_; lean_object* v_auxDeclNGen_2632_; lean_object* v_traceState_2633_; lean_object* v_recordedDeps_2634_; lean_object* v_messages_2635_; lean_object* v_infoState_2636_; lean_object* v_snapshotTasks_2637_; lean_object* v___x_2639_; uint8_t v_isShared_2640_; uint8_t v_isSharedCheck_2665_; 
v___x_2627_ = lean_st_ref_put(v___y_2506_, v___x_2626_);
v___x_2628_ = lean_st_ref_take(v___y_2508_);
v_env_2629_ = lean_ctor_get(v___x_2628_, 0);
v_nextMacroScope_2630_ = lean_ctor_get(v___x_2628_, 1);
v_ngen_2631_ = lean_ctor_get(v___x_2628_, 2);
v_auxDeclNGen_2632_ = lean_ctor_get(v___x_2628_, 3);
v_traceState_2633_ = lean_ctor_get(v___x_2628_, 4);
v_recordedDeps_2634_ = lean_ctor_get(v___x_2628_, 6);
v_messages_2635_ = lean_ctor_get(v___x_2628_, 7);
v_infoState_2636_ = lean_ctor_get(v___x_2628_, 8);
v_snapshotTasks_2637_ = lean_ctor_get(v___x_2628_, 9);
v_isSharedCheck_2665_ = !lean_is_exclusive(v___x_2628_);
if (v_isSharedCheck_2665_ == 0)
{
lean_object* v_unused_2666_; 
v_unused_2666_ = lean_ctor_get(v___x_2628_, 5);
lean_dec(v_unused_2666_);
v___x_2639_ = v___x_2628_;
v_isShared_2640_ = v_isSharedCheck_2665_;
goto v_resetjp_2638_;
}
else
{
lean_inc(v_snapshotTasks_2637_);
lean_inc(v_infoState_2636_);
lean_inc(v_messages_2635_);
lean_inc(v_recordedDeps_2634_);
lean_inc(v_traceState_2633_);
lean_inc(v_auxDeclNGen_2632_);
lean_inc(v_ngen_2631_);
lean_inc(v_nextMacroScope_2630_);
lean_inc(v_env_2629_);
lean_dec(v___x_2628_);
v___x_2639_ = lean_box(0);
v_isShared_2640_ = v_isSharedCheck_2665_;
goto v_resetjp_2638_;
}
v_resetjp_2638_:
{
lean_object* v___x_2641_; lean_object* v___x_2643_; 
lean_inc(v___x_2527_);
v___x_2641_ = l_Lean_addProtected(v_env_2629_, v___x_2527_);
if (v_isShared_2640_ == 0)
{
lean_ctor_set(v___x_2639_, 5, v___x_2556_);
lean_ctor_set(v___x_2639_, 0, v___x_2641_);
v___x_2643_ = v___x_2639_;
goto v_reusejp_2642_;
}
else
{
lean_object* v_reuseFailAlloc_2664_; 
v_reuseFailAlloc_2664_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2664_, 0, v___x_2641_);
lean_ctor_set(v_reuseFailAlloc_2664_, 1, v_nextMacroScope_2630_);
lean_ctor_set(v_reuseFailAlloc_2664_, 2, v_ngen_2631_);
lean_ctor_set(v_reuseFailAlloc_2664_, 3, v_auxDeclNGen_2632_);
lean_ctor_set(v_reuseFailAlloc_2664_, 4, v_traceState_2633_);
lean_ctor_set(v_reuseFailAlloc_2664_, 5, v___x_2556_);
lean_ctor_set(v_reuseFailAlloc_2664_, 6, v_recordedDeps_2634_);
lean_ctor_set(v_reuseFailAlloc_2664_, 7, v_messages_2635_);
lean_ctor_set(v_reuseFailAlloc_2664_, 8, v_infoState_2636_);
lean_ctor_set(v_reuseFailAlloc_2664_, 9, v_snapshotTasks_2637_);
v___x_2643_ = v_reuseFailAlloc_2664_;
goto v_reusejp_2642_;
}
v_reusejp_2642_:
{
lean_object* v___x_2644_; lean_object* v___x_2645_; lean_object* v_mctx_2646_; lean_object* v_zetaDeltaFVarIds_2647_; lean_object* v_postponed_2648_; lean_object* v_diag_2649_; lean_object* v___x_2651_; uint8_t v_isShared_2652_; uint8_t v_isSharedCheck_2662_; 
v___x_2644_ = lean_st_ref_put(v___y_2508_, v___x_2643_);
v___x_2645_ = lean_st_ref_take(v___y_2506_);
v_mctx_2646_ = lean_ctor_get(v___x_2645_, 0);
v_zetaDeltaFVarIds_2647_ = lean_ctor_get(v___x_2645_, 2);
v_postponed_2648_ = lean_ctor_get(v___x_2645_, 3);
v_diag_2649_ = lean_ctor_get(v___x_2645_, 4);
v_isSharedCheck_2662_ = !lean_is_exclusive(v___x_2645_);
if (v_isSharedCheck_2662_ == 0)
{
lean_object* v_unused_2663_; 
v_unused_2663_ = lean_ctor_get(v___x_2645_, 1);
lean_dec(v_unused_2663_);
v___x_2651_ = v___x_2645_;
v_isShared_2652_ = v_isSharedCheck_2662_;
goto v_resetjp_2650_;
}
else
{
lean_inc(v_diag_2649_);
lean_inc(v_postponed_2648_);
lean_inc(v_zetaDeltaFVarIds_2647_);
lean_inc(v_mctx_2646_);
lean_dec(v___x_2645_);
v___x_2651_ = lean_box(0);
v_isShared_2652_ = v_isSharedCheck_2662_;
goto v_resetjp_2650_;
}
v_resetjp_2650_:
{
lean_object* v___x_2654_; 
if (v_isShared_2652_ == 0)
{
lean_ctor_set(v___x_2651_, 1, v___x_2568_);
v___x_2654_ = v___x_2651_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2661_; 
v_reuseFailAlloc_2661_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2661_, 0, v_mctx_2646_);
lean_ctor_set(v_reuseFailAlloc_2661_, 1, v___x_2568_);
lean_ctor_set(v_reuseFailAlloc_2661_, 2, v_zetaDeltaFVarIds_2647_);
lean_ctor_set(v_reuseFailAlloc_2661_, 3, v_postponed_2648_);
lean_ctor_set(v_reuseFailAlloc_2661_, 4, v_diag_2649_);
v___x_2654_ = v_reuseFailAlloc_2661_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v___x_2657_; 
v___x_2655_ = lean_st_ref_put(v___y_2506_, v___x_2654_);
v___x_2656_ = l_Lean_Elab_Term_elabAsElim;
lean_inc(v___x_2527_);
v___x_2657_ = l_Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0(v___x_2656_, v___x_2527_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_);
if (lean_obj_tag(v___x_2657_) == 0)
{
lean_object* v___x_2658_; lean_object* v___x_2659_; 
lean_dec_ref_known(v___x_2657_, 1);
v___x_2658_ = l_Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8(v___x_2527_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_);
lean_dec_ref(v___x_2658_);
v___x_2659_ = lean_nat_add(v_i_2504_, v_step_2511_);
lean_dec(v_i_2504_);
v_b_2503_ = v___x_2523_;
v_i_2504_ = v___x_2659_;
goto _start;
}
else
{
lean_dec(v___x_2527_);
lean_dec(v_i_2504_);
lean_dec_ref(v_a_2501_);
lean_dec(v___x_2500_);
lean_dec(v___x_2499_);
lean_dec(v___x_2498_);
lean_dec(v_tail_2497_);
lean_dec(v_indName_2496_);
lean_dec_ref(v_val_2495_);
return v___x_2657_;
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
lean_dec(v___x_2527_);
lean_dec(v_i_2504_);
lean_dec_ref(v_a_2501_);
lean_dec(v___x_2500_);
lean_dec(v___x_2499_);
lean_dec(v___x_2498_);
lean_dec(v_tail_2497_);
lean_dec(v_indName_2496_);
lean_dec_ref(v_val_2495_);
return v___x_2541_;
}
}
}
}
else
{
lean_object* v_a_2687_; lean_object* v___x_2689_; uint8_t v_isShared_2690_; uint8_t v_isSharedCheck_2694_; 
lean_dec(v_a_2530_);
lean_dec(v___x_2527_);
lean_dec(v_i_2504_);
lean_dec_ref(v_a_2501_);
lean_dec(v___x_2500_);
lean_dec(v___x_2499_);
lean_dec(v___x_2498_);
lean_dec(v_tail_2497_);
lean_dec(v_indName_2496_);
lean_dec_ref(v_val_2495_);
v_a_2687_ = lean_ctor_get(v___x_2531_, 0);
v_isSharedCheck_2694_ = !lean_is_exclusive(v___x_2531_);
if (v_isSharedCheck_2694_ == 0)
{
v___x_2689_ = v___x_2531_;
v_isShared_2690_ = v_isSharedCheck_2694_;
goto v_resetjp_2688_;
}
else
{
lean_inc(v_a_2687_);
lean_dec(v___x_2531_);
v___x_2689_ = lean_box(0);
v_isShared_2690_ = v_isSharedCheck_2694_;
goto v_resetjp_2688_;
}
v_resetjp_2688_:
{
lean_object* v___x_2692_; 
if (v_isShared_2690_ == 0)
{
v___x_2692_ = v___x_2689_;
goto v_reusejp_2691_;
}
else
{
lean_object* v_reuseFailAlloc_2693_; 
v_reuseFailAlloc_2693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2693_, 0, v_a_2687_);
v___x_2692_ = v_reuseFailAlloc_2693_;
goto v_reusejp_2691_;
}
v_reusejp_2691_:
{
return v___x_2692_;
}
}
}
}
else
{
lean_object* v_a_2695_; lean_object* v___x_2697_; uint8_t v_isShared_2698_; uint8_t v_isSharedCheck_2702_; 
lean_dec(v___x_2527_);
lean_dec(v_i_2504_);
lean_dec_ref(v_a_2501_);
lean_dec(v___x_2500_);
lean_dec(v___x_2499_);
lean_dec(v___x_2498_);
lean_dec(v_tail_2497_);
lean_dec(v_indName_2496_);
lean_dec_ref(v_val_2495_);
v_a_2695_ = lean_ctor_get(v___x_2529_, 0);
v_isSharedCheck_2702_ = !lean_is_exclusive(v___x_2529_);
if (v_isSharedCheck_2702_ == 0)
{
v___x_2697_ = v___x_2529_;
v_isShared_2698_ = v_isSharedCheck_2702_;
goto v_resetjp_2696_;
}
else
{
lean_inc(v_a_2695_);
lean_dec(v___x_2529_);
v___x_2697_ = lean_box(0);
v_isShared_2698_ = v_isSharedCheck_2702_;
goto v_resetjp_2696_;
}
v_resetjp_2696_:
{
lean_object* v___x_2700_; 
if (v_isShared_2698_ == 0)
{
v___x_2700_ = v___x_2697_;
goto v_reusejp_2699_;
}
else
{
lean_object* v_reuseFailAlloc_2701_; 
v_reuseFailAlloc_2701_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2701_, 0, v_a_2695_);
v___x_2700_ = v_reuseFailAlloc_2701_;
goto v_reusejp_2699_;
}
v_reusejp_2699_:
{
return v___x_2700_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg___boxed(lean_object* v_val_2703_, lean_object* v_indName_2704_, lean_object* v_tail_2705_, lean_object* v___x_2706_, lean_object* v___x_2707_, lean_object* v___x_2708_, lean_object* v_a_2709_, lean_object* v_range_2710_, lean_object* v_b_2711_, lean_object* v_i_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_, lean_object* v___y_2717_){
_start:
{
lean_object* v_res_2718_; 
v_res_2718_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg(v_val_2703_, v_indName_2704_, v_tail_2705_, v___x_2706_, v___x_2707_, v___x_2708_, v_a_2709_, v_range_2710_, v_b_2711_, v_i_2712_, v___y_2713_, v___y_2714_, v___y_2715_, v___y_2716_);
lean_dec(v___y_2716_);
lean_dec_ref(v___y_2715_);
lean_dec(v___y_2714_);
lean_dec_ref(v___y_2713_);
lean_dec_ref(v_range_2710_);
return v_res_2718_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1(void){
_start:
{
lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; 
v___x_2720_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim___closed__1));
v___x_2721_ = lean_unsigned_to_nat(58u);
v___x_2722_ = lean_unsigned_to_nat(170u);
v___x_2723_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__0));
v___x_2724_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_2725_ = l_mkPanicMessageWithDecl(v___x_2724_, v___x_2723_, v___x_2722_, v___x_2721_, v___x_2720_);
return v___x_2725_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2(void){
_start:
{
lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; 
v___x_2726_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_2727_ = lean_unsigned_to_nat(60u);
v___x_2728_ = lean_unsigned_to_nat(167u);
v___x_2729_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__0));
v___x_2730_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_2731_ = l_mkPanicMessageWithDecl(v___x_2730_, v___x_2729_, v___x_2728_, v___x_2727_, v___x_2726_);
return v___x_2731_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim(lean_object* v_indName_2732_, lean_object* v_a_2733_, lean_object* v_a_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_){
_start:
{
lean_object* v___x_2738_; 
lean_inc(v_indName_2732_);
v___x_2738_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_indName_2732_, v_a_2733_, v_a_2734_, v_a_2735_, v_a_2736_);
if (lean_obj_tag(v___x_2738_) == 0)
{
lean_object* v_a_2739_; 
v_a_2739_ = lean_ctor_get(v___x_2738_, 0);
lean_inc(v_a_2739_);
lean_dec_ref_known(v___x_2738_, 1);
if (lean_obj_tag(v_a_2739_) == 5)
{
lean_object* v_val_2740_; lean_object* v___x_2741_; lean_object* v___x_2742_; 
v_val_2740_ = lean_ctor_get(v_a_2739_, 0);
lean_inc_ref(v_val_2740_);
lean_dec_ref_known(v_a_2739_, 1);
lean_inc(v_indName_2732_);
v___x_2741_ = l_Lean_mkCasesOnName(v_indName_2732_);
lean_inc(v___x_2741_);
v___x_2742_ = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(v___x_2741_, v_a_2733_, v_a_2734_, v_a_2735_, v_a_2736_);
if (lean_obj_tag(v___x_2742_) == 0)
{
lean_object* v_a_2743_; lean_object* v_levelParams_2744_; lean_object* v___x_2746_; uint8_t v_isShared_2747_; uint8_t v_isSharedCheck_2781_; 
v_a_2743_ = lean_ctor_get(v___x_2742_, 0);
lean_inc(v_a_2743_);
lean_dec_ref_known(v___x_2742_, 1);
v_levelParams_2744_ = lean_ctor_get(v_a_2743_, 1);
v_isSharedCheck_2781_ = !lean_is_exclusive(v_a_2743_);
if (v_isSharedCheck_2781_ == 0)
{
lean_object* v_unused_2782_; lean_object* v_unused_2783_; 
v_unused_2782_ = lean_ctor_get(v_a_2743_, 2);
lean_dec(v_unused_2782_);
v_unused_2783_ = lean_ctor_get(v_a_2743_, 0);
lean_dec(v_unused_2783_);
v___x_2746_ = v_a_2743_;
v_isShared_2747_ = v_isSharedCheck_2781_;
goto v_resetjp_2745_;
}
else
{
lean_inc(v_levelParams_2744_);
lean_dec(v_a_2743_);
v___x_2746_ = lean_box(0);
v_isShared_2747_ = v_isSharedCheck_2781_;
goto v_resetjp_2745_;
}
v_resetjp_2745_:
{
lean_object* v___x_2748_; lean_object* v___x_2749_; 
v___x_2748_ = lean_box(0);
v___x_2749_ = l_List_mapTR_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__0(v_levelParams_2744_, v___x_2748_);
if (lean_obj_tag(v___x_2749_) == 1)
{
lean_object* v_tail_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; 
v_tail_2750_ = lean_ctor_get(v___x_2749_, 1);
lean_inc(v_tail_2750_);
lean_inc_n(v_indName_2732_, 2);
v___x_2751_ = l_Lean_mkCtorElimName(v_indName_2732_);
v___x_2752_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimTypeName(v_indName_2732_);
v___x_2753_ = l_Lean_getConstVal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__3(v___x_2741_, v_a_2733_, v_a_2734_, v_a_2735_, v_a_2736_);
if (lean_obj_tag(v___x_2753_) == 0)
{
lean_object* v_a_2754_; lean_object* v___x_2755_; lean_object* v___x_2756_; lean_object* v___x_2757_; lean_object* v___x_2759_; 
v_a_2754_ = lean_ctor_get(v___x_2753_, 0);
lean_inc(v_a_2754_);
lean_dec_ref_known(v___x_2753_, 1);
v___x_2755_ = lean_unsigned_to_nat(0u);
v___x_2756_ = l_Lean_InductiveVal_numCtors(v_val_2740_);
v___x_2757_ = lean_unsigned_to_nat(1u);
if (v_isShared_2747_ == 0)
{
lean_ctor_set(v___x_2746_, 2, v___x_2757_);
lean_ctor_set(v___x_2746_, 1, v___x_2756_);
lean_ctor_set(v___x_2746_, 0, v___x_2755_);
v___x_2759_ = v___x_2746_;
goto v_reusejp_2758_;
}
else
{
lean_object* v_reuseFailAlloc_2770_; 
v_reuseFailAlloc_2770_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2770_, 0, v___x_2755_);
lean_ctor_set(v_reuseFailAlloc_2770_, 1, v___x_2756_);
lean_ctor_set(v_reuseFailAlloc_2770_, 2, v___x_2757_);
v___x_2759_ = v_reuseFailAlloc_2770_;
goto v_reusejp_2758_;
}
v_reusejp_2758_:
{
lean_object* v___x_2760_; lean_object* v___x_2761_; 
v___x_2760_ = lean_box(0);
v___x_2761_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg(v_val_2740_, v_indName_2732_, v_tail_2750_, v___x_2751_, v___x_2749_, v___x_2752_, v_a_2754_, v___x_2759_, v___x_2760_, v___x_2755_, v_a_2733_, v_a_2734_, v_a_2735_, v_a_2736_);
lean_dec_ref(v___x_2759_);
if (lean_obj_tag(v___x_2761_) == 0)
{
lean_object* v___x_2763_; uint8_t v_isShared_2764_; uint8_t v_isSharedCheck_2768_; 
v_isSharedCheck_2768_ = !lean_is_exclusive(v___x_2761_);
if (v_isSharedCheck_2768_ == 0)
{
lean_object* v_unused_2769_; 
v_unused_2769_ = lean_ctor_get(v___x_2761_, 0);
lean_dec(v_unused_2769_);
v___x_2763_ = v___x_2761_;
v_isShared_2764_ = v_isSharedCheck_2768_;
goto v_resetjp_2762_;
}
else
{
lean_dec(v___x_2761_);
v___x_2763_ = lean_box(0);
v_isShared_2764_ = v_isSharedCheck_2768_;
goto v_resetjp_2762_;
}
v_resetjp_2762_:
{
lean_object* v___x_2766_; 
if (v_isShared_2764_ == 0)
{
lean_ctor_set(v___x_2763_, 0, v___x_2760_);
v___x_2766_ = v___x_2763_;
goto v_reusejp_2765_;
}
else
{
lean_object* v_reuseFailAlloc_2767_; 
v_reuseFailAlloc_2767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2767_, 0, v___x_2760_);
v___x_2766_ = v_reuseFailAlloc_2767_;
goto v_reusejp_2765_;
}
v_reusejp_2765_:
{
return v___x_2766_;
}
}
}
else
{
return v___x_2761_;
}
}
}
else
{
lean_object* v_a_2771_; lean_object* v___x_2773_; uint8_t v_isShared_2774_; uint8_t v_isSharedCheck_2778_; 
lean_dec(v___x_2752_);
lean_dec(v___x_2751_);
lean_dec_ref_known(v___x_2749_, 2);
lean_dec(v_tail_2750_);
lean_del_object(v___x_2746_);
lean_dec_ref(v_val_2740_);
lean_dec(v_indName_2732_);
v_a_2771_ = lean_ctor_get(v___x_2753_, 0);
v_isSharedCheck_2778_ = !lean_is_exclusive(v___x_2753_);
if (v_isSharedCheck_2778_ == 0)
{
v___x_2773_ = v___x_2753_;
v_isShared_2774_ = v_isSharedCheck_2778_;
goto v_resetjp_2772_;
}
else
{
lean_inc(v_a_2771_);
lean_dec(v___x_2753_);
v___x_2773_ = lean_box(0);
v_isShared_2774_ = v_isSharedCheck_2778_;
goto v_resetjp_2772_;
}
v_resetjp_2772_:
{
lean_object* v___x_2776_; 
if (v_isShared_2774_ == 0)
{
v___x_2776_ = v___x_2773_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2777_; 
v_reuseFailAlloc_2777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2777_, 0, v_a_2771_);
v___x_2776_ = v_reuseFailAlloc_2777_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
return v___x_2776_;
}
}
}
}
else
{
lean_object* v___x_2779_; lean_object* v___x_2780_; 
lean_dec(v___x_2749_);
lean_del_object(v___x_2746_);
lean_dec(v___x_2741_);
lean_dec_ref(v_val_2740_);
lean_dec(v_indName_2732_);
v___x_2779_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__1);
v___x_2780_ = l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v___x_2779_, v_a_2733_, v_a_2734_, v_a_2735_, v_a_2736_);
return v___x_2780_;
}
}
}
else
{
lean_object* v_a_2784_; lean_object* v___x_2786_; uint8_t v_isShared_2787_; uint8_t v_isSharedCheck_2791_; 
lean_dec(v___x_2741_);
lean_dec_ref(v_val_2740_);
lean_dec(v_indName_2732_);
v_a_2784_ = lean_ctor_get(v___x_2742_, 0);
v_isSharedCheck_2791_ = !lean_is_exclusive(v___x_2742_);
if (v_isSharedCheck_2791_ == 0)
{
v___x_2786_ = v___x_2742_;
v_isShared_2787_ = v_isSharedCheck_2791_;
goto v_resetjp_2785_;
}
else
{
lean_inc(v_a_2784_);
lean_dec(v___x_2742_);
v___x_2786_ = lean_box(0);
v_isShared_2787_ = v_isSharedCheck_2791_;
goto v_resetjp_2785_;
}
v_resetjp_2785_:
{
lean_object* v___x_2789_; 
if (v_isShared_2787_ == 0)
{
v___x_2789_ = v___x_2786_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2790_; 
v_reuseFailAlloc_2790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2790_, 0, v_a_2784_);
v___x_2789_ = v_reuseFailAlloc_2790_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
return v___x_2789_;
}
}
}
}
else
{
lean_object* v___x_2792_; lean_object* v___x_2793_; 
lean_dec(v_a_2739_);
lean_dec(v_indName_2732_);
v___x_2792_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___closed__2);
v___x_2793_ = l_panic___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__9(v___x_2792_, v_a_2733_, v_a_2734_, v_a_2735_, v_a_2736_);
return v___x_2793_;
}
}
else
{
lean_object* v_a_2794_; lean_object* v___x_2796_; uint8_t v_isShared_2797_; uint8_t v_isSharedCheck_2801_; 
lean_dec(v_indName_2732_);
v_a_2794_ = lean_ctor_get(v___x_2738_, 0);
v_isSharedCheck_2801_ = !lean_is_exclusive(v___x_2738_);
if (v_isSharedCheck_2801_ == 0)
{
v___x_2796_ = v___x_2738_;
v_isShared_2797_ = v_isSharedCheck_2801_;
goto v_resetjp_2795_;
}
else
{
lean_inc(v_a_2794_);
lean_dec(v___x_2738_);
v___x_2796_ = lean_box(0);
v_isShared_2797_ = v_isSharedCheck_2801_;
goto v_resetjp_2795_;
}
v_resetjp_2795_:
{
lean_object* v___x_2799_; 
if (v_isShared_2797_ == 0)
{
v___x_2799_ = v___x_2796_;
goto v_reusejp_2798_;
}
else
{
lean_object* v_reuseFailAlloc_2800_; 
v_reuseFailAlloc_2800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2800_, 0, v_a_2794_);
v___x_2799_ = v_reuseFailAlloc_2800_;
goto v_reusejp_2798_;
}
v_reusejp_2798_:
{
return v___x_2799_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim___boxed(lean_object* v_indName_2802_, lean_object* v_a_2803_, lean_object* v_a_2804_, lean_object* v_a_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_){
_start:
{
lean_object* v_res_2808_; 
v_res_2808_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim(v_indName_2802_, v_a_2803_, v_a_2804_, v_a_2805_, v_a_2806_);
lean_dec(v_a_2806_);
lean_dec_ref(v_a_2805_);
lean_dec(v_a_2804_);
lean_dec_ref(v_a_2803_);
return v_res_2808_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1(lean_object* v_val_2809_, lean_object* v_indName_2810_, lean_object* v_tail_2811_, lean_object* v___x_2812_, lean_object* v___x_2813_, lean_object* v___x_2814_, lean_object* v_a_2815_, lean_object* v_range_2816_, lean_object* v_b_2817_, lean_object* v_i_2818_, lean_object* v_hs_2819_, lean_object* v_hl_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_){
_start:
{
lean_object* v___x_2826_; 
v___x_2826_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___redArg(v_val_2809_, v_indName_2810_, v_tail_2811_, v___x_2812_, v___x_2813_, v___x_2814_, v_a_2815_, v_range_2816_, v_b_2817_, v_i_2818_, v___y_2821_, v___y_2822_, v___y_2823_, v___y_2824_);
return v___x_2826_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1___boxed(lean_object** _args){
lean_object* v_val_2827_ = _args[0];
lean_object* v_indName_2828_ = _args[1];
lean_object* v_tail_2829_ = _args[2];
lean_object* v___x_2830_ = _args[3];
lean_object* v___x_2831_ = _args[4];
lean_object* v___x_2832_ = _args[5];
lean_object* v_a_2833_ = _args[6];
lean_object* v_range_2834_ = _args[7];
lean_object* v_b_2835_ = _args[8];
lean_object* v_i_2836_ = _args[9];
lean_object* v_hs_2837_ = _args[10];
lean_object* v_hl_2838_ = _args[11];
lean_object* v___y_2839_ = _args[12];
lean_object* v___y_2840_ = _args[13];
lean_object* v___y_2841_ = _args[14];
lean_object* v___y_2842_ = _args[15];
lean_object* v___y_2843_ = _args[16];
_start:
{
lean_object* v_res_2844_; 
v_res_2844_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__1(v_val_2827_, v_indName_2828_, v_tail_2829_, v___x_2830_, v___x_2831_, v___x_2832_, v_a_2833_, v_range_2834_, v_b_2835_, v_i_2836_, v_hs_2837_, v_hl_2838_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_);
lean_dec(v___y_2842_);
lean_dec_ref(v___y_2841_);
lean_dec(v___y_2840_);
lean_dec_ref(v___y_2839_);
lean_dec_ref(v_range_2834_);
return v_res_2844_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0(lean_object* v_00_u03b1_2845_, lean_object* v_attrName_2846_, lean_object* v_declName_2847_, lean_object* v_asyncPrefix_x3f_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_){
_start:
{
lean_object* v___x_2854_; 
v___x_2854_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___redArg(v_attrName_2846_, v_declName_2847_, v_asyncPrefix_x3f_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_);
return v___x_2854_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2855_, lean_object* v_attrName_2856_, lean_object* v_declName_2857_, lean_object* v_asyncPrefix_x3f_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_){
_start:
{
lean_object* v_res_2864_; 
v_res_2864_ = l_Lean_throwAttrNotInAsyncCtx___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__0(v_00_u03b1_2855_, v_attrName_2856_, v_declName_2857_, v_asyncPrefix_x3f_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_);
lean_dec(v___y_2862_);
lean_dec_ref(v___y_2861_);
lean_dec(v___y_2860_);
lean_dec_ref(v___y_2859_);
return v_res_2864_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1(lean_object* v_00_u03b1_2865_, lean_object* v_attrName_2866_, lean_object* v_declName_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_){
_start:
{
lean_object* v___x_2873_; 
v___x_2873_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___redArg(v_attrName_2866_, v_declName_2867_, v___y_2868_, v___y_2869_, v___y_2870_, v___y_2871_);
return v___x_2873_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2874_, lean_object* v_attrName_2875_, lean_object* v_declName_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_){
_start:
{
lean_object* v_res_2882_; 
v_res_2882_ = l_Lean_throwAttrDeclInImportedModule___at___00Lean_TagAttribute_setTag___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim_spec__0_spec__1(v_00_u03b1_2874_, v_attrName_2875_, v_declName_2876_, v___y_2877_, v___y_2878_, v___y_2879_, v___y_2880_);
lean_dec(v___y_2880_);
lean_dec_ref(v___y_2879_);
lean_dec(v___y_2878_);
lean_dec_ref(v___y_2877_);
return v_res_2882_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorElim___lam__0(lean_object* v_indName_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_){
_start:
{
lean_object* v___x_2889_; 
lean_inc(v_indName_2883_);
v___x_2889_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType(v_indName_2883_, v___y_2884_, v___y_2885_, v___y_2886_, v___y_2887_);
if (lean_obj_tag(v___x_2889_) == 0)
{
lean_object* v___x_2890_; 
lean_dec_ref_known(v___x_2889_, 1);
lean_inc(v_indName_2883_);
v___x_2890_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim(v_indName_2883_, v___y_2884_, v___y_2885_, v___y_2886_, v___y_2887_);
if (lean_obj_tag(v___x_2890_) == 0)
{
lean_object* v___x_2891_; 
lean_dec_ref_known(v___x_2890_, 1);
v___x_2891_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkConstructorElim(v_indName_2883_, v___y_2884_, v___y_2885_, v___y_2886_, v___y_2887_);
return v___x_2891_;
}
else
{
lean_dec(v_indName_2883_);
return v___x_2890_;
}
}
else
{
lean_dec(v_indName_2883_);
return v___x_2889_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorElim___lam__0___boxed(lean_object* v_indName_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_){
_start:
{
lean_object* v_res_2898_; 
v_res_2898_ = l_Lean_mkCtorElim___lam__0(v_indName_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_);
lean_dec(v___y_2896_);
lean_dec_ref(v___y_2895_);
lean_dec(v___y_2894_);
lean_dec_ref(v___y_2893_);
return v_res_2898_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0(lean_object* v_declName_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_){
_start:
{
lean_object* v___x_2905_; 
v___x_2905_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_declName_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_);
if (lean_obj_tag(v___x_2905_) == 0)
{
lean_object* v_a_2906_; lean_object* v___x_2908_; uint8_t v_isShared_2909_; uint8_t v_isSharedCheck_2921_; 
v_a_2906_ = lean_ctor_get(v___x_2905_, 0);
v_isSharedCheck_2921_ = !lean_is_exclusive(v___x_2905_);
if (v_isSharedCheck_2921_ == 0)
{
v___x_2908_ = v___x_2905_;
v_isShared_2909_ = v_isSharedCheck_2921_;
goto v_resetjp_2907_;
}
else
{
lean_inc(v_a_2906_);
lean_dec(v___x_2905_);
v___x_2908_ = lean_box(0);
v_isShared_2909_ = v_isSharedCheck_2921_;
goto v_resetjp_2907_;
}
v_resetjp_2907_:
{
if (lean_obj_tag(v_a_2906_) == 5)
{
lean_object* v_val_2910_; uint8_t v_hasLargeElim_2911_; lean_object* v___x_2912_; lean_object* v___x_2914_; 
v_val_2910_ = lean_ctor_get(v_a_2906_, 0);
lean_inc_ref(v_val_2910_);
lean_dec_ref_known(v_a_2906_, 1);
v_hasLargeElim_2911_ = lean_ctor_get_uint8(v_val_2910_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_2910_);
v___x_2912_ = lean_box(v_hasLargeElim_2911_);
if (v_isShared_2909_ == 0)
{
lean_ctor_set(v___x_2908_, 0, v___x_2912_);
v___x_2914_ = v___x_2908_;
goto v_reusejp_2913_;
}
else
{
lean_object* v_reuseFailAlloc_2915_; 
v_reuseFailAlloc_2915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2915_, 0, v___x_2912_);
v___x_2914_ = v_reuseFailAlloc_2915_;
goto v_reusejp_2913_;
}
v_reusejp_2913_:
{
return v___x_2914_;
}
}
else
{
uint8_t v___x_2916_; lean_object* v___x_2917_; lean_object* v___x_2919_; 
lean_dec(v_a_2906_);
v___x_2916_ = 0;
v___x_2917_ = lean_box(v___x_2916_);
if (v_isShared_2909_ == 0)
{
lean_ctor_set(v___x_2908_, 0, v___x_2917_);
v___x_2919_ = v___x_2908_;
goto v_reusejp_2918_;
}
else
{
lean_object* v_reuseFailAlloc_2920_; 
v_reuseFailAlloc_2920_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2920_, 0, v___x_2917_);
v___x_2919_ = v_reuseFailAlloc_2920_;
goto v_reusejp_2918_;
}
v_reusejp_2918_:
{
return v___x_2919_;
}
}
}
}
else
{
lean_object* v_a_2922_; lean_object* v___x_2924_; uint8_t v_isShared_2925_; uint8_t v_isSharedCheck_2929_; 
v_a_2922_ = lean_ctor_get(v___x_2905_, 0);
v_isSharedCheck_2929_ = !lean_is_exclusive(v___x_2905_);
if (v_isSharedCheck_2929_ == 0)
{
v___x_2924_ = v___x_2905_;
v_isShared_2925_ = v_isSharedCheck_2929_;
goto v_resetjp_2923_;
}
else
{
lean_inc(v_a_2922_);
lean_dec(v___x_2905_);
v___x_2924_ = lean_box(0);
v_isShared_2925_ = v_isSharedCheck_2929_;
goto v_resetjp_2923_;
}
v_resetjp_2923_:
{
lean_object* v___x_2927_; 
if (v_isShared_2925_ == 0)
{
v___x_2927_ = v___x_2924_;
goto v_reusejp_2926_;
}
else
{
lean_object* v_reuseFailAlloc_2928_; 
v_reuseFailAlloc_2928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2928_, 0, v_a_2922_);
v___x_2927_ = v_reuseFailAlloc_2928_;
goto v_reusejp_2926_;
}
v_reusejp_2926_:
{
return v___x_2927_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0___boxed(lean_object* v_declName_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_){
_start:
{
lean_object* v_res_2936_; 
v_res_2936_ = l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0(v_declName_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_);
lean_dec(v___y_2934_);
lean_dec_ref(v___y_2933_);
lean_dec(v___y_2932_);
lean_dec_ref(v___y_2931_);
return v_res_2936_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0(lean_object* v___y_2937_, uint8_t v_isExporting_2938_, lean_object* v___x_2939_, lean_object* v___y_2940_, lean_object* v___x_2941_, lean_object* v_a_x3f_2942_){
_start:
{
lean_object* v___x_2944_; lean_object* v_env_2945_; lean_object* v_nextMacroScope_2946_; lean_object* v_ngen_2947_; lean_object* v_auxDeclNGen_2948_; lean_object* v_traceState_2949_; lean_object* v_recordedDeps_2950_; lean_object* v_messages_2951_; lean_object* v_infoState_2952_; lean_object* v_snapshotTasks_2953_; lean_object* v___x_2955_; uint8_t v_isShared_2956_; uint8_t v_isSharedCheck_2978_; 
v___x_2944_ = lean_st_ref_take(v___y_2937_);
v_env_2945_ = lean_ctor_get(v___x_2944_, 0);
v_nextMacroScope_2946_ = lean_ctor_get(v___x_2944_, 1);
v_ngen_2947_ = lean_ctor_get(v___x_2944_, 2);
v_auxDeclNGen_2948_ = lean_ctor_get(v___x_2944_, 3);
v_traceState_2949_ = lean_ctor_get(v___x_2944_, 4);
v_recordedDeps_2950_ = lean_ctor_get(v___x_2944_, 6);
v_messages_2951_ = lean_ctor_get(v___x_2944_, 7);
v_infoState_2952_ = lean_ctor_get(v___x_2944_, 8);
v_snapshotTasks_2953_ = lean_ctor_get(v___x_2944_, 9);
v_isSharedCheck_2978_ = !lean_is_exclusive(v___x_2944_);
if (v_isSharedCheck_2978_ == 0)
{
lean_object* v_unused_2979_; 
v_unused_2979_ = lean_ctor_get(v___x_2944_, 5);
lean_dec(v_unused_2979_);
v___x_2955_ = v___x_2944_;
v_isShared_2956_ = v_isSharedCheck_2978_;
goto v_resetjp_2954_;
}
else
{
lean_inc(v_snapshotTasks_2953_);
lean_inc(v_infoState_2952_);
lean_inc(v_messages_2951_);
lean_inc(v_recordedDeps_2950_);
lean_inc(v_traceState_2949_);
lean_inc(v_auxDeclNGen_2948_);
lean_inc(v_ngen_2947_);
lean_inc(v_nextMacroScope_2946_);
lean_inc(v_env_2945_);
lean_dec(v___x_2944_);
v___x_2955_ = lean_box(0);
v_isShared_2956_ = v_isSharedCheck_2978_;
goto v_resetjp_2954_;
}
v_resetjp_2954_:
{
lean_object* v___x_2957_; lean_object* v___x_2959_; 
v___x_2957_ = l_Lean_Environment_setExporting(v_env_2945_, v_isExporting_2938_);
if (v_isShared_2956_ == 0)
{
lean_ctor_set(v___x_2955_, 5, v___x_2939_);
lean_ctor_set(v___x_2955_, 0, v___x_2957_);
v___x_2959_ = v___x_2955_;
goto v_reusejp_2958_;
}
else
{
lean_object* v_reuseFailAlloc_2977_; 
v_reuseFailAlloc_2977_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2977_, 0, v___x_2957_);
lean_ctor_set(v_reuseFailAlloc_2977_, 1, v_nextMacroScope_2946_);
lean_ctor_set(v_reuseFailAlloc_2977_, 2, v_ngen_2947_);
lean_ctor_set(v_reuseFailAlloc_2977_, 3, v_auxDeclNGen_2948_);
lean_ctor_set(v_reuseFailAlloc_2977_, 4, v_traceState_2949_);
lean_ctor_set(v_reuseFailAlloc_2977_, 5, v___x_2939_);
lean_ctor_set(v_reuseFailAlloc_2977_, 6, v_recordedDeps_2950_);
lean_ctor_set(v_reuseFailAlloc_2977_, 7, v_messages_2951_);
lean_ctor_set(v_reuseFailAlloc_2977_, 8, v_infoState_2952_);
lean_ctor_set(v_reuseFailAlloc_2977_, 9, v_snapshotTasks_2953_);
v___x_2959_ = v_reuseFailAlloc_2977_;
goto v_reusejp_2958_;
}
v_reusejp_2958_:
{
lean_object* v___x_2960_; lean_object* v___x_2961_; lean_object* v_mctx_2962_; lean_object* v_zetaDeltaFVarIds_2963_; lean_object* v_postponed_2964_; lean_object* v_diag_2965_; lean_object* v___x_2967_; uint8_t v_isShared_2968_; uint8_t v_isSharedCheck_2975_; 
v___x_2960_ = lean_st_ref_put(v___y_2937_, v___x_2959_);
v___x_2961_ = lean_st_ref_take(v___y_2940_);
v_mctx_2962_ = lean_ctor_get(v___x_2961_, 0);
v_zetaDeltaFVarIds_2963_ = lean_ctor_get(v___x_2961_, 2);
v_postponed_2964_ = lean_ctor_get(v___x_2961_, 3);
v_diag_2965_ = lean_ctor_get(v___x_2961_, 4);
v_isSharedCheck_2975_ = !lean_is_exclusive(v___x_2961_);
if (v_isSharedCheck_2975_ == 0)
{
lean_object* v_unused_2976_; 
v_unused_2976_ = lean_ctor_get(v___x_2961_, 1);
lean_dec(v_unused_2976_);
v___x_2967_ = v___x_2961_;
v_isShared_2968_ = v_isSharedCheck_2975_;
goto v_resetjp_2966_;
}
else
{
lean_inc(v_diag_2965_);
lean_inc(v_postponed_2964_);
lean_inc(v_zetaDeltaFVarIds_2963_);
lean_inc(v_mctx_2962_);
lean_dec(v___x_2961_);
v___x_2967_ = lean_box(0);
v_isShared_2968_ = v_isSharedCheck_2975_;
goto v_resetjp_2966_;
}
v_resetjp_2966_:
{
lean_object* v___x_2969_; lean_object* v___x_2971_; 
v___x_2969_ = lean_box(0);
if (v_isShared_2968_ == 0)
{
lean_ctor_set(v___x_2967_, 1, v___x_2941_);
v___x_2971_ = v___x_2967_;
goto v_reusejp_2970_;
}
else
{
lean_object* v_reuseFailAlloc_2974_; 
v_reuseFailAlloc_2974_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2974_, 0, v_mctx_2962_);
lean_ctor_set(v_reuseFailAlloc_2974_, 1, v___x_2941_);
lean_ctor_set(v_reuseFailAlloc_2974_, 2, v_zetaDeltaFVarIds_2963_);
lean_ctor_set(v_reuseFailAlloc_2974_, 3, v_postponed_2964_);
lean_ctor_set(v_reuseFailAlloc_2974_, 4, v_diag_2965_);
v___x_2971_ = v_reuseFailAlloc_2974_;
goto v_reusejp_2970_;
}
v_reusejp_2970_:
{
lean_object* v___x_2972_; lean_object* v___x_2973_; 
v___x_2972_ = lean_st_ref_put(v___y_2940_, v___x_2971_);
v___x_2973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2973_, 0, v___x_2969_);
return v___x_2973_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0___boxed(lean_object* v___y_2980_, lean_object* v_isExporting_2981_, lean_object* v___x_2982_, lean_object* v___y_2983_, lean_object* v___x_2984_, lean_object* v_a_x3f_2985_, lean_object* v___y_2986_){
_start:
{
uint8_t v_isExporting_boxed_2987_; lean_object* v_res_2988_; 
v_isExporting_boxed_2987_ = lean_unbox(v_isExporting_2981_);
v_res_2988_ = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0(v___y_2980_, v_isExporting_boxed_2987_, v___x_2982_, v___y_2983_, v___x_2984_, v_a_x3f_2985_);
lean_dec(v_a_x3f_2985_);
lean_dec(v___y_2983_);
lean_dec(v___y_2980_);
return v_res_2988_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(lean_object* v_x_2989_, uint8_t v_isExporting_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_){
_start:
{
lean_object* v___x_2996_; lean_object* v_env_2997_; lean_object* v___x_2998_; uint8_t v_isModule_2999_; 
v___x_2996_ = lean_st_ref_get(v___y_2994_);
v_env_2997_ = lean_ctor_get(v___x_2996_, 0);
lean_inc_ref(v_env_2997_);
lean_dec(v___x_2996_);
v___x_2998_ = l_Lean_Environment_header(v_env_2997_);
v_isModule_2999_ = lean_ctor_get_uint8(v___x_2998_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_2998_);
if (v_isModule_2999_ == 0)
{
lean_object* v___x_3000_; 
lean_dec_ref(v_env_2997_);
lean_inc(v___y_2994_);
lean_inc_ref(v___y_2993_);
lean_inc(v___y_2992_);
lean_inc_ref(v___y_2991_);
v___x_3000_ = lean_apply_5(v_x_2989_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_, lean_box(0));
return v___x_3000_;
}
else
{
uint8_t v_isExporting_3001_; 
v_isExporting_3001_ = lean_ctor_get_uint8(v_env_2997_, sizeof(void*)*13);
lean_dec_ref(v_env_2997_);
if (v_isExporting_2990_ == 0)
{
if (v_isExporting_3001_ == 0)
{
lean_object* v___x_3068_; 
lean_inc(v___y_2994_);
lean_inc_ref(v___y_2993_);
lean_inc(v___y_2992_);
lean_inc_ref(v___y_2991_);
v___x_3068_ = lean_apply_5(v_x_2989_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_, lean_box(0));
return v___x_3068_;
}
else
{
goto v___jp_3002_;
}
}
else
{
if (v_isExporting_3001_ == 0)
{
goto v___jp_3002_;
}
else
{
lean_object* v___x_3069_; 
lean_inc(v___y_2994_);
lean_inc_ref(v___y_2993_);
lean_inc(v___y_2992_);
lean_inc_ref(v___y_2991_);
v___x_3069_ = lean_apply_5(v_x_2989_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_, lean_box(0));
return v___x_3069_;
}
}
v___jp_3002_:
{
lean_object* v___x_3003_; lean_object* v_env_3004_; lean_object* v_nextMacroScope_3005_; lean_object* v_ngen_3006_; lean_object* v_auxDeclNGen_3007_; lean_object* v_traceState_3008_; lean_object* v_recordedDeps_3009_; lean_object* v_messages_3010_; lean_object* v_infoState_3011_; lean_object* v_snapshotTasks_3012_; lean_object* v___x_3014_; uint8_t v_isShared_3015_; uint8_t v_isSharedCheck_3066_; 
v___x_3003_ = lean_st_ref_take(v___y_2994_);
v_env_3004_ = lean_ctor_get(v___x_3003_, 0);
v_nextMacroScope_3005_ = lean_ctor_get(v___x_3003_, 1);
v_ngen_3006_ = lean_ctor_get(v___x_3003_, 2);
v_auxDeclNGen_3007_ = lean_ctor_get(v___x_3003_, 3);
v_traceState_3008_ = lean_ctor_get(v___x_3003_, 4);
v_recordedDeps_3009_ = lean_ctor_get(v___x_3003_, 6);
v_messages_3010_ = lean_ctor_get(v___x_3003_, 7);
v_infoState_3011_ = lean_ctor_get(v___x_3003_, 8);
v_snapshotTasks_3012_ = lean_ctor_get(v___x_3003_, 9);
v_isSharedCheck_3066_ = !lean_is_exclusive(v___x_3003_);
if (v_isSharedCheck_3066_ == 0)
{
lean_object* v_unused_3067_; 
v_unused_3067_ = lean_ctor_get(v___x_3003_, 5);
lean_dec(v_unused_3067_);
v___x_3014_ = v___x_3003_;
v_isShared_3015_ = v_isSharedCheck_3066_;
goto v_resetjp_3013_;
}
else
{
lean_inc(v_snapshotTasks_3012_);
lean_inc(v_infoState_3011_);
lean_inc(v_messages_3010_);
lean_inc(v_recordedDeps_3009_);
lean_inc(v_traceState_3008_);
lean_inc(v_auxDeclNGen_3007_);
lean_inc(v_ngen_3006_);
lean_inc(v_nextMacroScope_3005_);
lean_inc(v_env_3004_);
lean_dec(v___x_3003_);
v___x_3014_ = lean_box(0);
v_isShared_3015_ = v_isSharedCheck_3066_;
goto v_resetjp_3013_;
}
v_resetjp_3013_:
{
lean_object* v___x_3016_; lean_object* v___x_3017_; lean_object* v___x_3019_; 
v___x_3016_ = l_Lean_Environment_setExporting(v_env_3004_, v_isExporting_2990_);
v___x_3017_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__1);
if (v_isShared_3015_ == 0)
{
lean_ctor_set(v___x_3014_, 5, v___x_3017_);
lean_ctor_set(v___x_3014_, 0, v___x_3016_);
v___x_3019_ = v___x_3014_;
goto v_reusejp_3018_;
}
else
{
lean_object* v_reuseFailAlloc_3065_; 
v_reuseFailAlloc_3065_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_3065_, 0, v___x_3016_);
lean_ctor_set(v_reuseFailAlloc_3065_, 1, v_nextMacroScope_3005_);
lean_ctor_set(v_reuseFailAlloc_3065_, 2, v_ngen_3006_);
lean_ctor_set(v_reuseFailAlloc_3065_, 3, v_auxDeclNGen_3007_);
lean_ctor_set(v_reuseFailAlloc_3065_, 4, v_traceState_3008_);
lean_ctor_set(v_reuseFailAlloc_3065_, 5, v___x_3017_);
lean_ctor_set(v_reuseFailAlloc_3065_, 6, v_recordedDeps_3009_);
lean_ctor_set(v_reuseFailAlloc_3065_, 7, v_messages_3010_);
lean_ctor_set(v_reuseFailAlloc_3065_, 8, v_infoState_3011_);
lean_ctor_set(v_reuseFailAlloc_3065_, 9, v_snapshotTasks_3012_);
v___x_3019_ = v_reuseFailAlloc_3065_;
goto v_reusejp_3018_;
}
v_reusejp_3018_:
{
lean_object* v___x_3020_; lean_object* v___x_3021_; lean_object* v_mctx_3022_; lean_object* v_zetaDeltaFVarIds_3023_; lean_object* v_postponed_3024_; lean_object* v_diag_3025_; lean_object* v___x_3027_; uint8_t v_isShared_3028_; uint8_t v_isSharedCheck_3063_; 
v___x_3020_ = lean_st_ref_put(v___y_2994_, v___x_3019_);
v___x_3021_ = lean_st_ref_take(v___y_2992_);
v_mctx_3022_ = lean_ctor_get(v___x_3021_, 0);
v_zetaDeltaFVarIds_3023_ = lean_ctor_get(v___x_3021_, 2);
v_postponed_3024_ = lean_ctor_get(v___x_3021_, 3);
v_diag_3025_ = lean_ctor_get(v___x_3021_, 4);
v_isSharedCheck_3063_ = !lean_is_exclusive(v___x_3021_);
if (v_isSharedCheck_3063_ == 0)
{
lean_object* v_unused_3064_; 
v_unused_3064_ = lean_ctor_get(v___x_3021_, 1);
lean_dec(v_unused_3064_);
v___x_3027_ = v___x_3021_;
v_isShared_3028_ = v_isSharedCheck_3063_;
goto v_resetjp_3026_;
}
else
{
lean_inc(v_diag_3025_);
lean_inc(v_postponed_3024_);
lean_inc(v_zetaDeltaFVarIds_3023_);
lean_inc(v_mctx_3022_);
lean_dec(v___x_3021_);
v___x_3027_ = lean_box(0);
v_isShared_3028_ = v_isSharedCheck_3063_;
goto v_resetjp_3026_;
}
v_resetjp_3026_:
{
lean_object* v___x_3029_; lean_object* v___x_3031_; 
v___x_3029_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__6);
if (v_isShared_3028_ == 0)
{
lean_ctor_set(v___x_3027_, 1, v___x_3029_);
v___x_3031_ = v___x_3027_;
goto v_reusejp_3030_;
}
else
{
lean_object* v_reuseFailAlloc_3062_; 
v_reuseFailAlloc_3062_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3062_, 0, v_mctx_3022_);
lean_ctor_set(v_reuseFailAlloc_3062_, 1, v___x_3029_);
lean_ctor_set(v_reuseFailAlloc_3062_, 2, v_zetaDeltaFVarIds_3023_);
lean_ctor_set(v_reuseFailAlloc_3062_, 3, v_postponed_3024_);
lean_ctor_set(v_reuseFailAlloc_3062_, 4, v_diag_3025_);
v___x_3031_ = v_reuseFailAlloc_3062_;
goto v_reusejp_3030_;
}
v_reusejp_3030_:
{
lean_object* v___x_3032_; lean_object* v_r_3033_; 
v___x_3032_ = lean_st_ref_put(v___y_2992_, v___x_3031_);
lean_inc(v___y_2994_);
lean_inc_ref(v___y_2993_);
lean_inc(v___y_2992_);
lean_inc_ref(v___y_2991_);
v_r_3033_ = lean_apply_5(v_x_2989_, v___y_2991_, v___y_2992_, v___y_2993_, v___y_2994_, lean_box(0));
if (lean_obj_tag(v_r_3033_) == 0)
{
lean_object* v_a_3034_; lean_object* v___x_3036_; uint8_t v_isShared_3037_; uint8_t v_isSharedCheck_3050_; 
v_a_3034_ = lean_ctor_get(v_r_3033_, 0);
v_isSharedCheck_3050_ = !lean_is_exclusive(v_r_3033_);
if (v_isSharedCheck_3050_ == 0)
{
v___x_3036_ = v_r_3033_;
v_isShared_3037_ = v_isSharedCheck_3050_;
goto v_resetjp_3035_;
}
else
{
lean_inc(v_a_3034_);
lean_dec(v_r_3033_);
v___x_3036_ = lean_box(0);
v_isShared_3037_ = v_isSharedCheck_3050_;
goto v_resetjp_3035_;
}
v_resetjp_3035_:
{
lean_object* v___x_3039_; 
lean_inc(v_a_3034_);
if (v_isShared_3037_ == 0)
{
lean_ctor_set_tag(v___x_3036_, 1);
v___x_3039_ = v___x_3036_;
goto v_reusejp_3038_;
}
else
{
lean_object* v_reuseFailAlloc_3049_; 
v_reuseFailAlloc_3049_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3049_, 0, v_a_3034_);
v___x_3039_ = v_reuseFailAlloc_3049_;
goto v_reusejp_3038_;
}
v_reusejp_3038_:
{
lean_object* v___x_3040_; lean_object* v___x_3042_; uint8_t v_isShared_3043_; uint8_t v_isSharedCheck_3047_; 
v___x_3040_ = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0(v___y_2994_, v_isExporting_3001_, v___x_3017_, v___y_2992_, v___x_3029_, v___x_3039_);
lean_dec_ref(v___x_3039_);
v_isSharedCheck_3047_ = !lean_is_exclusive(v___x_3040_);
if (v_isSharedCheck_3047_ == 0)
{
lean_object* v_unused_3048_; 
v_unused_3048_ = lean_ctor_get(v___x_3040_, 0);
lean_dec(v_unused_3048_);
v___x_3042_ = v___x_3040_;
v_isShared_3043_ = v_isSharedCheck_3047_;
goto v_resetjp_3041_;
}
else
{
lean_dec(v___x_3040_);
v___x_3042_ = lean_box(0);
v_isShared_3043_ = v_isSharedCheck_3047_;
goto v_resetjp_3041_;
}
v_resetjp_3041_:
{
lean_object* v___x_3045_; 
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 0, v_a_3034_);
v___x_3045_ = v___x_3042_;
goto v_reusejp_3044_;
}
else
{
lean_object* v_reuseFailAlloc_3046_; 
v_reuseFailAlloc_3046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3046_, 0, v_a_3034_);
v___x_3045_ = v_reuseFailAlloc_3046_;
goto v_reusejp_3044_;
}
v_reusejp_3044_:
{
return v___x_3045_;
}
}
}
}
}
else
{
lean_object* v_a_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3055_; uint8_t v_isShared_3056_; uint8_t v_isSharedCheck_3060_; 
v_a_3051_ = lean_ctor_get(v_r_3033_, 0);
lean_inc(v_a_3051_);
lean_dec_ref_known(v_r_3033_, 1);
v___x_3052_ = lean_box(0);
v___x_3053_ = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___lam__0(v___y_2994_, v_isExporting_3001_, v___x_3017_, v___y_2992_, v___x_3029_, v___x_3052_);
v_isSharedCheck_3060_ = !lean_is_exclusive(v___x_3053_);
if (v_isSharedCheck_3060_ == 0)
{
lean_object* v_unused_3061_; 
v_unused_3061_ = lean_ctor_get(v___x_3053_, 0);
lean_dec(v_unused_3061_);
v___x_3055_ = v___x_3053_;
v_isShared_3056_ = v_isSharedCheck_3060_;
goto v_resetjp_3054_;
}
else
{
lean_dec(v___x_3053_);
v___x_3055_ = lean_box(0);
v_isShared_3056_ = v_isSharedCheck_3060_;
goto v_resetjp_3054_;
}
v_resetjp_3054_:
{
lean_object* v___x_3058_; 
if (v_isShared_3056_ == 0)
{
lean_ctor_set_tag(v___x_3055_, 1);
lean_ctor_set(v___x_3055_, 0, v_a_3051_);
v___x_3058_ = v___x_3055_;
goto v_reusejp_3057_;
}
else
{
lean_object* v_reuseFailAlloc_3059_; 
v_reuseFailAlloc_3059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3059_, 0, v_a_3051_);
v___x_3058_ = v_reuseFailAlloc_3059_;
goto v_reusejp_3057_;
}
v_reusejp_3057_:
{
return v___x_3058_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg___boxed(lean_object* v_x_3070_, lean_object* v_isExporting_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_){
_start:
{
uint8_t v_isExporting_boxed_3077_; lean_object* v_res_3078_; 
v_isExporting_boxed_3077_ = lean_unbox(v_isExporting_3071_);
v_res_3078_ = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(v_x_3070_, v_isExporting_boxed_3077_, v___y_3072_, v___y_3073_, v___y_3074_, v___y_3075_);
lean_dec(v___y_3075_);
lean_dec_ref(v___y_3074_);
lean_dec(v___y_3073_);
lean_dec_ref(v___y_3072_);
return v_res_3078_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorElim(lean_object* v_indName_3079_, lean_object* v_a_3080_, lean_object* v_a_3081_, lean_object* v_a_3082_, lean_object* v_a_3083_){
_start:
{
lean_object* v___f_3085_; lean_object* v___x_3086_; lean_object* v_env_3087_; lean_object* v___x_3088_; uint8_t v___x_3089_; uint8_t v___x_3090_; 
lean_inc_n(v_indName_3079_, 2);
v___f_3085_ = lean_alloc_closure((void*)(l_Lean_mkCtorElim___lam__0___boxed), 6, 1);
lean_closure_set(v___f_3085_, 0, v_indName_3079_);
v___x_3086_ = lean_st_ref_get(v_a_3083_);
v_env_3087_ = lean_ctor_get(v___x_3086_, 0);
lean_inc_ref(v_env_3087_);
lean_dec(v___x_3086_);
v___x_3088_ = l_Lean_mkCtorIdxName(v_indName_3079_);
v___x_3089_ = 1;
v___x_3090_ = l_Lean_Environment_contains(v_env_3087_, v___x_3088_, v___x_3089_);
if (v___x_3090_ == 0)
{
lean_object* v___x_3091_; lean_object* v___x_3092_; 
lean_dec_ref(v___f_3085_);
lean_dec(v_indName_3079_);
v___x_3091_ = lean_box(0);
v___x_3092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3092_, 0, v___x_3091_);
return v___x_3092_;
}
else
{
lean_object* v___x_3093_; 
lean_inc(v_indName_3079_);
v___x_3093_ = l_Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0(v_indName_3079_, v_a_3080_, v_a_3081_, v_a_3082_, v_a_3083_);
if (lean_obj_tag(v___x_3093_) == 0)
{
lean_object* v_a_3094_; lean_object* v___x_3096_; uint8_t v_isShared_3097_; uint8_t v_isSharedCheck_3155_; 
v_a_3094_ = lean_ctor_get(v___x_3093_, 0);
v_isSharedCheck_3155_ = !lean_is_exclusive(v___x_3093_);
if (v_isSharedCheck_3155_ == 0)
{
v___x_3096_ = v___x_3093_;
v_isShared_3097_ = v_isSharedCheck_3155_;
goto v_resetjp_3095_;
}
else
{
lean_inc(v_a_3094_);
lean_dec(v___x_3093_);
v___x_3096_ = lean_box(0);
v_isShared_3097_ = v_isSharedCheck_3155_;
goto v_resetjp_3095_;
}
v_resetjp_3095_:
{
if (lean_obj_tag(v_a_3094_) == 5)
{
lean_object* v_val_3098_; lean_object* v___x_3099_; lean_object* v___x_3100_; uint8_t v___x_3101_; 
v_val_3098_ = lean_ctor_get(v_a_3094_, 0);
lean_inc_ref(v_val_3098_);
lean_dec_ref_known(v_a_3094_, 1);
v___x_3099_ = lean_unsigned_to_nat(1u);
v___x_3100_ = l_Lean_InductiveVal_numCtors(v_val_3098_);
v___x_3101_ = lean_nat_dec_lt(v___x_3099_, v___x_3100_);
lean_dec(v___x_3100_);
if (v___x_3101_ == 0)
{
lean_object* v___x_3102_; lean_object* v___x_3104_; 
lean_dec_ref(v_val_3098_);
lean_dec_ref(v___f_3085_);
lean_dec(v_indName_3079_);
v___x_3102_ = lean_box(0);
if (v_isShared_3097_ == 0)
{
lean_ctor_set(v___x_3096_, 0, v___x_3102_);
v___x_3104_ = v___x_3096_;
goto v_reusejp_3103_;
}
else
{
lean_object* v_reuseFailAlloc_3105_; 
v_reuseFailAlloc_3105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3105_, 0, v___x_3102_);
v___x_3104_ = v_reuseFailAlloc_3105_;
goto v_reusejp_3103_;
}
v_reusejp_3103_:
{
return v___x_3104_;
}
}
else
{
lean_object* v_toConstantVal_3106_; lean_object* v_type_3107_; lean_object* v___x_3108_; 
lean_del_object(v___x_3096_);
v_toConstantVal_3106_ = lean_ctor_get(v_val_3098_, 0);
lean_inc_ref(v_toConstantVal_3106_);
lean_dec_ref(v_val_3098_);
v_type_3107_ = lean_ctor_get(v_toConstantVal_3106_, 2);
lean_inc_ref(v_type_3107_);
lean_dec_ref(v_toConstantVal_3106_);
v___x_3108_ = l_Lean_Meta_isPropFormerType(v_type_3107_, v_a_3080_, v_a_3081_, v_a_3082_, v_a_3083_);
if (lean_obj_tag(v___x_3108_) == 0)
{
lean_object* v_a_3109_; lean_object* v___x_3111_; uint8_t v_isShared_3112_; uint8_t v_isSharedCheck_3142_; 
v_a_3109_ = lean_ctor_get(v___x_3108_, 0);
v_isSharedCheck_3142_ = !lean_is_exclusive(v___x_3108_);
if (v_isSharedCheck_3142_ == 0)
{
v___x_3111_ = v___x_3108_;
v_isShared_3112_ = v_isSharedCheck_3142_;
goto v_resetjp_3110_;
}
else
{
lean_inc(v_a_3109_);
lean_dec(v___x_3108_);
v___x_3111_ = lean_box(0);
v_isShared_3112_ = v_isSharedCheck_3142_;
goto v_resetjp_3110_;
}
v_resetjp_3110_:
{
uint8_t v___x_3113_; 
v___x_3113_ = lean_unbox(v_a_3109_);
if (v___x_3113_ == 0)
{
lean_object* v___x_3114_; 
lean_del_object(v___x_3111_);
lean_inc(v_indName_3079_);
v___x_3114_ = l_Lean_isLargeEliminating___at___00Lean_mkCtorElim_spec__0(v_indName_3079_, v_a_3080_, v_a_3081_, v_a_3082_, v_a_3083_);
if (lean_obj_tag(v___x_3114_) == 0)
{
lean_object* v_a_3115_; lean_object* v___x_3117_; uint8_t v_isShared_3118_; uint8_t v_isSharedCheck_3129_; 
v_a_3115_ = lean_ctor_get(v___x_3114_, 0);
v_isSharedCheck_3129_ = !lean_is_exclusive(v___x_3114_);
if (v_isSharedCheck_3129_ == 0)
{
v___x_3117_ = v___x_3114_;
v_isShared_3118_ = v_isSharedCheck_3129_;
goto v_resetjp_3116_;
}
else
{
lean_inc(v_a_3115_);
lean_dec(v___x_3114_);
v___x_3117_ = lean_box(0);
v_isShared_3118_ = v_isSharedCheck_3129_;
goto v_resetjp_3116_;
}
v_resetjp_3116_:
{
uint8_t v___x_3119_; 
v___x_3119_ = lean_unbox(v_a_3115_);
if (v___x_3119_ == 0)
{
lean_object* v___x_3120_; lean_object* v___x_3122_; 
lean_dec(v_a_3115_);
lean_dec(v_a_3109_);
lean_dec_ref(v___f_3085_);
lean_dec(v_indName_3079_);
v___x_3120_ = lean_box(0);
if (v_isShared_3118_ == 0)
{
lean_ctor_set(v___x_3117_, 0, v___x_3120_);
v___x_3122_ = v___x_3117_;
goto v_reusejp_3121_;
}
else
{
lean_object* v_reuseFailAlloc_3123_; 
v_reuseFailAlloc_3123_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3123_, 0, v___x_3120_);
v___x_3122_ = v_reuseFailAlloc_3123_;
goto v_reusejp_3121_;
}
v_reusejp_3121_:
{
return v___x_3122_;
}
}
else
{
uint8_t v___x_3124_; 
lean_del_object(v___x_3117_);
v___x_3124_ = l_Lean_isPrivateName(v_indName_3079_);
lean_dec(v_indName_3079_);
if (v___x_3124_ == 0)
{
uint8_t v___x_3125_; lean_object* v___x_3126_; 
lean_dec(v_a_3109_);
v___x_3125_ = lean_unbox(v_a_3115_);
lean_dec(v_a_3115_);
v___x_3126_ = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(v___f_3085_, v___x_3125_, v_a_3080_, v_a_3081_, v_a_3082_, v_a_3083_);
return v___x_3126_;
}
else
{
uint8_t v___x_3127_; lean_object* v___x_3128_; 
lean_dec(v_a_3115_);
v___x_3127_ = lean_unbox(v_a_3109_);
lean_dec(v_a_3109_);
v___x_3128_ = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(v___f_3085_, v___x_3127_, v_a_3080_, v_a_3081_, v_a_3082_, v_a_3083_);
return v___x_3128_;
}
}
}
}
else
{
lean_object* v_a_3130_; lean_object* v___x_3132_; uint8_t v_isShared_3133_; uint8_t v_isSharedCheck_3137_; 
lean_dec(v_a_3109_);
lean_dec_ref(v___f_3085_);
lean_dec(v_indName_3079_);
v_a_3130_ = lean_ctor_get(v___x_3114_, 0);
v_isSharedCheck_3137_ = !lean_is_exclusive(v___x_3114_);
if (v_isSharedCheck_3137_ == 0)
{
v___x_3132_ = v___x_3114_;
v_isShared_3133_ = v_isSharedCheck_3137_;
goto v_resetjp_3131_;
}
else
{
lean_inc(v_a_3130_);
lean_dec(v___x_3114_);
v___x_3132_ = lean_box(0);
v_isShared_3133_ = v_isSharedCheck_3137_;
goto v_resetjp_3131_;
}
v_resetjp_3131_:
{
lean_object* v___x_3135_; 
if (v_isShared_3133_ == 0)
{
v___x_3135_ = v___x_3132_;
goto v_reusejp_3134_;
}
else
{
lean_object* v_reuseFailAlloc_3136_; 
v_reuseFailAlloc_3136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3136_, 0, v_a_3130_);
v___x_3135_ = v_reuseFailAlloc_3136_;
goto v_reusejp_3134_;
}
v_reusejp_3134_:
{
return v___x_3135_;
}
}
}
}
else
{
lean_object* v___x_3138_; lean_object* v___x_3140_; 
lean_dec(v_a_3109_);
lean_dec_ref(v___f_3085_);
lean_dec(v_indName_3079_);
v___x_3138_ = lean_box(0);
if (v_isShared_3112_ == 0)
{
lean_ctor_set(v___x_3111_, 0, v___x_3138_);
v___x_3140_ = v___x_3111_;
goto v_reusejp_3139_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v___x_3138_);
v___x_3140_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3139_;
}
v_reusejp_3139_:
{
return v___x_3140_;
}
}
}
}
else
{
lean_object* v_a_3143_; lean_object* v___x_3145_; uint8_t v_isShared_3146_; uint8_t v_isSharedCheck_3150_; 
lean_dec_ref(v___f_3085_);
lean_dec(v_indName_3079_);
v_a_3143_ = lean_ctor_get(v___x_3108_, 0);
v_isSharedCheck_3150_ = !lean_is_exclusive(v___x_3108_);
if (v_isSharedCheck_3150_ == 0)
{
v___x_3145_ = v___x_3108_;
v_isShared_3146_ = v_isSharedCheck_3150_;
goto v_resetjp_3144_;
}
else
{
lean_inc(v_a_3143_);
lean_dec(v___x_3108_);
v___x_3145_ = lean_box(0);
v_isShared_3146_ = v_isSharedCheck_3150_;
goto v_resetjp_3144_;
}
v_resetjp_3144_:
{
lean_object* v___x_3148_; 
if (v_isShared_3146_ == 0)
{
v___x_3148_ = v___x_3145_;
goto v_reusejp_3147_;
}
else
{
lean_object* v_reuseFailAlloc_3149_; 
v_reuseFailAlloc_3149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3149_, 0, v_a_3143_);
v___x_3148_ = v_reuseFailAlloc_3149_;
goto v_reusejp_3147_;
}
v_reusejp_3147_:
{
return v___x_3148_;
}
}
}
}
}
else
{
lean_object* v___x_3151_; lean_object* v___x_3153_; 
lean_dec(v_a_3094_);
lean_dec_ref(v___f_3085_);
lean_dec(v_indName_3079_);
v___x_3151_ = lean_box(0);
if (v_isShared_3097_ == 0)
{
lean_ctor_set(v___x_3096_, 0, v___x_3151_);
v___x_3153_ = v___x_3096_;
goto v_reusejp_3152_;
}
else
{
lean_object* v_reuseFailAlloc_3154_; 
v_reuseFailAlloc_3154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3154_, 0, v___x_3151_);
v___x_3153_ = v_reuseFailAlloc_3154_;
goto v_reusejp_3152_;
}
v_reusejp_3152_:
{
return v___x_3153_;
}
}
}
}
else
{
lean_object* v_a_3156_; lean_object* v___x_3158_; uint8_t v_isShared_3159_; uint8_t v_isSharedCheck_3163_; 
lean_dec_ref(v___f_3085_);
lean_dec(v_indName_3079_);
v_a_3156_ = lean_ctor_get(v___x_3093_, 0);
v_isSharedCheck_3163_ = !lean_is_exclusive(v___x_3093_);
if (v_isSharedCheck_3163_ == 0)
{
v___x_3158_ = v___x_3093_;
v_isShared_3159_ = v_isSharedCheck_3163_;
goto v_resetjp_3157_;
}
else
{
lean_inc(v_a_3156_);
lean_dec(v___x_3093_);
v___x_3158_ = lean_box(0);
v_isShared_3159_ = v_isSharedCheck_3163_;
goto v_resetjp_3157_;
}
v_resetjp_3157_:
{
lean_object* v___x_3161_; 
if (v_isShared_3159_ == 0)
{
v___x_3161_ = v___x_3158_;
goto v_reusejp_3160_;
}
else
{
lean_object* v_reuseFailAlloc_3162_; 
v_reuseFailAlloc_3162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3162_, 0, v_a_3156_);
v___x_3161_ = v_reuseFailAlloc_3162_;
goto v_reusejp_3160_;
}
v_reusejp_3160_:
{
return v___x_3161_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkCtorElim___boxed(lean_object* v_indName_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_){
_start:
{
lean_object* v_res_3170_; 
v_res_3170_ = l_Lean_mkCtorElim(v_indName_3164_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_);
lean_dec(v_a_3168_);
lean_dec_ref(v_a_3167_);
lean_dec(v_a_3166_);
lean_dec_ref(v_a_3165_);
return v_res_3170_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1(lean_object* v_00_u03b1_3171_, lean_object* v_x_3172_, uint8_t v_isExporting_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_){
_start:
{
lean_object* v___x_3179_; 
v___x_3179_ = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___redArg(v_x_3172_, v_isExporting_3173_, v___y_3174_, v___y_3175_, v___y_3176_, v___y_3177_);
return v___x_3179_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1___boxed(lean_object* v_00_u03b1_3180_, lean_object* v_x_3181_, lean_object* v_isExporting_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_){
_start:
{
uint8_t v_isExporting_boxed_3188_; lean_object* v_res_3189_; 
v_isExporting_boxed_3188_ = lean_unbox(v_isExporting_3182_);
v_res_3189_ = l_Lean_withExporting___at___00Lean_mkCtorElim_spec__1(v_00_u03b1_3180_, v_x_3181_, v_isExporting_boxed_3188_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_);
lean_dec(v___y_3186_);
lean_dec_ref(v___y_3185_);
lean_dec(v___y_3184_);
lean_dec_ref(v___y_3183_);
return v_res_3189_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object* v_stx_3192_){
_start:
{
lean_object* v___x_3193_; 
v___x_3193_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
return v___x_3193_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v_stx_3194_){
_start:
{
lean_object* v_res_3195_; 
v_res_3195_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(v_stx_3194_);
lean_dec(v_stx_3194_);
return v_res_3195_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object* v_decl_3196_, lean_object* v_____r_3197_, lean_object* v___y_3198_, lean_object* v___y_3199_, lean_object* v___y_3200_, lean_object* v___y_3201_){
_start:
{
lean_object* v___x_3203_; 
lean_inc(v_decl_3196_);
v___x_3203_ = l_Lean_mkCtorIdx(v_decl_3196_, v___y_3198_, v___y_3199_, v___y_3200_, v___y_3201_);
if (lean_obj_tag(v___x_3203_) == 0)
{
lean_object* v___x_3204_; 
lean_dec_ref_known(v___x_3203_, 1);
v___x_3204_ = l_Lean_mkCtorElim(v_decl_3196_, v___y_3198_, v___y_3199_, v___y_3200_, v___y_3201_);
return v___x_3204_;
}
else
{
lean_dec(v_decl_3196_);
return v___x_3203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v_decl_3205_, lean_object* v_____r_3206_, lean_object* v___y_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_){
_start:
{
lean_object* v_res_3212_; 
v_res_3212_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(v_decl_3205_, v_____r_3206_, v___y_3207_, v___y_3208_, v___y_3209_, v___y_3210_);
lean_dec(v___y_3210_);
lean_dec_ref(v___y_3209_);
lean_dec(v___y_3208_);
lean_dec_ref(v___y_3207_);
return v_res_3212_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_3214_; lean_object* v___x_3215_; 
v___x_3214_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__0));
v___x_3215_ = l_Lean_stringToMessageData(v___x_3214_);
return v___x_3215_;
}
}
static lean_object* _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_3217_; lean_object* v___x_3218_; 
v___x_3217_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__2));
v___x_3218_ = l_Lean_stringToMessageData(v___x_3217_);
return v___x_3218_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg(lean_object* v_name_3222_, uint8_t v_kind_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_, lean_object* v___y_3226_, lean_object* v___y_3227_){
_start:
{
lean_object* v___x_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___y_3235_; 
v___x_3229_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__1, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__1_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__1);
v___x_3230_ = l_Lean_MessageData_ofName(v_name_3222_);
v___x_3231_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3231_, 0, v___x_3229_);
lean_ctor_set(v___x_3231_, 1, v___x_3230_);
v___x_3232_ = lean_obj_once(&l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__3, &l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__3_once, _init_l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__3);
v___x_3233_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3233_, 0, v___x_3231_);
lean_ctor_set(v___x_3233_, 1, v___x_3232_);
switch(v_kind_3223_)
{
case 0:
{
lean_object* v___x_3242_; 
v___x_3242_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__4));
v___y_3235_ = v___x_3242_;
goto v___jp_3234_;
}
case 1:
{
lean_object* v___x_3243_; 
v___x_3243_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__5));
v___y_3235_ = v___x_3243_;
goto v___jp_3234_;
}
default: 
{
lean_object* v___x_3244_; 
v___x_3244_ = ((lean_object*)(l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___closed__6));
v___y_3235_ = v___x_3244_;
goto v___jp_3234_;
}
}
v___jp_3234_:
{
lean_object* v___x_3236_; lean_object* v___x_3237_; lean_object* v___x_3238_; lean_object* v___x_3239_; lean_object* v___x_3240_; lean_object* v___x_3241_; 
lean_inc_ref(v___y_3235_);
v___x_3236_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3236_, 0, v___y_3235_);
v___x_3237_ = l_Lean_MessageData_ofFormat(v___x_3236_);
v___x_3238_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3238_, 0, v___x_3233_);
lean_ctor_set(v___x_3238_, 1, v___x_3237_);
v___x_3239_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3);
v___x_3240_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3240_, 0, v___x_3238_);
lean_ctor_set(v___x_3240_, 1, v___x_3239_);
v___x_3241_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_withMkPULiftUp_spec__0___redArg(v___x_3240_, v___y_3224_, v___y_3225_, v___y_3226_, v___y_3227_);
return v___x_3241_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg___boxed(lean_object* v_name_3245_, lean_object* v_kind_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_){
_start:
{
uint8_t v_kind_boxed_3252_; lean_object* v_res_3253_; 
v_kind_boxed_3252_ = lean_unbox(v_kind_3246_);
v_res_3253_ = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg(v_name_3245_, v_kind_boxed_3252_, v___y_3247_, v___y_3248_, v___y_3249_, v___y_3250_);
lean_dec(v___y_3250_);
lean_dec_ref(v___y_3249_);
lean_dec(v___y_3248_);
lean_dec_ref(v___y_3247_);
return v_res_3253_;
}
}
static uint64_t _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3260_; uint64_t v___x_3261_; 
v___x_3260_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3261_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_3260_);
return v___x_3261_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
uint64_t v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; 
v___x_3262_ = lean_uint64_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3263_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3264_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3264_, 0, v___x_3263_);
lean_ctor_set_uint64(v___x_3264_, sizeof(void*)*1, v___x_3262_);
return v___x_3264_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3265_; lean_object* v___x_3266_; 
v___x_3265_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___redArg___closed__0);
v___x_3266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3266_, 0, v___x_3265_);
return v___x_3266_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3267_; lean_object* v___x_3268_; 
v___x_3267_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3268_, 0, v___x_3267_);
lean_ctor_set(v___x_3268_, 1, v___x_3267_);
return v___x_3268_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3269_; lean_object* v___x_3270_; 
v___x_3269_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3270_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3270_, 0, v___x_3269_);
lean_ctor_set(v___x_3270_, 1, v___x_3269_);
lean_ctor_set(v___x_3270_, 2, v___x_3269_);
lean_ctor_set(v___x_3270_, 3, v___x_3269_);
lean_ctor_set(v___x_3270_, 4, v___x_3269_);
return v___x_3270_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object* v___x_3271_, lean_object* v___x_3272_, lean_object* v___x_3273_, lean_object* v_decl_3274_, lean_object* v___stx_3275_, uint8_t v_kind_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_){
_start:
{
uint8_t v___x_3280_; uint8_t v___x_3281_; uint8_t v___x_3282_; uint8_t v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; size_t v___x_3289_; lean_object* v___x_3290_; lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v___y_3307_; 
v___x_3280_ = 0;
v___x_3281_ = l_Lean_instBEqAttributeKind_beq(v_kind_3276_, v___x_3280_);
v___x_3282_ = 1;
v___x_3283_ = 0;
v___x_3284_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3285_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3286_ = lean_unsigned_to_nat(32u);
v___x_3287_ = lean_mk_empty_array_with_capacity(v___x_3286_);
v___x_3288_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__2);
v___x_3289_ = ((size_t)5ULL);
lean_inc_n(v___x_3271_, 7);
v___x_3290_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3290_, 0, v___x_3288_);
lean_ctor_set(v___x_3290_, 1, v___x_3287_);
lean_ctor_set(v___x_3290_, 2, v___x_3271_);
lean_ctor_set(v___x_3290_, 3, v___x_3271_);
lean_ctor_set_usize(v___x_3290_, 4, v___x_3289_);
v___x_3291_ = lean_box(1);
lean_inc_ref(v___x_3290_);
v___x_3292_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3292_, 0, v___x_3285_);
lean_ctor_set(v___x_3292_, 1, v___x_3290_);
lean_ctor_set(v___x_3292_, 2, v___x_3291_);
v___x_3293_ = lean_mk_empty_array_with_capacity(v___x_3271_);
v___x_3294_ = lean_box(0);
lean_inc(v___x_3272_);
v___x_3295_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3295_, 0, v___x_3284_);
lean_ctor_set(v___x_3295_, 1, v___x_3272_);
lean_ctor_set(v___x_3295_, 2, v___x_3292_);
lean_ctor_set(v___x_3295_, 3, v___x_3293_);
lean_ctor_set(v___x_3295_, 4, v___x_3294_);
lean_ctor_set(v___x_3295_, 5, v___x_3271_);
lean_ctor_set(v___x_3295_, 6, v___x_3294_);
lean_ctor_set_uint8(v___x_3295_, sizeof(void*)*7, v___x_3283_);
lean_ctor_set_uint8(v___x_3295_, sizeof(void*)*7 + 1, v___x_3283_);
lean_ctor_set_uint8(v___x_3295_, sizeof(void*)*7 + 2, v___x_3283_);
lean_ctor_set_uint8(v___x_3295_, sizeof(void*)*7 + 3, v___x_3282_);
v___x_3296_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3296_, 0, v___x_3271_);
lean_ctor_set(v___x_3296_, 1, v___x_3271_);
lean_ctor_set(v___x_3296_, 2, v___x_3271_);
lean_ctor_set(v___x_3296_, 3, v___x_3271_);
lean_ctor_set(v___x_3296_, 4, v___x_3285_);
lean_ctor_set(v___x_3296_, 5, v___x_3285_);
lean_ctor_set(v___x_3296_, 6, v___x_3285_);
lean_ctor_set(v___x_3296_, 7, v___x_3285_);
lean_ctor_set(v___x_3296_, 8, v___x_3285_);
lean_ctor_set(v___x_3296_, 9, v___x_3285_);
lean_ctor_set(v___x_3296_, 10, v___x_3285_);
v___x_3297_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__2);
v___x_3298_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__4_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3299_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3299_, 0, v___x_3285_);
lean_ctor_set(v___x_3299_, 1, v___x_3285_);
lean_ctor_set(v___x_3299_, 2, v___x_3271_);
v___x_3300_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__7___closed__0);
v___x_3301_ = lean_obj_once(&l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5, &l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5_once, _init_l_Lean_setReducibilityStatus___at___00Lean_setReducibleAttribute___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__8_spec__11___redArg___closed__5);
v___x_3302_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3302_, 0, v___x_3297_);
lean_ctor_set(v___x_3302_, 1, v___x_3285_);
lean_ctor_set(v___x_3302_, 2, v___x_3298_);
lean_ctor_set(v___x_3302_, 3, v___x_3285_);
lean_ctor_set(v___x_3302_, 4, v___x_3285_);
lean_ctor_set(v___x_3302_, 5, v___x_3285_);
lean_ctor_set(v___x_3302_, 6, v___x_3299_);
lean_ctor_set(v___x_3302_, 7, v___x_3301_);
lean_ctor_set(v___x_3302_, 8, v___x_3300_);
v___x_3303_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2___closed__5_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3304_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3304_, 0, v___x_3296_);
lean_ctor_set(v___x_3304_, 1, v___x_3302_);
lean_ctor_set(v___x_3304_, 2, v___x_3272_);
lean_ctor_set(v___x_3304_, 3, v___x_3290_);
lean_ctor_set(v___x_3304_, 4, v___x_3303_);
v___x_3305_ = lean_st_mk_ref(v___x_3304_);
if (v___x_3281_ == 0)
{
lean_object* v___x_3317_; 
lean_dec(v_decl_3274_);
v___x_3317_ = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg(v___x_3273_, v_kind_3276_, v___x_3295_, v___x_3305_, v___y_3277_, v___y_3278_);
lean_dec(v___x_3305_);
lean_dec_ref_known(v___x_3295_, 7);
return v___x_3317_;
}
else
{
lean_object* v___x_3318_; lean_object* v___x_3319_; 
lean_dec(v___x_3273_);
v___x_3318_ = lean_box(0);
v___x_3319_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(v_decl_3274_, v___x_3318_, v___x_3295_, v___x_3305_, v___y_3277_, v___y_3278_);
lean_dec_ref_known(v___x_3295_, 7);
v___y_3307_ = v___x_3319_;
goto v___jp_3306_;
}
v___jp_3306_:
{
if (lean_obj_tag(v___y_3307_) == 0)
{
lean_object* v_a_3308_; lean_object* v___x_3310_; uint8_t v_isShared_3311_; uint8_t v_isSharedCheck_3316_; 
v_a_3308_ = lean_ctor_get(v___y_3307_, 0);
v_isSharedCheck_3316_ = !lean_is_exclusive(v___y_3307_);
if (v_isSharedCheck_3316_ == 0)
{
v___x_3310_ = v___y_3307_;
v_isShared_3311_ = v_isSharedCheck_3316_;
goto v_resetjp_3309_;
}
else
{
lean_inc(v_a_3308_);
lean_dec(v___y_3307_);
v___x_3310_ = lean_box(0);
v_isShared_3311_ = v_isSharedCheck_3316_;
goto v_resetjp_3309_;
}
v_resetjp_3309_:
{
lean_object* v___x_3312_; lean_object* v___x_3314_; 
v___x_3312_ = lean_st_ref_get(v___x_3305_);
lean_dec(v___x_3305_);
lean_dec(v___x_3312_);
if (v_isShared_3311_ == 0)
{
v___x_3314_ = v___x_3310_;
goto v_reusejp_3313_;
}
else
{
lean_object* v_reuseFailAlloc_3315_; 
v_reuseFailAlloc_3315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3315_, 0, v_a_3308_);
v___x_3314_ = v_reuseFailAlloc_3315_;
goto v_reusejp_3313_;
}
v_reusejp_3313_:
{
return v___x_3314_;
}
}
}
else
{
lean_dec(v___x_3305_);
return v___y_3307_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v___x_3320_, lean_object* v___x_3321_, lean_object* v___x_3322_, lean_object* v_decl_3323_, lean_object* v___stx_3324_, lean_object* v_kind_3325_, lean_object* v___y_3326_, lean_object* v___y_3327_, lean_object* v___y_3328_){
_start:
{
uint8_t v_kind_boxed_3329_; lean_object* v_res_3330_; 
v_kind_boxed_3329_ = lean_unbox(v_kind_3325_);
v_res_3330_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(v___x_3320_, v___x_3321_, v___x_3322_, v_decl_3323_, v___stx_3324_, v_kind_boxed_3329_, v___y_3326_, v___y_3327_);
lean_dec(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec(v___stx_3324_);
return v_res_3330_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0(lean_object* v_msgData_3331_, lean_object* v___y_3332_, lean_object* v___y_3333_){
_start:
{
lean_object* v___x_3335_; lean_object* v_toCold_3336_; lean_object* v_env_3337_; lean_object* v_options_3338_; uint8_t v___x_3339_; lean_object* v_env_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; lean_object* v___x_3347_; 
v___x_3335_ = lean_st_ref_get(v___y_3333_);
v_toCold_3336_ = lean_ctor_get(v___y_3332_, 0);
v_env_3337_ = lean_ctor_get(v___x_3335_, 0);
lean_inc_ref(v_env_3337_);
lean_dec(v___x_3335_);
v_options_3338_ = lean_ctor_get(v_toCold_3336_, 2);
v___x_3339_ = 0;
v_env_3340_ = l_Lean_Environment_setRecordingDeps(v_env_3337_, v___x_3339_);
v___x_3341_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__1);
v___x_3342_ = lean_unsigned_to_nat(32u);
v___x_3343_ = lean_mk_empty_array_with_capacity(v___x_3342_);
lean_dec_ref(v___x_3343_);
v___x_3344_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5_spec__13_spec__15_spec__16___redArg___closed__4);
lean_inc_ref(v_options_3338_);
v___x_3345_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3345_, 0, v_env_3340_);
lean_ctor_set(v___x_3345_, 1, v___x_3341_);
lean_ctor_set(v___x_3345_, 2, v___x_3344_);
lean_ctor_set(v___x_3345_, 3, v_options_3338_);
v___x_3346_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3346_, 0, v___x_3345_);
lean_ctor_set(v___x_3346_, 1, v_msgData_3331_);
v___x_3347_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3347_, 0, v___x_3346_);
return v___x_3347_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0___boxed(lean_object* v_msgData_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_){
_start:
{
lean_object* v_res_3352_; 
v_res_3352_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0(v_msgData_3348_, v___y_3349_, v___y_3350_);
lean_dec(v___y_3350_);
lean_dec_ref(v___y_3349_);
return v_res_3352_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg(lean_object* v_msg_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_){
_start:
{
lean_object* v_ref_3357_; lean_object* v___x_3358_; lean_object* v_a_3359_; lean_object* v___x_3361_; uint8_t v_isShared_3362_; uint8_t v_isSharedCheck_3367_; 
v_ref_3357_ = lean_ctor_get(v___y_3354_, 2);
v___x_3358_ = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0_spec__0(v_msg_3353_, v___y_3354_, v___y_3355_);
v_a_3359_ = lean_ctor_get(v___x_3358_, 0);
v_isSharedCheck_3367_ = !lean_is_exclusive(v___x_3358_);
if (v_isSharedCheck_3367_ == 0)
{
v___x_3361_ = v___x_3358_;
v_isShared_3362_ = v_isSharedCheck_3367_;
goto v_resetjp_3360_;
}
else
{
lean_inc(v_a_3359_);
lean_dec(v___x_3358_);
v___x_3361_ = lean_box(0);
v_isShared_3362_ = v_isSharedCheck_3367_;
goto v_resetjp_3360_;
}
v_resetjp_3360_:
{
lean_object* v___x_3363_; lean_object* v___x_3365_; 
lean_inc(v_ref_3357_);
v___x_3363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3363_, 0, v_ref_3357_);
lean_ctor_set(v___x_3363_, 1, v_a_3359_);
if (v_isShared_3362_ == 0)
{
lean_ctor_set_tag(v___x_3361_, 1);
lean_ctor_set(v___x_3361_, 0, v___x_3363_);
v___x_3365_ = v___x_3361_;
goto v_reusejp_3364_;
}
else
{
lean_object* v_reuseFailAlloc_3366_; 
v_reuseFailAlloc_3366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3366_, 0, v___x_3363_);
v___x_3365_ = v_reuseFailAlloc_3366_;
goto v_reusejp_3364_;
}
v_reusejp_3364_:
{
return v___x_3365_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg___boxed(lean_object* v_msg_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_){
_start:
{
lean_object* v_res_3372_; 
v_res_3372_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg(v_msg_3368_, v___y_3369_, v___y_3370_);
lean_dec(v___y_3370_);
lean_dec_ref(v___y_3369_);
return v_res_3372_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3374_; lean_object* v___x_3375_; 
v___x_3374_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3375_ = l_Lean_stringToMessageData(v___x_3374_);
return v___x_3375_;
}
}
static lean_object* _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_3377_; lean_object* v___x_3378_; 
v___x_3377_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__2_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3378_ = l_Lean_stringToMessageData(v___x_3377_);
return v___x_3378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(lean_object* v___x_3379_, lean_object* v_decl_3380_, lean_object* v___y_3381_, lean_object* v___y_3382_){
_start:
{
lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; 
v___x_3384_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3385_ = l_Lean_MessageData_ofName(v___x_3379_);
v___x_3386_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3384_);
lean_ctor_set(v___x_3386_, 1, v___x_3385_);
v___x_3387_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3___closed__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_);
v___x_3388_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3388_, 0, v___x_3386_);
lean_ctor_set(v___x_3388_, 1, v___x_3387_);
v___x_3389_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg(v___x_3388_, v___y_3381_, v___y_3382_);
return v___x_3389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v___x_3390_, lean_object* v_decl_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_){
_start:
{
lean_object* v_res_3395_; 
v_res_3395_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___lam__3_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(v___x_3390_, v_decl_3391_, v___y_3392_, v___y_3393_);
lean_dec(v___y_3393_);
lean_dec_ref(v___y_3392_);
lean_dec(v_decl_3391_);
return v_res_3395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3478_; lean_object* v___x_3479_; 
v___x_3478_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__33_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3479_ = l_Lean_registerBuiltinAttribute(v___x_3478_);
return v___x_3479_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v_a_3480_){
_start:
{
lean_object* v_res_3481_; 
v_res_3481_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_();
return v_res_3481_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0(lean_object* v_00_u03b1_3482_, lean_object* v_msg_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_){
_start:
{
lean_object* v___x_3487_; 
v___x_3487_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___redArg(v_msg_3483_, v___y_3484_, v___y_3485_);
return v___x_3487_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0___boxed(lean_object* v_00_u03b1_3488_, lean_object* v_msg_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_, lean_object* v___y_3492_){
_start:
{
lean_object* v_res_3493_; 
v_res_3493_ = l_Lean_throwError___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__0(v_00_u03b1_3488_, v_msg_3489_, v___y_3490_, v___y_3491_);
lean_dec(v___y_3491_);
lean_dec_ref(v___y_3490_);
return v_res_3493_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1(lean_object* v_00_u03b1_3494_, lean_object* v_name_3495_, uint8_t v_kind_3496_, lean_object* v___y_3497_, lean_object* v___y_3498_, lean_object* v___y_3499_, lean_object* v___y_3500_){
_start:
{
lean_object* v___x_3502_; 
v___x_3502_ = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___redArg(v_name_3495_, v_kind_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_);
return v___x_3502_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1___boxed(lean_object* v_00_u03b1_3503_, lean_object* v_name_3504_, lean_object* v_kind_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_){
_start:
{
uint8_t v_kind_boxed_3511_; lean_object* v_res_3512_; 
v_kind_boxed_3511_ = lean_unbox(v_kind_3505_);
v_res_3512_ = l_Lean_throwAttrMustBeGlobal___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2__spec__1(v_00_u03b1_3503_, v_name_3504_, v_kind_boxed_3511_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_);
lean_dec(v___y_3509_);
lean_dec_ref(v___y_3508_);
lean_dec(v___y_3507_);
lean_dec_ref(v___y_3506_);
return v_res_3512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3515_; lean_object* v___x_3516_; lean_object* v___x_3517_; 
v___x_3515_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___closed__26_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3516_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1___closed__0_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_));
v___x_3517_ = l_Lean_addBuiltinDocString(v___x_3515_, v___x_3516_);
return v___x_3517_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2____boxed(lean_object* v_a_3518_){
_start:
{
lean_object* v_res_3519_; 
v_res_3519_ = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_();
return v_res_3519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__0(lean_object* v_hcidx_3520_, uint8_t v___x_3521_, uint8_t v___x_3522_, lean_object* v_inst_3523_, lean_object* v_____do__lift_3524_){
_start:
{
lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; uint8_t v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v___x_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; 
v___x_3525_ = lean_unsigned_to_nat(1u);
v___x_3526_ = lean_mk_empty_array_with_capacity(v___x_3525_);
v___x_3527_ = lean_array_push(v___x_3526_, v_hcidx_3520_);
v___x_3528_ = 1;
v___x_3529_ = lean_box(v___x_3521_);
v___x_3530_ = lean_box(v___x_3522_);
v___x_3531_ = lean_box(v___x_3521_);
v___x_3532_ = lean_box(v___x_3522_);
v___x_3533_ = lean_box(v___x_3528_);
v___x_3534_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_3534_, 0, v___x_3527_);
lean_closure_set(v___x_3534_, 1, v_____do__lift_3524_);
lean_closure_set(v___x_3534_, 2, v___x_3529_);
lean_closure_set(v___x_3534_, 3, v___x_3530_);
lean_closure_set(v___x_3534_, 4, v___x_3531_);
lean_closure_set(v___x_3534_, 5, v___x_3532_);
lean_closure_set(v___x_3534_, 6, v___x_3533_);
v___x_3535_ = lean_apply_2(v_inst_3523_, lean_box(0), v___x_3534_);
return v___x_3535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__0___boxed(lean_object* v_hcidx_3536_, lean_object* v___x_3537_, lean_object* v___x_3538_, lean_object* v_inst_3539_, lean_object* v_____do__lift_3540_){
_start:
{
uint8_t v___x_227__boxed_3541_; uint8_t v___x_228__boxed_3542_; lean_object* v_res_3543_; 
v___x_227__boxed_3541_ = lean_unbox(v___x_3537_);
v___x_228__boxed_3542_ = lean_unbox(v___x_3538_);
v_res_3543_ = l_Lean_Meta_matchCtorIdxEq___redArg___lam__0(v_hcidx_3536_, v___x_227__boxed_3541_, v___x_228__boxed_3542_, v_inst_3539_, v_____do__lift_3540_);
return v_res_3543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__1(uint8_t v___x_3544_, uint8_t v___x_3545_, lean_object* v_inst_3546_, lean_object* v_ctorEqBranch_3547_, lean_object* v_toBind_3548_, lean_object* v_hcidx_3549_){
_start:
{
lean_object* v___x_3550_; lean_object* v___x_3551_; lean_object* v___f_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; 
v___x_3550_ = lean_box(v___x_3544_);
v___x_3551_ = lean_box(v___x_3545_);
lean_inc_ref(v_hcidx_3549_);
v___f_3552_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3552_, 0, v_hcidx_3549_);
lean_closure_set(v___f_3552_, 1, v___x_3550_);
lean_closure_set(v___f_3552_, 2, v___x_3551_);
lean_closure_set(v___f_3552_, 3, v_inst_3546_);
v___x_3553_ = lean_apply_1(v_ctorEqBranch_3547_, v_hcidx_3549_);
v___x_3554_ = lean_apply_4(v_toBind_3548_, lean_box(0), lean_box(0), v___x_3553_, v___f_3552_);
return v___x_3554_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__1___boxed(lean_object* v___x_3555_, lean_object* v___x_3556_, lean_object* v_inst_3557_, lean_object* v_ctorEqBranch_3558_, lean_object* v_toBind_3559_, lean_object* v_hcidx_3560_){
_start:
{
uint8_t v___x_261__boxed_3561_; uint8_t v___x_262__boxed_3562_; lean_object* v_res_3563_; 
v___x_261__boxed_3561_ = lean_unbox(v___x_3555_);
v___x_262__boxed_3562_ = lean_unbox(v___x_3556_);
v_res_3563_ = l_Lean_Meta_matchCtorIdxEq___redArg___lam__1(v___x_261__boxed_3561_, v___x_262__boxed_3562_, v_inst_3557_, v_ctorEqBranch_3558_, v_toBind_3559_, v_hcidx_3560_);
return v_res_3563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__3(uint8_t v___x_3564_, uint8_t v___x_3565_, lean_object* v_inst_3566_, lean_object* v_fallbackBranch_3567_, lean_object* v_toBind_3568_, lean_object* v_hcidx_3569_){
_start:
{
lean_object* v___x_3570_; lean_object* v___x_3571_; lean_object* v___f_3572_; lean_object* v___x_3573_; lean_object* v___x_3574_; 
v___x_3570_ = lean_box(v___x_3564_);
v___x_3571_ = lean_box(v___x_3565_);
lean_inc_ref(v_hcidx_3569_);
v___f_3572_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_3572_, 0, v_hcidx_3569_);
lean_closure_set(v___f_3572_, 1, v___x_3570_);
lean_closure_set(v___f_3572_, 2, v___x_3571_);
lean_closure_set(v___f_3572_, 3, v_inst_3566_);
v___x_3573_ = lean_apply_1(v_fallbackBranch_3567_, v_hcidx_3569_);
v___x_3574_ = lean_apply_4(v_toBind_3568_, lean_box(0), lean_box(0), v___x_3573_, v___f_3572_);
return v___x_3574_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__3___boxed(lean_object* v___x_3575_, lean_object* v___x_3576_, lean_object* v_inst_3577_, lean_object* v_fallbackBranch_3578_, lean_object* v_toBind_3579_, lean_object* v_hcidx_3580_){
_start:
{
uint8_t v___x_280__boxed_3581_; uint8_t v___x_281__boxed_3582_; lean_object* v_res_3583_; 
v___x_280__boxed_3581_ = lean_unbox(v___x_3575_);
v___x_281__boxed_3582_ = lean_unbox(v___x_3576_);
v_res_3583_ = l_Lean_Meta_matchCtorIdxEq___redArg___lam__3(v___x_280__boxed_3581_, v___x_281__boxed_3582_, v_inst_3577_, v_fallbackBranch_3578_, v_toBind_3579_, v_hcidx_3580_);
return v_res_3583_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__2(lean_object* v___x_3587_, lean_object* v_resultType_3588_, lean_object* v_natEq_3589_, lean_object* v_natDecEq_3590_, lean_object* v_trueBranch_3591_, lean_object* v_falseBranch_3592_, lean_object* v_toPure_3593_, lean_object* v_____do__lift_3594_){
_start:
{
lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; 
v___x_3595_ = ((lean_object*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__2___closed__1));
v___x_3596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3596_, 0, v_____do__lift_3594_);
lean_ctor_set(v___x_3596_, 1, v___x_3587_);
v___x_3597_ = l_Lean_Expr_const___override(v___x_3595_, v___x_3596_);
v___x_3598_ = l_Lean_mkApp5(v___x_3597_, v_resultType_3588_, v_natEq_3589_, v_natDecEq_3590_, v_trueBranch_3591_, v_falseBranch_3592_);
v___x_3599_ = lean_apply_2(v_toPure_3593_, lean_box(0), v___x_3598_);
return v___x_3599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__4(lean_object* v___x_3600_, lean_object* v_resultType_3601_, lean_object* v_natEq_3602_, lean_object* v_natDecEq_3603_, lean_object* v_trueBranch_3604_, lean_object* v_toPure_3605_, lean_object* v_inst_3606_, lean_object* v_toBind_3607_, lean_object* v_falseBranch_3608_){
_start:
{
lean_object* v___f_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___x_3612_; 
lean_inc_ref(v_resultType_3601_);
v___f_3609_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__2), 8, 7);
lean_closure_set(v___f_3609_, 0, v___x_3600_);
lean_closure_set(v___f_3609_, 1, v_resultType_3601_);
lean_closure_set(v___f_3609_, 2, v_natEq_3602_);
lean_closure_set(v___f_3609_, 3, v_natDecEq_3603_);
lean_closure_set(v___f_3609_, 4, v_trueBranch_3604_);
lean_closure_set(v___f_3609_, 5, v_falseBranch_3608_);
lean_closure_set(v___f_3609_, 6, v_toPure_3605_);
v___x_3610_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_3610_, 0, v_resultType_3601_);
v___x_3611_ = lean_apply_2(v_inst_3606_, lean_box(0), v___x_3610_);
v___x_3612_ = lean_apply_4(v_toBind_3607_, lean_box(0), lean_box(0), v___x_3611_, v___f_3609_);
return v___x_3612_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__5(lean_object* v___x_3616_, lean_object* v_resultType_3617_, lean_object* v_natEq_3618_, lean_object* v_natDecEq_3619_, lean_object* v_toPure_3620_, lean_object* v_inst_3621_, lean_object* v_toBind_3622_, lean_object* v_inst_3623_, lean_object* v_inst_3624_, lean_object* v___f_3625_, lean_object* v_trueBranch_3626_){
_start:
{
lean_object* v___f_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; 
lean_inc(v_toBind_3622_);
lean_inc_ref(v_natEq_3618_);
v___f_3627_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__4), 9, 8);
lean_closure_set(v___f_3627_, 0, v___x_3616_);
lean_closure_set(v___f_3627_, 1, v_resultType_3617_);
lean_closure_set(v___f_3627_, 2, v_natEq_3618_);
lean_closure_set(v___f_3627_, 3, v_natDecEq_3619_);
lean_closure_set(v___f_3627_, 4, v_trueBranch_3626_);
lean_closure_set(v___f_3627_, 5, v_toPure_3620_);
lean_closure_set(v___f_3627_, 6, v_inst_3621_);
lean_closure_set(v___f_3627_, 7, v_toBind_3622_);
v___x_3628_ = ((lean_object*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__5___closed__1));
v___x_3629_ = l_Lean_mkNot(v_natEq_3618_);
v___x_3630_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_3623_, v_inst_3624_, v___x_3628_, v___x_3629_, v___f_3625_);
v___x_3631_ = lean_apply_4(v_toBind_3622_, lean_box(0), lean_box(0), v___x_3630_, v___f_3627_);
return v___x_3631_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0(void){
_start:
{
lean_object* v___x_3632_; lean_object* v___x_3633_; 
v___x_3632_ = lean_unsigned_to_nat(0u);
v___x_3633_ = l_Lean_mkRawNatLit(v___x_3632_);
return v___x_3633_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1(void){
_start:
{
lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; 
v___x_3634_ = lean_box(0);
v___x_3635_ = lean_obj_once(&l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0, &l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0_once, _init_l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkNatLookupTableLifting___closed__0);
v___x_3636_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3636_, 0, v___x_3635_);
lean_ctor_set(v___x_3636_, 1, v___x_3634_);
return v___x_3636_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__2(void){
_start:
{
lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; 
v___x_3637_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1);
v___x_3638_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkIndCtorElim_spec__1___redArg___lam__1___closed__1));
v___x_3639_ = l_Lean_Expr_const___override(v___x_3638_, v___x_3637_);
return v___x_3639_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__5(void){
_start:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; lean_object* v___x_3646_; 
v___x_3644_ = lean_box(0);
v___x_3645_ = ((lean_object*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__4));
v___x_3646_ = l_Lean_Expr_const___override(v___x_3645_, v___x_3644_);
return v___x_3646_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__10(void){
_start:
{
lean_object* v___x_3653_; lean_object* v___x_3654_; lean_object* v___x_3655_; 
v___x_3653_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__1);
v___x_3654_ = ((lean_object*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__9));
v___x_3655_ = l_Lean_Expr_const___override(v___x_3654_, v___x_3653_);
return v___x_3655_;
}
}
static lean_object* _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__11(void){
_start:
{
lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; 
v___x_3656_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0);
v___x_3657_ = l_Lean_Nat_mkType;
v___x_3658_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__10, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__10_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__10);
v___x_3659_ = l_Lean_mkAppB(v___x_3658_, v___x_3657_, v___x_3656_);
return v___x_3659_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg___lam__6(lean_object* v_inst_3660_, lean_object* v_ctorEqBranch_3661_, lean_object* v_toBind_3662_, lean_object* v_fallbackBranch_3663_, lean_object* v_rhs_3664_, lean_object* v_resultType_3665_, lean_object* v_toPure_3666_, lean_object* v_inst_3667_, lean_object* v_inst_3668_, lean_object* v_cidx_3669_){
_start:
{
lean_object* v___x_3670_; uint8_t v___x_3671_; 
v___x_3670_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__0);
v___x_3671_ = lean_expr_eqv(v_cidx_3669_, v___x_3670_);
if (v___x_3671_ == 0)
{
uint8_t v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___f_3675_; lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___f_3678_; lean_object* v___x_3679_; lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v_natEq_3682_; lean_object* v___x_3683_; lean_object* v_natDecEq_3684_; lean_object* v___f_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; 
v___x_3672_ = 1;
v___x_3673_ = lean_box(v___x_3671_);
v___x_3674_ = lean_box(v___x_3672_);
lean_inc_n(v_toBind_3662_, 3);
lean_inc_n(v_inst_3660_, 2);
v___f_3675_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__1___boxed), 6, 5);
lean_closure_set(v___f_3675_, 0, v___x_3673_);
lean_closure_set(v___f_3675_, 1, v___x_3674_);
lean_closure_set(v___f_3675_, 2, v_inst_3660_);
lean_closure_set(v___f_3675_, 3, v_ctorEqBranch_3661_);
lean_closure_set(v___f_3675_, 4, v_toBind_3662_);
v___x_3676_ = lean_box(v___x_3671_);
v___x_3677_ = lean_box(v___x_3672_);
v___f_3678_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_3678_, 0, v___x_3676_);
lean_closure_set(v___f_3678_, 1, v___x_3677_);
lean_closure_set(v___f_3678_, 2, v_inst_3660_);
lean_closure_set(v___f_3678_, 3, v_fallbackBranch_3663_);
lean_closure_set(v___f_3678_, 4, v_toBind_3662_);
v___x_3679_ = lean_box(0);
v___x_3680_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__2, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__2_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__2);
v___x_3681_ = l_Lean_Nat_mkType;
lean_inc_ref(v_rhs_3664_);
lean_inc_ref(v_cidx_3669_);
v_natEq_3682_ = l_Lean_mkApp3(v___x_3680_, v___x_3681_, v_cidx_3669_, v_rhs_3664_);
v___x_3683_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__5, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__5_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__5);
v_natDecEq_3684_ = l_Lean_mkAppB(v___x_3683_, v_cidx_3669_, v_rhs_3664_);
lean_inc_ref(v_inst_3668_);
lean_inc_ref(v_inst_3667_);
lean_inc_ref(v_natEq_3682_);
v___f_3685_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__5), 11, 10);
lean_closure_set(v___f_3685_, 0, v___x_3679_);
lean_closure_set(v___f_3685_, 1, v_resultType_3665_);
lean_closure_set(v___f_3685_, 2, v_natEq_3682_);
lean_closure_set(v___f_3685_, 3, v_natDecEq_3684_);
lean_closure_set(v___f_3685_, 4, v_toPure_3666_);
lean_closure_set(v___f_3685_, 5, v_inst_3660_);
lean_closure_set(v___f_3685_, 6, v_toBind_3662_);
lean_closure_set(v___f_3685_, 7, v_inst_3667_);
lean_closure_set(v___f_3685_, 8, v_inst_3668_);
lean_closure_set(v___f_3685_, 9, v___f_3678_);
v___x_3686_ = ((lean_object*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__7));
v___x_3687_ = l_Lean_Meta_withLocalDeclD___redArg(v_inst_3667_, v_inst_3668_, v___x_3686_, v_natEq_3682_, v___f_3675_);
v___x_3688_ = lean_apply_4(v_toBind_3662_, lean_box(0), lean_box(0), v___x_3687_, v___f_3685_);
return v___x_3688_;
}
else
{
lean_object* v___x_3689_; lean_object* v___x_3690_; 
lean_dec_ref(v_cidx_3669_);
lean_dec_ref(v_inst_3668_);
lean_dec_ref(v_inst_3667_);
lean_dec(v_toPure_3666_);
lean_dec_ref(v_resultType_3665_);
lean_dec_ref(v_rhs_3664_);
lean_dec(v_fallbackBranch_3663_);
lean_dec(v_toBind_3662_);
lean_dec(v_inst_3660_);
v___x_3689_ = lean_obj_once(&l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__11, &l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__11_once, _init_l_Lean_Meta_matchCtorIdxEq___redArg___lam__6___closed__11);
v___x_3690_ = lean_apply_1(v_ctorEqBranch_3661_, v___x_3689_);
return v___x_3690_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___redArg(lean_object* v_inst_3691_, lean_object* v_inst_3692_, lean_object* v_inst_3693_, lean_object* v_discr_3694_, lean_object* v_rhs_3695_, lean_object* v_resultType_3696_, lean_object* v_ctorEqBranch_3697_, lean_object* v_fallbackBranch_3698_){
_start:
{
lean_object* v_toApplicative_3699_; lean_object* v_toBind_3700_; lean_object* v_toPure_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___f_3704_; lean_object* v___x_3705_; 
v_toApplicative_3699_ = lean_ctor_get(v_inst_3691_, 0);
v_toBind_3700_ = lean_ctor_get(v_inst_3691_, 1);
lean_inc_n(v_toBind_3700_, 2);
v_toPure_3701_ = lean_ctor_get(v_toApplicative_3699_, 1);
lean_inc(v_toPure_3701_);
v___x_3702_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorIdxApp___boxed), 6, 1);
lean_closure_set(v___x_3702_, 0, v_discr_3694_);
lean_inc(v_inst_3693_);
v___x_3703_ = lean_apply_2(v_inst_3693_, lean_box(0), v___x_3702_);
v___f_3704_ = lean_alloc_closure((void*)(l_Lean_Meta_matchCtorIdxEq___redArg___lam__6), 10, 9);
lean_closure_set(v___f_3704_, 0, v_inst_3693_);
lean_closure_set(v___f_3704_, 1, v_ctorEqBranch_3697_);
lean_closure_set(v___f_3704_, 2, v_toBind_3700_);
lean_closure_set(v___f_3704_, 3, v_fallbackBranch_3698_);
lean_closure_set(v___f_3704_, 4, v_rhs_3695_);
lean_closure_set(v___f_3704_, 5, v_resultType_3696_);
lean_closure_set(v___f_3704_, 6, v_toPure_3701_);
lean_closure_set(v___f_3704_, 7, v_inst_3692_);
lean_closure_set(v___f_3704_, 8, v_inst_3691_);
v___x_3705_ = lean_apply_4(v_toBind_3700_, lean_box(0), lean_box(0), v___x_3703_, v___f_3704_);
return v___x_3705_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq(lean_object* v_m_3706_, lean_object* v_inst_3707_, lean_object* v_inst_3708_, lean_object* v_inst_3709_, lean_object* v_inst_3710_, lean_object* v_inst_3711_, lean_object* v_discr_3712_, lean_object* v_rhs_3713_, lean_object* v_resultType_3714_, lean_object* v_ctorEqBranch_3715_, lean_object* v_fallbackBranch_3716_){
_start:
{
lean_object* v___x_3717_; 
v___x_3717_ = l_Lean_Meta_matchCtorIdxEq___redArg(v_inst_3707_, v_inst_3710_, v_inst_3711_, v_discr_3712_, v_rhs_3713_, v_resultType_3714_, v_ctorEqBranch_3715_, v_fallbackBranch_3716_);
return v___x_3717_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchCtorIdxEq___boxed(lean_object* v_m_3718_, lean_object* v_inst_3719_, lean_object* v_inst_3720_, lean_object* v_inst_3721_, lean_object* v_inst_3722_, lean_object* v_inst_3723_, lean_object* v_discr_3724_, lean_object* v_rhs_3725_, lean_object* v_resultType_3726_, lean_object* v_ctorEqBranch_3727_, lean_object* v_fallbackBranch_3728_){
_start:
{
lean_object* v_res_3729_; 
v_res_3729_ = l_Lean_Meta_matchCtorIdxEq(v_m_3718_, v_inst_3719_, v_inst_3720_, v_inst_3721_, v_inst_3722_, v_inst_3723_, v_discr_3724_, v_rhs_3725_, v_resultType_3726_, v_ctorEqBranch_3727_, v_fallbackBranch_3728_);
lean_dec_ref(v_inst_3721_);
lean_dec_ref(v_inst_3720_);
return v_res_3729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__0(lean_object* v_fields_3730_, uint8_t v___x_3731_, lean_object* v_inst_3732_, lean_object* v_____do__lift_3733_){
_start:
{
uint8_t v___x_3734_; uint8_t v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; 
v___x_3734_ = 0;
v___x_3735_ = 1;
v___x_3736_ = lean_box(v___x_3734_);
v___x_3737_ = lean_box(v___x_3731_);
v___x_3738_ = lean_box(v___x_3734_);
v___x_3739_ = lean_box(v___x_3731_);
v___x_3740_ = lean_box(v___x_3735_);
v___x_3741_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_3741_, 0, v_fields_3730_);
lean_closure_set(v___x_3741_, 1, v_____do__lift_3733_);
lean_closure_set(v___x_3741_, 2, v___x_3736_);
lean_closure_set(v___x_3741_, 3, v___x_3737_);
lean_closure_set(v___x_3741_, 4, v___x_3738_);
lean_closure_set(v___x_3741_, 5, v___x_3739_);
lean_closure_set(v___x_3741_, 6, v___x_3740_);
v___x_3742_ = lean_apply_2(v_inst_3732_, lean_box(0), v___x_3741_);
return v___x_3742_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__0___boxed(lean_object* v_fields_3743_, lean_object* v___x_3744_, lean_object* v_inst_3745_, lean_object* v_____do__lift_3746_){
_start:
{
uint8_t v___x_1226__boxed_3747_; lean_object* v_res_3748_; 
v___x_1226__boxed_3747_ = lean_unbox(v___x_3744_);
v_res_3748_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__0(v_fields_3743_, v___x_1226__boxed_3747_, v_inst_3745_, v_____do__lift_3746_);
return v_res_3748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__1(uint8_t v___x_3749_, lean_object* v_inst_3750_, lean_object* v_targetCtor_3751_, lean_object* v_us_3752_, lean_object* v_params_3753_, lean_object* v_alt_3754_, lean_object* v_indInfo_3755_, lean_object* v_ctorInfo_3756_, lean_object* v_toBind_3757_, lean_object* v_fields_3758_, lean_object* v_tgt_3759_){
_start:
{
lean_object* v___x_3760_; lean_object* v___f_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v_ctorApp_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; 
v___x_3760_ = lean_box(v___x_3749_);
lean_inc_ref(v_fields_3758_);
v___f_3761_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_3761_, 0, v_fields_3758_);
lean_closure_set(v___f_3761_, 1, v___x_3760_);
lean_closure_set(v___f_3761_, 2, v_inst_3750_);
v___x_3762_ = l_Lean_Expr_const___override(v_targetCtor_3751_, v_us_3752_);
v___x_3763_ = l_Lean_mkAppN(v___x_3762_, v_params_3753_);
v_ctorApp_3764_ = l_Lean_mkAppN(v___x_3763_, v_fields_3758_);
v___x_3765_ = l_Lean_Expr_headBeta(v_tgt_3759_);
v___x_3766_ = lean_apply_5(v_alt_3754_, v_indInfo_3755_, v_ctorInfo_3756_, v_fields_3758_, v_ctorApp_3764_, v___x_3765_);
v___x_3767_ = lean_apply_4(v_toBind_3757_, lean_box(0), lean_box(0), v___x_3766_, v___f_3761_);
return v___x_3767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__1___boxed(lean_object* v___x_3768_, lean_object* v_inst_3769_, lean_object* v_targetCtor_3770_, lean_object* v_us_3771_, lean_object* v_params_3772_, lean_object* v_alt_3773_, lean_object* v_indInfo_3774_, lean_object* v_ctorInfo_3775_, lean_object* v_toBind_3776_, lean_object* v_fields_3777_, lean_object* v_tgt_3778_){
_start:
{
uint8_t v___x_1253__boxed_3779_; lean_object* v_res_3780_; 
v___x_1253__boxed_3779_ = lean_unbox(v___x_3768_);
v_res_3780_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__1(v___x_1253__boxed_3779_, v_inst_3769_, v_targetCtor_3770_, v_us_3771_, v_params_3772_, v_alt_3773_, v_indInfo_3774_, v_ctorInfo_3775_, v_toBind_3776_, v_fields_3777_, v_tgt_3778_);
lean_dec_ref(v_params_3772_);
return v_res_3780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__2(lean_object* v_elimApp_3781_, lean_object* v_toPure_3782_, lean_object* v_minor_3783_){
_start:
{
lean_object* v_elimApp_3784_; lean_object* v___x_3785_; 
v_elimApp_3784_ = l_Lean_Expr_app___override(v_elimApp_3781_, v_minor_3783_);
v___x_3785_ = lean_apply_2(v_toPure_3782_, lean_box(0), v_elimApp_3784_);
return v___x_3785_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_3787_; lean_object* v___x_3788_; lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3792_; 
v___x_3787_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_3788_ = lean_unsigned_to_nat(41u);
v___x_3789_ = lean_unsigned_to_nat(326u);
v___x_3790_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0));
v___x_3791_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_3792_ = l_mkPanicMessageWithDecl(v___x_3791_, v___x_3790_, v___x_3789_, v___x_3788_, v___x_3787_);
return v___x_3792_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3(lean_object* v_toPure_3793_, lean_object* v_numFields_3794_, lean_object* v_inst_3795_, lean_object* v_inst_3796_, lean_object* v___f_3797_, lean_object* v_toBind_3798_, lean_object* v___x_3799_, lean_object* v_____r_3800_, lean_object* v_elimApp_3801_, lean_object* v_body_3802_){
_start:
{
if (lean_obj_tag(v_body_3802_) == 7)
{
lean_object* v_binderType_3803_; lean_object* v___f_3804_; lean_object* v___x_3805_; uint8_t v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; 
v_binderType_3803_ = lean_ctor_get(v_body_3802_, 1);
lean_inc_ref(v_binderType_3803_);
lean_dec_ref_known(v_body_3802_, 3);
v___f_3804_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__2), 3, 2);
lean_closure_set(v___f_3804_, 0, v_elimApp_3801_);
lean_closure_set(v___f_3804_, 1, v_toPure_3793_);
v___x_3805_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3805_, 0, v_numFields_3794_);
v___x_3806_ = 0;
v___x_3807_ = l_Lean_Meta_forallBoundedTelescope___redArg(v_inst_3795_, v_inst_3796_, v_binderType_3803_, v___x_3805_, v___f_3797_, v___x_3806_, v___x_3806_);
v___x_3808_ = lean_apply_4(v_toBind_3798_, lean_box(0), lean_box(0), v___x_3807_, v___f_3804_);
return v___x_3808_;
}
else
{
lean_object* v___x_3809_; lean_object* v___x_3810_; 
lean_dec_ref(v_body_3802_);
lean_dec_ref(v_elimApp_3801_);
lean_dec(v_toBind_3798_);
lean_dec(v___f_3797_);
lean_dec_ref(v_inst_3796_);
lean_dec_ref(v_inst_3795_);
lean_dec(v_numFields_3794_);
lean_dec(v_toPure_3793_);
v___x_3809_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__1, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__1_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__1);
v___x_3810_ = l_panic___redArg(v___x_3799_, v___x_3809_);
return v___x_3810_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___boxed(lean_object* v_toPure_3811_, lean_object* v_numFields_3812_, lean_object* v_inst_3813_, lean_object* v_inst_3814_, lean_object* v___f_3815_, lean_object* v_toBind_3816_, lean_object* v___x_3817_, lean_object* v_____r_3818_, lean_object* v_elimApp_3819_, lean_object* v_body_3820_){
_start:
{
lean_object* v_res_3821_; 
v_res_3821_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3(v_toPure_3811_, v_numFields_3812_, v_inst_3813_, v_inst_3814_, v___f_3815_, v_toBind_3816_, v___x_3817_, v_____r_3818_, v_elimApp_3819_, v_body_3820_);
lean_dec(v___x_3817_);
return v_res_3821_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__4(lean_object* v___f_3822_, lean_object* v_elimApp_3823_, lean_object* v_body_3824_, lean_object* v_____r_3825_){
_start:
{
lean_object* v___x_3826_; 
v___x_3826_ = lean_apply_3(v___f_3822_, v_____r_3825_, v_elimApp_3823_, v_body_3824_);
return v___x_3826_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___closed__0(void){
_start:
{
lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; 
v___x_3827_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_3828_ = lean_unsigned_to_nat(47u);
v___x_3829_ = lean_unsigned_to_nat(323u);
v___x_3830_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0));
v___x_3831_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_3832_ = l_mkPanicMessageWithDecl(v___x_3831_, v___x_3830_, v___x_3829_, v___x_3828_, v___x_3827_);
return v___x_3832_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5(lean_object* v_elimApp_3833_, lean_object* v_motive_3834_, lean_object* v_vars_3835_, uint8_t v___y_3836_, lean_object* v_ctorIdxEq_3837_, lean_object* v___f_3838_, lean_object* v___x_3839_, lean_object* v_toBind_3840_, lean_object* v_body_3841_){
_start:
{
lean_object* v___x_3842_; lean_object* v_elimApp_3843_; 
v___x_3842_ = l_Lean_Expr_app___override(v_elimApp_3833_, v_motive_3834_);
v_elimApp_3843_ = l_Lean_mkAppN(v___x_3842_, v_vars_3835_);
if (v___y_3836_ == 0)
{
if (lean_obj_tag(v_body_3841_) == 7)
{
lean_object* v_body_3844_; lean_object* v_elimApp_3845_; lean_object* v___x_3846_; lean_object* v___x_3847_; 
lean_dec(v_toBind_3840_);
v_body_3844_ = lean_ctor_get(v_body_3841_, 2);
lean_inc_ref(v_body_3844_);
lean_dec_ref_known(v_body_3841_, 3);
v_elimApp_3845_ = l_Lean_Expr_app___override(v_elimApp_3843_, v_ctorIdxEq_3837_);
v___x_3846_ = lean_box(0);
v___x_3847_ = lean_apply_3(v___f_3838_, v___x_3846_, v_elimApp_3845_, v_body_3844_);
return v___x_3847_;
}
else
{
lean_object* v___f_3848_; lean_object* v___x_3849_; lean_object* v___x_3850_; lean_object* v___x_3851_; 
lean_dec_ref(v_ctorIdxEq_3837_);
v___f_3848_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__4), 4, 3);
lean_closure_set(v___f_3848_, 0, v___f_3838_);
lean_closure_set(v___f_3848_, 1, v_elimApp_3843_);
lean_closure_set(v___f_3848_, 2, v_body_3841_);
v___x_3849_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___closed__0, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___closed__0_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___closed__0);
v___x_3850_ = l_panic___redArg(v___x_3839_, v___x_3849_);
v___x_3851_ = lean_apply_4(v_toBind_3840_, lean_box(0), lean_box(0), v___x_3850_, v___f_3848_);
return v___x_3851_;
}
}
else
{
lean_object* v___x_3852_; lean_object* v___x_3853_; 
lean_dec(v_toBind_3840_);
lean_dec_ref(v_ctorIdxEq_3837_);
v___x_3852_ = lean_box(0);
v___x_3853_ = lean_apply_3(v___f_3838_, v___x_3852_, v_elimApp_3843_, v_body_3841_);
return v___x_3853_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___boxed(lean_object* v_elimApp_3854_, lean_object* v_motive_3855_, lean_object* v_vars_3856_, lean_object* v___y_3857_, lean_object* v_ctorIdxEq_3858_, lean_object* v___f_3859_, lean_object* v___x_3860_, lean_object* v_toBind_3861_, lean_object* v_body_3862_){
_start:
{
uint8_t v___y_1356__boxed_3863_; lean_object* v_res_3864_; 
v___y_1356__boxed_3863_ = lean_unbox(v___y_3857_);
v_res_3864_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5(v_elimApp_3854_, v_motive_3855_, v_vars_3856_, v___y_1356__boxed_3863_, v_ctorIdxEq_3858_, v___f_3859_, v___x_3860_, v_toBind_3861_, v_body_3862_);
lean_dec(v___x_3860_);
lean_dec_ref(v_vars_3856_);
return v_res_3864_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__6(lean_object* v_body_3865_, lean_object* v_indices_3866_, lean_object* v_discr_3867_, lean_object* v_elimApp_3868_, uint8_t v___y_3869_, lean_object* v_ctorIdxEq_3870_, lean_object* v___f_3871_, lean_object* v___x_3872_, lean_object* v_toBind_3873_, lean_object* v_inst_3874_, lean_object* v_motive_3875_){
_start:
{
lean_object* v_body_3876_; lean_object* v_vars_3877_; lean_object* v___x_3878_; lean_object* v___f_3879_; lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; 
v_body_3876_ = lean_expr_instantiate1(v_body_3865_, v_motive_3875_);
v_vars_3877_ = lean_array_push(v_indices_3866_, v_discr_3867_);
v___x_3878_ = lean_box(v___y_3869_);
lean_inc(v_toBind_3873_);
lean_inc_ref(v_vars_3877_);
v___f_3879_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__5___boxed), 9, 8);
lean_closure_set(v___f_3879_, 0, v_elimApp_3868_);
lean_closure_set(v___f_3879_, 1, v_motive_3875_);
lean_closure_set(v___f_3879_, 2, v_vars_3877_);
lean_closure_set(v___f_3879_, 3, v___x_3878_);
lean_closure_set(v___f_3879_, 4, v_ctorIdxEq_3870_);
lean_closure_set(v___f_3879_, 5, v___f_3871_);
lean_closure_set(v___f_3879_, 6, v___x_3872_);
lean_closure_set(v___f_3879_, 7, v_toBind_3873_);
v___x_3880_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateForall___boxed), 7, 2);
lean_closure_set(v___x_3880_, 0, v_body_3876_);
lean_closure_set(v___x_3880_, 1, v_vars_3877_);
v___x_3881_ = lean_apply_2(v_inst_3874_, lean_box(0), v___x_3880_);
v___x_3882_ = lean_apply_4(v_toBind_3873_, lean_box(0), lean_box(0), v___x_3881_, v___f_3879_);
return v___x_3882_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__6___boxed(lean_object* v_body_3883_, lean_object* v_indices_3884_, lean_object* v_discr_3885_, lean_object* v_elimApp_3886_, lean_object* v___y_3887_, lean_object* v_ctorIdxEq_3888_, lean_object* v___f_3889_, lean_object* v___x_3890_, lean_object* v_toBind_3891_, lean_object* v_inst_3892_, lean_object* v_motive_3893_){
_start:
{
uint8_t v___y_1395__boxed_3894_; lean_object* v_res_3895_; 
v___y_1395__boxed_3894_ = lean_unbox(v___y_3887_);
v_res_3895_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__6(v_body_3883_, v_indices_3884_, v_discr_3885_, v_elimApp_3886_, v___y_1395__boxed_3894_, v_ctorIdxEq_3888_, v___f_3889_, v___x_3890_, v_toBind_3891_, v_inst_3892_, v_motive_3893_);
lean_dec_ref(v_body_3883_);
return v_res_3895_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___closed__0(void){
_start:
{
lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; 
v___x_3896_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType___closed__1));
v___x_3897_ = lean_unsigned_to_nat(51u);
v___x_3898_ = lean_unsigned_to_nat(315u);
v___x_3899_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0));
v___x_3900_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_3901_ = l_mkPanicMessageWithDecl(v___x_3900_, v___x_3899_, v___x_3898_, v___x_3897_, v___x_3896_);
return v___x_3901_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7(lean_object* v_indices_3902_, lean_object* v_discr_3903_, lean_object* v_elimApp_3904_, uint8_t v___y_3905_, lean_object* v_ctorIdxEq_3906_, lean_object* v___f_3907_, lean_object* v___x_3908_, lean_object* v_toBind_3909_, lean_object* v_inst_3910_, lean_object* v_computeMotive_3911_, lean_object* v___x_3912_, lean_object* v_elimType_3913_){
_start:
{
if (lean_obj_tag(v_elimType_3913_) == 7)
{
lean_object* v_binderType_3914_; lean_object* v_body_3915_; lean_object* v___x_3916_; lean_object* v___f_3917_; lean_object* v___x_3918_; lean_object* v___x_3919_; 
v_binderType_3914_ = lean_ctor_get(v_elimType_3913_, 1);
lean_inc_ref(v_binderType_3914_);
v_body_3915_ = lean_ctor_get(v_elimType_3913_, 2);
lean_inc_ref(v_body_3915_);
lean_dec_ref_known(v_elimType_3913_, 3);
v___x_3916_ = lean_box(v___y_3905_);
lean_inc(v_toBind_3909_);
lean_inc_ref(v_indices_3902_);
v___f_3917_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__6___boxed), 11, 10);
lean_closure_set(v___f_3917_, 0, v_body_3915_);
lean_closure_set(v___f_3917_, 1, v_indices_3902_);
lean_closure_set(v___f_3917_, 2, v_discr_3903_);
lean_closure_set(v___f_3917_, 3, v_elimApp_3904_);
lean_closure_set(v___f_3917_, 4, v___x_3916_);
lean_closure_set(v___f_3917_, 5, v_ctorIdxEq_3906_);
lean_closure_set(v___f_3917_, 6, v___f_3907_);
lean_closure_set(v___f_3917_, 7, v___x_3908_);
lean_closure_set(v___f_3917_, 8, v_toBind_3909_);
lean_closure_set(v___f_3917_, 9, v_inst_3910_);
v___x_3918_ = lean_apply_2(v_computeMotive_3911_, v_binderType_3914_, v_indices_3902_);
v___x_3919_ = lean_apply_4(v_toBind_3909_, lean_box(0), lean_box(0), v___x_3918_, v___f_3917_);
return v___x_3919_;
}
else
{
lean_object* v___x_3920_; lean_object* v___x_3921_; 
lean_dec_ref(v_elimType_3913_);
lean_dec(v_computeMotive_3911_);
lean_dec(v_inst_3910_);
lean_dec(v_toBind_3909_);
lean_dec(v___x_3908_);
lean_dec(v___f_3907_);
lean_dec_ref(v_ctorIdxEq_3906_);
lean_dec_ref(v_elimApp_3904_);
lean_dec_ref(v_discr_3903_);
lean_dec_ref(v_indices_3902_);
v___x_3920_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___closed__0, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___closed__0_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___closed__0);
v___x_3921_ = l_panic___redArg(v___x_3912_, v___x_3920_);
return v___x_3921_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___boxed(lean_object* v_indices_3922_, lean_object* v_discr_3923_, lean_object* v_elimApp_3924_, lean_object* v___y_3925_, lean_object* v_ctorIdxEq_3926_, lean_object* v___f_3927_, lean_object* v___x_3928_, lean_object* v_toBind_3929_, lean_object* v_inst_3930_, lean_object* v_computeMotive_3931_, lean_object* v___x_3932_, lean_object* v_elimType_3933_){
_start:
{
uint8_t v___y_1434__boxed_3934_; lean_object* v_res_3935_; 
v___y_1434__boxed_3934_ = lean_unbox(v___y_3925_);
v_res_3935_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7(v_indices_3922_, v_discr_3923_, v_elimApp_3924_, v___y_1434__boxed_3934_, v_ctorIdxEq_3926_, v___f_3927_, v___x_3928_, v_toBind_3929_, v_inst_3930_, v_computeMotive_3931_, v___x_3932_, v_elimType_3933_);
lean_dec(v___x_3932_);
return v_res_3935_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__8(lean_object* v_resultSort_3936_, lean_object* v_us_3937_, lean_object* v___y_3938_, lean_object* v_params_3939_, lean_object* v_indices_3940_, lean_object* v_discr_3941_, uint8_t v___y_3942_, lean_object* v_ctorIdxEq_3943_, lean_object* v___f_3944_, lean_object* v___x_3945_, lean_object* v_toBind_3946_, lean_object* v_inst_3947_, lean_object* v_computeMotive_3948_, lean_object* v___x_3949_, lean_object* v_____r_3950_){
_start:
{
lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v_elimApp_3953_; lean_object* v___x_3954_; lean_object* v___f_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; 
v___x_3951_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3951_, 0, v_resultSort_3936_);
lean_ctor_set(v___x_3951_, 1, v_us_3937_);
v___x_3952_ = l_Lean_Expr_const___override(v___y_3938_, v___x_3951_);
v_elimApp_3953_ = l_Lean_mkAppN(v___x_3952_, v_params_3939_);
v___x_3954_ = lean_box(v___y_3942_);
lean_inc(v_inst_3947_);
lean_inc(v_toBind_3946_);
lean_inc_ref(v_elimApp_3953_);
v___f_3955_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__7___boxed), 12, 11);
lean_closure_set(v___f_3955_, 0, v_indices_3940_);
lean_closure_set(v___f_3955_, 1, v_discr_3941_);
lean_closure_set(v___f_3955_, 2, v_elimApp_3953_);
lean_closure_set(v___f_3955_, 3, v___x_3954_);
lean_closure_set(v___f_3955_, 4, v_ctorIdxEq_3943_);
lean_closure_set(v___f_3955_, 5, v___f_3944_);
lean_closure_set(v___f_3955_, 6, v___x_3945_);
lean_closure_set(v___f_3955_, 7, v_toBind_3946_);
lean_closure_set(v___f_3955_, 8, v_inst_3947_);
lean_closure_set(v___f_3955_, 9, v_computeMotive_3948_);
lean_closure_set(v___f_3955_, 10, v___x_3949_);
v___x_3956_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_3956_, 0, v_elimApp_3953_);
v___x_3957_ = lean_apply_2(v_inst_3947_, lean_box(0), v___x_3956_);
v___x_3958_ = lean_apply_4(v_toBind_3946_, lean_box(0), lean_box(0), v___x_3957_, v___f_3955_);
return v___x_3958_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__8___boxed(lean_object* v_resultSort_3959_, lean_object* v_us_3960_, lean_object* v___y_3961_, lean_object* v_params_3962_, lean_object* v_indices_3963_, lean_object* v_discr_3964_, lean_object* v___y_3965_, lean_object* v_ctorIdxEq_3966_, lean_object* v___f_3967_, lean_object* v___x_3968_, lean_object* v_toBind_3969_, lean_object* v_inst_3970_, lean_object* v_computeMotive_3971_, lean_object* v___x_3972_, lean_object* v_____r_3973_){
_start:
{
uint8_t v___y_1475__boxed_3974_; lean_object* v_res_3975_; 
v___y_1475__boxed_3974_ = lean_unbox(v___y_3965_);
v_res_3975_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__8(v_resultSort_3959_, v_us_3960_, v___y_3961_, v_params_3962_, v_indices_3963_, v_discr_3964_, v___y_1475__boxed_3974_, v_ctorIdxEq_3966_, v___f_3967_, v___x_3968_, v_toBind_3969_, v_inst_3970_, v_computeMotive_3971_, v___x_3972_, v_____r_3973_);
lean_dec_ref(v_params_3962_);
return v_res_3975_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__9(lean_object* v___f_3976_, lean_object* v_____r_3977_){
_start:
{
lean_object* v___x_3978_; 
v___x_3978_ = lean_apply_1(v___f_3976_, v_____r_3977_);
return v___x_3978_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__1(void){
_start:
{
lean_object* v___x_3980_; lean_object* v___x_3981_; 
v___x_3980_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__0));
v___x_3981_ = l_Lean_stringToMessageData(v___x_3980_);
return v___x_3981_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__5(void){
_start:
{
lean_object* v___x_3988_; lean_object* v___x_3989_; 
v___x_3988_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__4));
v___x_3989_ = l_Lean_stringToMessageData(v___x_3988_);
return v___x_3989_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__7(void){
_start:
{
lean_object* v___x_3991_; lean_object* v___x_3992_; 
v___x_3991_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__6));
v___x_3992_ = l_Lean_stringToMessageData(v___x_3991_);
return v___x_3992_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10(lean_object* v_levelParams_3993_, lean_object* v_name_3994_, lean_object* v_inst_3995_, lean_object* v_inst_3996_, lean_object* v_toBind_3997_, lean_object* v___f_3998_, lean_object* v___f_3999_, lean_object* v_elimVal_4000_){
_start:
{
lean_object* v_levelParams_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; uint8_t v___x_4006_; 
v_levelParams_4001_ = lean_ctor_get(v_elimVal_4000_, 1);
v___x_4002_ = l_List_lengthTR___redArg(v_levelParams_4001_);
v___x_4003_ = l_List_lengthTR___redArg(v_levelParams_3993_);
v___x_4004_ = lean_unsigned_to_nat(1u);
v___x_4005_ = lean_nat_add(v___x_4003_, v___x_4004_);
lean_dec(v___x_4003_);
v___x_4006_ = lean_nat_dec_eq(v___x_4002_, v___x_4005_);
lean_dec(v___x_4005_);
lean_dec(v___x_4002_);
if (v___x_4006_ == 0)
{
lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; 
lean_dec(v___f_3999_);
v___x_4007_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__1, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__1_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__1);
v___x_4008_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3));
v___x_4009_ = l_Lean_MessageData_ofConstName(v___x_4008_, v___x_4006_);
v___x_4010_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4010_, 0, v___x_4007_);
lean_ctor_set(v___x_4010_, 1, v___x_4009_);
v___x_4011_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__5, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__5_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__5);
v___x_4012_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4012_, 0, v___x_4010_);
lean_ctor_set(v___x_4012_, 1, v___x_4011_);
v___x_4013_ = l_Lean_MessageData_ofConstName(v_name_3994_, v___x_4006_);
v___x_4014_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4014_, 0, v___x_4012_);
lean_ctor_set(v___x_4014_, 1, v___x_4013_);
v___x_4015_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__7, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__7_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__7);
v___x_4016_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4016_, 0, v___x_4014_);
lean_ctor_set(v___x_4016_, 1, v___x_4015_);
v___x_4017_ = l_Lean_throwError___redArg(v_inst_3995_, v_inst_3996_, v___x_4016_);
v___x_4018_ = lean_apply_4(v_toBind_3997_, lean_box(0), lean_box(0), v___x_4017_, v___f_3998_);
return v___x_4018_;
}
else
{
lean_object* v___x_4019_; lean_object* v___x_4020_; 
lean_dec(v___f_3998_);
lean_dec(v_toBind_3997_);
lean_dec_ref(v_inst_3996_);
lean_dec_ref(v_inst_3995_);
lean_dec(v_name_3994_);
v___x_4019_ = lean_box(0);
v___x_4020_ = lean_apply_1(v___f_3999_, v___x_4019_);
return v___x_4020_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___boxed(lean_object* v_levelParams_4021_, lean_object* v_name_4022_, lean_object* v_inst_4023_, lean_object* v_inst_4024_, lean_object* v_toBind_4025_, lean_object* v___f_4026_, lean_object* v___f_4027_, lean_object* v_elimVal_4028_){
_start:
{
lean_object* v_res_4029_; 
v_res_4029_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10(v_levelParams_4021_, v_name_4022_, v_inst_4023_, v_inst_4024_, v_toBind_4025_, v___f_4026_, v___f_4027_, v_elimVal_4028_);
lean_dec_ref(v_elimVal_4028_);
lean_dec(v_levelParams_4021_);
return v_res_4029_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__11(lean_object* v_args_4030_, lean_object* v_numParams_4031_, uint8_t v___x_4032_, lean_object* v_inst_4033_, lean_object* v_targetCtor_4034_, lean_object* v_us_4035_, lean_object* v_alt_4036_, lean_object* v_indInfo_4037_, lean_object* v_ctorInfo_4038_, lean_object* v_toBind_4039_, lean_object* v_toPure_4040_, lean_object* v_numFields_4041_, lean_object* v_inst_4042_, lean_object* v_inst_4043_, lean_object* v___x_4044_, lean_object* v___x_4045_, lean_object* v_discr_4046_, lean_object* v_ctorIdxEq_4047_, lean_object* v___x_4048_, lean_object* v_computeMotive_4049_, lean_object* v_levelParams_4050_, lean_object* v_name_4051_, lean_object* v_inst_4052_, lean_object* v_inst_4053_, lean_object* v_ctors_4054_, lean_object* v_resultSort_4055_){
_start:
{
lean_object* v___x_4056_; lean_object* v_params_4057_; lean_object* v___x_4058_; lean_object* v___f_4059_; lean_object* v___f_4060_; lean_object* v_indices_4061_; uint8_t v___y_4063_; lean_object* v___y_4064_; uint8_t v___y_4072_; 
v___x_4056_ = lean_unsigned_to_nat(0u);
lean_inc(v_numParams_4031_);
v_params_4057_ = l_Array_extract___redArg(v_args_4030_, v___x_4056_, v_numParams_4031_);
v___x_4058_ = lean_box(v___x_4032_);
lean_inc_n(v_toBind_4039_, 2);
lean_inc_ref(v_params_4057_);
lean_inc(v_us_4035_);
lean_inc(v_targetCtor_4034_);
lean_inc(v_inst_4033_);
v___f_4059_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__1___boxed), 11, 9);
lean_closure_set(v___f_4059_, 0, v___x_4058_);
lean_closure_set(v___f_4059_, 1, v_inst_4033_);
lean_closure_set(v___f_4059_, 2, v_targetCtor_4034_);
lean_closure_set(v___f_4059_, 3, v_us_4035_);
lean_closure_set(v___f_4059_, 4, v_params_4057_);
lean_closure_set(v___f_4059_, 5, v_alt_4036_);
lean_closure_set(v___f_4059_, 6, v_indInfo_4037_);
lean_closure_set(v___f_4059_, 7, v_ctorInfo_4038_);
lean_closure_set(v___f_4059_, 8, v_toBind_4039_);
lean_inc(v___x_4044_);
lean_inc_ref(v_inst_4043_);
v___f_4060_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___boxed), 10, 7);
lean_closure_set(v___f_4060_, 0, v_toPure_4040_);
lean_closure_set(v___f_4060_, 1, v_numFields_4041_);
lean_closure_set(v___f_4060_, 2, v_inst_4042_);
lean_closure_set(v___f_4060_, 3, v_inst_4043_);
lean_closure_set(v___f_4060_, 4, v___f_4059_);
lean_closure_set(v___f_4060_, 5, v_toBind_4039_);
lean_closure_set(v___f_4060_, 6, v___x_4044_);
v_indices_4061_ = l_Array_extract___redArg(v_args_4030_, v_numParams_4031_, v___x_4045_);
if (lean_obj_tag(v_ctors_4054_) == 1)
{
lean_object* v_tail_4076_; 
v_tail_4076_ = lean_ctor_get(v_ctors_4054_, 1);
if (lean_obj_tag(v_tail_4076_) == 0)
{
if (v___x_4032_ == 0)
{
v___y_4072_ = v___x_4032_;
goto v___jp_4071_;
}
else
{
lean_object* v___x_4077_; 
lean_dec(v_targetCtor_4034_);
lean_inc(v_name_4051_);
v___x_4077_ = l_Lean_mkCasesOnName(v_name_4051_);
v___y_4063_ = v___x_4032_;
v___y_4064_ = v___x_4077_;
goto v___jp_4062_;
}
}
else
{
goto v___jp_4074_;
}
}
else
{
goto v___jp_4074_;
}
v___jp_4062_:
{
lean_object* v___x_4065_; lean_object* v___f_4066_; lean_object* v___f_4067_; lean_object* v___f_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; 
v___x_4065_ = lean_box(v___y_4063_);
lean_inc_n(v_toBind_4039_, 2);
lean_inc(v___y_4064_);
v___f_4066_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__8___boxed), 15, 14);
lean_closure_set(v___f_4066_, 0, v_resultSort_4055_);
lean_closure_set(v___f_4066_, 1, v_us_4035_);
lean_closure_set(v___f_4066_, 2, v___y_4064_);
lean_closure_set(v___f_4066_, 3, v_params_4057_);
lean_closure_set(v___f_4066_, 4, v_indices_4061_);
lean_closure_set(v___f_4066_, 5, v_discr_4046_);
lean_closure_set(v___f_4066_, 6, v___x_4065_);
lean_closure_set(v___f_4066_, 7, v_ctorIdxEq_4047_);
lean_closure_set(v___f_4066_, 8, v___f_4060_);
lean_closure_set(v___f_4066_, 9, v___x_4048_);
lean_closure_set(v___f_4066_, 10, v_toBind_4039_);
lean_closure_set(v___f_4066_, 11, v_inst_4033_);
lean_closure_set(v___f_4066_, 12, v_computeMotive_4049_);
lean_closure_set(v___f_4066_, 13, v___x_4044_);
lean_inc_ref(v___f_4066_);
v___f_4067_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__9), 2, 1);
lean_closure_set(v___f_4067_, 0, v___f_4066_);
lean_inc_ref(v_inst_4052_);
lean_inc_ref(v_inst_4043_);
v___f_4068_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___boxed), 8, 7);
lean_closure_set(v___f_4068_, 0, v_levelParams_4050_);
lean_closure_set(v___f_4068_, 1, v_name_4051_);
lean_closure_set(v___f_4068_, 2, v_inst_4043_);
lean_closure_set(v___f_4068_, 3, v_inst_4052_);
lean_closure_set(v___f_4068_, 4, v_toBind_4039_);
lean_closure_set(v___f_4068_, 5, v___f_4067_);
lean_closure_set(v___f_4068_, 6, v___f_4066_);
v___x_4069_ = l_Lean_getConstVal___redArg(v_inst_4043_, v_inst_4053_, v_inst_4052_, v___y_4064_);
v___x_4070_ = lean_apply_4(v_toBind_4039_, lean_box(0), lean_box(0), v___x_4069_, v___f_4068_);
return v___x_4070_;
}
v___jp_4071_:
{
lean_object* v___x_4073_; 
lean_inc(v_name_4051_);
v___x_4073_ = l_Lean_mkConstructorElimName(v_name_4051_, v_targetCtor_4034_);
v___y_4063_ = v___y_4072_;
v___y_4064_ = v___x_4073_;
goto v___jp_4062_;
}
v___jp_4074_:
{
uint8_t v___x_4075_; 
v___x_4075_ = 0;
v___y_4072_ = v___x_4075_;
goto v___jp_4071_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__11___boxed(lean_object** _args){
lean_object* v_args_4078_ = _args[0];
lean_object* v_numParams_4079_ = _args[1];
lean_object* v___x_4080_ = _args[2];
lean_object* v_inst_4081_ = _args[3];
lean_object* v_targetCtor_4082_ = _args[4];
lean_object* v_us_4083_ = _args[5];
lean_object* v_alt_4084_ = _args[6];
lean_object* v_indInfo_4085_ = _args[7];
lean_object* v_ctorInfo_4086_ = _args[8];
lean_object* v_toBind_4087_ = _args[9];
lean_object* v_toPure_4088_ = _args[10];
lean_object* v_numFields_4089_ = _args[11];
lean_object* v_inst_4090_ = _args[12];
lean_object* v_inst_4091_ = _args[13];
lean_object* v___x_4092_ = _args[14];
lean_object* v___x_4093_ = _args[15];
lean_object* v_discr_4094_ = _args[16];
lean_object* v_ctorIdxEq_4095_ = _args[17];
lean_object* v___x_4096_ = _args[18];
lean_object* v_computeMotive_4097_ = _args[19];
lean_object* v_levelParams_4098_ = _args[20];
lean_object* v_name_4099_ = _args[21];
lean_object* v_inst_4100_ = _args[22];
lean_object* v_inst_4101_ = _args[23];
lean_object* v_ctors_4102_ = _args[24];
lean_object* v_resultSort_4103_ = _args[25];
_start:
{
uint8_t v___x_1616__boxed_4104_; lean_object* v_res_4105_; 
v___x_1616__boxed_4104_ = lean_unbox(v___x_4080_);
v_res_4105_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__11(v_args_4078_, v_numParams_4079_, v___x_1616__boxed_4104_, v_inst_4081_, v_targetCtor_4082_, v_us_4083_, v_alt_4084_, v_indInfo_4085_, v_ctorInfo_4086_, v_toBind_4087_, v_toPure_4088_, v_numFields_4089_, v_inst_4090_, v_inst_4091_, v___x_4092_, v___x_4093_, v_discr_4094_, v_ctorIdxEq_4095_, v___x_4096_, v_computeMotive_4097_, v_levelParams_4098_, v_name_4099_, v_inst_4100_, v_inst_4101_, v_ctors_4102_, v_resultSort_4103_);
lean_dec(v_ctors_4102_);
lean_dec_ref(v_args_4078_);
return v_res_4105_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__1(void){
_start:
{
lean_object* v___x_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; 
v___x_4107_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__0));
v___x_4108_ = lean_unsigned_to_nat(4u);
v___x_4109_ = lean_unsigned_to_nat(298u);
v___x_4110_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__3___closed__0));
v___x_4111_ = ((lean_object*)(l___private_Lean_Meta_Constructions_CtorElim_0__Lean_maxLevels___closed__0));
v___x_4112_ = l_mkPanicMessageWithDecl(v___x_4111_, v___x_4110_, v___x_4109_, v___x_4108_, v___x_4107_);
return v___x_4112_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12(lean_object* v_args_4113_, lean_object* v_numParams_4114_, lean_object* v_numIndices_4115_, lean_object* v___x_4116_, lean_object* v_inst_4117_, lean_object* v_targetCtor_4118_, lean_object* v_us_4119_, lean_object* v_alt_4120_, lean_object* v_indInfo_4121_, lean_object* v_ctorInfo_4122_, lean_object* v_toBind_4123_, lean_object* v_toPure_4124_, lean_object* v_numFields_4125_, lean_object* v_inst_4126_, lean_object* v_inst_4127_, lean_object* v_discr_4128_, lean_object* v_ctorIdxEq_4129_, lean_object* v___x_4130_, lean_object* v_computeMotive_4131_, lean_object* v_levelParams_4132_, lean_object* v_name_4133_, lean_object* v_inst_4134_, lean_object* v_inst_4135_, lean_object* v_ctors_4136_, lean_object* v_resultType_4137_, lean_object* v_____r_4138_){
_start:
{
lean_object* v___x_4139_; lean_object* v___x_4140_; uint8_t v___x_4141_; 
v___x_4139_ = lean_array_get_size(v_args_4113_);
v___x_4140_ = lean_nat_add(v_numParams_4114_, v_numIndices_4115_);
v___x_4141_ = lean_nat_dec_eq(v___x_4139_, v___x_4140_);
lean_dec(v___x_4140_);
if (v___x_4141_ == 0)
{
lean_object* v___x_4142_; lean_object* v___x_4143_; 
lean_dec_ref(v_resultType_4137_);
lean_dec(v_ctors_4136_);
lean_dec_ref(v_inst_4135_);
lean_dec_ref(v_inst_4134_);
lean_dec(v_name_4133_);
lean_dec(v_levelParams_4132_);
lean_dec(v_computeMotive_4131_);
lean_dec(v___x_4130_);
lean_dec_ref(v_ctorIdxEq_4129_);
lean_dec_ref(v_discr_4128_);
lean_dec_ref(v_inst_4127_);
lean_dec_ref(v_inst_4126_);
lean_dec(v_numFields_4125_);
lean_dec(v_toPure_4124_);
lean_dec(v_toBind_4123_);
lean_dec_ref(v_ctorInfo_4122_);
lean_dec_ref(v_indInfo_4121_);
lean_dec(v_alt_4120_);
lean_dec(v_us_4119_);
lean_dec(v_targetCtor_4118_);
lean_dec(v_inst_4117_);
lean_dec(v_numParams_4114_);
lean_dec_ref(v_args_4113_);
v___x_4142_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__1, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__1_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___closed__1);
v___x_4143_ = l_panic___redArg(v___x_4116_, v___x_4142_);
lean_dec(v___x_4116_);
return v___x_4143_;
}
else
{
lean_object* v___x_4144_; lean_object* v___f_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; 
v___x_4144_ = lean_box(v___x_4141_);
lean_inc(v_toBind_4123_);
lean_inc(v_inst_4117_);
v___f_4145_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__11___boxed), 26, 25);
lean_closure_set(v___f_4145_, 0, v_args_4113_);
lean_closure_set(v___f_4145_, 1, v_numParams_4114_);
lean_closure_set(v___f_4145_, 2, v___x_4144_);
lean_closure_set(v___f_4145_, 3, v_inst_4117_);
lean_closure_set(v___f_4145_, 4, v_targetCtor_4118_);
lean_closure_set(v___f_4145_, 5, v_us_4119_);
lean_closure_set(v___f_4145_, 6, v_alt_4120_);
lean_closure_set(v___f_4145_, 7, v_indInfo_4121_);
lean_closure_set(v___f_4145_, 8, v_ctorInfo_4122_);
lean_closure_set(v___f_4145_, 9, v_toBind_4123_);
lean_closure_set(v___f_4145_, 10, v_toPure_4124_);
lean_closure_set(v___f_4145_, 11, v_numFields_4125_);
lean_closure_set(v___f_4145_, 12, v_inst_4126_);
lean_closure_set(v___f_4145_, 13, v_inst_4127_);
lean_closure_set(v___f_4145_, 14, v___x_4116_);
lean_closure_set(v___f_4145_, 15, v___x_4139_);
lean_closure_set(v___f_4145_, 16, v_discr_4128_);
lean_closure_set(v___f_4145_, 17, v_ctorIdxEq_4129_);
lean_closure_set(v___f_4145_, 18, v___x_4130_);
lean_closure_set(v___f_4145_, 19, v_computeMotive_4131_);
lean_closure_set(v___f_4145_, 20, v_levelParams_4132_);
lean_closure_set(v___f_4145_, 21, v_name_4133_);
lean_closure_set(v___f_4145_, 22, v_inst_4134_);
lean_closure_set(v___f_4145_, 23, v_inst_4135_);
lean_closure_set(v___f_4145_, 24, v_ctors_4136_);
v___x_4146_ = lean_alloc_closure((void*)(l_Lean_Meta_getLevel___boxed), 6, 1);
lean_closure_set(v___x_4146_, 0, v_resultType_4137_);
v___x_4147_ = lean_apply_2(v_inst_4117_, lean_box(0), v___x_4146_);
v___x_4148_ = lean_apply_4(v_toBind_4123_, lean_box(0), lean_box(0), v___x_4147_, v___f_4145_);
return v___x_4148_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___boxed(lean_object** _args){
lean_object* v_args_4149_ = _args[0];
lean_object* v_numParams_4150_ = _args[1];
lean_object* v_numIndices_4151_ = _args[2];
lean_object* v___x_4152_ = _args[3];
lean_object* v_inst_4153_ = _args[4];
lean_object* v_targetCtor_4154_ = _args[5];
lean_object* v_us_4155_ = _args[6];
lean_object* v_alt_4156_ = _args[7];
lean_object* v_indInfo_4157_ = _args[8];
lean_object* v_ctorInfo_4158_ = _args[9];
lean_object* v_toBind_4159_ = _args[10];
lean_object* v_toPure_4160_ = _args[11];
lean_object* v_numFields_4161_ = _args[12];
lean_object* v_inst_4162_ = _args[13];
lean_object* v_inst_4163_ = _args[14];
lean_object* v_discr_4164_ = _args[15];
lean_object* v_ctorIdxEq_4165_ = _args[16];
lean_object* v___x_4166_ = _args[17];
lean_object* v_computeMotive_4167_ = _args[18];
lean_object* v_levelParams_4168_ = _args[19];
lean_object* v_name_4169_ = _args[20];
lean_object* v_inst_4170_ = _args[21];
lean_object* v_inst_4171_ = _args[22];
lean_object* v_ctors_4172_ = _args[23];
lean_object* v_resultType_4173_ = _args[24];
lean_object* v_____r_4174_ = _args[25];
_start:
{
lean_object* v_res_4175_; 
v_res_4175_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12(v_args_4149_, v_numParams_4150_, v_numIndices_4151_, v___x_4152_, v_inst_4153_, v_targetCtor_4154_, v_us_4155_, v_alt_4156_, v_indInfo_4157_, v_ctorInfo_4158_, v_toBind_4159_, v_toPure_4160_, v_numFields_4161_, v_inst_4162_, v_inst_4163_, v_discr_4164_, v_ctorIdxEq_4165_, v___x_4166_, v_computeMotive_4167_, v_levelParams_4168_, v_name_4169_, v_inst_4170_, v_inst_4171_, v_ctors_4172_, v_resultType_4173_, v_____r_4174_);
lean_dec(v_numIndices_4151_);
return v_res_4175_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1(void){
_start:
{
lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4177_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__0));
v___x_4178_ = l_Lean_stringToMessageData(v___x_4177_);
return v___x_4178_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__3(void){
_start:
{
lean_object* v___x_4180_; lean_object* v___x_4181_; 
v___x_4180_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__2));
v___x_4181_ = l_Lean_stringToMessageData(v___x_4180_);
return v___x_4181_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__5(void){
_start:
{
lean_object* v___x_4183_; lean_object* v___x_4184_; 
v___x_4183_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__4));
v___x_4184_ = l_Lean_stringToMessageData(v___x_4183_);
return v___x_4184_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__6(void){
_start:
{
uint8_t v___x_4185_; lean_object* v___x_4186_; lean_object* v___x_4187_; 
v___x_4185_ = 0;
v___x_4186_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3));
v___x_4187_ = l_Lean_MessageData_ofConstName(v___x_4186_, v___x_4185_);
return v___x_4187_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__7(void){
_start:
{
lean_object* v___x_4188_; lean_object* v___x_4189_; lean_object* v___x_4190_; 
v___x_4188_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__6, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__6_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__6);
v___x_4189_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1);
v___x_4190_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4190_, 0, v___x_4189_);
lean_ctor_set(v___x_4190_, 1, v___x_4188_);
return v___x_4190_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__9(void){
_start:
{
lean_object* v___x_4192_; lean_object* v___x_4193_; 
v___x_4192_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__8));
v___x_4193_ = l_Lean_stringToMessageData(v___x_4192_);
return v___x_4193_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__10(void){
_start:
{
lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; 
v___x_4194_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__9, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__9_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__9);
v___x_4195_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__7, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__7_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__7);
v___x_4196_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4196_, 0, v___x_4195_);
lean_ctor_set(v___x_4196_, 1, v___x_4194_);
return v___x_4196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14(lean_object* v_indInfo_4197_, lean_object* v___x_4198_, lean_object* v_inst_4199_, lean_object* v_targetCtor_4200_, lean_object* v_alt_4201_, lean_object* v_ctorInfo_4202_, lean_object* v_toBind_4203_, lean_object* v_toPure_4204_, lean_object* v_numFields_4205_, lean_object* v_inst_4206_, lean_object* v_inst_4207_, lean_object* v_discr_4208_, lean_object* v_ctorIdxEq_4209_, lean_object* v___x_4210_, lean_object* v_computeMotive_4211_, lean_object* v_inst_4212_, lean_object* v_inst_4213_, lean_object* v_resultType_4214_, lean_object* v_type_4215_, lean_object* v_fn_4216_, lean_object* v_args_4217_){
_start:
{
if (lean_obj_tag(v_fn_4216_) == 4)
{
lean_object* v_toConstantVal_4218_; lean_object* v_declName_4219_; lean_object* v_us_4220_; lean_object* v_numParams_4221_; lean_object* v_numIndices_4222_; lean_object* v_ctors_4223_; lean_object* v_name_4224_; lean_object* v_levelParams_4225_; lean_object* v___f_4226_; uint8_t v___x_4227_; 
lean_dec_ref(v_type_4215_);
v_toConstantVal_4218_ = lean_ctor_get(v_indInfo_4197_, 0);
v_declName_4219_ = lean_ctor_get(v_fn_4216_, 0);
lean_inc(v_declName_4219_);
v_us_4220_ = lean_ctor_get(v_fn_4216_, 1);
lean_inc_n(v_us_4220_, 2);
lean_dec_ref_known(v_fn_4216_, 2);
v_numParams_4221_ = lean_ctor_get(v_indInfo_4197_, 1);
lean_inc_n(v_numParams_4221_, 2);
v_numIndices_4222_ = lean_ctor_get(v_indInfo_4197_, 2);
lean_inc_n(v_numIndices_4222_, 2);
v_ctors_4223_ = lean_ctor_get(v_indInfo_4197_, 4);
lean_inc_n(v_ctors_4223_, 2);
v_name_4224_ = lean_ctor_get(v_toConstantVal_4218_, 0);
lean_inc_n(v_name_4224_, 2);
v_levelParams_4225_ = lean_ctor_get(v_toConstantVal_4218_, 1);
lean_inc_n(v_levelParams_4225_, 2);
lean_inc_ref(v_resultType_4214_);
lean_inc_ref(v_inst_4213_);
lean_inc_ref(v_inst_4212_);
lean_inc(v_computeMotive_4211_);
lean_inc(v___x_4210_);
lean_inc_ref(v_ctorIdxEq_4209_);
lean_inc_ref(v_discr_4208_);
lean_inc_ref(v_inst_4207_);
lean_inc_ref(v_inst_4206_);
lean_inc(v_numFields_4205_);
lean_inc(v_toPure_4204_);
lean_inc(v_toBind_4203_);
lean_inc_ref(v_ctorInfo_4202_);
lean_inc_ref(v_indInfo_4197_);
lean_inc(v_alt_4201_);
lean_inc(v_targetCtor_4200_);
lean_inc(v_inst_4199_);
lean_inc(v___x_4198_);
lean_inc_ref(v_args_4217_);
v___f_4226_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12___boxed), 26, 25);
lean_closure_set(v___f_4226_, 0, v_args_4217_);
lean_closure_set(v___f_4226_, 1, v_numParams_4221_);
lean_closure_set(v___f_4226_, 2, v_numIndices_4222_);
lean_closure_set(v___f_4226_, 3, v___x_4198_);
lean_closure_set(v___f_4226_, 4, v_inst_4199_);
lean_closure_set(v___f_4226_, 5, v_targetCtor_4200_);
lean_closure_set(v___f_4226_, 6, v_us_4220_);
lean_closure_set(v___f_4226_, 7, v_alt_4201_);
lean_closure_set(v___f_4226_, 8, v_indInfo_4197_);
lean_closure_set(v___f_4226_, 9, v_ctorInfo_4202_);
lean_closure_set(v___f_4226_, 10, v_toBind_4203_);
lean_closure_set(v___f_4226_, 11, v_toPure_4204_);
lean_closure_set(v___f_4226_, 12, v_numFields_4205_);
lean_closure_set(v___f_4226_, 13, v_inst_4206_);
lean_closure_set(v___f_4226_, 14, v_inst_4207_);
lean_closure_set(v___f_4226_, 15, v_discr_4208_);
lean_closure_set(v___f_4226_, 16, v_ctorIdxEq_4209_);
lean_closure_set(v___f_4226_, 17, v___x_4210_);
lean_closure_set(v___f_4226_, 18, v_computeMotive_4211_);
lean_closure_set(v___f_4226_, 19, v_levelParams_4225_);
lean_closure_set(v___f_4226_, 20, v_name_4224_);
lean_closure_set(v___f_4226_, 21, v_inst_4212_);
lean_closure_set(v___f_4226_, 22, v_inst_4213_);
lean_closure_set(v___f_4226_, 23, v_ctors_4223_);
lean_closure_set(v___f_4226_, 24, v_resultType_4214_);
v___x_4227_ = lean_name_eq(v_declName_4219_, v_name_4224_);
if (v___x_4227_ == 0)
{
lean_object* v___f_4228_; lean_object* v___x_4229_; lean_object* v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; lean_object* v___x_4236_; lean_object* v___x_4237_; lean_object* v___x_4238_; lean_object* v___x_4239_; lean_object* v___x_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___x_4244_; 
lean_dec(v_levelParams_4225_);
lean_dec(v_name_4224_);
lean_dec(v_ctors_4223_);
lean_dec(v_numIndices_4222_);
lean_dec(v_numParams_4221_);
lean_dec(v_us_4220_);
lean_dec_ref(v_args_4217_);
lean_dec_ref(v_resultType_4214_);
lean_dec_ref(v_inst_4213_);
lean_dec(v_computeMotive_4211_);
lean_dec(v___x_4210_);
lean_dec_ref(v_ctorIdxEq_4209_);
lean_dec_ref(v_discr_4208_);
lean_dec_ref(v_inst_4206_);
lean_dec(v_numFields_4205_);
lean_dec(v_toPure_4204_);
lean_dec_ref(v_ctorInfo_4202_);
lean_dec(v_alt_4201_);
lean_dec(v_inst_4199_);
lean_dec(v___x_4198_);
lean_dec_ref(v_indInfo_4197_);
v___f_4228_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__9), 2, 1);
lean_closure_set(v___f_4228_, 0, v___f_4226_);
v___x_4229_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__1);
v___x_4230_ = ((lean_object*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__10___closed__3));
v___x_4231_ = l_Lean_MessageData_ofConstName(v___x_4230_, v___x_4227_);
v___x_4232_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4232_, 0, v___x_4229_);
lean_ctor_set(v___x_4232_, 1, v___x_4231_);
v___x_4233_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__3, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__3_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__3);
v___x_4234_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4234_, 0, v___x_4232_);
lean_ctor_set(v___x_4234_, 1, v___x_4233_);
v___x_4235_ = l_Lean_MessageData_ofConstName(v_targetCtor_4200_, v___x_4227_);
v___x_4236_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4236_, 0, v___x_4234_);
lean_ctor_set(v___x_4236_, 1, v___x_4235_);
v___x_4237_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__5, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__5_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__5);
v___x_4238_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4238_, 0, v___x_4236_);
lean_ctor_set(v___x_4238_, 1, v___x_4237_);
v___x_4239_ = l_Lean_MessageData_ofConstName(v_declName_4219_, v___x_4227_);
v___x_4240_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4240_, 0, v___x_4238_);
lean_ctor_set(v___x_4240_, 1, v___x_4239_);
v___x_4241_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Constructions_CtorElim_0__Lean_mkCtorElimType_spec__0_spec__0_spec__5___redArg___closed__3);
v___x_4242_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4242_, 0, v___x_4240_);
lean_ctor_set(v___x_4242_, 1, v___x_4241_);
v___x_4243_ = l_Lean_throwError___redArg(v_inst_4207_, v_inst_4212_, v___x_4242_);
v___x_4244_ = lean_apply_4(v_toBind_4203_, lean_box(0), lean_box(0), v___x_4243_, v___f_4228_);
return v___x_4244_;
}
else
{
lean_object* v___x_4245_; lean_object* v___x_4246_; 
lean_dec_ref(v___f_4226_);
lean_dec(v_declName_4219_);
v___x_4245_ = lean_box(0);
v___x_4246_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__12(v_args_4217_, v_numParams_4221_, v_numIndices_4222_, v___x_4198_, v_inst_4199_, v_targetCtor_4200_, v_us_4220_, v_alt_4201_, v_indInfo_4197_, v_ctorInfo_4202_, v_toBind_4203_, v_toPure_4204_, v_numFields_4205_, v_inst_4206_, v_inst_4207_, v_discr_4208_, v_ctorIdxEq_4209_, v___x_4210_, v_computeMotive_4211_, v_levelParams_4225_, v_name_4224_, v_inst_4212_, v_inst_4213_, v_ctors_4223_, v_resultType_4214_, v___x_4245_);
lean_dec(v_numIndices_4222_);
return v___x_4246_;
}
}
else
{
lean_object* v___x_4247_; lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; 
lean_dec_ref(v_args_4217_);
lean_dec_ref(v_fn_4216_);
lean_dec_ref(v_resultType_4214_);
lean_dec_ref(v_inst_4213_);
lean_dec(v_computeMotive_4211_);
lean_dec(v___x_4210_);
lean_dec_ref(v_ctorIdxEq_4209_);
lean_dec_ref(v_discr_4208_);
lean_dec_ref(v_inst_4206_);
lean_dec(v_numFields_4205_);
lean_dec(v_toPure_4204_);
lean_dec(v_toBind_4203_);
lean_dec_ref(v_ctorInfo_4202_);
lean_dec(v_alt_4201_);
lean_dec(v_targetCtor_4200_);
lean_dec(v_inst_4199_);
lean_dec(v___x_4198_);
lean_dec_ref(v_indInfo_4197_);
v___x_4247_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__10, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__10_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___closed__10);
v___x_4248_ = l_Lean_indentExpr(v_type_4215_);
v___x_4249_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4249_, 0, v___x_4247_);
lean_ctor_set(v___x_4249_, 1, v___x_4248_);
v___x_4250_ = l_Lean_throwError___redArg(v_inst_4207_, v_inst_4212_, v___x_4249_);
return v___x_4250_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___boxed(lean_object** _args){
lean_object* v_indInfo_4251_ = _args[0];
lean_object* v___x_4252_ = _args[1];
lean_object* v_inst_4253_ = _args[2];
lean_object* v_targetCtor_4254_ = _args[3];
lean_object* v_alt_4255_ = _args[4];
lean_object* v_ctorInfo_4256_ = _args[5];
lean_object* v_toBind_4257_ = _args[6];
lean_object* v_toPure_4258_ = _args[7];
lean_object* v_numFields_4259_ = _args[8];
lean_object* v_inst_4260_ = _args[9];
lean_object* v_inst_4261_ = _args[10];
lean_object* v_discr_4262_ = _args[11];
lean_object* v_ctorIdxEq_4263_ = _args[12];
lean_object* v___x_4264_ = _args[13];
lean_object* v_computeMotive_4265_ = _args[14];
lean_object* v_inst_4266_ = _args[15];
lean_object* v_inst_4267_ = _args[16];
lean_object* v_resultType_4268_ = _args[17];
lean_object* v_type_4269_ = _args[18];
lean_object* v_fn_4270_ = _args[19];
lean_object* v_args_4271_ = _args[20];
_start:
{
lean_object* v_res_4272_; 
v_res_4272_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14(v_indInfo_4251_, v___x_4252_, v_inst_4253_, v_targetCtor_4254_, v_alt_4255_, v_ctorInfo_4256_, v_toBind_4257_, v_toPure_4258_, v_numFields_4259_, v_inst_4260_, v_inst_4261_, v_discr_4262_, v_ctorIdxEq_4263_, v___x_4264_, v_computeMotive_4265_, v_inst_4266_, v_inst_4267_, v_resultType_4268_, v_type_4269_, v_fn_4270_, v_args_4271_);
return v_res_4272_;
}
}
static lean_object* _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13___closed__0(void){
_start:
{
lean_object* v___x_4273_; lean_object* v_dummy_4274_; 
v___x_4273_ = lean_box(0);
v_dummy_4274_ = l_Lean_Expr_sort___override(v___x_4273_);
return v_dummy_4274_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13(lean_object* v_indInfo_4275_, lean_object* v___x_4276_, lean_object* v_inst_4277_, lean_object* v_targetCtor_4278_, lean_object* v_alt_4279_, lean_object* v_ctorInfo_4280_, lean_object* v_toBind_4281_, lean_object* v_toPure_4282_, lean_object* v_numFields_4283_, lean_object* v_inst_4284_, lean_object* v_inst_4285_, lean_object* v_discr_4286_, lean_object* v_ctorIdxEq_4287_, lean_object* v___x_4288_, lean_object* v_computeMotive_4289_, lean_object* v_inst_4290_, lean_object* v_inst_4291_, lean_object* v_resultType_4292_, lean_object* v_type_4293_){
_start:
{
lean_object* v___f_4294_; lean_object* v_dummy_4295_; lean_object* v_nargs_4296_; lean_object* v___x_4297_; lean_object* v___x_4298_; lean_object* v___x_4299_; lean_object* v___x_4300_; 
lean_inc_ref(v_type_4293_);
v___f_4294_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__14___boxed), 21, 19);
lean_closure_set(v___f_4294_, 0, v_indInfo_4275_);
lean_closure_set(v___f_4294_, 1, v___x_4276_);
lean_closure_set(v___f_4294_, 2, v_inst_4277_);
lean_closure_set(v___f_4294_, 3, v_targetCtor_4278_);
lean_closure_set(v___f_4294_, 4, v_alt_4279_);
lean_closure_set(v___f_4294_, 5, v_ctorInfo_4280_);
lean_closure_set(v___f_4294_, 6, v_toBind_4281_);
lean_closure_set(v___f_4294_, 7, v_toPure_4282_);
lean_closure_set(v___f_4294_, 8, v_numFields_4283_);
lean_closure_set(v___f_4294_, 9, v_inst_4284_);
lean_closure_set(v___f_4294_, 10, v_inst_4285_);
lean_closure_set(v___f_4294_, 11, v_discr_4286_);
lean_closure_set(v___f_4294_, 12, v_ctorIdxEq_4287_);
lean_closure_set(v___f_4294_, 13, v___x_4288_);
lean_closure_set(v___f_4294_, 14, v_computeMotive_4289_);
lean_closure_set(v___f_4294_, 15, v_inst_4290_);
lean_closure_set(v___f_4294_, 16, v_inst_4291_);
lean_closure_set(v___f_4294_, 17, v_resultType_4292_);
lean_closure_set(v___f_4294_, 18, v_type_4293_);
v_dummy_4295_ = lean_obj_once(&l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13___closed__0, &l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13___closed__0_once, _init_l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13___closed__0);
v_nargs_4296_ = l_Lean_Expr_getAppNumArgs(v_type_4293_);
lean_inc(v_nargs_4296_);
v___x_4297_ = lean_mk_array(v_nargs_4296_, v_dummy_4295_);
v___x_4298_ = lean_unsigned_to_nat(1u);
v___x_4299_ = lean_nat_sub(v_nargs_4296_, v___x_4298_);
lean_dec(v_nargs_4296_);
v___x_4300_ = l_Lean_Expr_withAppAux___redArg(v___f_4294_, v_type_4293_, v___x_4297_, v___x_4299_);
return v___x_4300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13___boxed(lean_object** _args){
lean_object* v_indInfo_4301_ = _args[0];
lean_object* v___x_4302_ = _args[1];
lean_object* v_inst_4303_ = _args[2];
lean_object* v_targetCtor_4304_ = _args[3];
lean_object* v_alt_4305_ = _args[4];
lean_object* v_ctorInfo_4306_ = _args[5];
lean_object* v_toBind_4307_ = _args[6];
lean_object* v_toPure_4308_ = _args[7];
lean_object* v_numFields_4309_ = _args[8];
lean_object* v_inst_4310_ = _args[9];
lean_object* v_inst_4311_ = _args[10];
lean_object* v_discr_4312_ = _args[11];
lean_object* v_ctorIdxEq_4313_ = _args[12];
lean_object* v___x_4314_ = _args[13];
lean_object* v_computeMotive_4315_ = _args[14];
lean_object* v_inst_4316_ = _args[15];
lean_object* v_inst_4317_ = _args[16];
lean_object* v_resultType_4318_ = _args[17];
lean_object* v_type_4319_ = _args[18];
_start:
{
lean_object* v_res_4320_; 
v_res_4320_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13(v_indInfo_4301_, v___x_4302_, v_inst_4303_, v_targetCtor_4304_, v_alt_4305_, v_ctorInfo_4306_, v_toBind_4307_, v_toPure_4308_, v_numFields_4309_, v_inst_4310_, v_inst_4311_, v_discr_4312_, v_ctorIdxEq_4313_, v___x_4314_, v_computeMotive_4315_, v_inst_4316_, v_inst_4317_, v_resultType_4318_, v_type_4319_);
return v_res_4320_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__15(lean_object* v_inst_4321_, lean_object* v_toBind_4322_, lean_object* v___f_4323_, lean_object* v_____do__lift_4324_){
_start:
{
lean_object* v___x_4325_; lean_object* v___x_4326_; lean_object* v___x_4327_; 
v___x_4325_ = lean_alloc_closure((void*)(l_Lean_Meta_whnfD___boxed), 6, 1);
lean_closure_set(v___x_4325_, 0, v_____do__lift_4324_);
v___x_4326_ = lean_apply_2(v_inst_4321_, lean_box(0), v___x_4325_);
v___x_4327_ = lean_apply_4(v_toBind_4322_, lean_box(0), lean_box(0), v___x_4326_, v___f_4323_);
return v___x_4327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__16(lean_object* v___x_4328_, lean_object* v_inst_4329_, lean_object* v_targetCtor_4330_, lean_object* v_alt_4331_, lean_object* v_ctorInfo_4332_, lean_object* v_toBind_4333_, lean_object* v_toPure_4334_, lean_object* v_numFields_4335_, lean_object* v_inst_4336_, lean_object* v_inst_4337_, lean_object* v_discr_4338_, lean_object* v_ctorIdxEq_4339_, lean_object* v___x_4340_, lean_object* v_computeMotive_4341_, lean_object* v_inst_4342_, lean_object* v_inst_4343_, lean_object* v_resultType_4344_, lean_object* v_indInfo_4345_){
_start:
{
lean_object* v___f_4346_; lean_object* v___f_4347_; lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4350_; 
lean_inc_ref(v_discr_4338_);
lean_inc_n(v_toBind_4333_, 2);
lean_inc_n(v_inst_4329_, 2);
v___f_4346_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__13___boxed), 19, 18);
lean_closure_set(v___f_4346_, 0, v_indInfo_4345_);
lean_closure_set(v___f_4346_, 1, v___x_4328_);
lean_closure_set(v___f_4346_, 2, v_inst_4329_);
lean_closure_set(v___f_4346_, 3, v_targetCtor_4330_);
lean_closure_set(v___f_4346_, 4, v_alt_4331_);
lean_closure_set(v___f_4346_, 5, v_ctorInfo_4332_);
lean_closure_set(v___f_4346_, 6, v_toBind_4333_);
lean_closure_set(v___f_4346_, 7, v_toPure_4334_);
lean_closure_set(v___f_4346_, 8, v_numFields_4335_);
lean_closure_set(v___f_4346_, 9, v_inst_4336_);
lean_closure_set(v___f_4346_, 10, v_inst_4337_);
lean_closure_set(v___f_4346_, 11, v_discr_4338_);
lean_closure_set(v___f_4346_, 12, v_ctorIdxEq_4339_);
lean_closure_set(v___f_4346_, 13, v___x_4340_);
lean_closure_set(v___f_4346_, 14, v_computeMotive_4341_);
lean_closure_set(v___f_4346_, 15, v_inst_4342_);
lean_closure_set(v___f_4346_, 16, v_inst_4343_);
lean_closure_set(v___f_4346_, 17, v_resultType_4344_);
v___f_4347_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__15), 4, 3);
lean_closure_set(v___f_4347_, 0, v_inst_4329_);
lean_closure_set(v___f_4347_, 1, v_toBind_4333_);
lean_closure_set(v___f_4347_, 2, v___f_4346_);
v___x_4348_ = lean_alloc_closure((void*)(l_Lean_Meta_inferType___boxed), 6, 1);
lean_closure_set(v___x_4348_, 0, v_discr_4338_);
v___x_4349_ = lean_apply_2(v_inst_4329_, lean_box(0), v___x_4348_);
v___x_4350_ = lean_apply_4(v_toBind_4333_, lean_box(0), lean_box(0), v___x_4349_, v___f_4347_);
return v___x_4350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__16___boxed(lean_object** _args){
lean_object* v___x_4351_ = _args[0];
lean_object* v_inst_4352_ = _args[1];
lean_object* v_targetCtor_4353_ = _args[2];
lean_object* v_alt_4354_ = _args[3];
lean_object* v_ctorInfo_4355_ = _args[4];
lean_object* v_toBind_4356_ = _args[5];
lean_object* v_toPure_4357_ = _args[6];
lean_object* v_numFields_4358_ = _args[7];
lean_object* v_inst_4359_ = _args[8];
lean_object* v_inst_4360_ = _args[9];
lean_object* v_discr_4361_ = _args[10];
lean_object* v_ctorIdxEq_4362_ = _args[11];
lean_object* v___x_4363_ = _args[12];
lean_object* v_computeMotive_4364_ = _args[13];
lean_object* v_inst_4365_ = _args[14];
lean_object* v_inst_4366_ = _args[15];
lean_object* v_resultType_4367_ = _args[16];
lean_object* v_indInfo_4368_ = _args[17];
_start:
{
lean_object* v_res_4369_; 
v_res_4369_ = l_Lean_Meta_mkCtorElimAppAux___redArg___lam__16(v___x_4351_, v_inst_4352_, v_targetCtor_4353_, v_alt_4354_, v_ctorInfo_4355_, v_toBind_4356_, v_toPure_4357_, v_numFields_4358_, v_inst_4359_, v_inst_4360_, v_discr_4361_, v_ctorIdxEq_4362_, v___x_4363_, v_computeMotive_4364_, v_inst_4365_, v_inst_4366_, v_resultType_4367_, v_indInfo_4368_);
return v_res_4369_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg___lam__17(lean_object* v___x_4370_, lean_object* v_inst_4371_, lean_object* v_targetCtor_4372_, lean_object* v_alt_4373_, lean_object* v_toBind_4374_, lean_object* v_toPure_4375_, lean_object* v_inst_4376_, lean_object* v_inst_4377_, lean_object* v_discr_4378_, lean_object* v_ctorIdxEq_4379_, lean_object* v___x_4380_, lean_object* v_computeMotive_4381_, lean_object* v_inst_4382_, lean_object* v_inst_4383_, lean_object* v_resultType_4384_, lean_object* v_ctorInfo_4385_){
_start:
{
lean_object* v_induct_4386_; lean_object* v_numFields_4387_; lean_object* v___f_4388_; lean_object* v___x_4389_; lean_object* v___x_4390_; 
v_induct_4386_ = lean_ctor_get(v_ctorInfo_4385_, 1);
lean_inc(v_induct_4386_);
v_numFields_4387_ = lean_ctor_get(v_ctorInfo_4385_, 4);
lean_inc(v_numFields_4387_);
lean_inc_ref(v_inst_4383_);
lean_inc_ref(v_inst_4382_);
lean_inc_ref(v_inst_4377_);
lean_inc(v_toBind_4374_);
v___f_4388_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__16___boxed), 18, 17);
lean_closure_set(v___f_4388_, 0, v___x_4370_);
lean_closure_set(v___f_4388_, 1, v_inst_4371_);
lean_closure_set(v___f_4388_, 2, v_targetCtor_4372_);
lean_closure_set(v___f_4388_, 3, v_alt_4373_);
lean_closure_set(v___f_4388_, 4, v_ctorInfo_4385_);
lean_closure_set(v___f_4388_, 5, v_toBind_4374_);
lean_closure_set(v___f_4388_, 6, v_toPure_4375_);
lean_closure_set(v___f_4388_, 7, v_numFields_4387_);
lean_closure_set(v___f_4388_, 8, v_inst_4376_);
lean_closure_set(v___f_4388_, 9, v_inst_4377_);
lean_closure_set(v___f_4388_, 10, v_discr_4378_);
lean_closure_set(v___f_4388_, 11, v_ctorIdxEq_4379_);
lean_closure_set(v___f_4388_, 12, v___x_4380_);
lean_closure_set(v___f_4388_, 13, v_computeMotive_4381_);
lean_closure_set(v___f_4388_, 14, v_inst_4382_);
lean_closure_set(v___f_4388_, 15, v_inst_4383_);
lean_closure_set(v___f_4388_, 16, v_resultType_4384_);
v___x_4389_ = l_Lean_getConstInfoInduct___redArg(v_inst_4377_, v_inst_4383_, v_inst_4382_, v_induct_4386_);
v___x_4390_ = lean_apply_4(v_toBind_4374_, lean_box(0), lean_box(0), v___x_4389_, v___f_4388_);
return v___x_4390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux___redArg(lean_object* v_inst_4391_, lean_object* v_inst_4392_, lean_object* v_inst_4393_, lean_object* v_inst_4394_, lean_object* v_inst_4395_, lean_object* v_discr_4396_, lean_object* v_resultType_4397_, lean_object* v_targetCtor_4398_, lean_object* v_ctorIdxEq_4399_, lean_object* v_alt_4400_, lean_object* v_computeMotive_4401_){
_start:
{
lean_object* v_toApplicative_4402_; lean_object* v_toBind_4403_; lean_object* v_toPure_4404_; lean_object* v___x_4405_; lean_object* v___x_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; lean_object* v___x_4409_; lean_object* v___f_4410_; lean_object* v___x_4411_; 
v_toApplicative_4402_ = lean_ctor_get(v_inst_4391_, 0);
v_toBind_4403_ = lean_ctor_get(v_inst_4391_, 1);
lean_inc_n(v_toBind_4403_, 2);
v_toPure_4404_ = lean_ctor_get(v_toApplicative_4402_, 1);
lean_inc(v_toPure_4404_);
lean_inc(v_targetCtor_4398_);
lean_inc_ref(v_inst_4393_);
lean_inc_ref(v_inst_4392_);
lean_inc_ref_n(v_inst_4391_, 3);
v___x_4405_ = l_Lean_getConstInfoCtor___redArg(v_inst_4391_, v_inst_4392_, v_inst_4393_, v_targetCtor_4398_);
v___x_4406_ = l_Lean_instInhabitedExpr;
v___x_4407_ = lean_box(0);
v___x_4408_ = l_instInhabitedOfMonad___redArg(v_inst_4391_, v___x_4406_);
v___x_4409_ = l_instInhabitedOfMonad___redArg(v_inst_4391_, v___x_4407_);
v___f_4410_ = lean_alloc_closure((void*)(l_Lean_Meta_mkCtorElimAppAux___redArg___lam__17), 16, 15);
lean_closure_set(v___f_4410_, 0, v___x_4408_);
lean_closure_set(v___f_4410_, 1, v_inst_4395_);
lean_closure_set(v___f_4410_, 2, v_targetCtor_4398_);
lean_closure_set(v___f_4410_, 3, v_alt_4400_);
lean_closure_set(v___f_4410_, 4, v_toBind_4403_);
lean_closure_set(v___f_4410_, 5, v_toPure_4404_);
lean_closure_set(v___f_4410_, 6, v_inst_4394_);
lean_closure_set(v___f_4410_, 7, v_inst_4391_);
lean_closure_set(v___f_4410_, 8, v_discr_4396_);
lean_closure_set(v___f_4410_, 9, v_ctorIdxEq_4399_);
lean_closure_set(v___f_4410_, 10, v___x_4409_);
lean_closure_set(v___f_4410_, 11, v_computeMotive_4401_);
lean_closure_set(v___f_4410_, 12, v_inst_4393_);
lean_closure_set(v___f_4410_, 13, v_inst_4392_);
lean_closure_set(v___f_4410_, 14, v_resultType_4397_);
v___x_4411_ = lean_apply_4(v_toBind_4403_, lean_box(0), lean_box(0), v___x_4405_, v___f_4410_);
return v___x_4411_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkCtorElimAppAux(lean_object* v_m_4412_, lean_object* v_inst_4413_, lean_object* v_inst_4414_, lean_object* v_inst_4415_, lean_object* v_inst_4416_, lean_object* v_inst_4417_, lean_object* v_discr_4418_, lean_object* v_resultType_4419_, lean_object* v_targetCtor_4420_, lean_object* v_ctorIdxEq_4421_, lean_object* v_alt_4422_, lean_object* v_computeMotive_4423_){
_start:
{
lean_object* v___x_4424_; 
v___x_4424_ = l_Lean_Meta_mkCtorElimAppAux___redArg(v_inst_4413_, v_inst_4414_, v_inst_4415_, v_inst_4416_, v_inst_4417_, v_discr_4418_, v_resultType_4419_, v_targetCtor_4420_, v_ctorIdxEq_4421_, v_alt_4422_, v_computeMotive_4423_);
return v___x_4424_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__0(lean_object* v_alt_4425_, lean_object* v_ival_4426_, lean_object* v_cval_4427_, lean_object* v_fields_4428_, lean_object* v_ctorApp_4429_, lean_object* v_x_4430_){
_start:
{
lean_object* v___x_4431_; 
v___x_4431_ = lean_apply_4(v_alt_4425_, v_ival_4426_, v_cval_4427_, v_fields_4428_, v_ctorApp_4429_);
return v___x_4431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__0___boxed(lean_object* v_alt_4432_, lean_object* v_ival_4433_, lean_object* v_cval_4434_, lean_object* v_fields_4435_, lean_object* v_ctorApp_4436_, lean_object* v_x_4437_){
_start:
{
lean_object* v_res_4438_; 
v_res_4438_ = l_Lean_Meta_mkNondepCtorElim___redArg___lam__0(v_alt_4432_, v_ival_4433_, v_cval_4434_, v_fields_4435_, v_ctorApp_4436_, v_x_4437_);
lean_dec_ref(v_x_4437_);
return v_res_4438_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__1(lean_object* v_resultType_4439_, lean_object* v_inst_4440_, lean_object* v_xs_4441_, lean_object* v_x_4442_){
_start:
{
uint8_t v___x_4443_; uint8_t v___x_4444_; uint8_t v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; lean_object* v___x_4452_; 
v___x_4443_ = 0;
v___x_4444_ = 1;
v___x_4445_ = 1;
v___x_4446_ = lean_box(v___x_4443_);
v___x_4447_ = lean_box(v___x_4444_);
v___x_4448_ = lean_box(v___x_4443_);
v___x_4449_ = lean_box(v___x_4444_);
v___x_4450_ = lean_box(v___x_4445_);
v___x_4451_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_4451_, 0, v_xs_4441_);
lean_closure_set(v___x_4451_, 1, v_resultType_4439_);
lean_closure_set(v___x_4451_, 2, v___x_4446_);
lean_closure_set(v___x_4451_, 3, v___x_4447_);
lean_closure_set(v___x_4451_, 4, v___x_4448_);
lean_closure_set(v___x_4451_, 5, v___x_4449_);
lean_closure_set(v___x_4451_, 6, v___x_4450_);
v___x_4452_ = lean_apply_2(v_inst_4440_, lean_box(0), v___x_4451_);
return v___x_4452_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__1___boxed(lean_object* v_resultType_4453_, lean_object* v_inst_4454_, lean_object* v_xs_4455_, lean_object* v_x_4456_){
_start:
{
lean_object* v_res_4457_; 
v_res_4457_ = l_Lean_Meta_mkNondepCtorElim___redArg___lam__1(v_resultType_4453_, v_inst_4454_, v_xs_4455_, v_x_4456_);
lean_dec_ref(v_x_4456_);
return v_res_4457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__2(lean_object* v_inst_4458_, lean_object* v_inst_4459_, lean_object* v___f_4460_, lean_object* v_motiveType_4461_, lean_object* v_x_4462_){
_start:
{
uint8_t v___x_4463_; lean_object* v___x_4464_; 
v___x_4463_ = 0;
v___x_4464_ = l_Lean_Meta_forallTelescope___redArg(v_inst_4458_, v_inst_4459_, v_motiveType_4461_, v___f_4460_, v___x_4463_);
return v___x_4464_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg___lam__2___boxed(lean_object* v_inst_4465_, lean_object* v_inst_4466_, lean_object* v___f_4467_, lean_object* v_motiveType_4468_, lean_object* v_x_4469_){
_start:
{
lean_object* v_res_4470_; 
v_res_4470_ = l_Lean_Meta_mkNondepCtorElim___redArg___lam__2(v_inst_4465_, v_inst_4466_, v___f_4467_, v_motiveType_4468_, v_x_4469_);
lean_dec_ref(v_x_4469_);
return v_res_4470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim___redArg(lean_object* v_inst_4471_, lean_object* v_inst_4472_, lean_object* v_inst_4473_, lean_object* v_inst_4474_, lean_object* v_inst_4475_, lean_object* v_discr_4476_, lean_object* v_resultType_4477_, lean_object* v_targetCtor_4478_, lean_object* v_ctorIdxEq_4479_, lean_object* v_alt_4480_){
_start:
{
lean_object* v___f_4481_; lean_object* v___f_4482_; lean_object* v___f_4483_; lean_object* v___x_4484_; 
v___f_4481_ = lean_alloc_closure((void*)(l_Lean_Meta_mkNondepCtorElim___redArg___lam__0___boxed), 6, 1);
lean_closure_set(v___f_4481_, 0, v_alt_4480_);
lean_inc(v_inst_4475_);
lean_inc_ref(v_resultType_4477_);
v___f_4482_ = lean_alloc_closure((void*)(l_Lean_Meta_mkNondepCtorElim___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_4482_, 0, v_resultType_4477_);
lean_closure_set(v___f_4482_, 1, v_inst_4475_);
lean_inc_ref(v_inst_4471_);
lean_inc_ref(v_inst_4474_);
v___f_4483_ = lean_alloc_closure((void*)(l_Lean_Meta_mkNondepCtorElim___redArg___lam__2___boxed), 5, 3);
lean_closure_set(v___f_4483_, 0, v_inst_4474_);
lean_closure_set(v___f_4483_, 1, v_inst_4471_);
lean_closure_set(v___f_4483_, 2, v___f_4482_);
v___x_4484_ = l_Lean_Meta_mkCtorElimAppAux___redArg(v_inst_4471_, v_inst_4472_, v_inst_4473_, v_inst_4474_, v_inst_4475_, v_discr_4476_, v_resultType_4477_, v_targetCtor_4478_, v_ctorIdxEq_4479_, v___f_4481_, v___f_4483_);
return v___x_4484_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkNondepCtorElim(lean_object* v_m_4485_, lean_object* v_inst_4486_, lean_object* v_inst_4487_, lean_object* v_inst_4488_, lean_object* v_inst_4489_, lean_object* v_inst_4490_, lean_object* v_discr_4491_, lean_object* v_resultType_4492_, lean_object* v_targetCtor_4493_, lean_object* v_ctorIdxEq_4494_, lean_object* v_alt_4495_){
_start:
{
lean_object* v___x_4496_; 
v___x_4496_ = l_Lean_Meta_mkNondepCtorElim___redArg(v_inst_4486_, v_inst_4487_, v_inst_4488_, v_inst_4489_, v_inst_4490_, v_discr_4491_, v_resultType_4492_, v_targetCtor_4493_, v_ctorIdxEq_4494_, v_alt_4495_);
return v___x_4496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim___redArg___lam__0(lean_object* v_discr_4497_, lean_object* v_resultType_4498_, lean_object* v_inst_4499_, lean_object* v_x_4500_, lean_object* v_indices_4501_){
_start:
{
lean_object* v___x_4502_; uint8_t v___x_4503_; uint8_t v___x_4504_; uint8_t v___x_4505_; lean_object* v___x_4506_; lean_object* v___x_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___x_4510_; lean_object* v___x_4511_; lean_object* v___x_4512_; 
v___x_4502_ = lean_array_push(v_indices_4501_, v_discr_4497_);
v___x_4503_ = 0;
v___x_4504_ = 1;
v___x_4505_ = 1;
v___x_4506_ = lean_box(v___x_4503_);
v___x_4507_ = lean_box(v___x_4504_);
v___x_4508_ = lean_box(v___x_4503_);
v___x_4509_ = lean_box(v___x_4504_);
v___x_4510_ = lean_box(v___x_4505_);
v___x_4511_ = lean_alloc_closure((void*)(l_Lean_Meta_mkLambdaFVars___boxed), 12, 7);
lean_closure_set(v___x_4511_, 0, v___x_4502_);
lean_closure_set(v___x_4511_, 1, v_resultType_4498_);
lean_closure_set(v___x_4511_, 2, v___x_4506_);
lean_closure_set(v___x_4511_, 3, v___x_4507_);
lean_closure_set(v___x_4511_, 4, v___x_4508_);
lean_closure_set(v___x_4511_, 5, v___x_4509_);
lean_closure_set(v___x_4511_, 6, v___x_4510_);
v___x_4512_ = lean_apply_2(v_inst_4499_, lean_box(0), v___x_4511_);
return v___x_4512_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim___redArg___lam__0___boxed(lean_object* v_discr_4513_, lean_object* v_resultType_4514_, lean_object* v_inst_4515_, lean_object* v_x_4516_, lean_object* v_indices_4517_){
_start:
{
lean_object* v_res_4518_; 
v_res_4518_ = l_Lean_Meta_mkDepCtorElim___redArg___lam__0(v_discr_4513_, v_resultType_4514_, v_inst_4515_, v_x_4516_, v_indices_4517_);
lean_dec_ref(v_x_4516_);
return v_res_4518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim___redArg(lean_object* v_inst_4519_, lean_object* v_inst_4520_, lean_object* v_inst_4521_, lean_object* v_inst_4522_, lean_object* v_inst_4523_, lean_object* v_discr_4524_, lean_object* v_resultType_4525_, lean_object* v_targetCtor_4526_, lean_object* v_ctorIdxEq_4527_, lean_object* v_alt_4528_){
_start:
{
lean_object* v___f_4529_; lean_object* v___x_4530_; 
lean_inc(v_inst_4523_);
lean_inc_ref(v_resultType_4525_);
lean_inc_ref(v_discr_4524_);
v___f_4529_ = lean_alloc_closure((void*)(l_Lean_Meta_mkDepCtorElim___redArg___lam__0___boxed), 5, 3);
lean_closure_set(v___f_4529_, 0, v_discr_4524_);
lean_closure_set(v___f_4529_, 1, v_resultType_4525_);
lean_closure_set(v___f_4529_, 2, v_inst_4523_);
v___x_4530_ = l_Lean_Meta_mkCtorElimAppAux___redArg(v_inst_4519_, v_inst_4520_, v_inst_4521_, v_inst_4522_, v_inst_4523_, v_discr_4524_, v_resultType_4525_, v_targetCtor_4526_, v_ctorIdxEq_4527_, v_alt_4528_, v___f_4529_);
return v___x_4530_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkDepCtorElim(lean_object* v_m_4531_, lean_object* v_inst_4532_, lean_object* v_inst_4533_, lean_object* v_inst_4534_, lean_object* v_inst_4535_, lean_object* v_inst_4536_, lean_object* v_discr_4537_, lean_object* v_resultType_4538_, lean_object* v_targetCtor_4539_, lean_object* v_ctorIdxEq_4540_, lean_object* v_alt_4541_){
_start:
{
lean_object* v___x_4542_; 
v___x_4542_ = l_Lean_Meta_mkDepCtorElim___redArg(v_inst_4532_, v_inst_4533_, v_inst_4534_, v_inst_4535_, v_inst_4536_, v_discr_4537_, v_resultType_4538_, v_targetCtor_4539_, v_ctorIdxEq_4540_, v_alt_4541_);
return v___x_4542_;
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
res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn___regBuiltin___private_Lean_Meta_Constructions_CtorElim_0__Lean_initFn_docString__1_00___x40_Lean_Meta_Constructions_CtorElim_299025572____hygCtx___hyg_2_();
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
