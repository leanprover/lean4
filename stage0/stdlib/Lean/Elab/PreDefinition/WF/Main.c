// Lean compiler output
// Module: Lean.Elab.PreDefinition.WF.Main
// Imports: public import Lean.Elab.PreDefinition.WF.PackMutual public import Lean.Elab.PreDefinition.WF.FloatRecApp public import Lean.Elab.PreDefinition.WF.Rel public import Lean.Elab.PreDefinition.WF.Fix public import Lean.Elab.PreDefinition.WF.Unfold public import Lean.Elab.PreDefinition.WF.Preprocess public import Lean.Elab.PreDefinition.WF.GuessLex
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
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_Lean_Elab_WF_varyingVarNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Elab_WF_floatRecApp(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_guessLex(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Mutual_cleanPreDef(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Elab_addAsAxiom___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_getFixedParamPerms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Meta_unfoldIfArgIsAppOf(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_packMutual(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_mkFix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_eraseRecAppSyntaxExpr(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_unfoldDeclsFrom(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_copyExtraModUses(lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_isNatLtWF(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
uint8_t l_Lean_Elab_DefKind_isTheorem(uint8_t);
lean_object* l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_mkBinaryUnfoldEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Mutual_addPreDefAttributes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_unlockAsync(lean_object*);
lean_object* l_Lean_Elab_WF_preDefsFromUnaryNonRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Mutual_addPreDefsFromUnary(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_addAndCompilePartialRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_registerEqnsInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_markAsRecursive___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_mkUnfoldEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
lean_object* l_Lean_Elab_WF_elabWFRel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__2_value;
static lean_once_cell_t l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__3;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__1_value;
static lean_once_cell_t l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2;
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "well-founded recursion cannot be used, `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "` does not take any (non-fixed) arguments"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_wfRecursion___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Elab_wfRecursion___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_wfRecursion___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_wfRecursion___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_wfRecursion___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Elab_wfRecursion___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_wfRecursion___lam__2___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5;
static lean_once_cell_t l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6;
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "marking functions defined by well-founded recursion as `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "` is not effective"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reducible"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__2_value),LEAN_SCALAR_PTR_LITERAL(29, 67, 225, 118, 155, 2, 197, 97)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "semireducible"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__4_value),LEAN_SCALAR_PTR_LITERAL(106, 254, 211, 230, 8, 182, 79, 36)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__5_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_wfRecursion___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "wfRel: "};
static const lean_object* l_Lean_Elab_wfRecursion___lam__3___closed__0 = (const lean_object*)&l_Lean_Elab_wfRecursion___lam__3___closed__0_value;
static lean_once_cell_t l_Lean_Elab_wfRecursion___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_wfRecursion___lam__3___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_wfRecursion___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "wfRecursion: expected unary function type: "};
static const lean_object* l_Lean_Elab_wfRecursion___lam__4___closed__0 = (const lean_object*)&l_Lean_Elab_wfRecursion___lam__4___closed__0_value;
static lean_once_cell_t l_Lean_Elab_wfRecursion___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_wfRecursion___lam__4___closed__1;
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__4(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_wfRecursion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_Lean_Elab_wfRecursion___closed__0 = (const lean_object*)&l_Lean_Elab_wfRecursion___closed__0_value;
static const lean_string_object l_Lean_Elab_wfRecursion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "wf"};
static const lean_object* l_Lean_Elab_wfRecursion___closed__1 = (const lean_object*)&l_Lean_Elab_wfRecursion___closed__1_value;
static const lean_ctor_object l_Lean_Elab_wfRecursion___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
static const lean_ctor_object l_Lean_Elab_wfRecursion___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_wfRecursion___closed__2_value_aux_0),((lean_object*)&l_Lean_Elab_wfRecursion___closed__0_value),LEAN_SCALAR_PTR_LITERAL(127, 238, 145, 63, 173, 125, 183, 95)}};
static const lean_ctor_object l_Lean_Elab_wfRecursion___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_wfRecursion___closed__2_value_aux_1),((lean_object*)&l_Lean_Elab_wfRecursion___closed__1_value),LEAN_SCALAR_PTR_LITERAL(235, 76, 232, 241, 91, 21, 77, 227)}};
static const lean_object* l_Lean_Elab_wfRecursion___closed__2 = (const lean_object*)&l_Lean_Elab_wfRecursion___closed__2_value;
static const lean_string_object l_Lean_Elab_wfRecursion___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = ">> "};
static const lean_object* l_Lean_Elab_wfRecursion___closed__3 = (const lean_object*)&l_Lean_Elab_wfRecursion___closed__3_value;
static lean_once_cell_t l_Lean_Elab_wfRecursion___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_wfRecursion___closed__4;
static const lean_string_object l_Lean_Elab_wfRecursion___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " :=\n"};
static const lean_object* l_Lean_Elab_wfRecursion___closed__5 = (const lean_object*)&l_Lean_Elab_wfRecursion___closed__5_value;
static lean_once_cell_t l_Lean_Elab_wfRecursion___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_wfRecursion___closed__6;
static const lean_string_object l_Lean_Elab_wfRecursion___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "unaryPreDefProcessed:"};
static const lean_object* l_Lean_Elab_wfRecursion___closed__7 = (const lean_object*)&l_Lean_Elab_wfRecursion___closed__7_value;
static lean_once_cell_t l_Lean_Elab_wfRecursion___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_wfRecursion___closed__8;
static const lean_string_object l_Lean_Elab_wfRecursion___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "unaryPreDef:"};
static const lean_object* l_Lean_Elab_wfRecursion___closed__9 = (const lean_object*)&l_Lean_Elab_wfRecursion___closed__9_value;
static lean_once_cell_t l_Lean_Elab_wfRecursion___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_wfRecursion___closed__10;
static const lean_ctor_object l_Lean_Elab_wfRecursion___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Elab_wfRecursion___boxed__const__1 = (const lean_object*)&l_Lean_Elab_wfRecursion___boxed__const__1_value;
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12(lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "PreDefinition"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 172, 242, 185, 134, 214, 81, 182)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "WF"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__6_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(231, 60, 146, 67, 170, 35, 9, 50)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Main"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__8_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(142, 191, 24, 173, 99, 110, 250, 159)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__10_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(183, 176, 152, 199, 88, 244, 126, 231)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__11_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(74, 192, 220, 42, 201, 36, 231, 139)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(136, 8, 70, 241, 95, 177, 39, 230)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__14_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(165, 164, 65, 123, 204, 166, 116, 237)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__17_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__15_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__16_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(24, 212, 71, 249, 113, 26, 236, 1)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__17_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__17_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__18_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__17_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(145, 192, 221, 228, 155, 175, 93, 246)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__18_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__18_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__19_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__18_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 119, 48, 4, 113, 111, 251, 171)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__19_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__19_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__20_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__19_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__5_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(12, 104, 40, 162, 247, 89, 56, 248)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__20_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__20_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__21_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__20_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__7_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(128, 159, 143, 175, 93, 190, 135, 30)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__21_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__21_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__22_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__21_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__9_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(5, 178, 65, 214, 219, 44, 29, 26)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__22_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__22_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__22_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1197449596) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(114, 70, 68, 25, 255, 132, 81, 38)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__24_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__24_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__24_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__23_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__24_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(253, 173, 23, 241, 152, 14, 79, 23)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__26_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__26_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__26_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__25_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__26_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(93, 207, 166, 163, 30, 74, 122, 49)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__27_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(48, 76, 225, 120, 116, 96, 87, 123)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2____boxed(lean_object*);
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__1(void){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0);
v___x_3_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg(){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__1);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___boxed(lean_object* v___dummy_6_){
_start:
{
lean_object* v_res_7_; 
v_res_7_ = l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg();
return v_res_7_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0(void){
_start:
{
lean_object* v___x_8_; 
v___x_8_ = l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg();
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13(lean_object* v_00_u03b2_9_){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0(lean_object* v_k_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v_b_14_, lean_object* v_c_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_){
_start:
{
lean_object* v___x_21_; 
lean_inc(v___y_19_);
lean_inc_ref(v___y_18_);
lean_inc(v___y_17_);
lean_inc_ref(v___y_16_);
lean_inc(v___y_13_);
lean_inc_ref(v___y_12_);
v___x_21_ = lean_apply_9(v_k_11_, v_b_14_, v_c_15_, v___y_12_, v___y_13_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, lean_box(0));
return v___x_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0___boxed(lean_object* v_k_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v_b_25_, lean_object* v_c_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v_res_32_; 
v_res_32_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0(v_k_22_, v___y_23_, v___y_24_, v_b_25_, v_c_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
lean_dec(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v___y_24_);
lean_dec_ref(v___y_23_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg(lean_object* v_type_33_, lean_object* v_maxFVars_x3f_34_, lean_object* v_k_35_, uint8_t v_cleanupAnnotations_36_, uint8_t v_whnfType_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
lean_object* v___f_45_; lean_object* v___x_46_; 
lean_inc(v___y_39_);
lean_inc_ref(v___y_38_);
v___f_45_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_45_, 0, v_k_35_);
lean_closure_set(v___f_45_, 1, v___y_38_);
lean_closure_set(v___f_45_, 2, v___y_39_);
v___x_46_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_33_, v_maxFVars_x3f_34_, v___f_45_, v_cleanupAnnotations_36_, v_whnfType_37_, v___y_40_, v___y_41_, v___y_42_, v___y_43_);
if (lean_ptr_tag(v___x_46_) == 0)
{
return v___x_46_;
}
else
{
lean_object* v_a_47_; lean_object* v___x_49_; uint8_t v_isShared_50_; uint8_t v_isSharedCheck_54_; 
v_a_47_ = lean_ctor_get(v___x_46_, 0);
v_isSharedCheck_54_ = !lean_is_exclusive(v___x_46_);
if (v_isSharedCheck_54_ == 0)
{
v___x_49_ = v___x_46_;
v_isShared_50_ = v_isSharedCheck_54_;
goto v_resetjp_48_;
}
else
{
lean_inc(v_a_47_);
lean_dec(v___x_46_);
v___x_49_ = lean_box(0);
v_isShared_50_ = v_isSharedCheck_54_;
goto v_resetjp_48_;
}
v_resetjp_48_:
{
lean_object* v___x_52_; 
if (v_isShared_50_ == 0)
{
v___x_52_ = v___x_49_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v_a_47_);
v___x_52_ = v_reuseFailAlloc_53_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
return v___x_52_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___boxed(lean_object* v_type_55_, lean_object* v_maxFVars_x3f_56_, lean_object* v_k_57_, lean_object* v_cleanupAnnotations_58_, lean_object* v_whnfType_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_67_; uint8_t v_whnfType_boxed_68_; lean_object* v_res_69_; 
v_cleanupAnnotations_boxed_67_ = lean_unbox(v_cleanupAnnotations_58_);
v_whnfType_boxed_68_ = lean_unbox(v_whnfType_59_);
v_res_69_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg(v_type_55_, v_maxFVars_x3f_56_, v_k_57_, v_cleanupAnnotations_boxed_67_, v_whnfType_boxed_68_, v___y_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_, v___y_65_);
lean_dec(v___y_65_);
lean_dec_ref(v___y_64_);
lean_dec(v___y_63_);
lean_dec_ref(v___y_62_);
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18(lean_object* v_00_u03b1_70_, lean_object* v_type_71_, lean_object* v_maxFVars_x3f_72_, lean_object* v_k_73_, uint8_t v_cleanupAnnotations_74_, uint8_t v_whnfType_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_){
_start:
{
lean_object* v___x_83_; 
v___x_83_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg(v_type_71_, v_maxFVars_x3f_72_, v_k_73_, v_cleanupAnnotations_74_, v_whnfType_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_);
return v___x_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___boxed(lean_object* v_00_u03b1_84_, lean_object* v_type_85_, lean_object* v_maxFVars_x3f_86_, lean_object* v_k_87_, lean_object* v_cleanupAnnotations_88_, lean_object* v_whnfType_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_97_; uint8_t v_whnfType_boxed_98_; lean_object* v_res_99_; 
v_cleanupAnnotations_boxed_97_ = lean_unbox(v_cleanupAnnotations_88_);
v_whnfType_boxed_98_ = lean_unbox(v_whnfType_89_);
v_res_99_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18(v_00_u03b1_84_, v_type_85_, v_maxFVars_x3f_86_, v_k_87_, v_cleanupAnnotations_boxed_97_, v_whnfType_boxed_98_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
lean_dec_ref(v___y_92_);
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(lean_object* v_as_100_, size_t v_sz_101_, size_t v_i_102_, lean_object* v_b_103_, lean_object* v___y_104_, lean_object* v___y_105_){
_start:
{
uint8_t v___x_107_; 
v___x_107_ = lean_usize_dec_lt(v_i_102_, v_sz_101_);
if (v___x_107_ == 0)
{
lean_object* v___x_108_; 
v___x_108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_108_, 0, v_b_103_);
return v___x_108_;
}
else
{
lean_object* v___x_109_; lean_object* v_a_110_; lean_object* v___x_111_; 
v___x_109_ = lean_box(0);
v_a_110_ = lean_array_uget_borrowed(v_as_100_, v_i_102_);
lean_inc(v_a_110_);
v___x_111_ = l_Lean_Elab_addAsAxiom___redArg(v_a_110_, v___y_104_, v___y_105_);
if (lean_ptr_tag(v___x_111_) == 0)
{
size_t v___x_112_; size_t v___x_113_; 
lean_dec_ref_known(v___x_111_, 1);
v___x_112_ = ((size_t)1ULL);
v___x_113_ = lean_usize_add(v_i_102_, v___x_112_);
v_i_102_ = v___x_113_;
v_b_103_ = v___x_109_;
goto _start;
}
else
{
return v___x_111_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg___boxed(lean_object* v_as_115_, lean_object* v_sz_116_, lean_object* v_i_117_, lean_object* v_b_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
size_t v_sz_boxed_122_; size_t v_i_boxed_123_; lean_object* v_res_124_; 
v_sz_boxed_122_ = lean_unbox_usize(v_sz_116_);
lean_dec(v_sz_116_);
v_i_boxed_123_ = lean_unbox_usize(v_i_117_);
lean_dec(v_i_117_);
v_res_124_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(v_as_115_, v_sz_boxed_122_, v_i_boxed_123_, v_b_118_, v___y_119_, v___y_120_);
lean_dec(v___y_120_);
lean_dec_ref(v___y_119_);
lean_dec_ref(v_as_115_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(size_t v_sz_125_, size_t v_i_126_, lean_object* v_bs_127_){
_start:
{
uint8_t v___x_128_; 
v___x_128_ = lean_usize_dec_lt(v_i_126_, v_sz_125_);
if (v___x_128_ == 0)
{
return v_bs_127_;
}
else
{
lean_object* v_v_129_; lean_object* v_declName_130_; lean_object* v_numSectionVars_131_; lean_object* v___x_132_; lean_object* v_bs_x27_133_; lean_object* v___x_134_; size_t v___x_135_; size_t v___x_136_; lean_object* v___x_137_; 
v_v_129_ = lean_array_uget_borrowed(v_bs_127_, v_i_126_);
v_declName_130_ = lean_ctor_get(v_v_129_, 3);
lean_inc(v_declName_130_);
v_numSectionVars_131_ = lean_ctor_get(v_v_129_, 5);
lean_inc(v_numSectionVars_131_);
v___x_132_ = lean_unsigned_to_nat(0u);
v_bs_x27_133_ = lean_array_uset(v_bs_127_, v_i_126_, v___x_132_);
v___x_134_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_134_, 0, v_declName_130_);
lean_ctor_set(v___x_134_, 1, v_numSectionVars_131_);
v___x_135_ = ((size_t)1ULL);
v___x_136_ = lean_usize_add(v_i_126_, v___x_135_);
v___x_137_ = lean_array_uset(v_bs_x27_133_, v_i_126_, v___x_134_);
v_i_126_ = v___x_136_;
v_bs_127_ = v___x_137_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6___boxed(lean_object* v_sz_139_, lean_object* v_i_140_, lean_object* v_bs_141_){
_start:
{
size_t v_sz_boxed_142_; size_t v_i_boxed_143_; lean_object* v_res_144_; 
v_sz_boxed_142_ = lean_unbox_usize(v_sz_139_);
lean_dec(v_sz_139_);
v_i_boxed_143_ = lean_unbox_usize(v_i_140_);
lean_dec(v_i_140_);
v_res_144_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(v_sz_boxed_142_, v_i_boxed_143_, v_bs_141_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(lean_object* v_a_145_, size_t v_sz_146_, size_t v_i_147_, lean_object* v_bs_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_){
_start:
{
uint8_t v___x_154_; 
v___x_154_ = lean_usize_dec_lt(v_i_147_, v_sz_146_);
if (v___x_154_ == 0)
{
lean_object* v___x_155_; 
lean_dec_ref(v_a_145_);
v___x_155_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_155_, 0, v_bs_148_);
return v___x_155_;
}
else
{
lean_object* v_v_156_; lean_object* v___x_157_; lean_object* v_bs_x27_158_; lean_object* v___x_159_; lean_object* v___x_160_; 
v_v_156_ = lean_array_uget(v_bs_148_, v_i_147_);
v___x_157_ = lean_unsigned_to_nat(0u);
v_bs_x27_158_ = lean_array_uset(v_bs_148_, v_i_147_, v___x_157_);
v___x_159_ = lean_usize_to_nat(v_i_147_);
lean_inc_ref(v_a_145_);
v___x_160_ = l_Lean_Elab_WF_varyingVarNames(v_a_145_, v___x_159_, v_v_156_, v___y_149_, v___y_150_, v___y_151_, v___y_152_);
if (lean_ptr_tag(v___x_160_) == 0)
{
lean_object* v_a_161_; size_t v___x_162_; size_t v___x_163_; lean_object* v___x_164_; 
v_a_161_ = lean_ctor_get(v___x_160_, 0);
lean_inc(v_a_161_);
lean_dec_ref_known(v___x_160_, 1);
v___x_162_ = ((size_t)1ULL);
v___x_163_ = lean_usize_add(v_i_147_, v___x_162_);
v___x_164_ = lean_array_uset(v_bs_x27_158_, v_i_147_, v_a_161_);
v_i_147_ = v___x_163_;
v_bs_148_ = v___x_164_;
goto _start;
}
else
{
lean_object* v_a_166_; lean_object* v___x_168_; uint8_t v_isShared_169_; uint8_t v_isSharedCheck_173_; 
lean_dec_ref(v_bs_x27_158_);
lean_dec_ref(v_a_145_);
v_a_166_ = lean_ctor_get(v___x_160_, 0);
v_isSharedCheck_173_ = !lean_is_exclusive(v___x_160_);
if (v_isSharedCheck_173_ == 0)
{
v___x_168_ = v___x_160_;
v_isShared_169_ = v_isSharedCheck_173_;
goto v_resetjp_167_;
}
else
{
lean_inc(v_a_166_);
lean_dec(v___x_160_);
v___x_168_ = lean_box(0);
v_isShared_169_ = v_isSharedCheck_173_;
goto v_resetjp_167_;
}
v_resetjp_167_:
{
lean_object* v___x_171_; 
if (v_isShared_169_ == 0)
{
v___x_171_ = v___x_168_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_172_; 
v_reuseFailAlloc_172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_172_, 0, v_a_166_);
v___x_171_ = v_reuseFailAlloc_172_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
return v___x_171_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg___boxed(lean_object* v_a_174_, lean_object* v_sz_175_, lean_object* v_i_176_, lean_object* v_bs_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_){
_start:
{
size_t v_sz_boxed_183_; size_t v_i_boxed_184_; lean_object* v_res_185_; 
v_sz_boxed_183_ = lean_unbox_usize(v_sz_175_);
lean_dec(v_sz_175_);
v_i_boxed_184_ = lean_unbox_usize(v_i_176_);
lean_dec(v_i_176_);
v_res_185_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(v_a_174_, v_sz_boxed_183_, v_i_boxed_184_, v_bs_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_);
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
lean_dec(v___y_179_);
lean_dec_ref(v___y_178_);
return v_res_185_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0(void){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = lean_box(1);
v___x_187_ = l_Lean_MessageData_ofFormat(v___x_186_);
return v___x_187_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__3(void){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; 
v___x_191_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__2));
v___x_192_ = l_Lean_MessageData_ofFormat(v___x_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5(lean_object* v_x_193_, lean_object* v_x_194_){
_start:
{
if (!lean_is_scalar(v_x_194_))
{
lean_object* v_head_195_; lean_object* v_tail_196_; lean_object* v___x_198_; uint8_t v_isShared_199_; uint8_t v_isSharedCheck_218_; 
v_head_195_ = lean_ctor_get(v_x_194_, 0);
v_tail_196_ = lean_ctor_get(v_x_194_, 1);
v_isSharedCheck_218_ = !lean_is_exclusive(v_x_194_);
if (v_isSharedCheck_218_ == 0)
{
v___x_198_ = v_x_194_;
v_isShared_199_ = v_isSharedCheck_218_;
goto v_resetjp_197_;
}
else
{
lean_inc(v_tail_196_);
lean_inc(v_head_195_);
lean_dec(v_x_194_);
v___x_198_ = lean_box(0);
v_isShared_199_ = v_isSharedCheck_218_;
goto v_resetjp_197_;
}
v_resetjp_197_:
{
lean_object* v_before_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_216_; 
v_before_200_ = lean_ctor_get(v_head_195_, 0);
v_isSharedCheck_216_ = !lean_is_exclusive(v_head_195_);
if (v_isSharedCheck_216_ == 0)
{
lean_object* v_unused_217_; 
v_unused_217_ = lean_ctor_get(v_head_195_, 1);
lean_dec(v_unused_217_);
v___x_202_ = v_head_195_;
v_isShared_203_ = v_isSharedCheck_216_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_before_200_);
lean_dec(v_head_195_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_216_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_204_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0);
if (v_isShared_203_ == 0)
{
lean_ctor_set_tag(v___x_202_, 7);
lean_ctor_set(v___x_202_, 1, v___x_204_);
lean_ctor_set(v___x_202_, 0, v_x_193_);
v___x_206_ = v___x_202_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v_x_193_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v___x_204_);
v___x_206_ = v_reuseFailAlloc_215_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
lean_object* v___x_207_; lean_object* v___x_209_; 
v___x_207_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__3, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__3_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__3);
if (v_isShared_199_ == 0)
{
lean_ctor_set_tag(v___x_198_, 7);
lean_ctor_set(v___x_198_, 1, v___x_207_);
lean_ctor_set(v___x_198_, 0, v___x_206_);
v___x_209_ = v___x_198_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v___x_206_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v___x_207_);
v___x_209_ = v_reuseFailAlloc_214_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_210_ = l_Lean_MessageData_ofSyntax(v_before_200_);
v___x_211_ = l_Lean_indentD(v___x_210_);
v___x_212_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_212_, 0, v___x_209_);
lean_ctor_set(v___x_212_, 1, v___x_211_);
v_x_193_ = v___x_212_;
v_x_194_ = v_tail_196_;
goto _start;
}
}
}
}
}
else
{
return v_x_193_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(lean_object* v_opts_219_, lean_object* v_opt_220_){
_start:
{
lean_object* v_name_221_; lean_object* v_defValue_222_; lean_object* v_map_223_; lean_object* v___x_224_; 
v_name_221_ = lean_ctor_get(v_opt_220_, 0);
v_defValue_222_ = lean_ctor_get(v_opt_220_, 1);
v_map_223_ = lean_ctor_get(v_opts_219_, 0);
v___x_224_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_223_, v_name_221_);
if (!lean_is_scalar(v___x_224_))
{
lean_object* v_val_226_; 
v_val_226_ = lean_ctor_get(v___x_224_, 0);
lean_inc(v_val_226_);
lean_dec_ref_known(v___x_224_, 1);
if (lean_obj_tag(v_val_226_) == 1)
{
uint8_t v_v_227_; 
v_v_227_ = lean_ctor_get_uint8(v_val_226_, 0);
lean_dec_ref_known(v_val_226_, 0);
return v_v_227_;
}
else
{
uint8_t v___x_228_; 
lean_dec(v_val_226_);
v___x_228_ = lean_unbox(v_defValue_222_);
return v___x_228_;
}
}
else
{
uint8_t v___x_225_; 
v___x_225_ = lean_unbox(v_defValue_222_);
return v___x_225_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___boxed(lean_object* v_opts_229_, lean_object* v_opt_230_){
_start:
{
uint8_t v_res_231_; lean_object* v_r_232_; 
v_res_231_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(v_opts_229_, v_opt_230_);
lean_dec_ref(v_opt_230_);
lean_dec_ref(v_opts_229_);
v_r_232_ = lean_box(v_res_231_);
return v_r_232_;
}
}
static lean_object* _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_236_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__1));
v___x_237_ = l_Lean_MessageData_ofFormat(v___x_236_);
return v___x_237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(lean_object* v_msgData_238_, lean_object* v_macroStack_239_, lean_object* v___y_240_){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; uint8_t v___x_244_; 
v___x_242_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_240_);
v___x_243_ = l_Lean_Elab_pp_macroStack;
v___x_244_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(v___x_242_, v___x_243_);
lean_dec_ref(v___x_242_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; 
lean_dec(v_macroStack_239_);
v___x_245_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_245_, 0, v_msgData_238_);
return v___x_245_;
}
else
{
if (!lean_is_scalar(v_macroStack_239_))
{
lean_object* v_head_247_; lean_object* v_after_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_263_; 
v_head_247_ = lean_ctor_get(v_macroStack_239_, 0);
lean_inc(v_head_247_);
v_after_248_ = lean_ctor_get(v_head_247_, 1);
v_isSharedCheck_263_ = !lean_is_exclusive(v_head_247_);
if (v_isSharedCheck_263_ == 0)
{
lean_object* v_unused_264_; 
v_unused_264_ = lean_ctor_get(v_head_247_, 0);
lean_dec(v_unused_264_);
v___x_250_ = v_head_247_;
v_isShared_251_ = v_isSharedCheck_263_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_after_248_);
lean_dec(v_head_247_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_263_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_252_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0);
if (v_isShared_251_ == 0)
{
lean_ctor_set_tag(v___x_250_, 7);
lean_ctor_set(v___x_250_, 1, v___x_252_);
lean_ctor_set(v___x_250_, 0, v_msgData_238_);
v___x_254_ = v___x_250_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v_msgData_238_);
lean_ctor_set(v_reuseFailAlloc_262_, 1, v___x_252_);
v___x_254_ = v_reuseFailAlloc_262_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v_msgData_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
v___x_255_ = lean_obj_once(&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2, &l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2_once, _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2);
v___x_256_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_256_, 0, v___x_254_);
lean_ctor_set(v___x_256_, 1, v___x_255_);
v___x_257_ = l_Lean_MessageData_ofSyntax(v_after_248_);
v___x_258_ = l_Lean_indentD(v___x_257_);
v_msgData_259_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_msgData_259_, 0, v___x_256_);
lean_ctor_set(v_msgData_259_, 1, v___x_258_);
v___x_260_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5(v_msgData_259_, v_macroStack_239_);
v___x_261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_261_, 0, v___x_260_);
return v___x_261_;
}
}
}
else
{
lean_object* v___x_246_; 
v___x_246_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_246_, 0, v_msgData_238_);
return v___x_246_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___boxed(lean_object* v_msgData_265_, lean_object* v_macroStack_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(v_msgData_265_, v_macroStack_266_, v___y_267_);
lean_dec_ref(v___y_267_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(lean_object* v_msgData_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_){
_start:
{
lean_object* v___x_276_; lean_object* v_env_277_; uint8_t v___x_278_; lean_object* v_env_279_; lean_object* v___x_280_; lean_object* v_toCold_281_; lean_object* v_mctx_282_; lean_object* v_lctx_283_; lean_object* v_options_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; 
v___x_276_ = lean_st_ref_get(v___y_274_);
v_env_277_ = lean_ctor_get(v___x_276_, 0);
lean_inc_ref(v_env_277_);
lean_dec(v___x_276_);
v___x_278_ = 0;
v_env_279_ = l_Lean_Environment_setRecordingDeps(v_env_277_, v___x_278_);
v___x_280_ = lean_st_ref_get(v___y_272_);
v_toCold_281_ = lean_ctor_get(v___y_273_, 0);
v_mctx_282_ = lean_ctor_get(v___x_280_, 0);
lean_inc_ref(v_mctx_282_);
lean_dec(v___x_280_);
v_lctx_283_ = lean_ctor_get(v___y_271_, 2);
v_options_284_ = lean_ctor_get(v_toCold_281_, 2);
lean_inc_ref(v_options_284_);
lean_inc_ref(v_lctx_283_);
v___x_285_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_285_, 0, v_env_279_);
lean_ctor_set(v___x_285_, 1, v_mctx_282_);
lean_ctor_set(v___x_285_, 2, v_lctx_283_);
lean_ctor_set(v___x_285_, 3, v_options_284_);
v___x_286_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_286_, 0, v___x_285_);
lean_ctor_set(v___x_286_, 1, v_msgData_270_);
v___x_287_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_287_, 0, v___x_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0___boxed(lean_object* v_msgData_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_){
_start:
{
lean_object* v_res_294_; 
v_res_294_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v_msgData_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_);
lean_dec(v___y_292_);
lean_dec_ref(v___y_291_);
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(lean_object* v_msg_295_, lean_object* v___y_296_, lean_object* v___y_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_){
_start:
{
lean_object* v_ref_303_; lean_object* v_macroStack_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v_a_307_; lean_object* v___x_308_; lean_object* v_a_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_317_; 
v_ref_303_ = lean_ctor_get(v___y_300_, 2);
v_macroStack_304_ = lean_ctor_get(v___y_296_, 1);
v___x_305_ = l_Lean_Elab_getBetterRef(v_ref_303_, v_macroStack_304_);
v___x_306_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v_msg_295_, v___y_298_, v___y_299_, v___y_300_, v___y_301_);
v_a_307_ = lean_ctor_get(v___x_306_, 0);
lean_inc(v_a_307_);
lean_dec_ref(v___x_306_);
lean_inc(v_macroStack_304_);
v___x_308_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(v_a_307_, v_macroStack_304_, v___y_300_);
v_a_309_ = lean_ctor_get(v___x_308_, 0);
v_isSharedCheck_317_ = !lean_is_exclusive(v___x_308_);
if (v_isSharedCheck_317_ == 0)
{
v___x_311_ = v___x_308_;
v_isShared_312_ = v_isSharedCheck_317_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_a_309_);
lean_dec(v___x_308_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_317_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
lean_object* v___x_313_; lean_object* v___x_315_; 
v___x_313_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_313_, 0, v___x_305_);
lean_ctor_set(v___x_313_, 1, v_a_309_);
if (v_isShared_312_ == 0)
{
lean_ctor_set_tag(v___x_311_, 1);
lean_ctor_set(v___x_311_, 0, v___x_313_);
v___x_315_ = v___x_311_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_313_);
v___x_315_ = v_reuseFailAlloc_316_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
return v___x_315_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg___boxed(lean_object* v_msg_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_){
_start:
{
lean_object* v_res_326_; 
v_res_326_ = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v_msg_318_, v___y_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_, v___y_324_);
lean_dec(v___y_324_);
lean_dec_ref(v___y_323_);
lean_dec(v___y_322_);
lean_dec_ref(v___y_321_);
lean_dec(v___y_320_);
lean_dec_ref(v___y_319_);
return v_res_326_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1(void){
_start:
{
lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_328_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__0));
v___x_329_ = l_Lean_stringToMessageData(v___x_328_);
return v___x_329_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3(void){
_start:
{
lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_331_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__2));
v___x_332_ = l_Lean_stringToMessageData(v___x_331_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(lean_object* v_as_333_, size_t v_sz_334_, size_t v_i_335_, lean_object* v_b_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v_a_345_; uint8_t v___x_349_; 
v___x_349_ = lean_usize_dec_lt(v_i_335_, v_sz_334_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; 
v___x_350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_350_, 0, v_b_336_);
return v___x_350_;
}
else
{
lean_object* v_array_351_; lean_object* v_start_352_; lean_object* v_stop_353_; uint8_t v___x_354_; 
v_array_351_ = lean_ctor_get(v_b_336_, 0);
v_start_352_ = lean_ctor_get(v_b_336_, 1);
v_stop_353_ = lean_ctor_get(v_b_336_, 2);
v___x_354_ = lean_nat_dec_lt(v_start_352_, v_stop_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; 
v___x_355_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_355_, 0, v_b_336_);
return v___x_355_;
}
else
{
lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_384_; 
lean_inc(v_stop_353_);
lean_inc(v_start_352_);
lean_inc_ref(v_array_351_);
v_isSharedCheck_384_ = !lean_is_exclusive(v_b_336_);
if (v_isSharedCheck_384_ == 0)
{
lean_object* v_unused_385_; lean_object* v_unused_386_; lean_object* v_unused_387_; 
v_unused_385_ = lean_ctor_get(v_b_336_, 2);
lean_dec(v_unused_385_);
v_unused_386_ = lean_ctor_get(v_b_336_, 1);
lean_dec(v_unused_386_);
v_unused_387_ = lean_ctor_get(v_b_336_, 0);
lean_dec(v_unused_387_);
v___x_357_ = v_b_336_;
v_isShared_358_ = v_isSharedCheck_384_;
goto v_resetjp_356_;
}
else
{
lean_dec(v_b_336_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_384_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v_a_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_364_; 
v_a_359_ = lean_array_uget_borrowed(v_as_333_, v_i_335_);
v___x_360_ = lean_array_fget(v_array_351_, v_start_352_);
v___x_361_ = lean_unsigned_to_nat(1u);
v___x_362_ = lean_nat_add(v_start_352_, v___x_361_);
lean_dec(v_start_352_);
if (v_isShared_358_ == 0)
{
lean_ctor_set(v___x_357_, 1, v___x_362_);
v___x_364_ = v___x_357_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_array_351_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v___x_362_);
lean_ctor_set(v_reuseFailAlloc_383_, 2, v_stop_353_);
v___x_364_ = v_reuseFailAlloc_383_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
lean_object* v___x_365_; lean_object* v___x_366_; uint8_t v___x_367_; 
v___x_365_ = lean_array_get_size(v_a_359_);
v___x_366_ = lean_unsigned_to_nat(0u);
v___x_367_ = lean_nat_dec_eq(v___x_365_, v___x_366_);
if (v___x_367_ == 0)
{
lean_dec(v___x_360_);
v_a_345_ = v___x_364_;
goto v___jp_344_;
}
else
{
lean_object* v_declName_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v_declName_368_ = lean_ctor_get(v___x_360_, 3);
lean_inc(v_declName_368_);
lean_dec(v___x_360_);
v___x_369_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1);
v___x_370_ = l_Lean_MessageData_ofName(v_declName_368_);
v___x_371_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_371_, 0, v___x_369_);
lean_ctor_set(v___x_371_, 1, v___x_370_);
v___x_372_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3);
v___x_373_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_373_, 0, v___x_371_);
lean_ctor_set(v___x_373_, 1, v___x_372_);
v___x_374_ = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v___x_373_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
if (lean_ptr_tag(v___x_374_) == 0)
{
lean_dec_ref_known(v___x_374_, 1);
v_a_345_ = v___x_364_;
goto v___jp_344_;
}
else
{
lean_object* v_a_375_; lean_object* v___x_377_; uint8_t v_isShared_378_; uint8_t v_isSharedCheck_382_; 
lean_dec_ref(v___x_364_);
v_a_375_ = lean_ctor_get(v___x_374_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_374_);
if (v_isSharedCheck_382_ == 0)
{
v___x_377_ = v___x_374_;
v_isShared_378_ = v_isSharedCheck_382_;
goto v_resetjp_376_;
}
else
{
lean_inc(v_a_375_);
lean_dec(v___x_374_);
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
}
}
v___jp_344_:
{
size_t v___x_346_; size_t v___x_347_; 
v___x_346_ = ((size_t)1ULL);
v___x_347_ = lean_usize_add(v_i_335_, v___x_346_);
v_i_335_ = v___x_347_;
v_b_336_ = v_a_345_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___boxed(lean_object* v_as_388_, lean_object* v_sz_389_, lean_object* v_i_390_, lean_object* v_b_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_){
_start:
{
size_t v_sz_boxed_399_; size_t v_i_boxed_400_; lean_object* v_res_401_; 
v_sz_boxed_399_ = lean_unbox_usize(v_sz_389_);
lean_dec(v_sz_389_);
v_i_boxed_400_ = lean_unbox_usize(v_i_390_);
lean_dec(v_i_390_);
v_res_401_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(v_as_388_, v_sz_boxed_399_, v_i_boxed_400_, v_b_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_);
lean_dec(v___y_397_);
lean_dec_ref(v___y_396_);
lean_dec(v___y_395_);
lean_dec_ref(v___y_394_);
lean_dec(v___y_393_);
lean_dec_ref(v___y_392_);
lean_dec_ref(v_as_388_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(lean_object* v___x_402_, size_t v_sz_403_, size_t v_i_404_, lean_object* v_bs_405_, lean_object* v___y_406_, lean_object* v___y_407_){
_start:
{
uint8_t v___x_409_; 
v___x_409_ = lean_usize_dec_lt(v_i_404_, v_sz_403_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; 
lean_dec_ref(v___x_402_);
v___x_410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_410_, 0, v_bs_405_);
return v___x_410_;
}
else
{
lean_object* v_v_411_; lean_object* v_ref_412_; uint8_t v_kind_413_; lean_object* v_levelParams_414_; lean_object* v_modifiers_415_; lean_object* v_declName_416_; lean_object* v_binders_417_; lean_object* v_numSectionVars_418_; lean_object* v_type_419_; lean_object* v_value_420_; lean_object* v_termination_421_; lean_object* v___x_423_; uint8_t v_isShared_424_; uint8_t v_isSharedCheck_444_; 
v_v_411_ = lean_array_uget(v_bs_405_, v_i_404_);
v_ref_412_ = lean_ctor_get(v_v_411_, 0);
v_kind_413_ = lean_ctor_get_uint8(v_v_411_, sizeof(void*)*9);
v_levelParams_414_ = lean_ctor_get(v_v_411_, 1);
v_modifiers_415_ = lean_ctor_get(v_v_411_, 2);
v_declName_416_ = lean_ctor_get(v_v_411_, 3);
v_binders_417_ = lean_ctor_get(v_v_411_, 4);
v_numSectionVars_418_ = lean_ctor_get(v_v_411_, 5);
v_type_419_ = lean_ctor_get(v_v_411_, 6);
v_value_420_ = lean_ctor_get(v_v_411_, 7);
v_termination_421_ = lean_ctor_get(v_v_411_, 8);
v_isSharedCheck_444_ = !lean_is_exclusive(v_v_411_);
if (v_isSharedCheck_444_ == 0)
{
v___x_423_ = v_v_411_;
v_isShared_424_ = v_isSharedCheck_444_;
goto v_resetjp_422_;
}
else
{
lean_inc(v_termination_421_);
lean_inc(v_value_420_);
lean_inc(v_type_419_);
lean_inc(v_numSectionVars_418_);
lean_inc(v_binders_417_);
lean_inc(v_declName_416_);
lean_inc(v_modifiers_415_);
lean_inc(v_levelParams_414_);
lean_inc(v_ref_412_);
lean_dec(v_v_411_);
v___x_423_ = lean_box(0);
v_isShared_424_ = v_isSharedCheck_444_;
goto v_resetjp_422_;
}
v_resetjp_422_:
{
lean_object* v___x_425_; lean_object* v_bs_x27_426_; lean_object* v___x_427_; 
v___x_425_ = lean_unsigned_to_nat(0u);
v_bs_x27_426_ = lean_array_uset(v_bs_405_, v_i_404_, v___x_425_);
lean_inc_ref(v___x_402_);
v___x_427_ = l_Lean_Meta_unfoldIfArgIsAppOf(v___x_402_, v_value_420_, v___y_406_, v___y_407_);
if (lean_ptr_tag(v___x_427_) == 0)
{
lean_object* v_a_428_; lean_object* v___x_430_; 
v_a_428_ = lean_ctor_get(v___x_427_, 0);
lean_inc(v_a_428_);
lean_dec_ref_known(v___x_427_, 1);
if (v_isShared_424_ == 0)
{
lean_ctor_set(v___x_423_, 7, v_a_428_);
v___x_430_ = v___x_423_;
goto v_reusejp_429_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v_ref_412_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v_levelParams_414_);
lean_ctor_set(v_reuseFailAlloc_435_, 2, v_modifiers_415_);
lean_ctor_set(v_reuseFailAlloc_435_, 3, v_declName_416_);
lean_ctor_set(v_reuseFailAlloc_435_, 4, v_binders_417_);
lean_ctor_set(v_reuseFailAlloc_435_, 5, v_numSectionVars_418_);
lean_ctor_set(v_reuseFailAlloc_435_, 6, v_type_419_);
lean_ctor_set(v_reuseFailAlloc_435_, 7, v_a_428_);
lean_ctor_set(v_reuseFailAlloc_435_, 8, v_termination_421_);
lean_ctor_set_uint8(v_reuseFailAlloc_435_, sizeof(void*)*9, v_kind_413_);
v___x_430_ = v_reuseFailAlloc_435_;
goto v_reusejp_429_;
}
v_reusejp_429_:
{
size_t v___x_431_; size_t v___x_432_; lean_object* v___x_433_; 
v___x_431_ = ((size_t)1ULL);
v___x_432_ = lean_usize_add(v_i_404_, v___x_431_);
v___x_433_ = lean_array_uset(v_bs_x27_426_, v_i_404_, v___x_430_);
v_i_404_ = v___x_432_;
v_bs_405_ = v___x_433_;
goto _start;
}
}
else
{
lean_object* v_a_436_; lean_object* v___x_438_; uint8_t v_isShared_439_; uint8_t v_isSharedCheck_443_; 
lean_dec_ref(v_bs_x27_426_);
lean_del_object(v___x_423_);
lean_dec_ref(v_termination_421_);
lean_dec_ref(v_type_419_);
lean_dec(v_numSectionVars_418_);
lean_dec(v_binders_417_);
lean_dec(v_declName_416_);
lean_dec_ref(v_modifiers_415_);
lean_dec(v_levelParams_414_);
lean_dec(v_ref_412_);
lean_dec_ref(v___x_402_);
v_a_436_ = lean_ctor_get(v___x_427_, 0);
v_isSharedCheck_443_ = !lean_is_exclusive(v___x_427_);
if (v_isSharedCheck_443_ == 0)
{
v___x_438_ = v___x_427_;
v_isShared_439_ = v_isSharedCheck_443_;
goto v_resetjp_437_;
}
else
{
lean_inc(v_a_436_);
lean_dec(v___x_427_);
v___x_438_ = lean_box(0);
v_isShared_439_ = v_isSharedCheck_443_;
goto v_resetjp_437_;
}
v_resetjp_437_:
{
lean_object* v___x_441_; 
if (v_isShared_439_ == 0)
{
v___x_441_ = v___x_438_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v_a_436_);
v___x_441_ = v_reuseFailAlloc_442_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
return v___x_441_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg___boxed(lean_object* v___x_445_, lean_object* v_sz_446_, lean_object* v_i_447_, lean_object* v_bs_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_){
_start:
{
size_t v_sz_boxed_452_; size_t v_i_boxed_453_; lean_object* v_res_454_; 
v_sz_boxed_452_ = lean_unbox_usize(v_sz_446_);
lean_dec(v_sz_446_);
v_i_boxed_453_ = lean_unbox_usize(v_i_447_);
lean_dec(v_i_447_);
v_res_454_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(v___x_445_, v_sz_boxed_452_, v_i_boxed_453_, v_bs_448_, v___y_449_, v___y_450_);
lean_dec(v___y_450_);
lean_dec_ref(v___y_449_);
return v_res_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__0(lean_object* v_a_455_, size_t v_sz_456_, size_t v___x_457_, lean_object* v___x_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
lean_object* v___x_466_; 
v___x_466_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(v_a_455_, v_sz_456_, v___x_457_, v___x_458_, v___y_463_, v___y_464_);
if (lean_ptr_tag(v___x_466_) == 0)
{
lean_object* v___x_467_; 
lean_dec_ref_known(v___x_466_, 1);
lean_inc_ref(v_a_455_);
v___x_467_ = l_Lean_Elab_getFixedParamPerms(v_a_455_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
if (lean_ptr_tag(v___x_467_) == 0)
{
lean_object* v_a_468_; lean_object* v___x_469_; 
v_a_468_ = lean_ctor_get(v___x_467_, 0);
lean_inc_n(v_a_468_, 2);
lean_dec_ref_known(v___x_467_, 1);
lean_inc_ref(v_a_455_);
v___x_469_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(v_a_468_, v_sz_456_, v___x_457_, v_a_455_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
if (lean_ptr_tag(v___x_469_) == 0)
{
lean_object* v_a_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; size_t v_sz_474_; lean_object* v___x_475_; 
v_a_470_ = lean_ctor_get(v___x_469_, 0);
lean_inc(v_a_470_);
lean_dec_ref_known(v___x_469_, 1);
v___x_471_ = lean_unsigned_to_nat(0u);
v___x_472_ = lean_array_get_size(v_a_455_);
lean_inc_ref(v_a_455_);
v___x_473_ = l_Array_toSubarray___redArg(v_a_455_, v___x_471_, v___x_472_);
v_sz_474_ = lean_array_size(v_a_470_);
v___x_475_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(v_a_470_, v_sz_474_, v___x_457_, v___x_473_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
if (lean_ptr_tag(v___x_475_) == 0)
{
lean_object* v___x_476_; lean_object* v___x_477_; 
lean_dec_ref_known(v___x_475_, 1);
lean_inc_ref(v_a_455_);
v___x_476_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(v_sz_456_, v___x_457_, v_a_455_);
v___x_477_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(v___x_476_, v_sz_456_, v___x_457_, v_a_455_, v___y_463_, v___y_464_);
if (lean_ptr_tag(v___x_477_) == 0)
{
lean_object* v_a_478_; lean_object* v___x_479_; 
v_a_478_ = lean_ctor_get(v___x_477_, 0);
lean_inc(v_a_478_);
lean_dec_ref_known(v___x_477_, 1);
lean_inc(v_a_470_);
lean_inc(v_a_468_);
v___x_479_ = l_Lean_Elab_WF_packMutual(v_a_468_, v_a_470_, v_a_478_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
if (lean_ptr_tag(v___x_479_) == 0)
{
lean_object* v_a_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_489_; 
v_a_480_ = lean_ctor_get(v___x_479_, 0);
v_isSharedCheck_489_ = !lean_is_exclusive(v___x_479_);
if (v_isSharedCheck_489_ == 0)
{
v___x_482_ = v___x_479_;
v_isShared_483_ = v_isSharedCheck_489_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_a_480_);
lean_dec(v___x_479_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_489_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_487_; 
v___x_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_484_, 0, v_a_470_);
lean_ctor_set(v___x_484_, 1, v_a_480_);
v___x_485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_485_, 0, v_a_468_);
lean_ctor_set(v___x_485_, 1, v___x_484_);
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 0, v___x_485_);
v___x_487_ = v___x_482_;
goto v_reusejp_486_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v___x_485_);
v___x_487_ = v_reuseFailAlloc_488_;
goto v_reusejp_486_;
}
v_reusejp_486_:
{
return v___x_487_;
}
}
}
else
{
lean_object* v_a_490_; lean_object* v___x_492_; uint8_t v_isShared_493_; uint8_t v_isSharedCheck_497_; 
lean_dec(v_a_470_);
lean_dec(v_a_468_);
v_a_490_ = lean_ctor_get(v___x_479_, 0);
v_isSharedCheck_497_ = !lean_is_exclusive(v___x_479_);
if (v_isSharedCheck_497_ == 0)
{
v___x_492_ = v___x_479_;
v_isShared_493_ = v_isSharedCheck_497_;
goto v_resetjp_491_;
}
else
{
lean_inc(v_a_490_);
lean_dec(v___x_479_);
v___x_492_ = lean_box(0);
v_isShared_493_ = v_isSharedCheck_497_;
goto v_resetjp_491_;
}
v_resetjp_491_:
{
lean_object* v___x_495_; 
if (v_isShared_493_ == 0)
{
v___x_495_ = v___x_492_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_496_; 
v_reuseFailAlloc_496_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_496_, 0, v_a_490_);
v___x_495_ = v_reuseFailAlloc_496_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
return v___x_495_;
}
}
}
}
else
{
lean_object* v_a_498_; lean_object* v___x_500_; uint8_t v_isShared_501_; uint8_t v_isSharedCheck_505_; 
lean_dec(v_a_470_);
lean_dec(v_a_468_);
v_a_498_ = lean_ctor_get(v___x_477_, 0);
v_isSharedCheck_505_ = !lean_is_exclusive(v___x_477_);
if (v_isSharedCheck_505_ == 0)
{
v___x_500_ = v___x_477_;
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
else
{
lean_inc(v_a_498_);
lean_dec(v___x_477_);
v___x_500_ = lean_box(0);
v_isShared_501_ = v_isSharedCheck_505_;
goto v_resetjp_499_;
}
v_resetjp_499_:
{
lean_object* v___x_503_; 
if (v_isShared_501_ == 0)
{
v___x_503_ = v___x_500_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_504_; 
v_reuseFailAlloc_504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_504_, 0, v_a_498_);
v___x_503_ = v_reuseFailAlloc_504_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
return v___x_503_;
}
}
}
}
else
{
lean_object* v_a_506_; lean_object* v___x_508_; uint8_t v_isShared_509_; uint8_t v_isSharedCheck_513_; 
lean_dec(v_a_470_);
lean_dec(v_a_468_);
lean_dec_ref(v_a_455_);
v_a_506_ = lean_ctor_get(v___x_475_, 0);
v_isSharedCheck_513_ = !lean_is_exclusive(v___x_475_);
if (v_isSharedCheck_513_ == 0)
{
v___x_508_ = v___x_475_;
v_isShared_509_ = v_isSharedCheck_513_;
goto v_resetjp_507_;
}
else
{
lean_inc(v_a_506_);
lean_dec(v___x_475_);
v___x_508_ = lean_box(0);
v_isShared_509_ = v_isSharedCheck_513_;
goto v_resetjp_507_;
}
v_resetjp_507_:
{
lean_object* v___x_511_; 
if (v_isShared_509_ == 0)
{
v___x_511_ = v___x_508_;
goto v_reusejp_510_;
}
else
{
lean_object* v_reuseFailAlloc_512_; 
v_reuseFailAlloc_512_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_512_, 0, v_a_506_);
v___x_511_ = v_reuseFailAlloc_512_;
goto v_reusejp_510_;
}
v_reusejp_510_:
{
return v___x_511_;
}
}
}
}
else
{
lean_object* v_a_514_; lean_object* v___x_516_; uint8_t v_isShared_517_; uint8_t v_isSharedCheck_521_; 
lean_dec(v_a_468_);
lean_dec_ref(v_a_455_);
v_a_514_ = lean_ctor_get(v___x_469_, 0);
v_isSharedCheck_521_ = !lean_is_exclusive(v___x_469_);
if (v_isSharedCheck_521_ == 0)
{
v___x_516_ = v___x_469_;
v_isShared_517_ = v_isSharedCheck_521_;
goto v_resetjp_515_;
}
else
{
lean_inc(v_a_514_);
lean_dec(v___x_469_);
v___x_516_ = lean_box(0);
v_isShared_517_ = v_isSharedCheck_521_;
goto v_resetjp_515_;
}
v_resetjp_515_:
{
lean_object* v___x_519_; 
if (v_isShared_517_ == 0)
{
v___x_519_ = v___x_516_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_a_514_);
v___x_519_ = v_reuseFailAlloc_520_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
return v___x_519_;
}
}
}
}
else
{
lean_object* v_a_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_529_; 
lean_dec_ref(v_a_455_);
v_a_522_ = lean_ctor_get(v___x_467_, 0);
v_isSharedCheck_529_ = !lean_is_exclusive(v___x_467_);
if (v_isSharedCheck_529_ == 0)
{
v___x_524_ = v___x_467_;
v_isShared_525_ = v_isSharedCheck_529_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_a_522_);
lean_dec(v___x_467_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_529_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_527_; 
if (v_isShared_525_ == 0)
{
v___x_527_ = v___x_524_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_528_; 
v_reuseFailAlloc_528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_528_, 0, v_a_522_);
v___x_527_ = v_reuseFailAlloc_528_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
return v___x_527_;
}
}
}
}
else
{
lean_object* v_a_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_537_; 
lean_dec_ref(v_a_455_);
v_a_530_ = lean_ctor_get(v___x_466_, 0);
v_isSharedCheck_537_ = !lean_is_exclusive(v___x_466_);
if (v_isSharedCheck_537_ == 0)
{
v___x_532_ = v___x_466_;
v_isShared_533_ = v_isSharedCheck_537_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_a_530_);
lean_dec(v___x_466_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_537_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_535_; 
if (v_isShared_533_ == 0)
{
v___x_535_ = v___x_532_;
goto v_reusejp_534_;
}
else
{
lean_object* v_reuseFailAlloc_536_; 
v_reuseFailAlloc_536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_536_, 0, v_a_530_);
v___x_535_ = v_reuseFailAlloc_536_;
goto v_reusejp_534_;
}
v_reusejp_534_:
{
return v___x_535_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__0___boxed(lean_object* v_a_538_, lean_object* v_sz_539_, lean_object* v___x_540_, lean_object* v___x_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_){
_start:
{
size_t v_sz_boxed_549_; size_t v___x_40712__boxed_550_; lean_object* v_res_551_; 
v_sz_boxed_549_ = lean_unbox_usize(v_sz_539_);
lean_dec(v_sz_539_);
v___x_40712__boxed_550_ = lean_unbox_usize(v___x_540_);
lean_dec(v___x_540_);
v_res_551_ = l_Lean_Elab_wfRecursion___lam__0(v_a_538_, v_sz_boxed_549_, v___x_40712__boxed_550_, v___x_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_, v___y_547_);
lean_dec(v___y_547_);
lean_dec_ref(v___y_546_);
lean_dec(v___y_545_);
lean_dec_ref(v___y_544_);
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
return v_res_551_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__1(lean_object* v_snd_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
lean_object* v___x_560_; 
lean_inc_ref(v_snd_552_);
v___x_560_ = l_Lean_Elab_addAsAxiom___redArg(v_snd_552_, v___y_557_, v___y_558_);
if (lean_ptr_tag(v___x_560_) == 0)
{
lean_object* v_ref_561_; uint8_t v_kind_562_; lean_object* v_levelParams_563_; lean_object* v_modifiers_564_; lean_object* v_declName_565_; lean_object* v_binders_566_; lean_object* v_numSectionVars_567_; lean_object* v_type_568_; lean_object* v_value_569_; lean_object* v_termination_570_; lean_object* v___x_572_; uint8_t v_isShared_573_; uint8_t v_isSharedCheck_596_; 
lean_dec_ref_known(v___x_560_, 1);
v_ref_561_ = lean_ctor_get(v_snd_552_, 0);
v_kind_562_ = lean_ctor_get_uint8(v_snd_552_, sizeof(void*)*9);
v_levelParams_563_ = lean_ctor_get(v_snd_552_, 1);
v_modifiers_564_ = lean_ctor_get(v_snd_552_, 2);
v_declName_565_ = lean_ctor_get(v_snd_552_, 3);
v_binders_566_ = lean_ctor_get(v_snd_552_, 4);
v_numSectionVars_567_ = lean_ctor_get(v_snd_552_, 5);
v_type_568_ = lean_ctor_get(v_snd_552_, 6);
v_value_569_ = lean_ctor_get(v_snd_552_, 7);
v_termination_570_ = lean_ctor_get(v_snd_552_, 8);
v_isSharedCheck_596_ = !lean_is_exclusive(v_snd_552_);
if (v_isSharedCheck_596_ == 0)
{
v___x_572_ = v_snd_552_;
v_isShared_573_ = v_isSharedCheck_596_;
goto v_resetjp_571_;
}
else
{
lean_inc(v_termination_570_);
lean_inc(v_value_569_);
lean_inc(v_type_568_);
lean_inc(v_numSectionVars_567_);
lean_inc(v_binders_566_);
lean_inc(v_declName_565_);
lean_inc(v_modifiers_564_);
lean_inc(v_levelParams_563_);
lean_inc(v_ref_561_);
lean_dec(v_snd_552_);
v___x_572_ = lean_box(0);
v_isShared_573_ = v_isSharedCheck_596_;
goto v_resetjp_571_;
}
v_resetjp_571_:
{
lean_object* v___x_574_; 
v___x_574_ = l_Lean_Elab_WF_preprocess(v_value_569_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
if (lean_ptr_tag(v___x_574_) == 0)
{
lean_object* v_a_575_; lean_object* v___x_577_; uint8_t v_isShared_578_; uint8_t v_isSharedCheck_587_; 
v_a_575_ = lean_ctor_get(v___x_574_, 0);
v_isSharedCheck_587_ = !lean_is_exclusive(v___x_574_);
if (v_isSharedCheck_587_ == 0)
{
v___x_577_ = v___x_574_;
v_isShared_578_ = v_isSharedCheck_587_;
goto v_resetjp_576_;
}
else
{
lean_inc(v_a_575_);
lean_dec(v___x_574_);
v___x_577_ = lean_box(0);
v_isShared_578_ = v_isSharedCheck_587_;
goto v_resetjp_576_;
}
v_resetjp_576_:
{
lean_object* v_expr_579_; lean_object* v___x_581_; 
v_expr_579_ = lean_ctor_get(v_a_575_, 0);
lean_inc_ref(v_expr_579_);
if (v_isShared_573_ == 0)
{
lean_ctor_set(v___x_572_, 7, v_expr_579_);
v___x_581_ = v___x_572_;
goto v_reusejp_580_;
}
else
{
lean_object* v_reuseFailAlloc_586_; 
v_reuseFailAlloc_586_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_586_, 0, v_ref_561_);
lean_ctor_set(v_reuseFailAlloc_586_, 1, v_levelParams_563_);
lean_ctor_set(v_reuseFailAlloc_586_, 2, v_modifiers_564_);
lean_ctor_set(v_reuseFailAlloc_586_, 3, v_declName_565_);
lean_ctor_set(v_reuseFailAlloc_586_, 4, v_binders_566_);
lean_ctor_set(v_reuseFailAlloc_586_, 5, v_numSectionVars_567_);
lean_ctor_set(v_reuseFailAlloc_586_, 6, v_type_568_);
lean_ctor_set(v_reuseFailAlloc_586_, 7, v_expr_579_);
lean_ctor_set(v_reuseFailAlloc_586_, 8, v_termination_570_);
lean_ctor_set_uint8(v_reuseFailAlloc_586_, sizeof(void*)*9, v_kind_562_);
v___x_581_ = v_reuseFailAlloc_586_;
goto v_reusejp_580_;
}
v_reusejp_580_:
{
lean_object* v___x_582_; lean_object* v___x_584_; 
v___x_582_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
lean_ctor_set(v___x_582_, 1, v_a_575_);
if (v_isShared_578_ == 0)
{
lean_ctor_set(v___x_577_, 0, v___x_582_);
v___x_584_ = v___x_577_;
goto v_reusejp_583_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v___x_582_);
v___x_584_ = v_reuseFailAlloc_585_;
goto v_reusejp_583_;
}
v_reusejp_583_:
{
return v___x_584_;
}
}
}
}
else
{
lean_object* v_a_588_; lean_object* v___x_590_; uint8_t v_isShared_591_; uint8_t v_isSharedCheck_595_; 
lean_del_object(v___x_572_);
lean_dec_ref(v_termination_570_);
lean_dec_ref(v_type_568_);
lean_dec(v_numSectionVars_567_);
lean_dec(v_binders_566_);
lean_dec(v_declName_565_);
lean_dec_ref(v_modifiers_564_);
lean_dec(v_levelParams_563_);
lean_dec(v_ref_561_);
v_a_588_ = lean_ctor_get(v___x_574_, 0);
v_isSharedCheck_595_ = !lean_is_exclusive(v___x_574_);
if (v_isSharedCheck_595_ == 0)
{
v___x_590_ = v___x_574_;
v_isShared_591_ = v_isSharedCheck_595_;
goto v_resetjp_589_;
}
else
{
lean_inc(v_a_588_);
lean_dec(v___x_574_);
v___x_590_ = lean_box(0);
v_isShared_591_ = v_isSharedCheck_595_;
goto v_resetjp_589_;
}
v_resetjp_589_:
{
lean_object* v___x_593_; 
if (v_isShared_591_ == 0)
{
v___x_593_ = v___x_590_;
goto v_reusejp_592_;
}
else
{
lean_object* v_reuseFailAlloc_594_; 
v_reuseFailAlloc_594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_594_, 0, v_a_588_);
v___x_593_ = v_reuseFailAlloc_594_;
goto v_reusejp_592_;
}
v_reusejp_592_:
{
return v___x_593_;
}
}
}
}
}
else
{
lean_object* v_a_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_604_; 
lean_dec_ref(v_snd_552_);
v_a_597_ = lean_ctor_get(v___x_560_, 0);
v_isSharedCheck_604_ = !lean_is_exclusive(v___x_560_);
if (v_isSharedCheck_604_ == 0)
{
v___x_599_ = v___x_560_;
v_isShared_600_ = v_isSharedCheck_604_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_a_597_);
lean_dec(v___x_560_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_604_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_602_; 
if (v_isShared_600_ == 0)
{
v___x_602_ = v___x_599_;
goto v_reusejp_601_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v_a_597_);
v___x_602_ = v_reuseFailAlloc_603_;
goto v_reusejp_601_;
}
v_reusejp_601_:
{
return v___x_602_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__1___boxed(lean_object* v_snd_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l_Lean_Elab_wfRecursion___lam__1(v_snd_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_);
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__2(lean_object* v___x_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_){
_start:
{
lean_object* v_toCold_625_; lean_object* v_options_626_; uint8_t v_hasTrace_627_; 
v_toCold_625_ = lean_ctor_get(v___y_622_, 0);
v_options_626_ = lean_ctor_get(v_toCold_625_, 2);
v_hasTrace_627_ = lean_ctor_get_uint8(v_options_626_, sizeof(void*)*1);
if (v_hasTrace_627_ == 0)
{
lean_object* v___x_628_; lean_object* v___x_629_; 
lean_dec(v___x_617_);
v___x_628_ = lean_box(v_hasTrace_627_);
v___x_629_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
return v___x_629_;
}
else
{
lean_object* v_inheritedTraceOptions_630_; lean_object* v___x_631_; lean_object* v___x_632_; uint8_t v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; 
v_inheritedTraceOptions_630_ = lean_ctor_get(v_toCold_625_, 11);
v___x_631_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__2___closed__1));
v___x_632_ = l_Lean_Name_append(v___x_631_, v___x_617_);
v___x_633_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_630_, v_options_626_, v___x_632_);
lean_dec(v___x_632_);
v___x_634_ = lean_box(v___x_633_);
v___x_635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_635_, 0, v___x_634_);
return v___x_635_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__2___boxed(lean_object* v___x_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
lean_object* v_res_644_; 
v_res_644_ = l_Lean_Elab_wfRecursion___lam__2(v___x_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
lean_dec(v___y_640_);
lean_dec_ref(v___y_639_);
lean_dec(v___y_638_);
lean_dec_ref(v___y_637_);
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(lean_object* v_cls_648_, lean_object* v_msg_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_){
_start:
{
lean_object* v_ref_655_; lean_object* v___x_656_; lean_object* v_a_657_; lean_object* v___x_659_; uint8_t v_isShared_660_; uint8_t v_isSharedCheck_702_; 
v_ref_655_ = lean_ctor_get(v___y_652_, 2);
v___x_656_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v_msg_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_);
v_a_657_ = lean_ctor_get(v___x_656_, 0);
v_isSharedCheck_702_ = !lean_is_exclusive(v___x_656_);
if (v_isSharedCheck_702_ == 0)
{
v___x_659_ = v___x_656_;
v_isShared_660_ = v_isSharedCheck_702_;
goto v_resetjp_658_;
}
else
{
lean_inc(v_a_657_);
lean_dec(v___x_656_);
v___x_659_ = lean_box(0);
v_isShared_660_ = v_isSharedCheck_702_;
goto v_resetjp_658_;
}
v_resetjp_658_:
{
lean_object* v___x_661_; lean_object* v_traceState_662_; lean_object* v_env_663_; lean_object* v_nextMacroScope_664_; lean_object* v_ngen_665_; lean_object* v_auxDeclNGen_666_; lean_object* v_cache_667_; lean_object* v_recordedDeps_668_; lean_object* v_messages_669_; lean_object* v_infoState_670_; lean_object* v_snapshotTasks_671_; lean_object* v___x_673_; uint8_t v_isShared_674_; uint8_t v_isSharedCheck_701_; 
v___x_661_ = lean_st_ref_take(v___y_653_);
v_traceState_662_ = lean_ctor_get(v___x_661_, 4);
v_env_663_ = lean_ctor_get(v___x_661_, 0);
v_nextMacroScope_664_ = lean_ctor_get(v___x_661_, 1);
v_ngen_665_ = lean_ctor_get(v___x_661_, 2);
v_auxDeclNGen_666_ = lean_ctor_get(v___x_661_, 3);
v_cache_667_ = lean_ctor_get(v___x_661_, 5);
v_recordedDeps_668_ = lean_ctor_get(v___x_661_, 6);
v_messages_669_ = lean_ctor_get(v___x_661_, 7);
v_infoState_670_ = lean_ctor_get(v___x_661_, 8);
v_snapshotTasks_671_ = lean_ctor_get(v___x_661_, 9);
v_isSharedCheck_701_ = !lean_is_exclusive(v___x_661_);
if (v_isSharedCheck_701_ == 0)
{
v___x_673_ = v___x_661_;
v_isShared_674_ = v_isSharedCheck_701_;
goto v_resetjp_672_;
}
else
{
lean_inc(v_snapshotTasks_671_);
lean_inc(v_infoState_670_);
lean_inc(v_messages_669_);
lean_inc(v_recordedDeps_668_);
lean_inc(v_cache_667_);
lean_inc(v_traceState_662_);
lean_inc(v_auxDeclNGen_666_);
lean_inc(v_ngen_665_);
lean_inc(v_nextMacroScope_664_);
lean_inc(v_env_663_);
lean_dec(v___x_661_);
v___x_673_ = lean_box(0);
v_isShared_674_ = v_isSharedCheck_701_;
goto v_resetjp_672_;
}
v_resetjp_672_:
{
uint64_t v_tid_675_; lean_object* v_traces_676_; lean_object* v___x_678_; uint8_t v_isShared_679_; uint8_t v_isSharedCheck_700_; 
v_tid_675_ = lean_ctor_get_uint64(v_traceState_662_, sizeof(void*)*1);
v_traces_676_ = lean_ctor_get(v_traceState_662_, 0);
v_isSharedCheck_700_ = !lean_is_exclusive(v_traceState_662_);
if (v_isSharedCheck_700_ == 0)
{
v___x_678_ = v_traceState_662_;
v_isShared_679_ = v_isSharedCheck_700_;
goto v_resetjp_677_;
}
else
{
lean_inc(v_traces_676_);
lean_dec(v_traceState_662_);
v___x_678_ = lean_box(0);
v_isShared_679_ = v_isSharedCheck_700_;
goto v_resetjp_677_;
}
v_resetjp_677_:
{
lean_object* v___x_680_; lean_object* v___x_681_; double v___x_682_; uint8_t v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_691_; 
v___x_680_ = lean_box(0);
v___x_681_ = lean_box(0);
v___x_682_ = lean_float_of_bits(0ULL);
v___x_683_ = 0;
v___x_684_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__0));
v___x_685_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_685_, 0, v_cls_648_);
lean_ctor_set(v___x_685_, 1, v___x_681_);
lean_ctor_set(v___x_685_, 2, v___x_684_);
lean_ctor_set_float(v___x_685_, sizeof(void*)*3, v___x_682_);
lean_ctor_set_float(v___x_685_, sizeof(void*)*3 + 8, v___x_682_);
lean_ctor_set_uint8(v___x_685_, sizeof(void*)*3 + 16, v___x_683_);
v___x_686_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__1));
v___x_687_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_687_, 0, v___x_685_);
lean_ctor_set(v___x_687_, 1, v_a_657_);
lean_ctor_set(v___x_687_, 2, v___x_686_);
lean_inc(v_ref_655_);
v___x_688_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_688_, 0, v_ref_655_);
lean_ctor_set(v___x_688_, 1, v___x_687_);
v___x_689_ = l_Lean_PersistentArray_push___redArg(v_traces_676_, v___x_688_);
if (v_isShared_679_ == 0)
{
lean_ctor_set(v___x_678_, 0, v___x_689_);
v___x_691_ = v___x_678_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_699_; 
v_reuseFailAlloc_699_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_699_, 0, v___x_689_);
lean_ctor_set_uint64(v_reuseFailAlloc_699_, sizeof(void*)*1, v_tid_675_);
v___x_691_ = v_reuseFailAlloc_699_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
lean_object* v___x_693_; 
if (v_isShared_674_ == 0)
{
lean_ctor_set(v___x_673_, 4, v___x_691_);
v___x_693_ = v___x_673_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_698_; 
v_reuseFailAlloc_698_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_698_, 0, v_env_663_);
lean_ctor_set(v_reuseFailAlloc_698_, 1, v_nextMacroScope_664_);
lean_ctor_set(v_reuseFailAlloc_698_, 2, v_ngen_665_);
lean_ctor_set(v_reuseFailAlloc_698_, 3, v_auxDeclNGen_666_);
lean_ctor_set(v_reuseFailAlloc_698_, 4, v___x_691_);
lean_ctor_set(v_reuseFailAlloc_698_, 5, v_cache_667_);
lean_ctor_set(v_reuseFailAlloc_698_, 6, v_recordedDeps_668_);
lean_ctor_set(v_reuseFailAlloc_698_, 7, v_messages_669_);
lean_ctor_set(v_reuseFailAlloc_698_, 8, v_infoState_670_);
lean_ctor_set(v_reuseFailAlloc_698_, 9, v_snapshotTasks_671_);
v___x_693_ = v_reuseFailAlloc_698_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_694_; lean_object* v___x_696_; 
v___x_694_ = lean_st_ref_put(v___y_653_, v___x_693_);
if (v_isShared_660_ == 0)
{
lean_ctor_set(v___x_659_, 0, v___x_680_);
v___x_696_ = v___x_659_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v___x_680_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___boxed(lean_object* v_cls_703_, lean_object* v_msg_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v_cls_703_, v_msg_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_);
lean_dec(v___y_708_);
lean_dec_ref(v___y_707_);
lean_dec(v___y_706_);
lean_dec_ref(v___y_705_);
return v_res_710_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0(void){
_start:
{
lean_object* v___x_711_; lean_object* v___x_712_; 
v___x_711_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0);
v___x_712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
return v___x_712_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg(){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___boxed(lean_object* v___dummy_715_){
_start:
{
lean_object* v_res_716_; 
v_res_716_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg();
return v_res_716_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_717_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0);
v___x_718_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_718_, 0, v___x_717_);
return v___x_718_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_719_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_720_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
lean_ctor_set(v___x_720_, 1, v___x_719_);
return v___x_720_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2(void){
_start:
{
lean_object* v___x_721_; 
v___x_721_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg();
return v___x_721_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; 
v___x_722_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_723_, 0, v___x_722_);
lean_ctor_set(v___x_723_, 1, v___x_722_);
return v___x_723_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4(void){
_start:
{
lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_724_ = lean_unsigned_to_nat(0u);
v___x_725_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_726_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_726_, 0, v___x_725_);
lean_ctor_set(v___x_726_, 1, v___x_725_);
lean_ctor_set(v___x_726_, 2, v___x_724_);
return v___x_726_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5(void){
_start:
{
lean_object* v___x_727_; lean_object* v___x_728_; 
v___x_727_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0);
v___x_728_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_728_, 0, v___x_727_);
lean_ctor_set(v___x_728_, 1, v___x_727_);
return v___x_728_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6(void){
_start:
{
lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; lean_object* v___x_735_; 
v___x_729_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0);
v___x_730_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5);
v___x_731_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4);
v___x_732_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3);
v___x_733_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_734_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
v___x_735_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_735_, 0, v___x_734_);
lean_ctor_set(v___x_735_, 1, v___x_733_);
lean_ctor_set(v___x_735_, 2, v___x_732_);
lean_ctor_set(v___x_735_, 3, v___x_733_);
lean_ctor_set(v___x_735_, 4, v___x_733_);
lean_ctor_set(v___x_735_, 5, v___x_733_);
lean_ctor_set(v___x_735_, 6, v___x_731_);
lean_ctor_set(v___x_735_, 7, v___x_730_);
lean_ctor_set(v___x_735_, 8, v___x_729_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(lean_object* v_env_736_, lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
lean_object* v___x_740_; lean_object* v_nextMacroScope_741_; lean_object* v_ngen_742_; lean_object* v_auxDeclNGen_743_; lean_object* v_traceState_744_; lean_object* v_recordedDeps_745_; lean_object* v_messages_746_; lean_object* v_infoState_747_; lean_object* v_snapshotTasks_748_; lean_object* v___x_750_; uint8_t v_isShared_751_; uint8_t v_isSharedCheck_774_; 
v___x_740_ = lean_st_ref_take(v___y_738_);
v_nextMacroScope_741_ = lean_ctor_get(v___x_740_, 1);
v_ngen_742_ = lean_ctor_get(v___x_740_, 2);
v_auxDeclNGen_743_ = lean_ctor_get(v___x_740_, 3);
v_traceState_744_ = lean_ctor_get(v___x_740_, 4);
v_recordedDeps_745_ = lean_ctor_get(v___x_740_, 6);
v_messages_746_ = lean_ctor_get(v___x_740_, 7);
v_infoState_747_ = lean_ctor_get(v___x_740_, 8);
v_snapshotTasks_748_ = lean_ctor_get(v___x_740_, 9);
v_isSharedCheck_774_ = !lean_is_exclusive(v___x_740_);
if (v_isSharedCheck_774_ == 0)
{
lean_object* v_unused_775_; lean_object* v_unused_776_; 
v_unused_775_ = lean_ctor_get(v___x_740_, 5);
lean_dec(v_unused_775_);
v_unused_776_ = lean_ctor_get(v___x_740_, 0);
lean_dec(v_unused_776_);
v___x_750_ = v___x_740_;
v_isShared_751_ = v_isSharedCheck_774_;
goto v_resetjp_749_;
}
else
{
lean_inc(v_snapshotTasks_748_);
lean_inc(v_infoState_747_);
lean_inc(v_messages_746_);
lean_inc(v_recordedDeps_745_);
lean_inc(v_traceState_744_);
lean_inc(v_auxDeclNGen_743_);
lean_inc(v_ngen_742_);
lean_inc(v_nextMacroScope_741_);
lean_dec(v___x_740_);
v___x_750_ = lean_box(0);
v_isShared_751_ = v_isSharedCheck_774_;
goto v_resetjp_749_;
}
v_resetjp_749_:
{
lean_object* v___x_752_; lean_object* v___x_754_; 
v___x_752_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1);
if (v_isShared_751_ == 0)
{
lean_ctor_set(v___x_750_, 5, v___x_752_);
lean_ctor_set(v___x_750_, 0, v_env_736_);
v___x_754_ = v___x_750_;
goto v_reusejp_753_;
}
else
{
lean_object* v_reuseFailAlloc_773_; 
v_reuseFailAlloc_773_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_773_, 0, v_env_736_);
lean_ctor_set(v_reuseFailAlloc_773_, 1, v_nextMacroScope_741_);
lean_ctor_set(v_reuseFailAlloc_773_, 2, v_ngen_742_);
lean_ctor_set(v_reuseFailAlloc_773_, 3, v_auxDeclNGen_743_);
lean_ctor_set(v_reuseFailAlloc_773_, 4, v_traceState_744_);
lean_ctor_set(v_reuseFailAlloc_773_, 5, v___x_752_);
lean_ctor_set(v_reuseFailAlloc_773_, 6, v_recordedDeps_745_);
lean_ctor_set(v_reuseFailAlloc_773_, 7, v_messages_746_);
lean_ctor_set(v_reuseFailAlloc_773_, 8, v_infoState_747_);
lean_ctor_set(v_reuseFailAlloc_773_, 9, v_snapshotTasks_748_);
v___x_754_ = v_reuseFailAlloc_773_;
goto v_reusejp_753_;
}
v_reusejp_753_:
{
lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v_mctx_757_; lean_object* v_zetaDeltaFVarIds_758_; lean_object* v_postponed_759_; lean_object* v_diag_760_; lean_object* v___x_762_; uint8_t v_isShared_763_; uint8_t v_isSharedCheck_771_; 
v___x_755_ = lean_st_ref_put(v___y_738_, v___x_754_);
v___x_756_ = lean_st_ref_take(v___y_737_);
v_mctx_757_ = lean_ctor_get(v___x_756_, 0);
v_zetaDeltaFVarIds_758_ = lean_ctor_get(v___x_756_, 2);
v_postponed_759_ = lean_ctor_get(v___x_756_, 3);
v_diag_760_ = lean_ctor_get(v___x_756_, 4);
v_isSharedCheck_771_ = !lean_is_exclusive(v___x_756_);
if (v_isSharedCheck_771_ == 0)
{
lean_object* v_unused_772_; 
v_unused_772_ = lean_ctor_get(v___x_756_, 1);
lean_dec(v_unused_772_);
v___x_762_ = v___x_756_;
v_isShared_763_ = v_isSharedCheck_771_;
goto v_resetjp_761_;
}
else
{
lean_inc(v_diag_760_);
lean_inc(v_postponed_759_);
lean_inc(v_zetaDeltaFVarIds_758_);
lean_inc(v_mctx_757_);
lean_dec(v___x_756_);
v___x_762_ = lean_box(0);
v_isShared_763_ = v_isSharedCheck_771_;
goto v_resetjp_761_;
}
v_resetjp_761_:
{
lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_767_; 
v___x_764_ = lean_box(0);
v___x_765_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6);
if (v_isShared_763_ == 0)
{
lean_ctor_set(v___x_762_, 1, v___x_765_);
v___x_767_ = v___x_762_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v_mctx_757_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v___x_765_);
lean_ctor_set(v_reuseFailAlloc_770_, 2, v_zetaDeltaFVarIds_758_);
lean_ctor_set(v_reuseFailAlloc_770_, 3, v_postponed_759_);
lean_ctor_set(v_reuseFailAlloc_770_, 4, v_diag_760_);
v___x_767_ = v_reuseFailAlloc_770_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
lean_object* v___x_768_; lean_object* v___x_769_; 
v___x_768_ = lean_st_ref_put(v___y_737_, v___x_767_);
v___x_769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_769_, 0, v___x_764_);
return v___x_769_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___boxed(lean_object* v_env_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_777_, v___y_778_, v___y_779_);
lean_dec(v___y_779_);
lean_dec(v___y_778_);
return v_res_781_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(size_t v_sz_782_, size_t v_i_783_, lean_object* v_bs_784_){
_start:
{
uint8_t v___x_785_; 
v___x_785_ = lean_usize_dec_lt(v_i_783_, v_sz_782_);
if (v___x_785_ == 0)
{
return v_bs_784_;
}
else
{
lean_object* v_v_786_; lean_object* v_termination_787_; lean_object* v_decreasingBy_x3f_788_; lean_object* v___x_789_; lean_object* v_bs_x27_790_; size_t v___x_791_; size_t v___x_792_; lean_object* v___x_793_; 
v_v_786_ = lean_array_uget_borrowed(v_bs_784_, v_i_783_);
v_termination_787_ = lean_ctor_get(v_v_786_, 8);
v_decreasingBy_x3f_788_ = lean_ctor_get(v_termination_787_, 4);
lean_inc(v_decreasingBy_x3f_788_);
v___x_789_ = lean_unsigned_to_nat(0u);
v_bs_x27_790_ = lean_array_uset(v_bs_784_, v_i_783_, v___x_789_);
v___x_791_ = ((size_t)1ULL);
v___x_792_ = lean_usize_add(v_i_783_, v___x_791_);
v___x_793_ = lean_array_uset(v_bs_x27_790_, v_i_783_, v_decreasingBy_x3f_788_);
v_i_783_ = v___x_792_;
v_bs_784_ = v___x_793_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11___boxed(lean_object* v_sz_795_, lean_object* v_i_796_, lean_object* v_bs_797_){
_start:
{
size_t v_sz_boxed_798_; size_t v_i_boxed_799_; lean_object* v_res_800_; 
v_sz_boxed_798_ = lean_unbox_usize(v_sz_795_);
lean_dec(v_sz_795_);
v_i_boxed_799_ = lean_unbox_usize(v_i_796_);
lean_dec(v_i_796_);
v_res_800_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(v_sz_boxed_798_, v_i_boxed_799_, v_bs_797_);
return v_res_800_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0(uint8_t v_suppressElabErrors_808_, lean_object* v_x_809_){
_start:
{
if (lean_obj_tag(v_x_809_) == 1)
{
lean_object* v_pre_810_; 
v_pre_810_ = lean_ctor_get(v_x_809_, 0);
switch(lean_obj_tag(v_pre_810_))
{
case 1:
{
lean_object* v_pre_811_; 
v_pre_811_ = lean_ctor_get(v_pre_810_, 0);
switch(lean_obj_tag(v_pre_811_))
{
case 0:
{
lean_object* v_str_812_; lean_object* v_str_813_; lean_object* v___x_814_; uint8_t v___x_815_; 
v_str_812_ = lean_ctor_get(v_x_809_, 1);
v_str_813_ = lean_ctor_get(v_pre_810_, 1);
v___x_814_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__0));
v___x_815_ = lean_string_dec_eq(v_str_813_, v___x_814_);
if (v___x_815_ == 0)
{
lean_object* v___x_816_; uint8_t v___x_817_; 
v___x_816_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__1));
v___x_817_ = lean_string_dec_eq(v_str_813_, v___x_816_);
if (v___x_817_ == 0)
{
return v___x_817_;
}
else
{
lean_object* v___x_818_; uint8_t v___x_819_; 
v___x_818_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__2));
v___x_819_ = lean_string_dec_eq(v_str_812_, v___x_818_);
if (v___x_819_ == 0)
{
return v___x_819_;
}
else
{
return v_suppressElabErrors_808_;
}
}
}
else
{
lean_object* v___x_820_; uint8_t v___x_821_; 
v___x_820_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__3));
v___x_821_ = lean_string_dec_eq(v_str_812_, v___x_820_);
if (v___x_821_ == 0)
{
return v___x_821_;
}
else
{
return v_suppressElabErrors_808_;
}
}
}
case 1:
{
lean_object* v_pre_822_; 
v_pre_822_ = lean_ctor_get(v_pre_811_, 0);
if (lean_obj_tag(v_pre_822_) == 0)
{
lean_object* v_str_823_; lean_object* v_str_824_; lean_object* v_str_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
v_str_823_ = lean_ctor_get(v_x_809_, 1);
v_str_824_ = lean_ctor_get(v_pre_810_, 1);
v_str_825_ = lean_ctor_get(v_pre_811_, 1);
v___x_826_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__4));
v___x_827_ = lean_string_dec_eq(v_str_825_, v___x_826_);
if (v___x_827_ == 0)
{
return v___x_827_;
}
else
{
lean_object* v___x_828_; uint8_t v___x_829_; 
v___x_828_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__5));
v___x_829_ = lean_string_dec_eq(v_str_824_, v___x_828_);
if (v___x_829_ == 0)
{
return v___x_829_;
}
else
{
lean_object* v___x_830_; uint8_t v___x_831_; 
v___x_830_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__6));
v___x_831_ = lean_string_dec_eq(v_str_823_, v___x_830_);
if (v___x_831_ == 0)
{
return v___x_831_;
}
else
{
return v_suppressElabErrors_808_;
}
}
}
}
else
{
uint8_t v___x_832_; 
v___x_832_ = 0;
return v___x_832_;
}
}
default: 
{
uint8_t v___x_833_; 
v___x_833_ = 0;
return v___x_833_;
}
}
}
case 0:
{
lean_object* v_str_834_; lean_object* v___x_835_; uint8_t v___x_836_; 
v_str_834_ = lean_ctor_get(v_x_809_, 1);
v___x_835_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__2___closed__0));
v___x_836_ = lean_string_dec_eq(v_str_834_, v___x_835_);
if (v___x_836_ == 0)
{
return v___x_836_;
}
else
{
return v_suppressElabErrors_808_;
}
}
default: 
{
uint8_t v___x_837_; 
v___x_837_ = 0;
return v___x_837_;
}
}
}
else
{
uint8_t v___x_838_; 
v___x_838_ = 0;
return v___x_838_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_839_, lean_object* v_x_840_){
_start:
{
uint8_t v_suppressElabErrors_boxed_841_; uint8_t v_res_842_; lean_object* v_r_843_; 
v_suppressElabErrors_boxed_841_ = lean_unbox(v_suppressElabErrors_839_);
v_res_842_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0(v_suppressElabErrors_boxed_841_, v_x_840_);
lean_dec(v_x_840_);
v_r_843_ = lean_box(v_res_842_);
return v_r_843_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg(lean_object* v_ref_844_, lean_object* v_msgData_845_, uint8_t v_severity_846_, uint8_t v_isSilent_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_){
_start:
{
lean_object* v___y_854_; uint8_t v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_858_; lean_object* v___y_859_; uint8_t v___y_860_; lean_object* v_toCold_861_; lean_object* v___y_862_; lean_object* v___y_891_; lean_object* v___y_892_; uint8_t v___y_893_; uint8_t v___y_894_; lean_object* v___y_895_; uint8_t v___y_896_; lean_object* v___y_897_; lean_object* v___y_898_; uint8_t v___y_918_; lean_object* v___y_919_; lean_object* v___y_920_; uint8_t v___y_921_; uint8_t v___y_922_; lean_object* v___y_923_; lean_object* v___y_924_; uint8_t v___y_928_; uint8_t v___y_929_; uint8_t v___x_939_; uint8_t v___y_941_; uint8_t v___x_947_; 
v___x_939_ = 2;
v___x_947_ = l_Lean_instBEqMessageSeverity_beq(v_severity_846_, v___x_939_);
if (v___x_947_ == 0)
{
v___y_941_ = v___x_947_;
goto v___jp_940_;
}
else
{
uint8_t v___x_948_; 
lean_inc_ref(v_msgData_845_);
v___x_948_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_845_);
if (v___x_948_ == 0)
{
v___y_941_ = v___x_948_;
goto v___jp_940_;
}
else
{
lean_object* v___x_949_; lean_object* v___x_950_; 
lean_dec_ref(v_msgData_845_);
v___x_949_ = lean_box(0);
v___x_950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_950_, 0, v___x_949_);
return v___x_950_;
}
}
v___jp_853_:
{
lean_object* v_currNamespace_863_; lean_object* v_openDecls_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v_env_869_; lean_object* v_nextMacroScope_870_; lean_object* v_ngen_871_; lean_object* v_auxDeclNGen_872_; lean_object* v_traceState_873_; lean_object* v_cache_874_; lean_object* v_recordedDeps_875_; lean_object* v_messages_876_; lean_object* v_infoState_877_; lean_object* v_snapshotTasks_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_889_; 
v_currNamespace_863_ = lean_ctor_get(v_toCold_861_, 4);
v_openDecls_864_ = lean_ctor_get(v_toCold_861_, 5);
lean_inc(v_openDecls_864_);
lean_inc(v_currNamespace_863_);
v___x_865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_865_, 0, v_currNamespace_863_);
lean_ctor_set(v___x_865_, 1, v_openDecls_864_);
v___x_866_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_866_, 0, v___x_865_);
lean_ctor_set(v___x_866_, 1, v___y_856_);
lean_inc_ref(v___y_859_);
lean_inc_ref(v___y_854_);
v___x_867_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_867_, 0, v___y_854_);
lean_ctor_set(v___x_867_, 1, v___y_858_);
lean_ctor_set(v___x_867_, 2, v___y_857_);
lean_ctor_set(v___x_867_, 3, v___y_859_);
lean_ctor_set(v___x_867_, 4, v___x_866_);
lean_ctor_set_uint8(v___x_867_, sizeof(void*)*5, v___y_855_);
lean_ctor_set_uint8(v___x_867_, sizeof(void*)*5 + 1, v___y_860_);
lean_ctor_set_uint8(v___x_867_, sizeof(void*)*5 + 2, v_isSilent_847_);
v___x_868_ = lean_st_ref_take(v___y_862_);
v_env_869_ = lean_ctor_get(v___x_868_, 0);
v_nextMacroScope_870_ = lean_ctor_get(v___x_868_, 1);
v_ngen_871_ = lean_ctor_get(v___x_868_, 2);
v_auxDeclNGen_872_ = lean_ctor_get(v___x_868_, 3);
v_traceState_873_ = lean_ctor_get(v___x_868_, 4);
v_cache_874_ = lean_ctor_get(v___x_868_, 5);
v_recordedDeps_875_ = lean_ctor_get(v___x_868_, 6);
v_messages_876_ = lean_ctor_get(v___x_868_, 7);
v_infoState_877_ = lean_ctor_get(v___x_868_, 8);
v_snapshotTasks_878_ = lean_ctor_get(v___x_868_, 9);
v_isSharedCheck_889_ = !lean_is_exclusive(v___x_868_);
if (v_isSharedCheck_889_ == 0)
{
v___x_880_ = v___x_868_;
v_isShared_881_ = v_isSharedCheck_889_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_snapshotTasks_878_);
lean_inc(v_infoState_877_);
lean_inc(v_messages_876_);
lean_inc(v_recordedDeps_875_);
lean_inc(v_cache_874_);
lean_inc(v_traceState_873_);
lean_inc(v_auxDeclNGen_872_);
lean_inc(v_ngen_871_);
lean_inc(v_nextMacroScope_870_);
lean_inc(v_env_869_);
lean_dec(v___x_868_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_889_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_885_; 
v___x_882_ = lean_box(0);
v___x_883_ = l_Lean_MessageLog_add(v___x_867_, v_messages_876_);
if (v_isShared_881_ == 0)
{
lean_ctor_set(v___x_880_, 7, v___x_883_);
v___x_885_ = v___x_880_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v_env_869_);
lean_ctor_set(v_reuseFailAlloc_888_, 1, v_nextMacroScope_870_);
lean_ctor_set(v_reuseFailAlloc_888_, 2, v_ngen_871_);
lean_ctor_set(v_reuseFailAlloc_888_, 3, v_auxDeclNGen_872_);
lean_ctor_set(v_reuseFailAlloc_888_, 4, v_traceState_873_);
lean_ctor_set(v_reuseFailAlloc_888_, 5, v_cache_874_);
lean_ctor_set(v_reuseFailAlloc_888_, 6, v_recordedDeps_875_);
lean_ctor_set(v_reuseFailAlloc_888_, 7, v___x_883_);
lean_ctor_set(v_reuseFailAlloc_888_, 8, v_infoState_877_);
lean_ctor_set(v_reuseFailAlloc_888_, 9, v_snapshotTasks_878_);
v___x_885_ = v_reuseFailAlloc_888_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_886_ = lean_st_ref_put(v___y_862_, v___x_885_);
v___x_887_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_887_, 0, v___x_882_);
return v___x_887_;
}
}
}
v___jp_890_:
{
lean_object* v_fileName_899_; lean_object* v_fileMap_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v_a_903_; lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_916_; 
v_fileName_899_ = lean_ctor_get(v___y_895_, 0);
v_fileMap_900_ = lean_ctor_get(v___y_895_, 1);
v___x_901_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_845_);
v___x_902_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v___x_901_, v___y_848_, v___y_849_, v___y_850_, v___y_851_);
v_a_903_ = lean_ctor_get(v___x_902_, 0);
v_isSharedCheck_916_ = !lean_is_exclusive(v___x_902_);
if (v_isSharedCheck_916_ == 0)
{
v___x_905_ = v___x_902_;
v_isShared_906_ = v_isSharedCheck_916_;
goto v_resetjp_904_;
}
else
{
lean_inc(v_a_903_);
lean_dec(v___x_902_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_916_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
lean_inc_ref_n(v_fileMap_900_, 2);
v___x_907_ = l_Lean_FileMap_toPosition(v_fileMap_900_, v___y_897_);
lean_dec(v___y_897_);
v___x_908_ = l_Lean_FileMap_toPosition(v_fileMap_900_, v___y_898_);
lean_dec(v___y_898_);
v___x_909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_909_, 0, v___x_908_);
v___x_910_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__0));
if (v___y_893_ == 0)
{
lean_del_object(v___x_905_);
lean_dec_ref(v___y_892_);
v___y_854_ = v_fileName_899_;
v___y_855_ = v___y_894_;
v___y_856_ = v_a_903_;
v___y_857_ = v___x_909_;
v___y_858_ = v___x_907_;
v___y_859_ = v___x_910_;
v___y_860_ = v___y_896_;
v_toCold_861_ = v___y_891_;
v___y_862_ = v___y_851_;
goto v___jp_853_;
}
else
{
uint8_t v___x_911_; 
lean_inc(v_a_903_);
v___x_911_ = l_Lean_MessageData_hasTag(v___y_892_, v_a_903_);
if (v___x_911_ == 0)
{
lean_object* v___x_912_; lean_object* v___x_914_; 
lean_dec_ref_known(v___x_909_, 1);
lean_dec_ref(v___x_907_);
lean_dec(v_a_903_);
v___x_912_ = lean_box(0);
if (v_isShared_906_ == 0)
{
lean_ctor_set(v___x_905_, 0, v___x_912_);
v___x_914_ = v___x_905_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_915_; 
v_reuseFailAlloc_915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_915_, 0, v___x_912_);
v___x_914_ = v_reuseFailAlloc_915_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
return v___x_914_;
}
}
else
{
lean_del_object(v___x_905_);
v___y_854_ = v_fileName_899_;
v___y_855_ = v___y_894_;
v___y_856_ = v_a_903_;
v___y_857_ = v___x_909_;
v___y_858_ = v___x_907_;
v___y_859_ = v___x_910_;
v___y_860_ = v___y_896_;
v_toCold_861_ = v___y_891_;
v___y_862_ = v___y_851_;
goto v___jp_853_;
}
}
}
}
v___jp_917_:
{
lean_object* v___x_925_; 
v___x_925_ = l_Lean_Syntax_getTailPos_x3f(v___y_923_, v___y_921_);
lean_dec(v___y_923_);
if (!lean_is_scalar(v___x_925_))
{
lean_object* v_val_926_; 
v_val_926_ = lean_ctor_get(v___x_925_, 0);
lean_inc(v_val_926_);
lean_dec_ref_known(v___x_925_, 1);
v___y_891_ = v___y_919_;
v___y_892_ = v___y_920_;
v___y_893_ = v___y_918_;
v___y_894_ = v___y_921_;
v___y_895_ = v___y_919_;
v___y_896_ = v___y_922_;
v___y_897_ = v___y_924_;
v___y_898_ = v_val_926_;
goto v___jp_890_;
}
else
{
lean_inc(v___y_924_);
v___y_891_ = v___y_919_;
v___y_892_ = v___y_920_;
v___y_893_ = v___y_918_;
v___y_894_ = v___y_921_;
v___y_895_ = v___y_919_;
v___y_896_ = v___y_922_;
v___y_897_ = v___y_924_;
v___y_898_ = v___y_924_;
goto v___jp_890_;
}
}
v___jp_927_:
{
lean_object* v_toCold_930_; lean_object* v_ref_931_; uint8_t v_suppressElabErrors_932_; lean_object* v___x_933_; lean_object* v___f_934_; lean_object* v_ref_935_; lean_object* v___x_936_; 
v_toCold_930_ = lean_ctor_get(v___y_850_, 0);
v_ref_931_ = lean_ctor_get(v___y_850_, 2);
v_suppressElabErrors_932_ = lean_ctor_get_uint8(v___y_850_, sizeof(void*)*3 + 2);
v___x_933_ = lean_box(v_suppressElabErrors_932_);
v___f_934_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_934_, 0, v___x_933_);
v_ref_935_ = l_Lean_replaceRef(v_ref_844_, v_ref_931_);
v___x_936_ = l_Lean_Syntax_getPos_x3f(v_ref_935_, v___y_928_);
if (!lean_is_scalar(v___x_936_))
{
lean_object* v_val_938_; 
v_val_938_ = lean_ctor_get(v___x_936_, 0);
lean_inc(v_val_938_);
lean_dec_ref_known(v___x_936_, 1);
v___y_918_ = v_suppressElabErrors_932_;
v___y_919_ = v_toCold_930_;
v___y_920_ = v___f_934_;
v___y_921_ = v___y_928_;
v___y_922_ = v___y_929_;
v___y_923_ = v_ref_935_;
v___y_924_ = v_val_938_;
goto v___jp_917_;
}
else
{
lean_object* v___x_937_; 
v___x_937_ = lean_unsigned_to_nat(0u);
v___y_918_ = v_suppressElabErrors_932_;
v___y_919_ = v_toCold_930_;
v___y_920_ = v___f_934_;
v___y_921_ = v___y_928_;
v___y_922_ = v___y_929_;
v___y_923_ = v_ref_935_;
v___y_924_ = v___x_937_;
goto v___jp_917_;
}
}
v___jp_940_:
{
uint8_t v___x_942_; uint8_t v___x_943_; 
v___x_942_ = 1;
v___x_943_ = l_Lean_instBEqMessageSeverity_beq(v_severity_846_, v___x_942_);
if (v___x_943_ == 0)
{
v___y_928_ = v___y_941_;
v___y_929_ = v_severity_846_;
goto v___jp_927_;
}
else
{
lean_object* v___x_944_; lean_object* v___x_945_; uint8_t v___x_946_; 
v___x_944_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_850_);
v___x_945_ = l_Lean_warningAsError;
v___x_946_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(v___x_944_, v___x_945_);
lean_dec_ref(v___x_944_);
if (v___x_946_ == 0)
{
v___y_928_ = v___y_941_;
v___y_929_ = v_severity_846_;
goto v___jp_927_;
}
else
{
v___y_928_ = v___y_941_;
v___y_929_ = v___x_939_;
goto v___jp_927_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___boxed(lean_object* v_ref_951_, lean_object* v_msgData_952_, lean_object* v_severity_953_, lean_object* v_isSilent_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_){
_start:
{
uint8_t v_severity_boxed_960_; uint8_t v_isSilent_boxed_961_; lean_object* v_res_962_; 
v_severity_boxed_960_ = lean_unbox(v_severity_953_);
v_isSilent_boxed_961_ = lean_unbox(v_isSilent_954_);
v_res_962_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg(v_ref_951_, v_msgData_952_, v_severity_boxed_960_, v_isSilent_boxed_961_, v___y_955_, v___y_956_, v___y_957_, v___y_958_);
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
lean_dec(v___y_956_);
lean_dec_ref(v___y_955_);
lean_dec(v_ref_951_);
return v_res_962_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14(lean_object* v_ref_963_, lean_object* v_msgData_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_, lean_object* v___y_969_, lean_object* v___y_970_){
_start:
{
uint8_t v___x_972_; uint8_t v___x_973_; lean_object* v___x_974_; 
v___x_972_ = 1;
v___x_973_ = 0;
v___x_974_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg(v_ref_963_, v_msgData_964_, v___x_972_, v___x_973_, v___y_967_, v___y_968_, v___y_969_, v___y_970_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14___boxed(lean_object* v_ref_975_, lean_object* v_msgData_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_){
_start:
{
lean_object* v_res_984_; 
v_res_984_ = l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14(v_ref_975_, v_msgData_976_, v___y_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_);
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
lean_dec(v___y_980_);
lean_dec_ref(v___y_979_);
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
lean_dec(v_ref_975_);
return v_res_984_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(lean_object* v___x_993_, lean_object* v_as_994_, size_t v_i_995_, size_t v_stop_996_, lean_object* v_b_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_){
_start:
{
lean_object* v_a_1006_; uint8_t v___x_1010_; 
v___x_1010_ = lean_usize_dec_eq(v_i_995_, v_stop_996_);
if (v___x_1010_ == 0)
{
lean_object* v___x_1011_; lean_object* v_name_1012_; lean_object* v_stx_1013_; uint8_t v___y_1015_; lean_object* v___x_1025_; uint8_t v___x_1026_; 
v___x_1011_ = lean_array_uget_borrowed(v_as_994_, v_i_995_);
v_name_1012_ = lean_ctor_get(v___x_1011_, 0);
v_stx_1013_ = lean_ctor_get(v___x_1011_, 1);
v___x_1025_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__3));
v___x_1026_ = lean_name_eq(v_name_1012_, v___x_1025_);
if (v___x_1026_ == 0)
{
lean_object* v___x_1027_; uint8_t v___x_1028_; 
v___x_1027_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__5));
v___x_1028_ = lean_name_eq(v_name_1012_, v___x_1027_);
if (v___x_1028_ == 0)
{
lean_object* v___x_1029_; 
v___x_1029_ = lean_box(0);
v_a_1006_ = v___x_1029_;
goto v___jp_1005_;
}
else
{
v___y_1015_ = v___x_1028_;
goto v___jp_1014_;
}
}
else
{
lean_object* v___x_1030_; uint8_t v___x_1031_; 
v___x_1030_ = lean_unsigned_to_nat(0u);
v___x_1031_ = lean_nat_dec_lt(v___x_1030_, v___x_993_);
v___y_1015_ = v___x_1031_;
goto v___jp_1014_;
}
v___jp_1014_:
{
lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1016_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__0));
lean_inc(v_name_1012_);
v___x_1017_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1012_, v___y_1015_);
v___x_1018_ = lean_string_append(v___x_1016_, v___x_1017_);
lean_dec_ref(v___x_1017_);
v___x_1019_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__1));
v___x_1020_ = lean_string_append(v___x_1018_, v___x_1019_);
v___x_1021_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1021_, 0, v___x_1020_);
v___x_1022_ = l_Lean_MessageData_ofFormat(v___x_1021_);
v___x_1023_ = l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14(v_stx_1013_, v___x_1022_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_);
if (lean_ptr_tag(v___x_1023_) == 0)
{
lean_object* v_a_1024_; 
v_a_1024_ = lean_ctor_get(v___x_1023_, 0);
lean_inc(v_a_1024_);
lean_dec_ref_known(v___x_1023_, 1);
v_a_1006_ = v_a_1024_;
goto v___jp_1005_;
}
else
{
return v___x_1023_;
}
}
}
else
{
lean_object* v___x_1032_; 
v___x_1032_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1032_, 0, v_b_997_);
return v___x_1032_;
}
v___jp_1005_:
{
size_t v___x_1007_; size_t v___x_1008_; 
v___x_1007_ = ((size_t)1ULL);
v___x_1008_ = lean_usize_add(v_i_995_, v___x_1007_);
v_i_995_ = v___x_1008_;
v_b_997_ = v_a_1006_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___boxed(lean_object* v___x_1033_, lean_object* v_as_1034_, lean_object* v_i_1035_, lean_object* v_stop_1036_, lean_object* v_b_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_){
_start:
{
size_t v_i_boxed_1045_; size_t v_stop_boxed_1046_; lean_object* v_res_1047_; 
v_i_boxed_1045_ = lean_unbox_usize(v_i_1035_);
lean_dec(v_i_1035_);
v_stop_boxed_1046_ = lean_unbox_usize(v_stop_1036_);
lean_dec(v_stop_1036_);
v_res_1047_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(v___x_1033_, v_as_1034_, v_i_boxed_1045_, v_stop_boxed_1046_, v_b_1037_, v___y_1038_, v___y_1039_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_);
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec(v___y_1039_);
lean_dec_ref(v___y_1038_);
lean_dec_ref(v_as_1034_);
lean_dec(v___x_1033_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16(lean_object* v___x_1048_, lean_object* v_as_1049_, size_t v_i_1050_, size_t v_stop_1051_, lean_object* v_b_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_){
_start:
{
lean_object* v_a_1061_; uint8_t v___x_1065_; 
v___x_1065_ = lean_usize_dec_eq(v_i_1050_, v_stop_1051_);
if (v___x_1065_ == 0)
{
lean_object* v___x_1066_; lean_object* v_modifiers_1067_; lean_object* v_attrs_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; uint8_t v___x_1072_; 
v___x_1066_ = lean_array_uget_borrowed(v_as_1049_, v_i_1050_);
v_modifiers_1067_ = lean_ctor_get(v___x_1066_, 2);
v_attrs_1068_ = lean_ctor_get(v_modifiers_1067_, 2);
v___x_1069_ = lean_unsigned_to_nat(0u);
v___x_1070_ = lean_array_get_size(v_attrs_1068_);
v___x_1071_ = lean_box(0);
v___x_1072_ = lean_nat_dec_lt(v___x_1069_, v___x_1070_);
if (v___x_1072_ == 0)
{
v_a_1061_ = v___x_1071_;
goto v___jp_1060_;
}
else
{
size_t v___x_1073_; size_t v___x_1074_; lean_object* v___x_1075_; 
v___x_1073_ = ((size_t)0ULL);
v___x_1074_ = lean_usize_of_nat(v___x_1070_);
v___x_1075_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(v___x_1048_, v_attrs_1068_, v___x_1073_, v___x_1074_, v___x_1071_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_);
if (lean_ptr_tag(v___x_1075_) == 0)
{
lean_object* v_a_1076_; 
v_a_1076_ = lean_ctor_get(v___x_1075_, 0);
lean_inc(v_a_1076_);
lean_dec_ref_known(v___x_1075_, 1);
v_a_1061_ = v_a_1076_;
goto v___jp_1060_;
}
else
{
return v___x_1075_;
}
}
}
else
{
lean_object* v___x_1077_; 
v___x_1077_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1077_, 0, v_b_1052_);
return v___x_1077_;
}
v___jp_1060_:
{
size_t v___x_1062_; size_t v___x_1063_; 
v___x_1062_ = ((size_t)1ULL);
v___x_1063_ = lean_usize_add(v_i_1050_, v___x_1062_);
v_i_1050_ = v___x_1063_;
v_b_1052_ = v_a_1061_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16___boxed(lean_object* v___x_1078_, lean_object* v_as_1079_, lean_object* v_i_1080_, lean_object* v_stop_1081_, lean_object* v_b_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
size_t v_i_boxed_1090_; size_t v_stop_boxed_1091_; lean_object* v_res_1092_; 
v_i_boxed_1090_ = lean_unbox_usize(v_i_1080_);
lean_dec(v_i_1080_);
v_stop_boxed_1091_ = lean_unbox_usize(v_stop_1081_);
lean_dec(v_stop_1081_);
v_res_1092_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16(v___x_1078_, v_as_1079_, v_i_boxed_1090_, v_stop_boxed_1091_, v_b_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_);
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec_ref(v_as_1079_);
lean_dec(v___x_1078_);
return v_res_1092_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1094_; lean_object* v___x_1095_; 
v___x_1094_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__3___closed__0));
v___x_1095_ = l_Lean_stringToMessageData(v___x_1094_);
return v___x_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__3(lean_object* v_snd_1096_, size_t v_sz_1097_, size_t v___x_1098_, lean_object* v_a_1099_, lean_object* v_fst_1100_, lean_object* v_fixedArgs_1101_, lean_object* v_fst_1102_, lean_object* v___x_1103_, lean_object* v___x_1104_, lean_object* v___x_1105_, lean_object* v_wfRel_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_){
_start:
{
lean_object* v___y_1115_; lean_object* v___y_1116_; lean_object* v___y_1117_; lean_object* v___y_1118_; lean_object* v___y_1119_; lean_object* v___y_1120_; lean_object* v___y_1121_; lean_object* v_a_1122_; lean_object* v___y_1133_; lean_object* v___y_1134_; lean_object* v___y_1135_; lean_object* v___y_1136_; lean_object* v___y_1137_; lean_object* v___y_1138_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v___y_1226_; lean_object* v___y_1227_; lean_object* v___y_1228_; lean_object* v___y_1229_; lean_object* v_toCold_1253_; lean_object* v_options_1254_; uint8_t v_hasTrace_1255_; 
v_toCold_1253_ = lean_ctor_get(v___y_1111_, 0);
v_options_1254_ = lean_ctor_get(v_toCold_1253_, 2);
v_hasTrace_1255_ = lean_ctor_get_uint8(v_options_1254_, sizeof(void*)*1);
if (v_hasTrace_1255_ == 0)
{
lean_dec(v___x_1105_);
v___y_1224_ = v___y_1107_;
v___y_1225_ = v___y_1108_;
v___y_1226_ = v___y_1109_;
v___y_1227_ = v___y_1110_;
v___y_1228_ = v___y_1111_;
v___y_1229_ = v___y_1112_;
goto v___jp_1223_;
}
else
{
lean_object* v_inheritedTraceOptions_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; uint8_t v___x_1259_; 
v_inheritedTraceOptions_1256_ = lean_ctor_get(v_toCold_1253_, 11);
v___x_1257_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__2___closed__1));
lean_inc(v___x_1105_);
v___x_1258_ = l_Lean_Name_append(v___x_1257_, v___x_1105_);
v___x_1259_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1256_, v_options_1254_, v___x_1258_);
lean_dec(v___x_1258_);
if (v___x_1259_ == 0)
{
lean_dec(v___x_1105_);
v___y_1224_ = v___y_1107_;
v___y_1225_ = v___y_1108_;
v___y_1226_ = v___y_1109_;
v___y_1227_ = v___y_1110_;
v___y_1228_ = v___y_1111_;
v___y_1229_ = v___y_1112_;
goto v___jp_1223_;
}
else
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; 
v___x_1260_ = lean_obj_once(&l_Lean_Elab_wfRecursion___lam__3___closed__1, &l_Lean_Elab_wfRecursion___lam__3___closed__1_once, _init_l_Lean_Elab_wfRecursion___lam__3___closed__1);
lean_inc_ref(v_wfRel_1106_);
v___x_1261_ = l_Lean_MessageData_ofExpr(v_wfRel_1106_);
v___x_1262_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1260_);
lean_ctor_set(v___x_1262_, 1, v___x_1261_);
v___x_1263_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v___x_1105_, v___x_1262_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
if (lean_ptr_tag(v___x_1263_) == 0)
{
lean_dec_ref_known(v___x_1263_, 1);
v___y_1224_ = v___y_1107_;
v___y_1225_ = v___y_1108_;
v___y_1226_ = v___y_1109_;
v___y_1227_ = v___y_1110_;
v___y_1228_ = v___y_1111_;
v___y_1229_ = v___y_1112_;
goto v___jp_1223_;
}
else
{
lean_object* v_a_1264_; lean_object* v___x_1266_; uint8_t v_isShared_1267_; uint8_t v_isSharedCheck_1271_; 
lean_dec_ref(v_wfRel_1106_);
lean_dec_ref(v___x_1103_);
lean_dec_ref(v_fst_1102_);
lean_dec_ref(v_fixedArgs_1101_);
lean_dec_ref(v_fst_1100_);
lean_dec_ref(v_a_1099_);
lean_dec_ref(v_snd_1096_);
v_a_1264_ = lean_ctor_get(v___x_1263_, 0);
v_isSharedCheck_1271_ = !lean_is_exclusive(v___x_1263_);
if (v_isSharedCheck_1271_ == 0)
{
v___x_1266_ = v___x_1263_;
v_isShared_1267_ = v_isSharedCheck_1271_;
goto v_resetjp_1265_;
}
else
{
lean_inc(v_a_1264_);
lean_dec(v___x_1263_);
v___x_1266_ = lean_box(0);
v_isShared_1267_ = v_isSharedCheck_1271_;
goto v_resetjp_1265_;
}
v_resetjp_1265_:
{
lean_object* v___x_1269_; 
if (v_isShared_1267_ == 0)
{
v___x_1269_ = v___x_1266_;
goto v_reusejp_1268_;
}
else
{
lean_object* v_reuseFailAlloc_1270_; 
v_reuseFailAlloc_1270_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1270_, 0, v_a_1264_);
v___x_1269_ = v_reuseFailAlloc_1270_;
goto v_reusejp_1268_;
}
v_reusejp_1268_:
{
return v___x_1269_;
}
}
}
}
}
v___jp_1114_:
{
lean_object* v___x_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1130_; 
v___x_1123_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v___y_1119_, v___y_1117_, v___y_1120_);
v_isSharedCheck_1130_ = !lean_is_exclusive(v___x_1123_);
if (v_isSharedCheck_1130_ == 0)
{
lean_object* v_unused_1131_; 
v_unused_1131_ = lean_ctor_get(v___x_1123_, 0);
lean_dec(v_unused_1131_);
v___x_1125_ = v___x_1123_;
v_isShared_1126_ = v_isSharedCheck_1130_;
goto v_resetjp_1124_;
}
else
{
lean_dec(v___x_1123_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1130_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v___x_1128_; 
if (v_isShared_1126_ == 0)
{
lean_ctor_set_tag(v___x_1125_, 1);
lean_ctor_set(v___x_1125_, 0, v_a_1122_);
v___x_1128_ = v___x_1125_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v_a_1122_);
v___x_1128_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
return v___x_1128_;
}
}
}
v___jp_1132_:
{
lean_object* v___x_1139_; lean_object* v_env_1140_; lean_object* v___x_1141_; 
v___x_1139_ = lean_st_ref_get(v___y_1138_);
v_env_1140_ = lean_ctor_get(v___x_1139_, 0);
lean_inc_ref(v_env_1140_);
lean_dec(v___x_1139_);
v___x_1141_ = l_Lean_Elab_addAsAxiom___redArg(v_snd_1096_, v___y_1137_, v___y_1138_);
if (lean_ptr_tag(v___x_1141_) == 0)
{
lean_object* v___x_1142_; lean_object* v___x_1143_; 
lean_dec_ref_known(v___x_1141_, 1);
v___x_1142_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(v_sz_1097_, v___x_1098_, v_a_1099_);
lean_inc_ref(v_fst_1100_);
v___x_1143_ = l_Lean_Elab_WF_mkFix(v_fst_1100_, v_fixedArgs_1101_, v_fst_1102_, v_wfRel_1106_, v___x_1103_, v___x_1142_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
if (lean_ptr_tag(v___x_1143_) == 0)
{
lean_object* v_a_1144_; lean_object* v___x_1145_; 
v_a_1144_ = lean_ctor_get(v___x_1143_, 0);
lean_inc(v_a_1144_);
lean_dec_ref_known(v___x_1143_, 1);
v___x_1145_ = l_Lean_Elab_eraseRecAppSyntaxExpr(v_a_1144_, v___y_1137_, v___y_1138_);
if (lean_ptr_tag(v___x_1145_) == 0)
{
lean_object* v_a_1146_; lean_object* v___x_1147_; lean_object* v_env_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v_a_1146_ = lean_ctor_get(v___x_1145_, 0);
lean_inc(v_a_1146_);
lean_dec_ref_known(v___x_1145_, 1);
v___x_1147_ = lean_st_ref_get(v___y_1138_);
v_env_1148_ = lean_ctor_get(v___x_1147_, 0);
lean_inc_ref_n(v_env_1148_, 2);
lean_dec(v___x_1147_);
v___x_1149_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1140_, v___y_1136_, v___y_1138_);
lean_dec_ref(v___x_1149_);
v___x_1150_ = l_Lean_Meta_unfoldDeclsFrom(v_env_1148_, v_a_1146_, v___y_1137_, v___y_1138_);
if (lean_ptr_tag(v___x_1150_) == 0)
{
lean_object* v_a_1151_; lean_object* v___x_1153_; uint8_t v_isShared_1154_; uint8_t v_isSharedCheck_1211_; 
v_a_1151_ = lean_ctor_get(v___x_1150_, 0);
v_isSharedCheck_1211_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1211_ == 0)
{
v___x_1153_ = v___x_1150_;
v_isShared_1154_ = v_isSharedCheck_1211_;
goto v_resetjp_1152_;
}
else
{
lean_inc(v_a_1151_);
lean_dec(v___x_1150_);
v___x_1153_ = lean_box(0);
v_isShared_1154_ = v_isSharedCheck_1211_;
goto v_resetjp_1152_;
}
v_resetjp_1152_:
{
lean_object* v___x_1155_; lean_object* v_env_1156_; lean_object* v_nextMacroScope_1157_; lean_object* v_ngen_1158_; lean_object* v_auxDeclNGen_1159_; lean_object* v_traceState_1160_; lean_object* v_recordedDeps_1161_; lean_object* v_messages_1162_; lean_object* v_infoState_1163_; lean_object* v_snapshotTasks_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1209_; 
v___x_1155_ = lean_st_ref_take(v___y_1138_);
v_env_1156_ = lean_ctor_get(v___x_1155_, 0);
v_nextMacroScope_1157_ = lean_ctor_get(v___x_1155_, 1);
v_ngen_1158_ = lean_ctor_get(v___x_1155_, 2);
v_auxDeclNGen_1159_ = lean_ctor_get(v___x_1155_, 3);
v_traceState_1160_ = lean_ctor_get(v___x_1155_, 4);
v_recordedDeps_1161_ = lean_ctor_get(v___x_1155_, 6);
v_messages_1162_ = lean_ctor_get(v___x_1155_, 7);
v_infoState_1163_ = lean_ctor_get(v___x_1155_, 8);
v_snapshotTasks_1164_ = lean_ctor_get(v___x_1155_, 9);
v_isSharedCheck_1209_ = !lean_is_exclusive(v___x_1155_);
if (v_isSharedCheck_1209_ == 0)
{
lean_object* v_unused_1210_; 
v_unused_1210_ = lean_ctor_get(v___x_1155_, 5);
lean_dec(v_unused_1210_);
v___x_1166_ = v___x_1155_;
v_isShared_1167_ = v_isSharedCheck_1209_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_snapshotTasks_1164_);
lean_inc(v_infoState_1163_);
lean_inc(v_messages_1162_);
lean_inc(v_recordedDeps_1161_);
lean_inc(v_traceState_1160_);
lean_inc(v_auxDeclNGen_1159_);
lean_inc(v_ngen_1158_);
lean_inc(v_nextMacroScope_1157_);
lean_inc(v_env_1156_);
lean_dec(v___x_1155_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1209_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1171_; 
v___x_1168_ = l_Lean_copyExtraModUses(v_env_1148_, v_env_1156_);
lean_dec_ref(v_env_1148_);
v___x_1169_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1);
if (v_isShared_1167_ == 0)
{
lean_ctor_set(v___x_1166_, 5, v___x_1169_);
lean_ctor_set(v___x_1166_, 0, v___x_1168_);
v___x_1171_ = v___x_1166_;
goto v_reusejp_1170_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v___x_1168_);
lean_ctor_set(v_reuseFailAlloc_1208_, 1, v_nextMacroScope_1157_);
lean_ctor_set(v_reuseFailAlloc_1208_, 2, v_ngen_1158_);
lean_ctor_set(v_reuseFailAlloc_1208_, 3, v_auxDeclNGen_1159_);
lean_ctor_set(v_reuseFailAlloc_1208_, 4, v_traceState_1160_);
lean_ctor_set(v_reuseFailAlloc_1208_, 5, v___x_1169_);
lean_ctor_set(v_reuseFailAlloc_1208_, 6, v_recordedDeps_1161_);
lean_ctor_set(v_reuseFailAlloc_1208_, 7, v_messages_1162_);
lean_ctor_set(v_reuseFailAlloc_1208_, 8, v_infoState_1163_);
lean_ctor_set(v_reuseFailAlloc_1208_, 9, v_snapshotTasks_1164_);
v___x_1171_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1170_;
}
v_reusejp_1170_:
{
lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v_mctx_1174_; lean_object* v_zetaDeltaFVarIds_1175_; lean_object* v_postponed_1176_; lean_object* v_diag_1177_; lean_object* v___x_1179_; uint8_t v_isShared_1180_; uint8_t v_isSharedCheck_1206_; 
v___x_1172_ = lean_st_ref_put(v___y_1138_, v___x_1171_);
v___x_1173_ = lean_st_ref_take(v___y_1136_);
v_mctx_1174_ = lean_ctor_get(v___x_1173_, 0);
v_zetaDeltaFVarIds_1175_ = lean_ctor_get(v___x_1173_, 2);
v_postponed_1176_ = lean_ctor_get(v___x_1173_, 3);
v_diag_1177_ = lean_ctor_get(v___x_1173_, 4);
v_isSharedCheck_1206_ = !lean_is_exclusive(v___x_1173_);
if (v_isSharedCheck_1206_ == 0)
{
lean_object* v_unused_1207_; 
v_unused_1207_ = lean_ctor_get(v___x_1173_, 1);
lean_dec(v_unused_1207_);
v___x_1179_ = v___x_1173_;
v_isShared_1180_ = v_isSharedCheck_1206_;
goto v_resetjp_1178_;
}
else
{
lean_inc(v_diag_1177_);
lean_inc(v_postponed_1176_);
lean_inc(v_zetaDeltaFVarIds_1175_);
lean_inc(v_mctx_1174_);
lean_dec(v___x_1173_);
v___x_1179_ = lean_box(0);
v_isShared_1180_ = v_isSharedCheck_1206_;
goto v_resetjp_1178_;
}
v_resetjp_1178_:
{
lean_object* v___x_1181_; lean_object* v___x_1183_; 
v___x_1181_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6);
if (v_isShared_1180_ == 0)
{
lean_ctor_set(v___x_1179_, 1, v___x_1181_);
v___x_1183_ = v___x_1179_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v_mctx_1174_);
lean_ctor_set(v_reuseFailAlloc_1205_, 1, v___x_1181_);
lean_ctor_set(v_reuseFailAlloc_1205_, 2, v_zetaDeltaFVarIds_1175_);
lean_ctor_set(v_reuseFailAlloc_1205_, 3, v_postponed_1176_);
lean_ctor_set(v_reuseFailAlloc_1205_, 4, v_diag_1177_);
v___x_1183_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
lean_object* v___x_1184_; lean_object* v_ref_1185_; uint8_t v_kind_1186_; lean_object* v_levelParams_1187_; lean_object* v_modifiers_1188_; lean_object* v_declName_1189_; lean_object* v_binders_1190_; lean_object* v_numSectionVars_1191_; lean_object* v_type_1192_; lean_object* v_termination_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1203_; 
v___x_1184_ = lean_st_ref_put(v___y_1136_, v___x_1183_);
v_ref_1185_ = lean_ctor_get(v_fst_1100_, 0);
v_kind_1186_ = lean_ctor_get_uint8(v_fst_1100_, sizeof(void*)*9);
v_levelParams_1187_ = lean_ctor_get(v_fst_1100_, 1);
v_modifiers_1188_ = lean_ctor_get(v_fst_1100_, 2);
v_declName_1189_ = lean_ctor_get(v_fst_1100_, 3);
v_binders_1190_ = lean_ctor_get(v_fst_1100_, 4);
v_numSectionVars_1191_ = lean_ctor_get(v_fst_1100_, 5);
v_type_1192_ = lean_ctor_get(v_fst_1100_, 6);
v_termination_1193_ = lean_ctor_get(v_fst_1100_, 8);
v_isSharedCheck_1203_ = !lean_is_exclusive(v_fst_1100_);
if (v_isSharedCheck_1203_ == 0)
{
lean_object* v_unused_1204_; 
v_unused_1204_ = lean_ctor_get(v_fst_1100_, 7);
lean_dec(v_unused_1204_);
v___x_1195_ = v_fst_1100_;
v_isShared_1196_ = v_isSharedCheck_1203_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_termination_1193_);
lean_inc(v_type_1192_);
lean_inc(v_numSectionVars_1191_);
lean_inc(v_binders_1190_);
lean_inc(v_declName_1189_);
lean_inc(v_modifiers_1188_);
lean_inc(v_levelParams_1187_);
lean_inc(v_ref_1185_);
lean_dec(v_fst_1100_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1203_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1198_; 
if (v_isShared_1196_ == 0)
{
lean_ctor_set(v___x_1195_, 7, v_a_1151_);
v___x_1198_ = v___x_1195_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v_ref_1185_);
lean_ctor_set(v_reuseFailAlloc_1202_, 1, v_levelParams_1187_);
lean_ctor_set(v_reuseFailAlloc_1202_, 2, v_modifiers_1188_);
lean_ctor_set(v_reuseFailAlloc_1202_, 3, v_declName_1189_);
lean_ctor_set(v_reuseFailAlloc_1202_, 4, v_binders_1190_);
lean_ctor_set(v_reuseFailAlloc_1202_, 5, v_numSectionVars_1191_);
lean_ctor_set(v_reuseFailAlloc_1202_, 6, v_type_1192_);
lean_ctor_set(v_reuseFailAlloc_1202_, 7, v_a_1151_);
lean_ctor_set(v_reuseFailAlloc_1202_, 8, v_termination_1193_);
lean_ctor_set_uint8(v_reuseFailAlloc_1202_, sizeof(void*)*9, v_kind_1186_);
v___x_1198_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
lean_object* v___x_1200_; 
if (v_isShared_1154_ == 0)
{
lean_ctor_set(v___x_1153_, 0, v___x_1198_);
v___x_1200_ = v___x_1153_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1201_; 
v_reuseFailAlloc_1201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1201_, 0, v___x_1198_);
v___x_1200_ = v_reuseFailAlloc_1201_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
return v___x_1200_;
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
lean_object* v_a_1212_; lean_object* v___x_1214_; uint8_t v_isShared_1215_; uint8_t v_isSharedCheck_1219_; 
lean_dec_ref(v_env_1148_);
lean_dec_ref(v_fst_1100_);
v_a_1212_ = lean_ctor_get(v___x_1150_, 0);
v_isSharedCheck_1219_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1219_ == 0)
{
v___x_1214_ = v___x_1150_;
v_isShared_1215_ = v_isSharedCheck_1219_;
goto v_resetjp_1213_;
}
else
{
lean_inc(v_a_1212_);
lean_dec(v___x_1150_);
v___x_1214_ = lean_box(0);
v_isShared_1215_ = v_isSharedCheck_1219_;
goto v_resetjp_1213_;
}
v_resetjp_1213_:
{
lean_object* v___x_1217_; 
if (v_isShared_1215_ == 0)
{
v___x_1217_ = v___x_1214_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1218_; 
v_reuseFailAlloc_1218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1218_, 0, v_a_1212_);
v___x_1217_ = v_reuseFailAlloc_1218_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
return v___x_1217_;
}
}
}
}
else
{
lean_object* v_a_1220_; 
lean_dec_ref(v_fst_1100_);
v_a_1220_ = lean_ctor_get(v___x_1145_, 0);
lean_inc(v_a_1220_);
lean_dec_ref_known(v___x_1145_, 1);
v___y_1115_ = v___y_1135_;
v___y_1116_ = v___y_1134_;
v___y_1117_ = v___y_1136_;
v___y_1118_ = v___y_1137_;
v___y_1119_ = v_env_1140_;
v___y_1120_ = v___y_1138_;
v___y_1121_ = v___y_1133_;
v_a_1122_ = v_a_1220_;
goto v___jp_1114_;
}
}
else
{
lean_object* v_a_1221_; 
lean_dec_ref(v_fst_1100_);
v_a_1221_ = lean_ctor_get(v___x_1143_, 0);
lean_inc(v_a_1221_);
lean_dec_ref_known(v___x_1143_, 1);
v___y_1115_ = v___y_1135_;
v___y_1116_ = v___y_1134_;
v___y_1117_ = v___y_1136_;
v___y_1118_ = v___y_1137_;
v___y_1119_ = v_env_1140_;
v___y_1120_ = v___y_1138_;
v___y_1121_ = v___y_1133_;
v_a_1122_ = v_a_1221_;
goto v___jp_1114_;
}
}
else
{
lean_object* v_a_1222_; 
lean_dec_ref(v_wfRel_1106_);
lean_dec_ref(v___x_1103_);
lean_dec_ref(v_fst_1102_);
lean_dec_ref(v_fixedArgs_1101_);
lean_dec_ref(v_fst_1100_);
lean_dec_ref(v_a_1099_);
v_a_1222_ = lean_ctor_get(v___x_1141_, 0);
lean_inc(v_a_1222_);
lean_dec_ref_known(v___x_1141_, 1);
v___y_1115_ = v___y_1135_;
v___y_1116_ = v___y_1134_;
v___y_1117_ = v___y_1136_;
v___y_1118_ = v___y_1137_;
v___y_1119_ = v_env_1140_;
v___y_1120_ = v___y_1138_;
v___y_1121_ = v___y_1133_;
v_a_1122_ = v_a_1222_;
goto v___jp_1114_;
}
}
v___jp_1223_:
{
lean_object* v___x_1230_; 
lean_inc_ref(v_wfRel_1106_);
v___x_1230_ = l_Lean_Elab_WF_isNatLtWF(v_wfRel_1106_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_);
if (lean_ptr_tag(v___x_1230_) == 0)
{
lean_object* v_a_1231_; 
v_a_1231_ = lean_ctor_get(v___x_1230_, 0);
lean_inc(v_a_1231_);
lean_dec_ref_known(v___x_1230_, 1);
if (!lean_is_scalar(v_a_1231_))
{
lean_dec_ref_known(v_a_1231_, 1);
v___y_1133_ = v___y_1224_;
v___y_1134_ = v___y_1225_;
v___y_1135_ = v___y_1226_;
v___y_1136_ = v___y_1227_;
v___y_1137_ = v___y_1228_;
v___y_1138_ = v___y_1229_;
goto v___jp_1132_;
}
else
{
lean_object* v___x_1232_; lean_object* v___x_1233_; uint8_t v___x_1234_; 
v___x_1232_ = lean_unsigned_to_nat(0u);
v___x_1233_ = lean_array_get_size(v_a_1099_);
v___x_1234_ = lean_nat_dec_lt(v___x_1232_, v___x_1233_);
if (v___x_1234_ == 0)
{
v___y_1133_ = v___y_1224_;
v___y_1134_ = v___y_1225_;
v___y_1135_ = v___y_1226_;
v___y_1136_ = v___y_1227_;
v___y_1137_ = v___y_1228_;
v___y_1138_ = v___y_1229_;
goto v___jp_1132_;
}
else
{
size_t v___x_1235_; lean_object* v___x_1236_; 
v___x_1235_ = lean_usize_of_nat(v___x_1233_);
v___x_1236_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16(v___x_1233_, v_a_1099_, v___x_1098_, v___x_1235_, v___x_1104_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_);
if (lean_ptr_tag(v___x_1236_) == 0)
{
lean_dec_ref_known(v___x_1236_, 1);
v___y_1133_ = v___y_1224_;
v___y_1134_ = v___y_1225_;
v___y_1135_ = v___y_1226_;
v___y_1136_ = v___y_1227_;
v___y_1137_ = v___y_1228_;
v___y_1138_ = v___y_1229_;
goto v___jp_1132_;
}
else
{
lean_object* v_a_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1244_; 
lean_dec_ref(v_wfRel_1106_);
lean_dec_ref(v___x_1103_);
lean_dec_ref(v_fst_1102_);
lean_dec_ref(v_fixedArgs_1101_);
lean_dec_ref(v_fst_1100_);
lean_dec_ref(v_a_1099_);
lean_dec_ref(v_snd_1096_);
v_a_1237_ = lean_ctor_get(v___x_1236_, 0);
v_isSharedCheck_1244_ = !lean_is_exclusive(v___x_1236_);
if (v_isSharedCheck_1244_ == 0)
{
v___x_1239_ = v___x_1236_;
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_a_1237_);
lean_dec(v___x_1236_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1244_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v___x_1242_; 
if (v_isShared_1240_ == 0)
{
v___x_1242_ = v___x_1239_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v_a_1237_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
return v___x_1242_;
}
}
}
}
}
}
else
{
lean_object* v_a_1245_; lean_object* v___x_1247_; uint8_t v_isShared_1248_; uint8_t v_isSharedCheck_1252_; 
lean_dec_ref(v_wfRel_1106_);
lean_dec_ref(v___x_1103_);
lean_dec_ref(v_fst_1102_);
lean_dec_ref(v_fixedArgs_1101_);
lean_dec_ref(v_fst_1100_);
lean_dec_ref(v_a_1099_);
lean_dec_ref(v_snd_1096_);
v_a_1245_ = lean_ctor_get(v___x_1230_, 0);
v_isSharedCheck_1252_ = !lean_is_exclusive(v___x_1230_);
if (v_isSharedCheck_1252_ == 0)
{
v___x_1247_ = v___x_1230_;
v_isShared_1248_ = v_isSharedCheck_1252_;
goto v_resetjp_1246_;
}
else
{
lean_inc(v_a_1245_);
lean_dec(v___x_1230_);
v___x_1247_ = lean_box(0);
v_isShared_1248_ = v_isSharedCheck_1252_;
goto v_resetjp_1246_;
}
v_resetjp_1246_:
{
lean_object* v___x_1250_; 
if (v_isShared_1248_ == 0)
{
v___x_1250_ = v___x_1247_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v_a_1245_);
v___x_1250_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
return v___x_1250_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__3___boxed(lean_object** _args){
lean_object* v_snd_1272_ = _args[0];
lean_object* v_sz_1273_ = _args[1];
lean_object* v___x_1274_ = _args[2];
lean_object* v_a_1275_ = _args[3];
lean_object* v_fst_1276_ = _args[4];
lean_object* v_fixedArgs_1277_ = _args[5];
lean_object* v_fst_1278_ = _args[6];
lean_object* v___x_1279_ = _args[7];
lean_object* v___x_1280_ = _args[8];
lean_object* v___x_1281_ = _args[9];
lean_object* v_wfRel_1282_ = _args[10];
lean_object* v___y_1283_ = _args[11];
lean_object* v___y_1284_ = _args[12];
lean_object* v___y_1285_ = _args[13];
lean_object* v___y_1286_ = _args[14];
lean_object* v___y_1287_ = _args[15];
lean_object* v___y_1288_ = _args[16];
lean_object* v___y_1289_ = _args[17];
_start:
{
size_t v_sz_boxed_1290_; size_t v___x_41758__boxed_1291_; lean_object* v_res_1292_; 
v_sz_boxed_1290_ = lean_unbox_usize(v_sz_1273_);
lean_dec(v_sz_1273_);
v___x_41758__boxed_1291_ = lean_unbox_usize(v___x_1274_);
lean_dec(v___x_1274_);
v_res_1292_ = l_Lean_Elab_wfRecursion___lam__3(v_snd_1272_, v_sz_boxed_1290_, v___x_41758__boxed_1291_, v_a_1275_, v_fst_1276_, v_fixedArgs_1277_, v_fst_1278_, v___x_1279_, v___x_1280_, v___x_1281_, v_wfRel_1282_, v___y_1283_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_);
lean_dec(v___y_1288_);
lean_dec_ref(v___y_1287_);
lean_dec(v___y_1286_);
lean_dec_ref(v___y_1285_);
lean_dec(v___y_1284_);
lean_dec_ref(v___y_1283_);
return v_res_1292_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(size_t v_sz_1293_, size_t v_i_1294_, lean_object* v_bs_1295_){
_start:
{
uint8_t v___x_1296_; 
v___x_1296_ = lean_usize_dec_lt(v_i_1294_, v_sz_1293_);
if (v___x_1296_ == 0)
{
return v_bs_1295_;
}
else
{
lean_object* v_v_1297_; lean_object* v_declName_1298_; lean_object* v___x_1299_; lean_object* v_bs_x27_1300_; size_t v___x_1301_; size_t v___x_1302_; lean_object* v___x_1303_; 
v_v_1297_ = lean_array_uget_borrowed(v_bs_1295_, v_i_1294_);
v_declName_1298_ = lean_ctor_get(v_v_1297_, 3);
lean_inc(v_declName_1298_);
v___x_1299_ = lean_unsigned_to_nat(0u);
v_bs_x27_1300_ = lean_array_uset(v_bs_1295_, v_i_1294_, v___x_1299_);
v___x_1301_ = ((size_t)1ULL);
v___x_1302_ = lean_usize_add(v_i_1294_, v___x_1301_);
v___x_1303_ = lean_array_uset(v_bs_x27_1300_, v_i_1294_, v_declName_1298_);
v_i_1294_ = v___x_1302_;
v_bs_1295_ = v___x_1303_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9___boxed(lean_object* v_sz_1305_, lean_object* v_i_1306_, lean_object* v_bs_1307_){
_start:
{
size_t v_sz_boxed_1308_; size_t v_i_boxed_1309_; lean_object* v_res_1310_; 
v_sz_boxed_1308_ = lean_unbox_usize(v_sz_1305_);
lean_dec(v_sz_1305_);
v_i_boxed_1309_ = lean_unbox_usize(v_i_1306_);
lean_dec(v_i_1306_);
v_res_1310_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(v_sz_boxed_1308_, v_i_boxed_1309_, v_bs_1307_);
return v_res_1310_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___lam__4___closed__1(void){
_start:
{
lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1312_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__4___closed__0));
v___x_1313_ = l_Lean_stringToMessageData(v___x_1312_);
return v___x_1313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__4(size_t v_sz_1314_, size_t v___x_1315_, lean_object* v_a_1316_, lean_object* v_snd_1317_, lean_object* v_fst_1318_, lean_object* v_fst_1319_, lean_object* v___x_1320_, lean_object* v___x_1321_, lean_object* v_declName_1322_, lean_object* v_fst_1323_, lean_object* v_wf_1324_, lean_object* v_fixedArgs_1325_, lean_object* v_type_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_){
_start:
{
lean_object* v___x_1334_; 
v___x_1334_ = l_Lean_Meta_whnfForall(v_type_1326_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_);
if (lean_ptr_tag(v___x_1334_) == 0)
{
lean_object* v_a_1335_; lean_object* v___y_1337_; lean_object* v___y_1338_; lean_object* v___y_1339_; lean_object* v___y_1340_; lean_object* v___y_1341_; lean_object* v___y_1342_; uint8_t v___x_1349_; 
v_a_1335_ = lean_ctor_get(v___x_1334_, 0);
lean_inc(v_a_1335_);
lean_dec_ref_known(v___x_1334_, 1);
v___x_1349_ = l_Lean_Expr_isForall(v_a_1335_);
if (v___x_1349_ == 0)
{
lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v_a_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1361_; 
lean_dec_ref(v_fixedArgs_1325_);
lean_dec_ref(v_wf_1324_);
lean_dec_ref(v_fst_1323_);
lean_dec(v_declName_1322_);
lean_dec(v___x_1321_);
lean_dec_ref(v_fst_1319_);
lean_dec_ref(v_fst_1318_);
lean_dec_ref(v_snd_1317_);
lean_dec_ref(v_a_1316_);
v___x_1350_ = lean_obj_once(&l_Lean_Elab_wfRecursion___lam__4___closed__1, &l_Lean_Elab_wfRecursion___lam__4___closed__1_once, _init_l_Lean_Elab_wfRecursion___lam__4___closed__1);
v___x_1351_ = l_Lean_MessageData_ofExpr(v_a_1335_);
v___x_1352_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1352_, 0, v___x_1350_);
lean_ctor_set(v___x_1352_, 1, v___x_1351_);
v___x_1353_ = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v___x_1352_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_);
v_a_1354_ = lean_ctor_get(v___x_1353_, 0);
v_isSharedCheck_1361_ = !lean_is_exclusive(v___x_1353_);
if (v_isSharedCheck_1361_ == 0)
{
v___x_1356_ = v___x_1353_;
v_isShared_1357_ = v_isSharedCheck_1361_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_a_1354_);
lean_dec(v___x_1353_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1361_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
lean_object* v___x_1359_; 
if (v_isShared_1357_ == 0)
{
v___x_1359_ = v___x_1356_;
goto v_reusejp_1358_;
}
else
{
lean_object* v_reuseFailAlloc_1360_; 
v_reuseFailAlloc_1360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1360_, 0, v_a_1354_);
v___x_1359_ = v_reuseFailAlloc_1360_;
goto v_reusejp_1358_;
}
v_reusejp_1358_:
{
return v___x_1359_;
}
}
}
else
{
v___y_1337_ = v___y_1327_;
v___y_1338_ = v___y_1328_;
v___y_1339_ = v___y_1329_;
v___y_1340_ = v___y_1330_;
v___y_1341_ = v___y_1331_;
v___y_1342_ = v___y_1332_;
goto v___jp_1336_;
}
v___jp_1336_:
{
lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___f_1347_; lean_object* v___x_1348_; 
v___x_1343_ = l_Lean_Expr_bindingDomain_x21(v_a_1335_);
lean_dec(v_a_1335_);
lean_inc_ref(v_a_1316_);
v___x_1344_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(v_sz_1314_, v___x_1315_, v_a_1316_);
v___x_1345_ = lean_box_usize(v_sz_1314_);
v___x_1346_ = lean_box_usize(v___x_1315_);
lean_inc_ref(v___x_1344_);
lean_inc_ref(v_fst_1319_);
lean_inc_ref(v_fixedArgs_1325_);
v___f_1347_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__3___boxed), 18, 10);
lean_closure_set(v___f_1347_, 0, v_snd_1317_);
lean_closure_set(v___f_1347_, 1, v___x_1345_);
lean_closure_set(v___f_1347_, 2, v___x_1346_);
lean_closure_set(v___f_1347_, 3, v_a_1316_);
lean_closure_set(v___f_1347_, 4, v_fst_1318_);
lean_closure_set(v___f_1347_, 5, v_fixedArgs_1325_);
lean_closure_set(v___f_1347_, 6, v_fst_1319_);
lean_closure_set(v___f_1347_, 7, v___x_1344_);
lean_closure_set(v___f_1347_, 8, v___x_1320_);
lean_closure_set(v___f_1347_, 9, v___x_1321_);
v___x_1348_ = l_Lean_Elab_WF_elabWFRel___redArg(v___x_1344_, v_declName_1322_, v_fst_1323_, v_fixedArgs_1325_, v_fst_1319_, v___x_1343_, v_wf_1324_, v___f_1347_, v___y_1337_, v___y_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_);
return v___x_1348_;
}
}
else
{
lean_object* v_a_1362_; lean_object* v___x_1364_; uint8_t v_isShared_1365_; uint8_t v_isSharedCheck_1369_; 
lean_dec_ref(v_fixedArgs_1325_);
lean_dec_ref(v_wf_1324_);
lean_dec_ref(v_fst_1323_);
lean_dec(v_declName_1322_);
lean_dec(v___x_1321_);
lean_dec_ref(v_fst_1319_);
lean_dec_ref(v_fst_1318_);
lean_dec_ref(v_snd_1317_);
lean_dec_ref(v_a_1316_);
v_a_1362_ = lean_ctor_get(v___x_1334_, 0);
v_isSharedCheck_1369_ = !lean_is_exclusive(v___x_1334_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1364_ = v___x_1334_;
v_isShared_1365_ = v_isSharedCheck_1369_;
goto v_resetjp_1363_;
}
else
{
lean_inc(v_a_1362_);
lean_dec(v___x_1334_);
v___x_1364_ = lean_box(0);
v_isShared_1365_ = v_isSharedCheck_1369_;
goto v_resetjp_1363_;
}
v_resetjp_1363_:
{
lean_object* v___x_1367_; 
if (v_isShared_1365_ == 0)
{
v___x_1367_ = v___x_1364_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v_a_1362_);
v___x_1367_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
return v___x_1367_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__4___boxed(lean_object** _args){
lean_object* v_sz_1370_ = _args[0];
lean_object* v___x_1371_ = _args[1];
lean_object* v_a_1372_ = _args[2];
lean_object* v_snd_1373_ = _args[3];
lean_object* v_fst_1374_ = _args[4];
lean_object* v_fst_1375_ = _args[5];
lean_object* v___x_1376_ = _args[6];
lean_object* v___x_1377_ = _args[7];
lean_object* v_declName_1378_ = _args[8];
lean_object* v_fst_1379_ = _args[9];
lean_object* v_wf_1380_ = _args[10];
lean_object* v_fixedArgs_1381_ = _args[11];
lean_object* v_type_1382_ = _args[12];
lean_object* v___y_1383_ = _args[13];
lean_object* v___y_1384_ = _args[14];
lean_object* v___y_1385_ = _args[15];
lean_object* v___y_1386_ = _args[16];
lean_object* v___y_1387_ = _args[17];
lean_object* v___y_1388_ = _args[18];
lean_object* v___y_1389_ = _args[19];
_start:
{
size_t v_sz_boxed_1390_; size_t v___x_42091__boxed_1391_; lean_object* v_res_1392_; 
v_sz_boxed_1390_ = lean_unbox_usize(v_sz_1370_);
lean_dec(v_sz_1370_);
v___x_42091__boxed_1391_ = lean_unbox_usize(v___x_1371_);
lean_dec(v___x_1371_);
v_res_1392_ = l_Lean_Elab_wfRecursion___lam__4(v_sz_boxed_1390_, v___x_42091__boxed_1391_, v_a_1372_, v_snd_1373_, v_fst_1374_, v_fst_1375_, v___x_1376_, v___x_1377_, v_declName_1378_, v_fst_1379_, v_wf_1380_, v_fixedArgs_1381_, v_type_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
lean_dec(v___y_1384_);
lean_dec_ref(v___y_1383_);
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__5(lean_object* v_a_1393_, lean_object* v_fst_1394_, lean_object* v_fst_1395_, lean_object* v_fst_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_){
_start:
{
lean_object* v___x_1404_; 
v___x_1404_ = l_Lean_Elab_WF_guessLex(v_a_1393_, v_fst_1394_, v_fst_1395_, v_fst_1396_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_);
return v___x_1404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__5___boxed(lean_object* v_a_1405_, lean_object* v_fst_1406_, lean_object* v_fst_1407_, lean_object* v_fst_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_){
_start:
{
lean_object* v_res_1416_; 
v_res_1416_ = l_Lean_Elab_wfRecursion___lam__5(v_a_1405_, v_fst_1406_, v_fst_1407_, v_fst_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_);
lean_dec(v___y_1414_);
lean_dec_ref(v___y_1413_);
lean_dec(v___y_1412_);
lean_dec_ref(v___y_1411_);
lean_dec(v___y_1410_);
lean_dec_ref(v___y_1409_);
return v_res_1416_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(lean_object* v_env_1417_, lean_object* v_x_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_){
_start:
{
lean_object* v___x_1426_; lean_object* v_env_1427_; lean_object* v_a_1429_; lean_object* v___x_1439_; lean_object* v___x_1440_; 
v___x_1426_ = lean_st_ref_get(v___y_1424_);
v_env_1427_ = lean_ctor_get(v___x_1426_, 0);
lean_inc_ref(v_env_1427_);
lean_dec(v___x_1426_);
v___x_1439_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1417_, v___y_1422_, v___y_1424_);
lean_dec_ref(v___x_1439_);
lean_inc(v___y_1424_);
lean_inc_ref(v___y_1423_);
lean_inc(v___y_1422_);
lean_inc_ref(v___y_1421_);
lean_inc(v___y_1420_);
lean_inc_ref(v___y_1419_);
v___x_1440_ = lean_apply_7(v_x_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, lean_box(0));
if (lean_ptr_tag(v___x_1440_) == 0)
{
lean_object* v_a_1441_; lean_object* v___x_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1449_; 
v_a_1441_ = lean_ctor_get(v___x_1440_, 0);
lean_inc(v_a_1441_);
lean_dec_ref_known(v___x_1440_, 1);
v___x_1442_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1427_, v___y_1422_, v___y_1424_);
v_isSharedCheck_1449_ = !lean_is_exclusive(v___x_1442_);
if (v_isSharedCheck_1449_ == 0)
{
lean_object* v_unused_1450_; 
v_unused_1450_ = lean_ctor_get(v___x_1442_, 0);
lean_dec(v_unused_1450_);
v___x_1444_ = v___x_1442_;
v_isShared_1445_ = v_isSharedCheck_1449_;
goto v_resetjp_1443_;
}
else
{
lean_dec(v___x_1442_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1449_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v___x_1447_; 
if (v_isShared_1445_ == 0)
{
lean_ctor_set(v___x_1444_, 0, v_a_1441_);
v___x_1447_ = v___x_1444_;
goto v_reusejp_1446_;
}
else
{
lean_object* v_reuseFailAlloc_1448_; 
v_reuseFailAlloc_1448_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1448_, 0, v_a_1441_);
v___x_1447_ = v_reuseFailAlloc_1448_;
goto v_reusejp_1446_;
}
v_reusejp_1446_:
{
return v___x_1447_;
}
}
}
else
{
lean_object* v_a_1451_; 
v_a_1451_ = lean_ctor_get(v___x_1440_, 0);
lean_inc(v_a_1451_);
lean_dec_ref_known(v___x_1440_, 1);
v_a_1429_ = v_a_1451_;
goto v___jp_1428_;
}
v___jp_1428_:
{
lean_object* v___x_1430_; lean_object* v___x_1432_; uint8_t v_isShared_1433_; uint8_t v_isSharedCheck_1437_; 
v___x_1430_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1427_, v___y_1422_, v___y_1424_);
v_isSharedCheck_1437_ = !lean_is_exclusive(v___x_1430_);
if (v_isSharedCheck_1437_ == 0)
{
lean_object* v_unused_1438_; 
v_unused_1438_ = lean_ctor_get(v___x_1430_, 0);
lean_dec(v_unused_1438_);
v___x_1432_ = v___x_1430_;
v_isShared_1433_ = v_isSharedCheck_1437_;
goto v_resetjp_1431_;
}
else
{
lean_dec(v___x_1430_);
v___x_1432_ = lean_box(0);
v_isShared_1433_ = v_isSharedCheck_1437_;
goto v_resetjp_1431_;
}
v_resetjp_1431_:
{
lean_object* v___x_1435_; 
if (v_isShared_1433_ == 0)
{
lean_ctor_set_tag(v___x_1432_, 1);
lean_ctor_set(v___x_1432_, 0, v_a_1429_);
v___x_1435_ = v___x_1432_;
goto v_reusejp_1434_;
}
else
{
lean_object* v_reuseFailAlloc_1436_; 
v_reuseFailAlloc_1436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1436_, 0, v_a_1429_);
v___x_1435_ = v_reuseFailAlloc_1436_;
goto v_reusejp_1434_;
}
v_reusejp_1434_:
{
return v___x_1435_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg___boxed(lean_object* v_env_1452_, lean_object* v_x_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v_env_1452_, v_x_1453_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_);
lean_dec(v___y_1459_);
lean_dec_ref(v___y_1458_);
lean_dec(v___y_1457_);
lean_dec_ref(v___y_1456_);
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg(size_t v_sz_1462_, size_t v_i_1463_, lean_object* v_bs_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_){
_start:
{
uint8_t v___x_1470_; 
v___x_1470_ = lean_usize_dec_lt(v_i_1463_, v_sz_1462_);
if (v___x_1470_ == 0)
{
lean_object* v___x_1471_; 
v___x_1471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1471_, 0, v_bs_1464_);
return v___x_1471_;
}
else
{
uint8_t v___x_1472_; lean_object* v_v_1473_; lean_object* v___x_1474_; lean_object* v_bs_x27_1475_; lean_object* v___x_1476_; 
v___x_1472_ = 0;
v_v_1473_ = lean_array_uget(v_bs_1464_, v_i_1463_);
v___x_1474_ = lean_unsigned_to_nat(0u);
v_bs_x27_1475_ = lean_array_uset(v_bs_1464_, v_i_1463_, v___x_1474_);
v___x_1476_ = l_Lean_Elab_Mutual_cleanPreDef(v_v_1473_, v___x_1472_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_);
if (lean_ptr_tag(v___x_1476_) == 0)
{
lean_object* v_a_1477_; size_t v___x_1478_; size_t v___x_1479_; lean_object* v___x_1480_; 
v_a_1477_ = lean_ctor_get(v___x_1476_, 0);
lean_inc(v_a_1477_);
lean_dec_ref_known(v___x_1476_, 1);
v___x_1478_ = ((size_t)1ULL);
v___x_1479_ = lean_usize_add(v_i_1463_, v___x_1478_);
v___x_1480_ = lean_array_uset(v_bs_x27_1475_, v_i_1463_, v_a_1477_);
v_i_1463_ = v___x_1479_;
v_bs_1464_ = v___x_1480_;
goto _start;
}
else
{
lean_object* v_a_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1489_; 
lean_dec_ref(v_bs_x27_1475_);
v_a_1482_ = lean_ctor_get(v___x_1476_, 0);
v_isSharedCheck_1489_ = !lean_is_exclusive(v___x_1476_);
if (v_isSharedCheck_1489_ == 0)
{
v___x_1484_ = v___x_1476_;
v_isShared_1485_ = v_isSharedCheck_1489_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_a_1482_);
lean_dec(v___x_1476_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1489_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1487_; 
if (v_isShared_1485_ == 0)
{
v___x_1487_ = v___x_1484_;
goto v_reusejp_1486_;
}
else
{
lean_object* v_reuseFailAlloc_1488_; 
v_reuseFailAlloc_1488_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1488_, 0, v_a_1482_);
v___x_1487_ = v_reuseFailAlloc_1488_;
goto v_reusejp_1486_;
}
v_reusejp_1486_:
{
return v___x_1487_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg___boxed(lean_object* v_sz_1490_, lean_object* v_i_1491_, lean_object* v_bs_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_){
_start:
{
size_t v_sz_boxed_1498_; size_t v_i_boxed_1499_; lean_object* v_res_1500_; 
v_sz_boxed_1498_ = lean_unbox_usize(v_sz_1490_);
lean_dec(v_sz_1490_);
v_i_boxed_1499_ = lean_unbox_usize(v_i_1491_);
lean_dec(v_i_1491_);
v_res_1500_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg(v_sz_boxed_1498_, v_i_boxed_1499_, v_bs_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(size_t v_sz_1501_, size_t v_i_1502_, lean_object* v_bs_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_){
_start:
{
uint8_t v___x_1507_; 
v___x_1507_ = lean_usize_dec_lt(v_i_1502_, v_sz_1501_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; 
v___x_1508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1508_, 0, v_bs_1503_);
return v___x_1508_;
}
else
{
lean_object* v_v_1509_; lean_object* v_ref_1510_; uint8_t v_kind_1511_; lean_object* v_levelParams_1512_; lean_object* v_modifiers_1513_; lean_object* v_declName_1514_; lean_object* v_binders_1515_; lean_object* v_numSectionVars_1516_; lean_object* v_type_1517_; lean_object* v_value_1518_; lean_object* v_termination_1519_; lean_object* v___x_1521_; uint8_t v_isShared_1522_; uint8_t v_isSharedCheck_1542_; 
v_v_1509_ = lean_array_uget(v_bs_1503_, v_i_1502_);
v_ref_1510_ = lean_ctor_get(v_v_1509_, 0);
v_kind_1511_ = lean_ctor_get_uint8(v_v_1509_, sizeof(void*)*9);
v_levelParams_1512_ = lean_ctor_get(v_v_1509_, 1);
v_modifiers_1513_ = lean_ctor_get(v_v_1509_, 2);
v_declName_1514_ = lean_ctor_get(v_v_1509_, 3);
v_binders_1515_ = lean_ctor_get(v_v_1509_, 4);
v_numSectionVars_1516_ = lean_ctor_get(v_v_1509_, 5);
v_type_1517_ = lean_ctor_get(v_v_1509_, 6);
v_value_1518_ = lean_ctor_get(v_v_1509_, 7);
v_termination_1519_ = lean_ctor_get(v_v_1509_, 8);
v_isSharedCheck_1542_ = !lean_is_exclusive(v_v_1509_);
if (v_isSharedCheck_1542_ == 0)
{
v___x_1521_ = v_v_1509_;
v_isShared_1522_ = v_isSharedCheck_1542_;
goto v_resetjp_1520_;
}
else
{
lean_inc(v_termination_1519_);
lean_inc(v_value_1518_);
lean_inc(v_type_1517_);
lean_inc(v_numSectionVars_1516_);
lean_inc(v_binders_1515_);
lean_inc(v_declName_1514_);
lean_inc(v_modifiers_1513_);
lean_inc(v_levelParams_1512_);
lean_inc(v_ref_1510_);
lean_dec(v_v_1509_);
v___x_1521_ = lean_box(0);
v_isShared_1522_ = v_isSharedCheck_1542_;
goto v_resetjp_1520_;
}
v_resetjp_1520_:
{
lean_object* v___x_1523_; lean_object* v_bs_x27_1524_; lean_object* v___x_1525_; 
v___x_1523_ = lean_unsigned_to_nat(0u);
v_bs_x27_1524_ = lean_array_uset(v_bs_1503_, v_i_1502_, v___x_1523_);
v___x_1525_ = l_Lean_Elab_WF_floatRecApp(v_value_1518_, v___y_1504_, v___y_1505_);
if (lean_ptr_tag(v___x_1525_) == 0)
{
lean_object* v_a_1526_; lean_object* v___x_1528_; 
v_a_1526_ = lean_ctor_get(v___x_1525_, 0);
lean_inc(v_a_1526_);
lean_dec_ref_known(v___x_1525_, 1);
if (v_isShared_1522_ == 0)
{
lean_ctor_set(v___x_1521_, 7, v_a_1526_);
v___x_1528_ = v___x_1521_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v_ref_1510_);
lean_ctor_set(v_reuseFailAlloc_1533_, 1, v_levelParams_1512_);
lean_ctor_set(v_reuseFailAlloc_1533_, 2, v_modifiers_1513_);
lean_ctor_set(v_reuseFailAlloc_1533_, 3, v_declName_1514_);
lean_ctor_set(v_reuseFailAlloc_1533_, 4, v_binders_1515_);
lean_ctor_set(v_reuseFailAlloc_1533_, 5, v_numSectionVars_1516_);
lean_ctor_set(v_reuseFailAlloc_1533_, 6, v_type_1517_);
lean_ctor_set(v_reuseFailAlloc_1533_, 7, v_a_1526_);
lean_ctor_set(v_reuseFailAlloc_1533_, 8, v_termination_1519_);
lean_ctor_set_uint8(v_reuseFailAlloc_1533_, sizeof(void*)*9, v_kind_1511_);
v___x_1528_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
size_t v___x_1529_; size_t v___x_1530_; lean_object* v___x_1531_; 
v___x_1529_ = ((size_t)1ULL);
v___x_1530_ = lean_usize_add(v_i_1502_, v___x_1529_);
v___x_1531_ = lean_array_uset(v_bs_x27_1524_, v_i_1502_, v___x_1528_);
v_i_1502_ = v___x_1530_;
v_bs_1503_ = v___x_1531_;
goto _start;
}
}
else
{
lean_object* v_a_1534_; lean_object* v___x_1536_; uint8_t v_isShared_1537_; uint8_t v_isSharedCheck_1541_; 
lean_dec_ref(v_bs_x27_1524_);
lean_del_object(v___x_1521_);
lean_dec_ref(v_termination_1519_);
lean_dec_ref(v_type_1517_);
lean_dec(v_numSectionVars_1516_);
lean_dec(v_binders_1515_);
lean_dec(v_declName_1514_);
lean_dec_ref(v_modifiers_1513_);
lean_dec(v_levelParams_1512_);
lean_dec(v_ref_1510_);
v_a_1534_ = lean_ctor_get(v___x_1525_, 0);
v_isSharedCheck_1541_ = !lean_is_exclusive(v___x_1525_);
if (v_isSharedCheck_1541_ == 0)
{
v___x_1536_ = v___x_1525_;
v_isShared_1537_ = v_isSharedCheck_1541_;
goto v_resetjp_1535_;
}
else
{
lean_inc(v_a_1534_);
lean_dec(v___x_1525_);
v___x_1536_ = lean_box(0);
v_isShared_1537_ = v_isSharedCheck_1541_;
goto v_resetjp_1535_;
}
v_resetjp_1535_:
{
lean_object* v___x_1539_; 
if (v_isShared_1537_ == 0)
{
v___x_1539_ = v___x_1536_;
goto v_reusejp_1538_;
}
else
{
lean_object* v_reuseFailAlloc_1540_; 
v_reuseFailAlloc_1540_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1540_, 0, v_a_1534_);
v___x_1539_ = v_reuseFailAlloc_1540_;
goto v_reusejp_1538_;
}
v_reusejp_1538_:
{
return v___x_1539_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg___boxed(lean_object* v_sz_1543_, lean_object* v_i_1544_, lean_object* v_bs_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_){
_start:
{
size_t v_sz_boxed_1549_; size_t v_i_boxed_1550_; lean_object* v_res_1551_; 
v_sz_boxed_1549_ = lean_unbox_usize(v_sz_1543_);
lean_dec(v_sz_1543_);
v_i_boxed_1550_ = lean_unbox_usize(v_i_1544_);
lean_dec(v_i_1544_);
v_res_1551_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(v_sz_boxed_1549_, v_i_boxed_1550_, v_bs_1545_, v___y_1546_, v___y_1547_);
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
return v_res_1551_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0(lean_object* v___y_1552_, uint8_t v_isExporting_1553_, lean_object* v___x_1554_, lean_object* v___y_1555_, lean_object* v___x_1556_, lean_object* v_a_x3f_1557_){
_start:
{
lean_object* v___x_1559_; lean_object* v_env_1560_; lean_object* v_nextMacroScope_1561_; lean_object* v_ngen_1562_; lean_object* v_auxDeclNGen_1563_; lean_object* v_traceState_1564_; lean_object* v_recordedDeps_1565_; lean_object* v_messages_1566_; lean_object* v_infoState_1567_; lean_object* v_snapshotTasks_1568_; lean_object* v___x_1570_; uint8_t v_isShared_1571_; uint8_t v_isSharedCheck_1593_; 
v___x_1559_ = lean_st_ref_take(v___y_1552_);
v_env_1560_ = lean_ctor_get(v___x_1559_, 0);
v_nextMacroScope_1561_ = lean_ctor_get(v___x_1559_, 1);
v_ngen_1562_ = lean_ctor_get(v___x_1559_, 2);
v_auxDeclNGen_1563_ = lean_ctor_get(v___x_1559_, 3);
v_traceState_1564_ = lean_ctor_get(v___x_1559_, 4);
v_recordedDeps_1565_ = lean_ctor_get(v___x_1559_, 6);
v_messages_1566_ = lean_ctor_get(v___x_1559_, 7);
v_infoState_1567_ = lean_ctor_get(v___x_1559_, 8);
v_snapshotTasks_1568_ = lean_ctor_get(v___x_1559_, 9);
v_isSharedCheck_1593_ = !lean_is_exclusive(v___x_1559_);
if (v_isSharedCheck_1593_ == 0)
{
lean_object* v_unused_1594_; 
v_unused_1594_ = lean_ctor_get(v___x_1559_, 5);
lean_dec(v_unused_1594_);
v___x_1570_ = v___x_1559_;
v_isShared_1571_ = v_isSharedCheck_1593_;
goto v_resetjp_1569_;
}
else
{
lean_inc(v_snapshotTasks_1568_);
lean_inc(v_infoState_1567_);
lean_inc(v_messages_1566_);
lean_inc(v_recordedDeps_1565_);
lean_inc(v_traceState_1564_);
lean_inc(v_auxDeclNGen_1563_);
lean_inc(v_ngen_1562_);
lean_inc(v_nextMacroScope_1561_);
lean_inc(v_env_1560_);
lean_dec(v___x_1559_);
v___x_1570_ = lean_box(0);
v_isShared_1571_ = v_isSharedCheck_1593_;
goto v_resetjp_1569_;
}
v_resetjp_1569_:
{
lean_object* v___x_1572_; lean_object* v___x_1574_; 
v___x_1572_ = l_Lean_Environment_setExporting(v_env_1560_, v_isExporting_1553_);
if (v_isShared_1571_ == 0)
{
lean_ctor_set(v___x_1570_, 5, v___x_1554_);
lean_ctor_set(v___x_1570_, 0, v___x_1572_);
v___x_1574_ = v___x_1570_;
goto v_reusejp_1573_;
}
else
{
lean_object* v_reuseFailAlloc_1592_; 
v_reuseFailAlloc_1592_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1592_, 0, v___x_1572_);
lean_ctor_set(v_reuseFailAlloc_1592_, 1, v_nextMacroScope_1561_);
lean_ctor_set(v_reuseFailAlloc_1592_, 2, v_ngen_1562_);
lean_ctor_set(v_reuseFailAlloc_1592_, 3, v_auxDeclNGen_1563_);
lean_ctor_set(v_reuseFailAlloc_1592_, 4, v_traceState_1564_);
lean_ctor_set(v_reuseFailAlloc_1592_, 5, v___x_1554_);
lean_ctor_set(v_reuseFailAlloc_1592_, 6, v_recordedDeps_1565_);
lean_ctor_set(v_reuseFailAlloc_1592_, 7, v_messages_1566_);
lean_ctor_set(v_reuseFailAlloc_1592_, 8, v_infoState_1567_);
lean_ctor_set(v_reuseFailAlloc_1592_, 9, v_snapshotTasks_1568_);
v___x_1574_ = v_reuseFailAlloc_1592_;
goto v_reusejp_1573_;
}
v_reusejp_1573_:
{
lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v_mctx_1577_; lean_object* v_zetaDeltaFVarIds_1578_; lean_object* v_postponed_1579_; lean_object* v_diag_1580_; lean_object* v___x_1582_; uint8_t v_isShared_1583_; uint8_t v_isSharedCheck_1590_; 
v___x_1575_ = lean_st_ref_put(v___y_1552_, v___x_1574_);
v___x_1576_ = lean_st_ref_take(v___y_1555_);
v_mctx_1577_ = lean_ctor_get(v___x_1576_, 0);
v_zetaDeltaFVarIds_1578_ = lean_ctor_get(v___x_1576_, 2);
v_postponed_1579_ = lean_ctor_get(v___x_1576_, 3);
v_diag_1580_ = lean_ctor_get(v___x_1576_, 4);
v_isSharedCheck_1590_ = !lean_is_exclusive(v___x_1576_);
if (v_isSharedCheck_1590_ == 0)
{
lean_object* v_unused_1591_; 
v_unused_1591_ = lean_ctor_get(v___x_1576_, 1);
lean_dec(v_unused_1591_);
v___x_1582_ = v___x_1576_;
v_isShared_1583_ = v_isSharedCheck_1590_;
goto v_resetjp_1581_;
}
else
{
lean_inc(v_diag_1580_);
lean_inc(v_postponed_1579_);
lean_inc(v_zetaDeltaFVarIds_1578_);
lean_inc(v_mctx_1577_);
lean_dec(v___x_1576_);
v___x_1582_ = lean_box(0);
v_isShared_1583_ = v_isSharedCheck_1590_;
goto v_resetjp_1581_;
}
v_resetjp_1581_:
{
lean_object* v___x_1584_; lean_object* v___x_1586_; 
v___x_1584_ = lean_box(0);
if (v_isShared_1583_ == 0)
{
lean_ctor_set(v___x_1582_, 1, v___x_1556_);
v___x_1586_ = v___x_1582_;
goto v_reusejp_1585_;
}
else
{
lean_object* v_reuseFailAlloc_1589_; 
v_reuseFailAlloc_1589_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1589_, 0, v_mctx_1577_);
lean_ctor_set(v_reuseFailAlloc_1589_, 1, v___x_1556_);
lean_ctor_set(v_reuseFailAlloc_1589_, 2, v_zetaDeltaFVarIds_1578_);
lean_ctor_set(v_reuseFailAlloc_1589_, 3, v_postponed_1579_);
lean_ctor_set(v_reuseFailAlloc_1589_, 4, v_diag_1580_);
v___x_1586_ = v_reuseFailAlloc_1589_;
goto v_reusejp_1585_;
}
v_reusejp_1585_:
{
lean_object* v___x_1587_; lean_object* v___x_1588_; 
v___x_1587_ = lean_st_ref_put(v___y_1555_, v___x_1586_);
v___x_1588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1588_, 0, v___x_1584_);
return v___x_1588_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0___boxed(lean_object* v___y_1595_, lean_object* v_isExporting_1596_, lean_object* v___x_1597_, lean_object* v___y_1598_, lean_object* v___x_1599_, lean_object* v_a_x3f_1600_, lean_object* v___y_1601_){
_start:
{
uint8_t v_isExporting_boxed_1602_; lean_object* v_res_1603_; 
v_isExporting_boxed_1602_ = lean_unbox(v_isExporting_1596_);
v_res_1603_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0(v___y_1595_, v_isExporting_boxed_1602_, v___x_1597_, v___y_1598_, v___x_1599_, v_a_x3f_1600_);
lean_dec(v_a_x3f_1600_);
lean_dec(v___y_1598_);
lean_dec(v___y_1595_);
return v_res_1603_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg(lean_object* v_x_1604_, uint8_t v_isExporting_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_){
_start:
{
lean_object* v___x_1613_; lean_object* v_env_1614_; lean_object* v___x_1615_; uint8_t v_isModule_1616_; 
v___x_1613_ = lean_st_ref_get(v___y_1611_);
v_env_1614_ = lean_ctor_get(v___x_1613_, 0);
lean_inc_ref(v_env_1614_);
lean_dec(v___x_1613_);
v___x_1615_ = l_Lean_Environment_header(v_env_1614_);
v_isModule_1616_ = lean_ctor_get_uint8(v___x_1615_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1615_);
if (v_isModule_1616_ == 0)
{
lean_object* v___x_1617_; 
lean_dec_ref(v_env_1614_);
lean_inc(v___y_1611_);
lean_inc_ref(v___y_1610_);
lean_inc(v___y_1609_);
lean_inc_ref(v___y_1608_);
lean_inc(v___y_1607_);
lean_inc_ref(v___y_1606_);
v___x_1617_ = lean_apply_7(v_x_1604_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, lean_box(0));
return v___x_1617_;
}
else
{
uint8_t v_isExporting_1618_; 
v_isExporting_1618_ = lean_ctor_get_uint8(v_env_1614_, sizeof(void*)*13);
lean_dec_ref(v_env_1614_);
if (v_isExporting_1605_ == 0)
{
if (v_isExporting_1618_ == 0)
{
lean_object* v___x_1685_; 
lean_inc(v___y_1611_);
lean_inc_ref(v___y_1610_);
lean_inc(v___y_1609_);
lean_inc_ref(v___y_1608_);
lean_inc(v___y_1607_);
lean_inc_ref(v___y_1606_);
v___x_1685_ = lean_apply_7(v_x_1604_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, lean_box(0));
return v___x_1685_;
}
else
{
goto v___jp_1619_;
}
}
else
{
if (v_isExporting_1618_ == 0)
{
goto v___jp_1619_;
}
else
{
lean_object* v___x_1686_; 
lean_inc(v___y_1611_);
lean_inc_ref(v___y_1610_);
lean_inc(v___y_1609_);
lean_inc_ref(v___y_1608_);
lean_inc(v___y_1607_);
lean_inc_ref(v___y_1606_);
v___x_1686_ = lean_apply_7(v_x_1604_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, lean_box(0));
return v___x_1686_;
}
}
v___jp_1619_:
{
lean_object* v___x_1620_; lean_object* v_env_1621_; lean_object* v_nextMacroScope_1622_; lean_object* v_ngen_1623_; lean_object* v_auxDeclNGen_1624_; lean_object* v_traceState_1625_; lean_object* v_recordedDeps_1626_; lean_object* v_messages_1627_; lean_object* v_infoState_1628_; lean_object* v_snapshotTasks_1629_; lean_object* v___x_1631_; uint8_t v_isShared_1632_; uint8_t v_isSharedCheck_1683_; 
v___x_1620_ = lean_st_ref_take(v___y_1611_);
v_env_1621_ = lean_ctor_get(v___x_1620_, 0);
v_nextMacroScope_1622_ = lean_ctor_get(v___x_1620_, 1);
v_ngen_1623_ = lean_ctor_get(v___x_1620_, 2);
v_auxDeclNGen_1624_ = lean_ctor_get(v___x_1620_, 3);
v_traceState_1625_ = lean_ctor_get(v___x_1620_, 4);
v_recordedDeps_1626_ = lean_ctor_get(v___x_1620_, 6);
v_messages_1627_ = lean_ctor_get(v___x_1620_, 7);
v_infoState_1628_ = lean_ctor_get(v___x_1620_, 8);
v_snapshotTasks_1629_ = lean_ctor_get(v___x_1620_, 9);
v_isSharedCheck_1683_ = !lean_is_exclusive(v___x_1620_);
if (v_isSharedCheck_1683_ == 0)
{
lean_object* v_unused_1684_; 
v_unused_1684_ = lean_ctor_get(v___x_1620_, 5);
lean_dec(v_unused_1684_);
v___x_1631_ = v___x_1620_;
v_isShared_1632_ = v_isSharedCheck_1683_;
goto v_resetjp_1630_;
}
else
{
lean_inc(v_snapshotTasks_1629_);
lean_inc(v_infoState_1628_);
lean_inc(v_messages_1627_);
lean_inc(v_recordedDeps_1626_);
lean_inc(v_traceState_1625_);
lean_inc(v_auxDeclNGen_1624_);
lean_inc(v_ngen_1623_);
lean_inc(v_nextMacroScope_1622_);
lean_inc(v_env_1621_);
lean_dec(v___x_1620_);
v___x_1631_ = lean_box(0);
v_isShared_1632_ = v_isSharedCheck_1683_;
goto v_resetjp_1630_;
}
v_resetjp_1630_:
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1636_; 
v___x_1633_ = l_Lean_Environment_setExporting(v_env_1621_, v_isExporting_1605_);
v___x_1634_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1);
if (v_isShared_1632_ == 0)
{
lean_ctor_set(v___x_1631_, 5, v___x_1634_);
lean_ctor_set(v___x_1631_, 0, v___x_1633_);
v___x_1636_ = v___x_1631_;
goto v_reusejp_1635_;
}
else
{
lean_object* v_reuseFailAlloc_1682_; 
v_reuseFailAlloc_1682_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1682_, 0, v___x_1633_);
lean_ctor_set(v_reuseFailAlloc_1682_, 1, v_nextMacroScope_1622_);
lean_ctor_set(v_reuseFailAlloc_1682_, 2, v_ngen_1623_);
lean_ctor_set(v_reuseFailAlloc_1682_, 3, v_auxDeclNGen_1624_);
lean_ctor_set(v_reuseFailAlloc_1682_, 4, v_traceState_1625_);
lean_ctor_set(v_reuseFailAlloc_1682_, 5, v___x_1634_);
lean_ctor_set(v_reuseFailAlloc_1682_, 6, v_recordedDeps_1626_);
lean_ctor_set(v_reuseFailAlloc_1682_, 7, v_messages_1627_);
lean_ctor_set(v_reuseFailAlloc_1682_, 8, v_infoState_1628_);
lean_ctor_set(v_reuseFailAlloc_1682_, 9, v_snapshotTasks_1629_);
v___x_1636_ = v_reuseFailAlloc_1682_;
goto v_reusejp_1635_;
}
v_reusejp_1635_:
{
lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v_mctx_1639_; lean_object* v_zetaDeltaFVarIds_1640_; lean_object* v_postponed_1641_; lean_object* v_diag_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1680_; 
v___x_1637_ = lean_st_ref_put(v___y_1611_, v___x_1636_);
v___x_1638_ = lean_st_ref_take(v___y_1609_);
v_mctx_1639_ = lean_ctor_get(v___x_1638_, 0);
v_zetaDeltaFVarIds_1640_ = lean_ctor_get(v___x_1638_, 2);
v_postponed_1641_ = lean_ctor_get(v___x_1638_, 3);
v_diag_1642_ = lean_ctor_get(v___x_1638_, 4);
v_isSharedCheck_1680_ = !lean_is_exclusive(v___x_1638_);
if (v_isSharedCheck_1680_ == 0)
{
lean_object* v_unused_1681_; 
v_unused_1681_ = lean_ctor_get(v___x_1638_, 1);
lean_dec(v_unused_1681_);
v___x_1644_ = v___x_1638_;
v_isShared_1645_ = v_isSharedCheck_1680_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_diag_1642_);
lean_inc(v_postponed_1641_);
lean_inc(v_zetaDeltaFVarIds_1640_);
lean_inc(v_mctx_1639_);
lean_dec(v___x_1638_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1680_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1646_; lean_object* v___x_1648_; 
v___x_1646_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6);
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 1, v___x_1646_);
v___x_1648_ = v___x_1644_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v_mctx_1639_);
lean_ctor_set(v_reuseFailAlloc_1679_, 1, v___x_1646_);
lean_ctor_set(v_reuseFailAlloc_1679_, 2, v_zetaDeltaFVarIds_1640_);
lean_ctor_set(v_reuseFailAlloc_1679_, 3, v_postponed_1641_);
lean_ctor_set(v_reuseFailAlloc_1679_, 4, v_diag_1642_);
v___x_1648_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
lean_object* v___x_1649_; lean_object* v_r_1650_; 
v___x_1649_ = lean_st_ref_put(v___y_1609_, v___x_1648_);
lean_inc(v___y_1611_);
lean_inc_ref(v___y_1610_);
lean_inc(v___y_1609_);
lean_inc_ref(v___y_1608_);
lean_inc(v___y_1607_);
lean_inc_ref(v___y_1606_);
v_r_1650_ = lean_apply_7(v_x_1604_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, lean_box(0));
if (lean_ptr_tag(v_r_1650_) == 0)
{
lean_object* v_a_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1667_; 
v_a_1651_ = lean_ctor_get(v_r_1650_, 0);
v_isSharedCheck_1667_ = !lean_is_exclusive(v_r_1650_);
if (v_isSharedCheck_1667_ == 0)
{
v___x_1653_ = v_r_1650_;
v_isShared_1654_ = v_isSharedCheck_1667_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_a_1651_);
lean_dec(v_r_1650_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1667_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1656_; 
lean_inc(v_a_1651_);
if (v_isShared_1654_ == 0)
{
lean_ctor_set_tag(v___x_1653_, 1);
v___x_1656_ = v___x_1653_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v_a_1651_);
v___x_1656_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
lean_object* v___x_1657_; lean_object* v___x_1659_; uint8_t v_isShared_1660_; uint8_t v_isSharedCheck_1664_; 
v___x_1657_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0(v___y_1611_, v_isExporting_1618_, v___x_1634_, v___y_1609_, v___x_1646_, v___x_1656_);
lean_dec_ref(v___x_1656_);
v_isSharedCheck_1664_ = !lean_is_exclusive(v___x_1657_);
if (v_isSharedCheck_1664_ == 0)
{
lean_object* v_unused_1665_; 
v_unused_1665_ = lean_ctor_get(v___x_1657_, 0);
lean_dec(v_unused_1665_);
v___x_1659_ = v___x_1657_;
v_isShared_1660_ = v_isSharedCheck_1664_;
goto v_resetjp_1658_;
}
else
{
lean_dec(v___x_1657_);
v___x_1659_ = lean_box(0);
v_isShared_1660_ = v_isSharedCheck_1664_;
goto v_resetjp_1658_;
}
v_resetjp_1658_:
{
lean_object* v___x_1662_; 
if (v_isShared_1660_ == 0)
{
lean_ctor_set(v___x_1659_, 0, v_a_1651_);
v___x_1662_ = v___x_1659_;
goto v_reusejp_1661_;
}
else
{
lean_object* v_reuseFailAlloc_1663_; 
v_reuseFailAlloc_1663_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1663_, 0, v_a_1651_);
v___x_1662_ = v_reuseFailAlloc_1663_;
goto v_reusejp_1661_;
}
v_reusejp_1661_:
{
return v___x_1662_;
}
}
}
}
}
else
{
lean_object* v_a_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1677_; 
v_a_1668_ = lean_ctor_get(v_r_1650_, 0);
lean_inc(v_a_1668_);
lean_dec_ref_known(v_r_1650_, 1);
v___x_1669_ = lean_box(0);
v___x_1670_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0(v___y_1611_, v_isExporting_1618_, v___x_1634_, v___y_1609_, v___x_1646_, v___x_1669_);
v_isSharedCheck_1677_ = !lean_is_exclusive(v___x_1670_);
if (v_isSharedCheck_1677_ == 0)
{
lean_object* v_unused_1678_; 
v_unused_1678_ = lean_ctor_get(v___x_1670_, 0);
lean_dec(v_unused_1678_);
v___x_1672_ = v___x_1670_;
v_isShared_1673_ = v_isSharedCheck_1677_;
goto v_resetjp_1671_;
}
else
{
lean_dec(v___x_1670_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1677_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v___x_1675_; 
if (v_isShared_1673_ == 0)
{
lean_ctor_set_tag(v___x_1672_, 1);
lean_ctor_set(v___x_1672_, 0, v_a_1668_);
v___x_1675_ = v___x_1672_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v_a_1668_);
v___x_1675_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
return v___x_1675_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___boxed(lean_object* v_x_1687_, lean_object* v_isExporting_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_){
_start:
{
uint8_t v_isExporting_boxed_1696_; lean_object* v_res_1697_; 
v_isExporting_boxed_1696_ = lean_unbox(v_isExporting_1688_);
v_res_1697_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg(v_x_1687_, v_isExporting_boxed_1696_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
lean_dec(v___y_1694_);
lean_dec_ref(v___y_1693_);
lean_dec(v___y_1692_);
lean_dec_ref(v___y_1691_);
lean_dec(v___y_1690_);
lean_dec_ref(v___y_1689_);
return v_res_1697_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg(lean_object* v_x_1698_, uint8_t v_when_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_){
_start:
{
if (v_when_1699_ == 0)
{
lean_object* v___x_1707_; 
lean_inc(v___y_1705_);
lean_inc_ref(v___y_1704_);
lean_inc(v___y_1703_);
lean_inc_ref(v___y_1702_);
lean_inc(v___y_1701_);
lean_inc_ref(v___y_1700_);
v___x_1707_ = lean_apply_7(v_x_1698_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, lean_box(0));
return v___x_1707_;
}
else
{
uint8_t v___x_1708_; lean_object* v___x_1709_; 
v___x_1708_ = 0;
v___x_1709_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg(v_x_1698_, v___x_1708_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_);
return v___x_1709_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg___boxed(lean_object* v_x_1710_, lean_object* v_when_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_){
_start:
{
uint8_t v_when_boxed_1719_; lean_object* v_res_1720_; 
v_when_boxed_1719_ = lean_unbox(v_when_1711_);
v_res_1720_ = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg(v_x_1710_, v_when_boxed_1719_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_);
lean_dec(v___y_1717_);
lean_dec_ref(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec_ref(v___y_1714_);
lean_dec(v___y_1713_);
lean_dec_ref(v___y_1712_);
return v_res_1720_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(size_t v_sz_1721_, size_t v_i_1722_, lean_object* v_bs_1723_){
_start:
{
uint8_t v___x_1724_; 
v___x_1724_ = lean_usize_dec_lt(v_i_1722_, v_sz_1721_);
if (v___x_1724_ == 0)
{
lean_object* v___x_1725_; 
v___x_1725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1725_, 0, v_bs_1723_);
return v___x_1725_;
}
else
{
lean_object* v_v_1726_; 
v_v_1726_ = lean_array_uget_borrowed(v_bs_1723_, v_i_1722_);
if (!lean_is_scalar(v_v_1726_))
{
lean_object* v_val_1728_; lean_object* v___x_1729_; lean_object* v_bs_x27_1730_; size_t v___x_1731_; size_t v___x_1732_; lean_object* v___x_1733_; 
v_val_1728_ = lean_ctor_get(v_v_1726_, 0);
lean_inc(v_val_1728_);
v___x_1729_ = lean_unsigned_to_nat(0u);
v_bs_x27_1730_ = lean_array_uset(v_bs_1723_, v_i_1722_, v___x_1729_);
v___x_1731_ = ((size_t)1ULL);
v___x_1732_ = lean_usize_add(v_i_1722_, v___x_1731_);
v___x_1733_ = lean_array_uset(v_bs_x27_1730_, v_i_1722_, v_val_1728_);
v_i_1722_ = v___x_1732_;
v_bs_1723_ = v___x_1733_;
goto _start;
}
else
{
lean_object* v___x_1727_; 
lean_dec_ref(v_bs_1723_);
v___x_1727_ = lean_box(0);
return v___x_1727_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1___boxed(lean_object* v_sz_1735_, lean_object* v_i_1736_, lean_object* v_bs_1737_){
_start:
{
size_t v_sz_boxed_1738_; size_t v_i_boxed_1739_; lean_object* v_res_1740_; 
v_sz_boxed_1738_ = lean_unbox_usize(v_sz_1735_);
lean_dec(v_sz_1735_);
v_i_boxed_1739_ = lean_unbox_usize(v_i_1736_);
lean_dec(v_i_1736_);
v_res_1740_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(v_sz_boxed_1738_, v_i_boxed_1739_, v_bs_1737_);
return v_res_1740_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg(lean_object* v___x_1741_, lean_object* v_as_1742_, size_t v_sz_1743_, size_t v_i_1744_, lean_object* v_b_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
lean_object* v_a_1752_; uint8_t v___x_1756_; 
v___x_1756_ = lean_usize_dec_lt(v_i_1744_, v_sz_1743_);
if (v___x_1756_ == 0)
{
lean_object* v___x_1757_; 
lean_dec(v___x_1741_);
v___x_1757_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1757_, 0, v_b_1745_);
return v___x_1757_;
}
else
{
lean_object* v_a_1758_; uint8_t v_kind_1759_; lean_object* v_declName_1760_; lean_object* v_type_1761_; lean_object* v___x_1762_; uint8_t v___x_1763_; 
v_a_1758_ = lean_array_uget_borrowed(v_as_1742_, v_i_1744_);
v_kind_1759_ = lean_ctor_get_uint8(v_a_1758_, sizeof(void*)*9);
v_declName_1760_ = lean_ctor_get(v_a_1758_, 3);
v_type_1761_ = lean_ctor_get(v_a_1758_, 6);
v___x_1762_ = lean_box(0);
v___x_1763_ = lean_name_eq(v_declName_1760_, v___x_1741_);
if (v___x_1763_ == 0)
{
uint8_t v___x_1764_; 
v___x_1764_ = l_Lean_Elab_DefKind_isTheorem(v_kind_1759_);
if (v___x_1764_ == 0)
{
lean_object* v___x_1765_; 
lean_inc_ref(v_type_1761_);
v___x_1765_ = l_Lean_Meta_isProp(v_type_1761_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
if (lean_ptr_tag(v___x_1765_) == 0)
{
lean_object* v_a_1766_; uint8_t v___x_1767_; 
v_a_1766_ = lean_ctor_get(v___x_1765_, 0);
lean_inc(v_a_1766_);
lean_dec_ref_known(v___x_1765_, 1);
v___x_1767_ = lean_unbox(v_a_1766_);
lean_dec(v_a_1766_);
if (v___x_1767_ == 0)
{
lean_object* v___x_1768_; 
lean_inc(v___x_1741_);
lean_inc(v_a_1758_);
v___x_1768_ = l_Lean_Elab_WF_mkBinaryUnfoldEq(v_a_1758_, v___x_1741_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
if (lean_ptr_tag(v___x_1768_) == 0)
{
lean_dec_ref_known(v___x_1768_, 1);
v_a_1752_ = v___x_1762_;
goto v___jp_1751_;
}
else
{
lean_dec(v___x_1741_);
return v___x_1768_;
}
}
else
{
v_a_1752_ = v___x_1762_;
goto v___jp_1751_;
}
}
else
{
lean_object* v_a_1769_; lean_object* v___x_1771_; uint8_t v_isShared_1772_; uint8_t v_isSharedCheck_1776_; 
lean_dec(v___x_1741_);
v_a_1769_ = lean_ctor_get(v___x_1765_, 0);
v_isSharedCheck_1776_ = !lean_is_exclusive(v___x_1765_);
if (v_isSharedCheck_1776_ == 0)
{
v___x_1771_ = v___x_1765_;
v_isShared_1772_ = v_isSharedCheck_1776_;
goto v_resetjp_1770_;
}
else
{
lean_inc(v_a_1769_);
lean_dec(v___x_1765_);
v___x_1771_ = lean_box(0);
v_isShared_1772_ = v_isSharedCheck_1776_;
goto v_resetjp_1770_;
}
v_resetjp_1770_:
{
lean_object* v___x_1774_; 
if (v_isShared_1772_ == 0)
{
v___x_1774_ = v___x_1771_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v_a_1769_);
v___x_1774_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
return v___x_1774_;
}
}
}
}
else
{
v_a_1752_ = v___x_1762_;
goto v___jp_1751_;
}
}
else
{
v_a_1752_ = v___x_1762_;
goto v___jp_1751_;
}
}
v___jp_1751_:
{
size_t v___x_1753_; size_t v___x_1754_; 
v___x_1753_ = ((size_t)1ULL);
v___x_1754_ = lean_usize_add(v_i_1744_, v___x_1753_);
v_i_1744_ = v___x_1754_;
v_b_1745_ = v_a_1752_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg___boxed(lean_object* v___x_1777_, lean_object* v_as_1778_, lean_object* v_sz_1779_, lean_object* v_i_1780_, lean_object* v_b_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_){
_start:
{
size_t v_sz_boxed_1787_; size_t v_i_boxed_1788_; lean_object* v_res_1789_; 
v_sz_boxed_1787_ = lean_unbox_usize(v_sz_1779_);
lean_dec(v_sz_1779_);
v_i_boxed_1788_ = lean_unbox_usize(v_i_1780_);
lean_dec(v_i_1780_);
v_res_1789_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg(v___x_1777_, v_as_1778_, v_sz_boxed_1787_, v_i_boxed_1788_, v_b_1781_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_);
lean_dec(v___y_1785_);
lean_dec_ref(v___y_1784_);
lean_dec(v___y_1783_);
lean_dec_ref(v___y_1782_);
lean_dec_ref(v_as_1778_);
return v_res_1789_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__4(void){
_start:
{
lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1797_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__3));
v___x_1798_ = l_Lean_stringToMessageData(v___x_1797_);
return v___x_1798_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__6(void){
_start:
{
lean_object* v___x_1800_; lean_object* v___x_1801_; 
v___x_1800_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__5));
v___x_1801_ = l_Lean_stringToMessageData(v___x_1800_);
return v___x_1801_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__8(void){
_start:
{
lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1803_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__7));
v___x_1804_ = l_Lean_stringToMessageData(v___x_1803_);
return v___x_1804_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__10(void){
_start:
{
lean_object* v___x_1806_; lean_object* v___x_1807_; 
v___x_1806_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__9));
v___x_1807_ = l_Lean_stringToMessageData(v___x_1806_);
return v___x_1807_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion(lean_object* v_docCtx_1810_, lean_object* v_preDefs_1811_, lean_object* v_termMeasure_x3fs_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_){
_start:
{
size_t v_sz_1820_; size_t v___x_1821_; lean_object* v_termMeasures_x3f_1822_; size_t v_sz_1823_; lean_object* v___x_1824_; 
v_sz_1820_ = lean_array_size(v_termMeasure_x3fs_1812_);
v___x_1821_ = ((size_t)0ULL);
v_termMeasures_x3f_1822_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(v_sz_1820_, v___x_1821_, v_termMeasure_x3fs_1812_);
v_sz_1823_ = lean_array_size(v_preDefs_1811_);
v___x_1824_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(v_sz_1823_, v___x_1821_, v_preDefs_1811_, v_a_1817_, v_a_1818_);
if (lean_ptr_tag(v___x_1824_) == 0)
{
lean_object* v_a_1825_; lean_object* v___x_1826_; lean_object* v___y_1828_; lean_object* v___y_1829_; lean_object* v___y_1830_; lean_object* v___y_1831_; lean_object* v___y_1832_; lean_object* v___y_1833_; lean_object* v___y_1834_; lean_object* v___y_1835_; size_t v_sz_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___f_1843_; lean_object* v___x_1844_; lean_object* v_env_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
v_a_1825_ = lean_ctor_get(v___x_1824_, 0);
lean_inc_n(v_a_1825_, 2);
lean_dec_ref_known(v___x_1824_, 1);
v___x_1826_ = lean_box(0);
v_sz_1840_ = lean_array_size(v_a_1825_);
v___x_1841_ = lean_box_usize(v_sz_1840_);
v___x_1842_ = ((lean_object*)(l_Lean_Elab_wfRecursion___boxed__const__1));
v___f_1843_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1843_, 0, v_a_1825_);
lean_closure_set(v___f_1843_, 1, v___x_1841_);
lean_closure_set(v___f_1843_, 2, v___x_1842_);
lean_closure_set(v___f_1843_, 3, v___x_1826_);
v___x_1844_ = lean_st_ref_get(v_a_1818_);
v_env_1845_ = lean_ctor_get(v___x_1844_, 0);
lean_inc_ref(v_env_1845_);
lean_dec(v___x_1844_);
v___x_1846_ = l_Lean_Environment_unlockAsync(v_env_1845_);
v___x_1847_ = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v___x_1846_, v___f_1843_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_);
if (lean_ptr_tag(v___x_1847_) == 0)
{
lean_object* v_a_1848_; lean_object* v_snd_1849_; lean_object* v_fst_1850_; lean_object* v___x_1852_; uint8_t v_isShared_1853_; uint8_t v_isSharedCheck_2035_; 
v_a_1848_ = lean_ctor_get(v___x_1847_, 0);
lean_inc(v_a_1848_);
lean_dec_ref_known(v___x_1847_, 1);
v_snd_1849_ = lean_ctor_get(v_a_1848_, 1);
v_fst_1850_ = lean_ctor_get(v_a_1848_, 0);
v_isSharedCheck_2035_ = !lean_is_exclusive(v_a_1848_);
if (v_isSharedCheck_2035_ == 0)
{
v___x_1852_ = v_a_1848_;
v_isShared_1853_ = v_isSharedCheck_2035_;
goto v_resetjp_1851_;
}
else
{
lean_inc(v_snd_1849_);
lean_inc(v_fst_1850_);
lean_dec(v_a_1848_);
v___x_1852_ = lean_box(0);
v_isShared_1853_ = v_isSharedCheck_2035_;
goto v_resetjp_1851_;
}
v_resetjp_1851_:
{
lean_object* v_fst_1854_; lean_object* v_snd_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_2034_; 
v_fst_1854_ = lean_ctor_get(v_snd_1849_, 0);
v_snd_1855_ = lean_ctor_get(v_snd_1849_, 1);
v_isSharedCheck_2034_ = !lean_is_exclusive(v_snd_1849_);
if (v_isSharedCheck_2034_ == 0)
{
v___x_1857_ = v_snd_1849_;
v_isShared_1858_ = v_isSharedCheck_2034_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_snd_1855_);
lean_inc(v_fst_1854_);
lean_dec(v_snd_1849_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_2034_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
uint8_t v___y_1860_; lean_object* v___y_1861_; lean_object* v___y_1862_; lean_object* v___y_1863_; lean_object* v___y_1864_; lean_object* v___y_1865_; lean_object* v___y_1866_; lean_object* v___y_1867_; lean_object* v___y_1868_; lean_object* v___f_1918_; lean_object* v___x_1919_; lean_object* v___y_1921_; lean_object* v___y_1922_; lean_object* v_wf_1923_; lean_object* v___y_1924_; lean_object* v___y_1925_; lean_object* v___y_1926_; lean_object* v___y_1927_; lean_object* v___y_1928_; lean_object* v___y_1929_; lean_object* v___y_1966_; lean_object* v___y_1967_; lean_object* v___y_1968_; lean_object* v___y_1969_; lean_object* v___y_1970_; lean_object* v___y_1971_; lean_object* v___y_1972_; lean_object* v___y_1973_; lean_object* v___y_1974_; lean_object* v___y_1988_; lean_object* v___y_1989_; lean_object* v___y_1990_; lean_object* v___y_1991_; lean_object* v___y_1992_; lean_object* v___y_1993_; lean_object* v___x_2025_; lean_object* v_a_2026_; uint8_t v___x_2027_; 
lean_inc(v_snd_1855_);
v___f_1918_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__1___boxed), 8, 1);
lean_closure_set(v___f_1918_, 0, v_snd_1855_);
v___x_1919_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__2));
v___x_2025_ = l_Lean_Elab_wfRecursion___lam__2(v___x_1919_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_);
v_a_2026_ = lean_ctor_get(v___x_2025_, 0);
lean_inc(v_a_2026_);
lean_dec_ref(v___x_2025_);
v___x_2027_ = lean_unbox(v_a_2026_);
lean_dec(v_a_2026_);
if (v___x_2027_ == 0)
{
v___y_1988_ = v_a_1813_;
v___y_1989_ = v_a_1814_;
v___y_1990_ = v_a_1815_;
v___y_1991_ = v_a_1816_;
v___y_1992_ = v_a_1817_;
v___y_1993_ = v_a_1818_;
goto v___jp_1987_;
}
else
{
lean_object* v_value_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; 
v_value_2028_ = lean_ctor_get(v_snd_1855_, 7);
v___x_2029_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__10, &l_Lean_Elab_wfRecursion___closed__10_once, _init_l_Lean_Elab_wfRecursion___closed__10);
lean_inc_ref(v_value_2028_);
v___x_2030_ = l_Lean_MessageData_ofExpr(v_value_2028_);
v___x_2031_ = l_Lean_indentD(v___x_2030_);
v___x_2032_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2032_, 0, v___x_2029_);
lean_ctor_set(v___x_2032_, 1, v___x_2031_);
v___x_2033_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v___x_1919_, v___x_2032_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_);
if (lean_ptr_tag(v___x_2033_) == 0)
{
lean_dec_ref_known(v___x_2033_, 1);
v___y_1988_ = v_a_1813_;
v___y_1989_ = v_a_1814_;
v___y_1990_ = v_a_1815_;
v___y_1991_ = v_a_1816_;
v___y_1992_ = v_a_1817_;
v___y_1993_ = v_a_1818_;
goto v___jp_1987_;
}
else
{
lean_dec_ref(v___f_1918_);
lean_del_object(v___x_1857_);
lean_dec(v_snd_1855_);
lean_dec(v_fst_1854_);
lean_del_object(v___x_1852_);
lean_dec(v_fst_1850_);
lean_dec(v_a_1825_);
lean_dec(v_termMeasures_x3f_1822_);
lean_dec_ref(v_docCtx_1810_);
return v___x_2033_;
}
}
v___jp_1859_:
{
lean_object* v___x_1869_; 
lean_inc_ref(v___y_1861_);
lean_inc(v_a_1825_);
lean_inc(v_fst_1854_);
lean_inc(v_fst_1850_);
v___x_1869_ = l_Lean_Elab_WF_preDefsFromUnaryNonRec(v_fst_1850_, v_fst_1854_, v_a_1825_, v___y_1861_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
if (lean_ptr_tag(v___x_1869_) == 0)
{
lean_object* v_a_1870_; lean_object* v___x_1871_; 
v_a_1870_ = lean_ctor_get(v___x_1869_, 0);
lean_inc(v_a_1870_);
lean_dec_ref_known(v___x_1869_, 1);
lean_inc_ref(v___y_1861_);
lean_inc(v_a_1825_);
lean_inc_ref(v_docCtx_1810_);
v___x_1871_ = l_Lean_Elab_Mutual_addPreDefsFromUnary(v_docCtx_1810_, v_a_1825_, v_a_1870_, v___y_1861_, v___y_1860_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
lean_dec(v_a_1870_);
if (lean_ptr_tag(v___x_1871_) == 0)
{
lean_object* v___x_1872_; 
lean_dec_ref_known(v___x_1871_, 1);
lean_inc(v_a_1825_);
v___x_1872_ = l_Lean_Elab_addAndCompilePartialRec(v_docCtx_1810_, v_a_1825_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
if (lean_ptr_tag(v___x_1872_) == 0)
{
lean_object* v___x_1873_; 
lean_dec_ref_known(v___x_1872_, 1);
v___x_1873_ = l_Lean_Elab_Mutual_cleanPreDef(v_snd_1855_, v___y_1860_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
if (lean_ptr_tag(v___x_1873_) == 0)
{
lean_object* v_a_1874_; lean_object* v___x_1875_; 
v_a_1874_ = lean_ctor_get(v___x_1873_, 0);
lean_inc(v_a_1874_);
lean_dec_ref_known(v___x_1873_, 1);
v___x_1875_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg(v_sz_1840_, v___x_1821_, v_a_1825_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
if (lean_ptr_tag(v___x_1875_) == 0)
{
lean_object* v_a_1876_; lean_object* v_declName_1877_; lean_object* v___x_1878_; 
v_a_1876_ = lean_ctor_get(v___x_1875_, 0);
lean_inc_n(v_a_1876_, 2);
lean_dec_ref_known(v___x_1875_, 1);
v_declName_1877_ = lean_ctor_get(v___y_1861_, 3);
lean_inc_n(v_declName_1877_, 2);
lean_dec_ref(v___y_1861_);
v___x_1878_ = l_Lean_Elab_WF_registerEqnsInfo(v_a_1876_, v_declName_1877_, v_fst_1850_, v_fst_1854_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
if (lean_ptr_tag(v___x_1878_) == 0)
{
lean_object* v_declName_1879_; lean_object* v_type_1880_; lean_object* v___x_1881_; 
lean_dec_ref_known(v___x_1878_, 1);
v_declName_1879_ = lean_ctor_get(v_a_1874_, 3);
v_type_1880_ = lean_ctor_get(v_a_1874_, 6);
lean_inc(v_declName_1879_);
v___x_1881_ = l_Lean_Meta_markAsRecursive___redArg(v_declName_1879_, v___y_1868_);
if (lean_ptr_tag(v___x_1881_) == 0)
{
lean_object* v___x_1882_; 
lean_dec_ref_known(v___x_1881_, 1);
lean_inc_ref(v_type_1880_);
v___x_1882_ = l_Lean_Meta_isProp(v_type_1880_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
if (lean_ptr_tag(v___x_1882_) == 0)
{
lean_object* v_a_1883_; uint8_t v___x_1884_; 
v_a_1883_ = lean_ctor_get(v___x_1882_, 0);
lean_inc(v_a_1883_);
lean_dec_ref_known(v___x_1882_, 1);
v___x_1884_ = lean_unbox(v_a_1883_);
lean_dec(v_a_1883_);
if (v___x_1884_ == 0)
{
lean_object* v___x_1885_; 
lean_inc(v_declName_1877_);
v___x_1885_ = l_Lean_Elab_WF_mkUnfoldEq(v_a_1874_, v_declName_1877_, v___y_1862_, v___y_1865_, v___y_1866_, v___y_1867_, v___y_1868_);
if (lean_ptr_tag(v___x_1885_) == 0)
{
lean_dec_ref_known(v___x_1885_, 1);
v___y_1828_ = v_declName_1877_;
v___y_1829_ = v_a_1876_;
v___y_1830_ = v___y_1863_;
v___y_1831_ = v___y_1864_;
v___y_1832_ = v___y_1865_;
v___y_1833_ = v___y_1866_;
v___y_1834_ = v___y_1867_;
v___y_1835_ = v___y_1868_;
goto v___jp_1827_;
}
else
{
lean_dec(v_declName_1877_);
lean_dec(v_a_1876_);
return v___x_1885_;
}
}
else
{
lean_dec(v_a_1874_);
lean_dec_ref(v___y_1862_);
v___y_1828_ = v_declName_1877_;
v___y_1829_ = v_a_1876_;
v___y_1830_ = v___y_1863_;
v___y_1831_ = v___y_1864_;
v___y_1832_ = v___y_1865_;
v___y_1833_ = v___y_1866_;
v___y_1834_ = v___y_1867_;
v___y_1835_ = v___y_1868_;
goto v___jp_1827_;
}
}
else
{
lean_object* v_a_1886_; lean_object* v___x_1888_; uint8_t v_isShared_1889_; uint8_t v_isSharedCheck_1893_; 
lean_dec(v_declName_1877_);
lean_dec(v_a_1876_);
lean_dec(v_a_1874_);
lean_dec_ref(v___y_1862_);
v_a_1886_ = lean_ctor_get(v___x_1882_, 0);
v_isSharedCheck_1893_ = !lean_is_exclusive(v___x_1882_);
if (v_isSharedCheck_1893_ == 0)
{
v___x_1888_ = v___x_1882_;
v_isShared_1889_ = v_isSharedCheck_1893_;
goto v_resetjp_1887_;
}
else
{
lean_inc(v_a_1886_);
lean_dec(v___x_1882_);
v___x_1888_ = lean_box(0);
v_isShared_1889_ = v_isSharedCheck_1893_;
goto v_resetjp_1887_;
}
v_resetjp_1887_:
{
lean_object* v___x_1891_; 
if (v_isShared_1889_ == 0)
{
v___x_1891_ = v___x_1888_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1892_; 
v_reuseFailAlloc_1892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1892_, 0, v_a_1886_);
v___x_1891_ = v_reuseFailAlloc_1892_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
return v___x_1891_;
}
}
}
}
else
{
lean_dec(v_declName_1877_);
lean_dec(v_a_1876_);
lean_dec(v_a_1874_);
lean_dec_ref(v___y_1862_);
return v___x_1881_;
}
}
else
{
lean_dec(v_declName_1877_);
lean_dec(v_a_1876_);
lean_dec(v_a_1874_);
lean_dec_ref(v___y_1862_);
return v___x_1878_;
}
}
else
{
lean_object* v_a_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1901_; 
lean_dec(v_a_1874_);
lean_dec_ref(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec(v_fst_1854_);
lean_dec(v_fst_1850_);
v_a_1894_ = lean_ctor_get(v___x_1875_, 0);
v_isSharedCheck_1901_ = !lean_is_exclusive(v___x_1875_);
if (v_isSharedCheck_1901_ == 0)
{
v___x_1896_ = v___x_1875_;
v_isShared_1897_ = v_isSharedCheck_1901_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_a_1894_);
lean_dec(v___x_1875_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1901_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___x_1899_; 
if (v_isShared_1897_ == 0)
{
v___x_1899_ = v___x_1896_;
goto v_reusejp_1898_;
}
else
{
lean_object* v_reuseFailAlloc_1900_; 
v_reuseFailAlloc_1900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1900_, 0, v_a_1894_);
v___x_1899_ = v_reuseFailAlloc_1900_;
goto v_reusejp_1898_;
}
v_reusejp_1898_:
{
return v___x_1899_;
}
}
}
}
else
{
lean_object* v_a_1902_; lean_object* v___x_1904_; uint8_t v_isShared_1905_; uint8_t v_isSharedCheck_1909_; 
lean_dec_ref(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec(v_fst_1854_);
lean_dec(v_fst_1850_);
lean_dec(v_a_1825_);
v_a_1902_ = lean_ctor_get(v___x_1873_, 0);
v_isSharedCheck_1909_ = !lean_is_exclusive(v___x_1873_);
if (v_isSharedCheck_1909_ == 0)
{
v___x_1904_ = v___x_1873_;
v_isShared_1905_ = v_isSharedCheck_1909_;
goto v_resetjp_1903_;
}
else
{
lean_inc(v_a_1902_);
lean_dec(v___x_1873_);
v___x_1904_ = lean_box(0);
v_isShared_1905_ = v_isSharedCheck_1909_;
goto v_resetjp_1903_;
}
v_resetjp_1903_:
{
lean_object* v___x_1907_; 
if (v_isShared_1905_ == 0)
{
v___x_1907_ = v___x_1904_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1908_; 
v_reuseFailAlloc_1908_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1908_, 0, v_a_1902_);
v___x_1907_ = v_reuseFailAlloc_1908_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
return v___x_1907_;
}
}
}
}
else
{
lean_dec_ref(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec(v_snd_1855_);
lean_dec(v_fst_1854_);
lean_dec(v_fst_1850_);
lean_dec(v_a_1825_);
return v___x_1872_;
}
}
else
{
lean_dec_ref(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec(v_snd_1855_);
lean_dec(v_fst_1854_);
lean_dec(v_fst_1850_);
lean_dec(v_a_1825_);
lean_dec_ref(v_docCtx_1810_);
return v___x_1871_;
}
}
else
{
lean_object* v_a_1910_; lean_object* v___x_1912_; uint8_t v_isShared_1913_; uint8_t v_isSharedCheck_1917_; 
lean_dec_ref(v___y_1862_);
lean_dec_ref(v___y_1861_);
lean_dec(v_snd_1855_);
lean_dec(v_fst_1854_);
lean_dec(v_fst_1850_);
lean_dec(v_a_1825_);
lean_dec_ref(v_docCtx_1810_);
v_a_1910_ = lean_ctor_get(v___x_1869_, 0);
v_isSharedCheck_1917_ = !lean_is_exclusive(v___x_1869_);
if (v_isSharedCheck_1917_ == 0)
{
v___x_1912_ = v___x_1869_;
v_isShared_1913_ = v_isSharedCheck_1917_;
goto v_resetjp_1911_;
}
else
{
lean_inc(v_a_1910_);
lean_dec(v___x_1869_);
v___x_1912_ = lean_box(0);
v_isShared_1913_ = v_isSharedCheck_1917_;
goto v_resetjp_1911_;
}
v_resetjp_1911_:
{
lean_object* v___x_1915_; 
if (v_isShared_1913_ == 0)
{
v___x_1915_ = v___x_1912_;
goto v_reusejp_1914_;
}
else
{
lean_object* v_reuseFailAlloc_1916_; 
v_reuseFailAlloc_1916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1916_, 0, v_a_1910_);
v___x_1915_ = v_reuseFailAlloc_1916_;
goto v_reusejp_1914_;
}
v_reusejp_1914_:
{
return v___x_1915_;
}
}
}
}
v___jp_1920_:
{
lean_object* v_declName_1930_; lean_object* v_type_1931_; lean_object* v_numFixed_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___f_1935_; lean_object* v___x_1936_; uint8_t v___x_1937_; lean_object* v___x_1938_; 
v_declName_1930_ = lean_ctor_get(v_snd_1855_, 3);
v_type_1931_ = lean_ctor_get(v_snd_1855_, 6);
v_numFixed_1932_ = lean_ctor_get(v_fst_1850_, 0);
v___x_1933_ = lean_box_usize(v_sz_1840_);
v___x_1934_ = ((lean_object*)(l_Lean_Elab_wfRecursion___boxed__const__1));
lean_inc(v_fst_1850_);
lean_inc(v_declName_1930_);
lean_inc(v_fst_1854_);
lean_inc(v_snd_1855_);
lean_inc(v_a_1825_);
v___f_1935_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__4___boxed), 20, 11);
lean_closure_set(v___f_1935_, 0, v___x_1933_);
lean_closure_set(v___f_1935_, 1, v___x_1934_);
lean_closure_set(v___f_1935_, 2, v_a_1825_);
lean_closure_set(v___f_1935_, 3, v_snd_1855_);
lean_closure_set(v___f_1935_, 4, v___y_1921_);
lean_closure_set(v___f_1935_, 5, v_fst_1854_);
lean_closure_set(v___f_1935_, 6, v___x_1826_);
lean_closure_set(v___f_1935_, 7, v___x_1919_);
lean_closure_set(v___f_1935_, 8, v_declName_1930_);
lean_closure_set(v___f_1935_, 9, v_fst_1850_);
lean_closure_set(v___f_1935_, 10, v_wf_1923_);
lean_inc(v_numFixed_1932_);
v___x_1936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1936_, 0, v_numFixed_1932_);
v___x_1937_ = 0;
lean_inc_ref(v_type_1931_);
v___x_1938_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg(v_type_1931_, v___x_1936_, v___f_1935_, v___x_1937_, v___x_1937_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_);
if (lean_ptr_tag(v___x_1938_) == 0)
{
lean_object* v_a_1939_; lean_object* v___x_1940_; lean_object* v_a_1941_; uint8_t v___x_1942_; 
v_a_1939_ = lean_ctor_get(v___x_1938_, 0);
lean_inc(v_a_1939_);
lean_dec_ref_known(v___x_1938_, 1);
v___x_1940_ = l_Lean_Elab_wfRecursion___lam__2(v___x_1919_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_);
v_a_1941_ = lean_ctor_get(v___x_1940_, 0);
lean_inc(v_a_1941_);
lean_dec_ref(v___x_1940_);
v___x_1942_ = lean_unbox(v_a_1941_);
lean_dec(v_a_1941_);
if (v___x_1942_ == 0)
{
lean_del_object(v___x_1857_);
lean_del_object(v___x_1852_);
v___y_1860_ = v___x_1937_;
v___y_1861_ = v_a_1939_;
v___y_1862_ = v___y_1922_;
v___y_1863_ = v___y_1924_;
v___y_1864_ = v___y_1925_;
v___y_1865_ = v___y_1926_;
v___y_1866_ = v___y_1927_;
v___y_1867_ = v___y_1928_;
v___y_1868_ = v___y_1929_;
goto v___jp_1859_;
}
else
{
lean_object* v_declName_1943_; lean_object* v_value_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1948_; 
v_declName_1943_ = lean_ctor_get(v_a_1939_, 3);
v_value_1944_ = lean_ctor_get(v_a_1939_, 7);
v___x_1945_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__4, &l_Lean_Elab_wfRecursion___closed__4_once, _init_l_Lean_Elab_wfRecursion___closed__4);
lean_inc(v_declName_1943_);
v___x_1946_ = l_Lean_MessageData_ofName(v_declName_1943_);
if (v_isShared_1858_ == 0)
{
lean_ctor_set_tag(v___x_1857_, 7);
lean_ctor_set(v___x_1857_, 1, v___x_1946_);
lean_ctor_set(v___x_1857_, 0, v___x_1945_);
v___x_1948_ = v___x_1857_;
goto v_reusejp_1947_;
}
else
{
lean_object* v_reuseFailAlloc_1956_; 
v_reuseFailAlloc_1956_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1956_, 0, v___x_1945_);
lean_ctor_set(v_reuseFailAlloc_1956_, 1, v___x_1946_);
v___x_1948_ = v_reuseFailAlloc_1956_;
goto v_reusejp_1947_;
}
v_reusejp_1947_:
{
lean_object* v___x_1949_; lean_object* v___x_1951_; 
v___x_1949_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__6, &l_Lean_Elab_wfRecursion___closed__6_once, _init_l_Lean_Elab_wfRecursion___closed__6);
if (v_isShared_1853_ == 0)
{
lean_ctor_set_tag(v___x_1852_, 7);
lean_ctor_set(v___x_1852_, 1, v___x_1949_);
lean_ctor_set(v___x_1852_, 0, v___x_1948_);
v___x_1951_ = v___x_1852_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v___x_1948_);
lean_ctor_set(v_reuseFailAlloc_1955_, 1, v___x_1949_);
v___x_1951_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; 
lean_inc_ref(v_value_1944_);
v___x_1952_ = l_Lean_MessageData_ofExpr(v_value_1944_);
v___x_1953_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1951_);
lean_ctor_set(v___x_1953_, 1, v___x_1952_);
v___x_1954_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v___x_1919_, v___x_1953_, v___y_1926_, v___y_1927_, v___y_1928_, v___y_1929_);
if (lean_ptr_tag(v___x_1954_) == 0)
{
lean_dec_ref_known(v___x_1954_, 1);
v___y_1860_ = v___x_1937_;
v___y_1861_ = v_a_1939_;
v___y_1862_ = v___y_1922_;
v___y_1863_ = v___y_1924_;
v___y_1864_ = v___y_1925_;
v___y_1865_ = v___y_1926_;
v___y_1866_ = v___y_1927_;
v___y_1867_ = v___y_1928_;
v___y_1868_ = v___y_1929_;
goto v___jp_1859_;
}
else
{
lean_dec(v_a_1939_);
lean_dec_ref(v___y_1922_);
lean_dec(v_snd_1855_);
lean_dec(v_fst_1854_);
lean_dec(v_fst_1850_);
lean_dec(v_a_1825_);
lean_dec_ref(v_docCtx_1810_);
return v___x_1954_;
}
}
}
}
}
else
{
lean_object* v_a_1957_; lean_object* v___x_1959_; uint8_t v_isShared_1960_; uint8_t v_isSharedCheck_1964_; 
lean_dec_ref(v___y_1922_);
lean_del_object(v___x_1857_);
lean_dec(v_snd_1855_);
lean_dec(v_fst_1854_);
lean_del_object(v___x_1852_);
lean_dec(v_fst_1850_);
lean_dec(v_a_1825_);
lean_dec_ref(v_docCtx_1810_);
v_a_1957_ = lean_ctor_get(v___x_1938_, 0);
v_isSharedCheck_1964_ = !lean_is_exclusive(v___x_1938_);
if (v_isSharedCheck_1964_ == 0)
{
v___x_1959_ = v___x_1938_;
v_isShared_1960_ = v_isSharedCheck_1964_;
goto v_resetjp_1958_;
}
else
{
lean_inc(v_a_1957_);
lean_dec(v___x_1938_);
v___x_1959_ = lean_box(0);
v_isShared_1960_ = v_isSharedCheck_1964_;
goto v_resetjp_1958_;
}
v_resetjp_1958_:
{
lean_object* v___x_1962_; 
if (v_isShared_1960_ == 0)
{
v___x_1962_ = v___x_1959_;
goto v_reusejp_1961_;
}
else
{
lean_object* v_reuseFailAlloc_1963_; 
v_reuseFailAlloc_1963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1963_, 0, v_a_1957_);
v___x_1962_ = v_reuseFailAlloc_1963_;
goto v_reusejp_1961_;
}
v_reusejp_1961_:
{
return v___x_1962_;
}
}
}
}
v___jp_1965_:
{
if (lean_obj_tag(v_termMeasures_x3f_1822_) == 1)
{
lean_object* v_val_1975_; 
lean_dec_ref(v___y_1968_);
v_val_1975_ = lean_ctor_get(v_termMeasures_x3f_1822_, 0);
lean_inc(v_val_1975_);
lean_dec_ref_known(v_termMeasures_x3f_1822_, 1);
v___y_1921_ = v___y_1967_;
v___y_1922_ = v___y_1966_;
v_wf_1923_ = v_val_1975_;
v___y_1924_ = v___y_1969_;
v___y_1925_ = v___y_1970_;
v___y_1926_ = v___y_1971_;
v___y_1927_ = v___y_1972_;
v___y_1928_ = v___y_1973_;
v___y_1929_ = v___y_1974_;
goto v___jp_1920_;
}
else
{
uint8_t v___x_1976_; lean_object* v___x_1977_; 
lean_dec(v_termMeasures_x3f_1822_);
v___x_1976_ = 1;
v___x_1977_ = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg(v___y_1968_, v___x_1976_, v___y_1969_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_);
if (lean_ptr_tag(v___x_1977_) == 0)
{
lean_object* v_a_1978_; 
v_a_1978_ = lean_ctor_get(v___x_1977_, 0);
lean_inc(v_a_1978_);
lean_dec_ref_known(v___x_1977_, 1);
v___y_1921_ = v___y_1967_;
v___y_1922_ = v___y_1966_;
v_wf_1923_ = v_a_1978_;
v___y_1924_ = v___y_1969_;
v___y_1925_ = v___y_1970_;
v___y_1926_ = v___y_1971_;
v___y_1927_ = v___y_1972_;
v___y_1928_ = v___y_1973_;
v___y_1929_ = v___y_1974_;
goto v___jp_1920_;
}
else
{
lean_object* v_a_1979_; lean_object* v___x_1981_; uint8_t v_isShared_1982_; uint8_t v_isSharedCheck_1986_; 
lean_dec_ref(v___y_1967_);
lean_dec_ref(v___y_1966_);
lean_del_object(v___x_1857_);
lean_dec(v_snd_1855_);
lean_dec(v_fst_1854_);
lean_del_object(v___x_1852_);
lean_dec(v_fst_1850_);
lean_dec(v_a_1825_);
lean_dec_ref(v_docCtx_1810_);
v_a_1979_ = lean_ctor_get(v___x_1977_, 0);
v_isSharedCheck_1986_ = !lean_is_exclusive(v___x_1977_);
if (v_isSharedCheck_1986_ == 0)
{
v___x_1981_ = v___x_1977_;
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
else
{
lean_inc(v_a_1979_);
lean_dec(v___x_1977_);
v___x_1981_ = lean_box(0);
v_isShared_1982_ = v_isSharedCheck_1986_;
goto v_resetjp_1980_;
}
v_resetjp_1980_:
{
lean_object* v___x_1984_; 
if (v_isShared_1982_ == 0)
{
v___x_1984_ = v___x_1981_;
goto v_reusejp_1983_;
}
else
{
lean_object* v_reuseFailAlloc_1985_; 
v_reuseFailAlloc_1985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1985_, 0, v_a_1979_);
v___x_1984_ = v_reuseFailAlloc_1985_;
goto v_reusejp_1983_;
}
v_reusejp_1983_:
{
return v___x_1984_;
}
}
}
}
}
v___jp_1987_:
{
lean_object* v___x_1994_; lean_object* v_env_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; 
v___x_1994_ = lean_st_ref_get(v___y_1993_);
v_env_1995_ = lean_ctor_get(v___x_1994_, 0);
lean_inc_ref(v_env_1995_);
lean_dec(v___x_1994_);
v___x_1996_ = l_Lean_Environment_unlockAsync(v_env_1995_);
v___x_1997_ = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v___x_1996_, v___f_1918_, v___y_1988_, v___y_1989_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_);
if (lean_ptr_tag(v___x_1997_) == 0)
{
lean_object* v_a_1998_; lean_object* v_fst_1999_; lean_object* v_snd_2000_; lean_object* v___x_2002_; uint8_t v_isShared_2003_; uint8_t v_isSharedCheck_2016_; 
v_a_1998_ = lean_ctor_get(v___x_1997_, 0);
lean_inc(v_a_1998_);
lean_dec_ref_known(v___x_1997_, 1);
v_fst_1999_ = lean_ctor_get(v_a_1998_, 0);
v_snd_2000_ = lean_ctor_get(v_a_1998_, 1);
v_isSharedCheck_2016_ = !lean_is_exclusive(v_a_1998_);
if (v_isSharedCheck_2016_ == 0)
{
v___x_2002_ = v_a_1998_;
v_isShared_2003_ = v_isSharedCheck_2016_;
goto v_resetjp_2001_;
}
else
{
lean_inc(v_snd_2000_);
lean_inc(v_fst_1999_);
lean_dec(v_a_1998_);
v___x_2002_ = lean_box(0);
v_isShared_2003_ = v_isSharedCheck_2016_;
goto v_resetjp_2001_;
}
v_resetjp_2001_:
{
lean_object* v___f_2004_; lean_object* v___x_2005_; lean_object* v_a_2006_; uint8_t v___x_2007_; 
lean_inc(v_fst_1854_);
lean_inc(v_fst_1850_);
lean_inc(v_fst_1999_);
lean_inc(v_a_1825_);
v___f_2004_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__5___boxed), 11, 4);
lean_closure_set(v___f_2004_, 0, v_a_1825_);
lean_closure_set(v___f_2004_, 1, v_fst_1999_);
lean_closure_set(v___f_2004_, 2, v_fst_1850_);
lean_closure_set(v___f_2004_, 3, v_fst_1854_);
v___x_2005_ = l_Lean_Elab_wfRecursion___lam__2(v___x_1919_, v___y_1988_, v___y_1989_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_);
v_a_2006_ = lean_ctor_get(v___x_2005_, 0);
lean_inc(v_a_2006_);
lean_dec_ref(v___x_2005_);
v___x_2007_ = lean_unbox(v_a_2006_);
lean_dec(v_a_2006_);
if (v___x_2007_ == 0)
{
lean_del_object(v___x_2002_);
v___y_1966_ = v_snd_2000_;
v___y_1967_ = v_fst_1999_;
v___y_1968_ = v___f_2004_;
v___y_1969_ = v___y_1988_;
v___y_1970_ = v___y_1989_;
v___y_1971_ = v___y_1990_;
v___y_1972_ = v___y_1991_;
v___y_1973_ = v___y_1992_;
v___y_1974_ = v___y_1993_;
goto v___jp_1965_;
}
else
{
lean_object* v_value_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2013_; 
v_value_2008_ = lean_ctor_get(v_snd_1855_, 7);
v___x_2009_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__8, &l_Lean_Elab_wfRecursion___closed__8_once, _init_l_Lean_Elab_wfRecursion___closed__8);
lean_inc_ref(v_value_2008_);
v___x_2010_ = l_Lean_MessageData_ofExpr(v_value_2008_);
v___x_2011_ = l_Lean_indentD(v___x_2010_);
if (v_isShared_2003_ == 0)
{
lean_ctor_set_tag(v___x_2002_, 7);
lean_ctor_set(v___x_2002_, 1, v___x_2011_);
lean_ctor_set(v___x_2002_, 0, v___x_2009_);
v___x_2013_ = v___x_2002_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2015_; 
v_reuseFailAlloc_2015_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2015_, 0, v___x_2009_);
lean_ctor_set(v_reuseFailAlloc_2015_, 1, v___x_2011_);
v___x_2013_ = v_reuseFailAlloc_2015_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
lean_object* v___x_2014_; 
v___x_2014_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v___x_1919_, v___x_2013_, v___y_1990_, v___y_1991_, v___y_1992_, v___y_1993_);
if (lean_ptr_tag(v___x_2014_) == 0)
{
lean_dec_ref_known(v___x_2014_, 1);
v___y_1966_ = v_snd_2000_;
v___y_1967_ = v_fst_1999_;
v___y_1968_ = v___f_2004_;
v___y_1969_ = v___y_1988_;
v___y_1970_ = v___y_1989_;
v___y_1971_ = v___y_1990_;
v___y_1972_ = v___y_1991_;
v___y_1973_ = v___y_1992_;
v___y_1974_ = v___y_1993_;
goto v___jp_1965_;
}
else
{
lean_dec_ref(v___f_2004_);
lean_dec(v_snd_2000_);
lean_dec(v_fst_1999_);
lean_del_object(v___x_1857_);
lean_dec(v_snd_1855_);
lean_dec(v_fst_1854_);
lean_del_object(v___x_1852_);
lean_dec(v_fst_1850_);
lean_dec(v_a_1825_);
lean_dec(v_termMeasures_x3f_1822_);
lean_dec_ref(v_docCtx_1810_);
return v___x_2014_;
}
}
}
}
}
else
{
lean_object* v_a_2017_; lean_object* v___x_2019_; uint8_t v_isShared_2020_; uint8_t v_isSharedCheck_2024_; 
lean_del_object(v___x_1857_);
lean_dec(v_snd_1855_);
lean_dec(v_fst_1854_);
lean_del_object(v___x_1852_);
lean_dec(v_fst_1850_);
lean_dec(v_a_1825_);
lean_dec(v_termMeasures_x3f_1822_);
lean_dec_ref(v_docCtx_1810_);
v_a_2017_ = lean_ctor_get(v___x_1997_, 0);
v_isSharedCheck_2024_ = !lean_is_exclusive(v___x_1997_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_2019_ = v___x_1997_;
v_isShared_2020_ = v_isSharedCheck_2024_;
goto v_resetjp_2018_;
}
else
{
lean_inc(v_a_2017_);
lean_dec(v___x_1997_);
v___x_2019_ = lean_box(0);
v_isShared_2020_ = v_isSharedCheck_2024_;
goto v_resetjp_2018_;
}
v_resetjp_2018_:
{
lean_object* v___x_2022_; 
if (v_isShared_2020_ == 0)
{
v___x_2022_ = v___x_2019_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_a_2017_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2036_; lean_object* v___x_2038_; uint8_t v_isShared_2039_; uint8_t v_isSharedCheck_2043_; 
lean_dec(v_a_1825_);
lean_dec(v_termMeasures_x3f_1822_);
lean_dec_ref(v_docCtx_1810_);
v_a_2036_ = lean_ctor_get(v___x_1847_, 0);
v_isSharedCheck_2043_ = !lean_is_exclusive(v___x_1847_);
if (v_isSharedCheck_2043_ == 0)
{
v___x_2038_ = v___x_1847_;
v_isShared_2039_ = v_isSharedCheck_2043_;
goto v_resetjp_2037_;
}
else
{
lean_inc(v_a_2036_);
lean_dec(v___x_1847_);
v___x_2038_ = lean_box(0);
v_isShared_2039_ = v_isSharedCheck_2043_;
goto v_resetjp_2037_;
}
v_resetjp_2037_:
{
lean_object* v___x_2041_; 
if (v_isShared_2039_ == 0)
{
v___x_2041_ = v___x_2038_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2042_; 
v_reuseFailAlloc_2042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2042_, 0, v_a_2036_);
v___x_2041_ = v_reuseFailAlloc_2042_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
return v___x_2041_;
}
}
}
v___jp_1827_:
{
size_t v_sz_1836_; lean_object* v___x_1837_; 
v_sz_1836_ = lean_array_size(v___y_1829_);
lean_inc(v___y_1828_);
v___x_1837_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg(v___y_1828_, v___y_1829_, v_sz_1836_, v___x_1821_, v___x_1826_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_);
if (lean_ptr_tag(v___x_1837_) == 0)
{
lean_object* v___x_1838_; 
lean_dec_ref_known(v___x_1837_, 1);
v___x_1838_ = l_Lean_enableRealizationsForConst(v___y_1828_, v___y_1834_, v___y_1835_);
if (lean_ptr_tag(v___x_1838_) == 0)
{
lean_object* v___x_1839_; 
lean_dec_ref_known(v___x_1838_, 1);
v___x_1839_ = l_Lean_Elab_Mutual_addPreDefAttributes(v___y_1829_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_, v___y_1834_, v___y_1835_);
return v___x_1839_;
}
else
{
lean_dec_ref(v___y_1829_);
return v___x_1838_;
}
}
else
{
lean_dec_ref(v___y_1829_);
lean_dec(v___y_1828_);
return v___x_1837_;
}
}
}
else
{
lean_object* v_a_2044_; lean_object* v___x_2046_; uint8_t v_isShared_2047_; uint8_t v_isSharedCheck_2051_; 
lean_dec(v_termMeasures_x3f_1822_);
lean_dec_ref(v_docCtx_1810_);
v_a_2044_ = lean_ctor_get(v___x_1824_, 0);
v_isSharedCheck_2051_ = !lean_is_exclusive(v___x_1824_);
if (v_isSharedCheck_2051_ == 0)
{
v___x_2046_ = v___x_1824_;
v_isShared_2047_ = v_isSharedCheck_2051_;
goto v_resetjp_2045_;
}
else
{
lean_inc(v_a_2044_);
lean_dec(v___x_1824_);
v___x_2046_ = lean_box(0);
v_isShared_2047_ = v_isSharedCheck_2051_;
goto v_resetjp_2045_;
}
v_resetjp_2045_:
{
lean_object* v___x_2049_; 
if (v_isShared_2047_ == 0)
{
v___x_2049_ = v___x_2046_;
goto v_reusejp_2048_;
}
else
{
lean_object* v_reuseFailAlloc_2050_; 
v_reuseFailAlloc_2050_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2050_, 0, v_a_2044_);
v___x_2049_ = v_reuseFailAlloc_2050_;
goto v_reusejp_2048_;
}
v_reusejp_2048_:
{
return v___x_2049_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___boxed(lean_object* v_docCtx_2052_, lean_object* v_preDefs_2053_, lean_object* v_termMeasure_x3fs_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_, lean_object* v_a_2060_, lean_object* v_a_2061_){
_start:
{
lean_object* v_res_2062_; 
v_res_2062_ = l_Lean_Elab_wfRecursion(v_docCtx_2052_, v_preDefs_2053_, v_termMeasure_x3fs_2054_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_, v_a_2059_, v_a_2060_);
lean_dec(v_a_2060_);
lean_dec_ref(v_a_2059_);
lean_dec(v_a_2058_);
lean_dec_ref(v_a_2057_);
lean_dec(v_a_2056_);
lean_dec_ref(v_a_2055_);
return v_res_2062_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0(lean_object* v_00_u03b1_2063_, lean_object* v_msg_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_){
_start:
{
lean_object* v___x_2072_; 
v___x_2072_ = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v_msg_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_);
return v___x_2072_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___boxed(lean_object* v_00_u03b1_2073_, lean_object* v_msg_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_){
_start:
{
lean_object* v_res_2082_; 
v_res_2082_ = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0(v_00_u03b1_2073_, v_msg_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
lean_dec(v___y_2080_);
lean_dec_ref(v___y_2079_);
lean_dec(v___y_2078_);
lean_dec_ref(v___y_2077_);
lean_dec(v___y_2076_);
lean_dec_ref(v___y_2075_);
return v_res_2082_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2(size_t v_sz_2083_, size_t v_i_2084_, lean_object* v_bs_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_){
_start:
{
lean_object* v___x_2093_; 
v___x_2093_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(v_sz_2083_, v_i_2084_, v_bs_2085_, v___y_2090_, v___y_2091_);
return v___x_2093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___boxed(lean_object* v_sz_2094_, lean_object* v_i_2095_, lean_object* v_bs_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_){
_start:
{
size_t v_sz_boxed_2104_; size_t v_i_boxed_2105_; lean_object* v_res_2106_; 
v_sz_boxed_2104_ = lean_unbox_usize(v_sz_2094_);
lean_dec(v_sz_2094_);
v_i_boxed_2105_ = lean_unbox_usize(v_i_2095_);
lean_dec(v_i_2095_);
v_res_2106_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2(v_sz_boxed_2104_, v_i_boxed_2105_, v_bs_2096_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_, v___y_2101_, v___y_2102_);
lean_dec(v___y_2102_);
lean_dec_ref(v___y_2101_);
lean_dec(v___y_2100_);
lean_dec_ref(v___y_2099_);
lean_dec(v___y_2098_);
lean_dec_ref(v___y_2097_);
return v_res_2106_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3(lean_object* v_as_2107_, size_t v_sz_2108_, size_t v_i_2109_, lean_object* v_b_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_){
_start:
{
lean_object* v___x_2118_; 
v___x_2118_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(v_as_2107_, v_sz_2108_, v_i_2109_, v_b_2110_, v___y_2115_, v___y_2116_);
return v___x_2118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___boxed(lean_object* v_as_2119_, lean_object* v_sz_2120_, lean_object* v_i_2121_, lean_object* v_b_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_){
_start:
{
size_t v_sz_boxed_2130_; size_t v_i_boxed_2131_; lean_object* v_res_2132_; 
v_sz_boxed_2130_ = lean_unbox_usize(v_sz_2120_);
lean_dec(v_sz_2120_);
v_i_boxed_2131_ = lean_unbox_usize(v_i_2121_);
lean_dec(v_i_2121_);
v_res_2132_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3(v_as_2119_, v_sz_boxed_2130_, v_i_boxed_2131_, v_b_2122_, v___y_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_, v___y_2128_);
lean_dec(v___y_2128_);
lean_dec_ref(v___y_2127_);
lean_dec(v___y_2126_);
lean_dec_ref(v___y_2125_);
lean_dec(v___y_2124_);
lean_dec_ref(v___y_2123_);
lean_dec_ref(v_as_2119_);
return v_res_2132_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4(lean_object* v_a_2133_, lean_object* v_as_2134_, size_t v_sz_2135_, size_t v_i_2136_, lean_object* v_bs_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_){
_start:
{
lean_object* v___x_2145_; 
v___x_2145_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(v_a_2133_, v_sz_2135_, v_i_2136_, v_bs_2137_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_);
return v___x_2145_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___boxed(lean_object* v_a_2146_, lean_object* v_as_2147_, lean_object* v_sz_2148_, lean_object* v_i_2149_, lean_object* v_bs_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
size_t v_sz_boxed_2158_; size_t v_i_boxed_2159_; lean_object* v_res_2160_; 
v_sz_boxed_2158_ = lean_unbox_usize(v_sz_2148_);
lean_dec(v_sz_2148_);
v_i_boxed_2159_ = lean_unbox_usize(v_i_2149_);
lean_dec(v_i_2149_);
v_res_2160_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4(v_a_2146_, v_as_2147_, v_sz_boxed_2158_, v_i_boxed_2159_, v_bs_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
lean_dec(v___y_2154_);
lean_dec_ref(v___y_2153_);
lean_dec(v___y_2152_);
lean_dec_ref(v___y_2151_);
lean_dec_ref(v_as_2147_);
return v_res_2160_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7(lean_object* v___x_2161_, size_t v_sz_2162_, size_t v_i_2163_, lean_object* v_bs_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_){
_start:
{
lean_object* v___x_2172_; 
v___x_2172_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(v___x_2161_, v_sz_2162_, v_i_2163_, v_bs_2164_, v___y_2169_, v___y_2170_);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___boxed(lean_object* v___x_2173_, lean_object* v_sz_2174_, lean_object* v_i_2175_, lean_object* v_bs_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_){
_start:
{
size_t v_sz_boxed_2184_; size_t v_i_boxed_2185_; lean_object* v_res_2186_; 
v_sz_boxed_2184_ = lean_unbox_usize(v_sz_2174_);
lean_dec(v_sz_2174_);
v_i_boxed_2185_ = lean_unbox_usize(v_i_2175_);
lean_dec(v_i_2175_);
v_res_2186_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7(v___x_2173_, v_sz_boxed_2184_, v_i_boxed_2185_, v_bs_2176_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_);
lean_dec(v___y_2182_);
lean_dec_ref(v___y_2181_);
lean_dec(v___y_2180_);
lean_dec_ref(v___y_2179_);
lean_dec(v___y_2178_);
lean_dec_ref(v___y_2177_);
return v_res_2186_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8(lean_object* v_00_u03b1_2187_, lean_object* v_env_2188_, lean_object* v_x_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_){
_start:
{
lean_object* v___x_2197_; 
v___x_2197_ = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v_env_2188_, v_x_2189_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_);
return v___x_2197_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___boxed(lean_object* v_00_u03b1_2198_, lean_object* v_env_2199_, lean_object* v_x_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_){
_start:
{
lean_object* v_res_2208_; 
v_res_2208_ = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8(v_00_u03b1_2198_, v_env_2199_, v_x_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_);
lean_dec(v___y_2206_);
lean_dec_ref(v___y_2205_);
lean_dec(v___y_2204_);
lean_dec_ref(v___y_2203_);
lean_dec(v___y_2202_);
lean_dec_ref(v___y_2201_);
return v_res_2208_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10(lean_object* v_env_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_, lean_object* v___y_2215_){
_start:
{
lean_object* v___x_2217_; 
v___x_2217_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_2209_, v___y_2213_, v___y_2215_);
return v___x_2217_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___boxed(lean_object* v_env_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_){
_start:
{
lean_object* v_res_2226_; 
v_res_2226_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10(v_env_2218_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_);
lean_dec(v___y_2224_);
lean_dec_ref(v___y_2223_);
lean_dec(v___y_2222_);
lean_dec_ref(v___y_2221_);
lean_dec(v___y_2220_);
lean_dec_ref(v___y_2219_);
return v_res_2226_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14(lean_object* v_00_u03b2_2227_){
_start:
{
lean_object* v___x_2228_; 
v___x_2228_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
return v___x_2228_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg(){
_start:
{
lean_object* v___x_2230_; 
v___x_2230_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
return v___x_2230_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg___boxed(lean_object* v___dummy_2231_){
_start:
{
lean_object* v_res_2232_; 
v_res_2232_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg();
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12(lean_object* v_00_u03b2_2233_){
_start:
{
lean_object* v___x_2234_; 
v___x_2234_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
return v___x_2234_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17(lean_object* v_cls_2235_, lean_object* v_msg_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_){
_start:
{
lean_object* v___x_2244_; 
v___x_2244_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v_cls_2235_, v_msg_2236_, v___y_2239_, v___y_2240_, v___y_2241_, v___y_2242_);
return v___x_2244_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___boxed(lean_object* v_cls_2245_, lean_object* v_msg_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_){
_start:
{
lean_object* v_res_2254_; 
v_res_2254_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17(v_cls_2245_, v_msg_2246_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_);
lean_dec(v___y_2252_);
lean_dec_ref(v___y_2251_);
lean_dec(v___y_2250_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
return v_res_2254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19(size_t v_sz_2255_, size_t v_i_2256_, lean_object* v_bs_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_){
_start:
{
lean_object* v___x_2265_; 
v___x_2265_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg(v_sz_2255_, v_i_2256_, v_bs_2257_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_);
return v___x_2265_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___boxed(lean_object* v_sz_2266_, lean_object* v_i_2267_, lean_object* v_bs_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_){
_start:
{
size_t v_sz_boxed_2276_; size_t v_i_boxed_2277_; lean_object* v_res_2278_; 
v_sz_boxed_2276_ = lean_unbox_usize(v_sz_2266_);
lean_dec(v_sz_2266_);
v_i_boxed_2277_ = lean_unbox_usize(v_i_2267_);
lean_dec(v_i_2267_);
v_res_2278_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19(v_sz_boxed_2276_, v_i_boxed_2277_, v_bs_2268_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_, v___y_2274_);
lean_dec(v___y_2274_);
lean_dec_ref(v___y_2273_);
lean_dec(v___y_2272_);
lean_dec_ref(v___y_2271_);
lean_dec(v___y_2270_);
lean_dec_ref(v___y_2269_);
return v_res_2278_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20(lean_object* v___x_2279_, lean_object* v_as_2280_, size_t v_sz_2281_, size_t v_i_2282_, lean_object* v_b_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_){
_start:
{
lean_object* v___x_2291_; 
v___x_2291_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg(v___x_2279_, v_as_2280_, v_sz_2281_, v_i_2282_, v_b_2283_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_);
return v___x_2291_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___boxed(lean_object* v___x_2292_, lean_object* v_as_2293_, lean_object* v_sz_2294_, lean_object* v_i_2295_, lean_object* v_b_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_){
_start:
{
size_t v_sz_boxed_2304_; size_t v_i_boxed_2305_; lean_object* v_res_2306_; 
v_sz_boxed_2304_ = lean_unbox_usize(v_sz_2294_);
lean_dec(v_sz_2294_);
v_i_boxed_2305_ = lean_unbox_usize(v_i_2295_);
lean_dec(v_i_2295_);
v_res_2306_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20(v___x_2292_, v_as_2293_, v_sz_boxed_2304_, v_i_boxed_2305_, v_b_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_);
lean_dec(v___y_2302_);
lean_dec_ref(v___y_2301_);
lean_dec(v___y_2300_);
lean_dec_ref(v___y_2299_);
lean_dec(v___y_2298_);
lean_dec_ref(v___y_2297_);
lean_dec_ref(v_as_2293_);
return v_res_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21(lean_object* v_00_u03b1_2307_, lean_object* v_x_2308_, uint8_t v_when_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_){
_start:
{
lean_object* v___x_2317_; 
v___x_2317_ = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg(v_x_2308_, v_when_2309_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_);
return v___x_2317_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___boxed(lean_object* v_00_u03b1_2318_, lean_object* v_x_2319_, lean_object* v_when_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_){
_start:
{
uint8_t v_when_boxed_2328_; lean_object* v_res_2329_; 
v_when_boxed_2328_ = lean_unbox(v_when_2320_);
v_res_2329_ = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21(v_00_u03b1_2318_, v_x_2319_, v_when_boxed_2328_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_);
lean_dec(v___y_2326_);
lean_dec_ref(v___y_2325_);
lean_dec(v___y_2324_);
lean_dec_ref(v___y_2323_);
lean_dec(v___y_2322_);
lean_dec_ref(v___y_2321_);
return v_res_2329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1(lean_object* v_msgData_2330_, lean_object* v_macroStack_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_){
_start:
{
lean_object* v___x_2339_; 
v___x_2339_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(v_msgData_2330_, v_macroStack_2331_, v___y_2336_);
return v___x_2339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___boxed(lean_object* v_msgData_2340_, lean_object* v_macroStack_2341_, lean_object* v___y_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_){
_start:
{
lean_object* v_res_2349_; 
v_res_2349_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1(v_msgData_2340_, v_macroStack_2341_, v___y_2342_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_, v___y_2347_);
lean_dec(v___y_2347_);
lean_dec_ref(v___y_2346_);
lean_dec(v___y_2345_);
lean_dec_ref(v___y_2344_);
lean_dec(v___y_2343_);
lean_dec_ref(v___y_2342_);
return v_res_2349_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17(lean_object* v_ref_2350_, lean_object* v_msgData_2351_, uint8_t v_severity_2352_, uint8_t v_isSilent_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_){
_start:
{
lean_object* v___x_2361_; 
v___x_2361_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg(v_ref_2350_, v_msgData_2351_, v_severity_2352_, v_isSilent_2353_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_);
return v___x_2361_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___boxed(lean_object* v_ref_2362_, lean_object* v_msgData_2363_, lean_object* v_severity_2364_, lean_object* v_isSilent_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_){
_start:
{
uint8_t v_severity_boxed_2373_; uint8_t v_isSilent_boxed_2374_; lean_object* v_res_2375_; 
v_severity_boxed_2373_ = lean_unbox(v_severity_2364_);
v_isSilent_boxed_2374_ = lean_unbox(v_isSilent_2365_);
v_res_2375_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17(v_ref_2362_, v_msgData_2363_, v_severity_boxed_2373_, v_isSilent_boxed_2374_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec(v___y_2369_);
lean_dec_ref(v___y_2368_);
lean_dec(v___y_2367_);
lean_dec_ref(v___y_2366_);
lean_dec(v_ref_2362_);
return v_res_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25(lean_object* v_00_u03b1_2376_, lean_object* v_x_2377_, uint8_t v_isExporting_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_){
_start:
{
lean_object* v___x_2386_; 
v___x_2386_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg(v_x_2377_, v_isExporting_2378_, v___y_2379_, v___y_2380_, v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_);
return v___x_2386_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___boxed(lean_object* v_00_u03b1_2387_, lean_object* v_x_2388_, lean_object* v_isExporting_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_){
_start:
{
uint8_t v_isExporting_boxed_2397_; lean_object* v_res_2398_; 
v_isExporting_boxed_2397_ = lean_unbox(v_isExporting_2389_);
v_res_2398_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25(v_00_u03b1_2387_, v_x_2388_, v_isExporting_boxed_2397_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_);
lean_dec(v___y_2395_);
lean_dec_ref(v___y_2394_);
lean_dec(v___y_2393_);
lean_dec_ref(v___y_2392_);
lean_dec(v___y_2391_);
lean_dec_ref(v___y_2390_);
return v_res_2398_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2469_; uint8_t v___x_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; 
v___x_2469_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__2));
v___x_2470_ = 0;
v___x_2471_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_));
v___x_2472_ = l_Lean_registerTraceClass(v___x_2469_, v___x_2470_, v___x_2471_);
return v___x_2472_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2____boxed(lean_object* v_a_2473_){
_start:
{
lean_object* v_res_2474_; 
v_res_2474_ = l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_();
return v_res_2474_;
}
}
lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_PackMutual(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_FloatRecApp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Rel(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Fix(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Unfold(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Preprocess(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_GuessLex(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_PreDefinition_WF_Main(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_PreDefinition_WF_PackMutual(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_FloatRecApp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Rel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Fix(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Unfold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Preprocess(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_GuessLex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_();
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_PreDefinition_WF_Main(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_PreDefinition_WF_PackMutual(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_WF_FloatRecApp(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_WF_Rel(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_WF_Fix(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_WF_Unfold(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_WF_Preprocess(uint8_t builtin);
lean_object* initialize_Lean_Elab_PreDefinition_WF_GuessLex(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_PreDefinition_WF_Main(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_PreDefinition_WF_PackMutual(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_WF_FloatRecApp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_WF_Rel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_WF_Fix(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_WF_Unfold(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_WF_Preprocess(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_PreDefinition_WF_GuessLex(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_PreDefinition_WF_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_PreDefinition_WF_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_PreDefinition_WF_Main(builtin);
}
#ifdef __cplusplus
}
#endif
