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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_WF_varyingVarNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Elab_WF_floatRecApp(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_WF_guessLex(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Mutual_cleanPreDef(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Elab_addAsAxiom___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_getFixedParamPerms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldIfArgIsAppOf(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_WF_packMutual(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_WF_mkFix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_eraseRecAppSyntaxExpr(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDeclsFrom(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_copyExtraModUses(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_WF_isNatLtWF(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
struct lean_results_1 l_Lean_Elab_WF_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
uint8_t l_Lean_Elab_DefKind_isTheorem(uint8_t);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_WF_mkBinaryUnfoldEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_enableRealizationsForConst(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Mutual_addPreDefAttributes(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_unlockAsync(lean_object*);
struct lean_results_1 l_Lean_Elab_WF_preDefsFromUnaryNonRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Mutual_addPreDefsFromUnary(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_addAndCompilePartialRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_WF_registerEqnsInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_markAsRecursive___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_WF_mkUnfoldEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
struct lean_results_1 l_Lean_Elab_WF_elabWFRel___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "well-founded recursion cannot be used, `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "` does not take any (non-fixed) arguments"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_wfRecursion___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Elab_wfRecursion___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_wfRecursion___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_wfRecursion___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_wfRecursion___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Elab_wfRecursion___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_wfRecursion___lam__2___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_wfRecursion___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "wfRel: "};
static const lean_object* l_Lean_Elab_wfRecursion___lam__3___closed__0 = (const lean_object*)&l_Lean_Elab_wfRecursion___lam__3___closed__0_value;
static lean_once_cell_t l_Lean_Elab_wfRecursion___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_wfRecursion___lam__3___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_wfRecursion___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "wfRecursion: expected unary function type: "};
static const lean_object* l_Lean_Elab_wfRecursion___lam__4___closed__0 = (const lean_object*)&l_Lean_Elab_wfRecursion___lam__4___closed__0_value;
static lean_once_cell_t l_Lean_Elab_wfRecursion___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_wfRecursion___lam__4___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__4(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_();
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0(lean_object* v_k_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v_b_14_, lean_object* v_c_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_){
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
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_21_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_21_);
lean_dec_ref(v___x_21_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0___boxed(lean_object* v_k_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v_b_25_, lean_object* v_c_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0(v_k_22_, v___y_23_, v___y_24_, v_b_25_, v_c_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
lean_dec(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v___y_24_);
lean_dec_ref(v___y_23_);
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg(lean_object* v_type_33_, lean_object* v_maxFVars_x3f_34_, lean_object* v_k_35_, uint8_t v_cleanupAnnotations_36_, uint8_t v_whnfType_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
lean_object* v___f_45_; lean_object* v___y_46_; uint8_t v___y_47_; 
lean_inc(v___y_39_);
lean_inc_ref(v___y_38_);
v___f_45_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_45_, 0, v_k_35_);
lean_closure_set(v___f_45_, 1, v___y_38_);
lean_closure_set(v___f_45_, 2, v___y_39_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_33_, v_maxFVars_x3f_34_, v___f_45_, v_cleanupAnnotations_36_, v_whnfType_37_, v___y_40_, v___y_41_, v___y_42_, v___y_43_);
v___y_46_ = _res.v0;
v___y_47_ = _res.v1;
}
if (v___y_47_ == 0)
{
struct lean_results_1 _res = {v___y_46_, v___y_47_};
return _res;
}
else
{
uint8_t v_tag_48_; 
v_tag_48_ = 1;
struct lean_results_1 _res = {v___y_46_, v_tag_48_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg___boxed(lean_object* v_type_49_, lean_object* v_maxFVars_x3f_50_, lean_object* v_k_51_, lean_object* v_cleanupAnnotations_52_, lean_object* v_whnfType_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_61_; uint8_t v_whnfType_boxed_62_; lean_object* v_res_63_; 
v_cleanupAnnotations_boxed_61_ = lean_unbox(v_cleanupAnnotations_52_);
v_whnfType_boxed_62_ = lean_unbox(v_whnfType_53_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg(v_type_49_, v_maxFVars_x3f_50_, v_k_51_, v_cleanupAnnotations_boxed_61_, v_whnfType_boxed_62_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
return v_res_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18(lean_object* v_00_u03b1_64_, lean_object* v_type_65_, lean_object* v_maxFVars_x3f_66_, lean_object* v_k_67_, uint8_t v_cleanupAnnotations_68_, uint8_t v_whnfType_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_, lean_object* v___y_75_){
_start:
{
return l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg(v_type_65_, v_maxFVars_x3f_66_, v_k_67_, v_cleanupAnnotations_68_, v_whnfType_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_, v___y_74_, v___y_75_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___boxed(lean_object* v_00_u03b1_79_, lean_object* v_type_80_, lean_object* v_maxFVars_x3f_81_, lean_object* v_k_82_, lean_object* v_cleanupAnnotations_83_, lean_object* v_whnfType_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_92_; uint8_t v_whnfType_boxed_93_; lean_object* v_res_94_; 
v_cleanupAnnotations_boxed_92_ = lean_unbox(v_cleanupAnnotations_83_);
v_whnfType_boxed_93_ = lean_unbox(v_whnfType_84_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18(v_00_u03b1_79_, v_type_80_, v_maxFVars_x3f_81_, v_k_82_, v_cleanupAnnotations_boxed_92_, v_whnfType_boxed_93_, v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_);
v_res_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_94_, 0, _res.v0);
}
lean_dec(v___y_90_);
lean_dec_ref(v___y_89_);
lean_dec(v___y_88_);
lean_dec_ref(v___y_87_);
lean_dec(v___y_86_);
lean_dec_ref(v___y_85_);
return v_res_94_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(lean_object* v_as_95_, size_t v_sz_96_, size_t v_i_97_, lean_object* v_b_98_, lean_object* v___y_99_, lean_object* v___y_100_){
_start:
{
uint8_t v___x_102_; 
v___x_102_ = lean_usize_dec_lt(v_i_97_, v_sz_96_);
if (v___x_102_ == 0)
{
uint8_t v_tag_103_; 
v_tag_103_ = 0;
struct lean_results_1 _res = {v_b_98_, v_tag_103_};
return _res;
}
else
{
lean_object* v___x_104_; lean_object* v_a_105_; lean_object* v___y_106_; uint8_t v___y_107_; 
v___x_104_ = lean_box(0);
v_a_105_ = lean_array_uget_borrowed(v_as_95_, v_i_97_);
lean_inc(v_a_105_);
{
struct lean_results_1 _res = l_Lean_Elab_addAsAxiom___redArg(v_a_105_, v___y_99_, v___y_100_);
v___y_106_ = _res.v0;
v___y_107_ = _res.v1;
}
if (v___y_107_ == 0)
{
size_t v___x_108_; size_t v___x_109_; 
lean_dec(v___y_106_);
v___x_108_ = ((size_t)1ULL);
v___x_109_ = lean_usize_add(v_i_97_, v___x_108_);
v_i_97_ = v___x_109_;
v_b_98_ = v___x_104_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_106_, v___y_107_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg___boxed(lean_object* v_as_112_, lean_object* v_sz_113_, lean_object* v_i_114_, lean_object* v_b_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
size_t v_sz_boxed_119_; size_t v_i_boxed_120_; lean_object* v_res_121_; 
v_sz_boxed_119_ = lean_unbox_usize(v_sz_113_);
lean_dec(v_sz_113_);
v_i_boxed_120_ = lean_unbox_usize(v_i_114_);
lean_dec(v_i_114_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(v_as_112_, v_sz_boxed_119_, v_i_boxed_120_, v_b_115_, v___y_116_, v___y_117_);
v_res_121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_121_, 0, _res.v0);
}
lean_dec(v___y_117_);
lean_dec_ref(v___y_116_);
lean_dec_ref(v_as_112_);
return v_res_121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(size_t v_sz_122_, size_t v_i_123_, lean_object* v_bs_124_){
_start:
{
uint8_t v___x_125_; 
v___x_125_ = lean_usize_dec_lt(v_i_123_, v_sz_122_);
if (v___x_125_ == 0)
{
return v_bs_124_;
}
else
{
lean_object* v_v_126_; lean_object* v_declName_127_; lean_object* v_numSectionVars_128_; lean_object* v___x_129_; lean_object* v_bs_x27_130_; lean_object* v___x_131_; size_t v___x_132_; size_t v___x_133_; lean_object* v___x_134_; 
v_v_126_ = lean_array_uget_borrowed(v_bs_124_, v_i_123_);
v_declName_127_ = lean_ctor_get(v_v_126_, 3);
lean_inc(v_declName_127_);
v_numSectionVars_128_ = lean_ctor_get(v_v_126_, 5);
lean_inc(v_numSectionVars_128_);
v___x_129_ = lean_unsigned_to_nat(0u);
v_bs_x27_130_ = lean_array_uset(v_bs_124_, v_i_123_, v___x_129_);
v___x_131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_131_, 0, v_declName_127_);
lean_ctor_set(v___x_131_, 1, v_numSectionVars_128_);
v___x_132_ = ((size_t)1ULL);
v___x_133_ = lean_usize_add(v_i_123_, v___x_132_);
v___x_134_ = lean_array_uset(v_bs_x27_130_, v_i_123_, v___x_131_);
v_i_123_ = v___x_133_;
v_bs_124_ = v___x_134_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6___boxed(lean_object* v_sz_136_, lean_object* v_i_137_, lean_object* v_bs_138_){
_start:
{
size_t v_sz_boxed_139_; size_t v_i_boxed_140_; lean_object* v_res_141_; 
v_sz_boxed_139_ = lean_unbox_usize(v_sz_136_);
lean_dec(v_sz_136_);
v_i_boxed_140_ = lean_unbox_usize(v_i_137_);
lean_dec(v_i_137_);
v_res_141_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(v_sz_boxed_139_, v_i_boxed_140_, v_bs_138_);
return v_res_141_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(lean_object* v_a_142_, size_t v_sz_143_, size_t v_i_144_, lean_object* v_bs_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_){
_start:
{
uint8_t v___x_151_; 
v___x_151_ = lean_usize_dec_lt(v_i_144_, v_sz_143_);
if (v___x_151_ == 0)
{
uint8_t v_tag_152_; 
lean_dec_ref(v_a_142_);
v_tag_152_ = 0;
struct lean_results_1 _res = {v_bs_145_, v_tag_152_};
return _res;
}
else
{
lean_object* v_v_153_; lean_object* v___x_154_; lean_object* v_bs_x27_155_; lean_object* v___x_156_; lean_object* v___y_157_; uint8_t v___y_158_; 
v_v_153_ = lean_array_uget(v_bs_145_, v_i_144_);
v___x_154_ = lean_unsigned_to_nat(0u);
v_bs_x27_155_ = lean_array_uset(v_bs_145_, v_i_144_, v___x_154_);
v___x_156_ = lean_usize_to_nat(v_i_144_);
lean_inc_ref(v_a_142_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_varyingVarNames(v_a_142_, v___x_156_, v_v_153_, v___y_146_, v___y_147_, v___y_148_, v___y_149_);
v___y_157_ = _res.v0;
v___y_158_ = _res.v1;
}
if (v___y_158_ == 0)
{
size_t v___x_159_; size_t v___x_160_; lean_object* v___x_161_; 
v___x_159_ = ((size_t)1ULL);
v___x_160_ = lean_usize_add(v_i_144_, v___x_159_);
v___x_161_ = lean_array_uset(v_bs_x27_155_, v_i_144_, v___y_157_);
v_i_144_ = v___x_160_;
v_bs_145_ = v___x_161_;
goto _start;
}
else
{
uint8_t v_tag_164_; 
lean_dec_ref(v_bs_x27_155_);
lean_dec_ref(v_a_142_);
v_tag_164_ = 1;
struct lean_results_1 _res = {v___y_157_, v_tag_164_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg___boxed(lean_object* v_a_165_, lean_object* v_sz_166_, lean_object* v_i_167_, lean_object* v_bs_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_){
_start:
{
size_t v_sz_boxed_174_; size_t v_i_boxed_175_; lean_object* v_res_176_; 
v_sz_boxed_174_ = lean_unbox_usize(v_sz_166_);
lean_dec(v_sz_166_);
v_i_boxed_175_ = lean_unbox_usize(v_i_167_);
lean_dec(v_i_167_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(v_a_165_, v_sz_boxed_174_, v_i_boxed_175_, v_bs_168_, v___y_169_, v___y_170_, v___y_171_, v___y_172_);
v_res_176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_176_, 0, _res.v0);
}
lean_dec(v___y_172_);
lean_dec_ref(v___y_171_);
lean_dec(v___y_170_);
lean_dec_ref(v___y_169_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5(lean_object* v_x_184_, lean_object* v_x_185_){
_start:
{
if (!lean_is_scalar(v_x_185_))
{
lean_object* v_head_186_; lean_object* v_tail_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_209_; 
v_head_186_ = lean_ctor_get(v_x_185_, 0);
v_tail_187_ = lean_ctor_get(v_x_185_, 1);
v_isSharedCheck_209_ = !lean_is_exclusive(v_x_185_);
if (v_isSharedCheck_209_ == 0)
{
v___x_189_ = v_x_185_;
v_isShared_190_ = v_isSharedCheck_209_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_tail_187_);
lean_inc(v_head_186_);
lean_dec(v_x_185_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_209_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v_before_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_207_; 
v_before_191_ = lean_ctor_get(v_head_186_, 0);
v_isSharedCheck_207_ = !lean_is_exclusive(v_head_186_);
if (v_isSharedCheck_207_ == 0)
{
lean_object* v_unused_208_; 
v_unused_208_ = lean_ctor_get(v_head_186_, 1);
lean_dec(v_unused_208_);
v___x_193_ = v_head_186_;
v_isShared_194_ = v_isSharedCheck_207_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_before_191_);
lean_dec(v_head_186_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_207_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_195_; lean_object* v___x_197_; 
v___x_195_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0));
if (v_isShared_194_ == 0)
{
lean_ctor_set_tag(v___x_193_, 8);
lean_ctor_set(v___x_193_, 1, v___x_195_);
lean_ctor_set(v___x_193_, 0, v_x_184_);
v___x_197_ = v___x_193_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_x_184_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v___x_195_);
v___x_197_ = v_reuseFailAlloc_206_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_198_; lean_object* v___x_200_; 
v___x_198_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__3));
if (v_isShared_190_ == 0)
{
lean_ctor_set_tag(v___x_189_, 8);
lean_ctor_set(v___x_189_, 1, v___x_198_);
lean_ctor_set(v___x_189_, 0, v___x_197_);
v___x_200_ = v___x_189_;
goto v_reusejp_199_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___x_198_);
v___x_200_ = v_reuseFailAlloc_205_;
goto v_reusejp_199_;
}
v_reusejp_199_:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; 
v___x_201_ = l_Lean_MessageData_ofSyntax(v_before_191_);
v___x_202_ = l_Lean_indentD(v___x_201_);
v___x_203_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_203_, 0, v___x_200_);
lean_ctor_set(v___x_203_, 1, v___x_202_);
v_x_184_ = v___x_203_;
v_x_185_ = v_tail_187_;
goto _start;
}
}
}
}
}
else
{
return v_x_184_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(lean_object* v_opts_210_, lean_object* v_opt_211_){
_start:
{
lean_object* v_name_212_; lean_object* v_defValue_213_; lean_object* v_map_214_; lean_object* v___x_215_; 
v_name_212_ = lean_ctor_get(v_opt_211_, 0);
v_defValue_213_ = lean_ctor_get(v_opt_211_, 1);
v_map_214_ = lean_ctor_get(v_opts_210_, 0);
v___x_215_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_214_, v_name_212_);
if (!lean_is_scalar(v___x_215_))
{
lean_object* v_val_217_; 
v_val_217_ = lean_ctor_get(v___x_215_, 0);
lean_inc(v_val_217_);
lean_dec_ref_known(v___x_215_, 1);
if (lean_obj_tag(v_val_217_) == 1)
{
uint8_t v_v_218_; 
v_v_218_ = lean_ctor_get_uint8(v_val_217_, 0);
lean_dec_ref_known(v_val_217_, 0);
return v_v_218_;
}
else
{
uint8_t v___x_219_; 
lean_dec(v_val_217_);
v___x_219_ = lean_unbox(v_defValue_213_);
return v___x_219_;
}
}
else
{
uint8_t v___x_216_; 
v___x_216_ = lean_unbox(v_defValue_213_);
return v___x_216_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___boxed(lean_object* v_opts_220_, lean_object* v_opt_221_){
_start:
{
uint8_t v_res_222_; lean_object* v_r_223_; 
v_res_222_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(v_opts_220_, v_opt_221_);
lean_dec_ref(v_opt_221_);
lean_dec_ref(v_opts_220_);
v_r_223_ = lean_box(v_res_222_);
return v_r_223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(lean_object* v_msgData_229_, lean_object* v_macroStack_230_, lean_object* v___y_231_){
_start:
{
lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; 
v___x_233_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_231_);
v___x_234_ = l_Lean_Elab_pp_macroStack;
v___x_235_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(v___x_233_, v___x_234_);
lean_dec_ref(v___x_233_);
if (v___x_235_ == 0)
{
uint8_t v_tag_236_; 
lean_dec(v_macroStack_230_);
v_tag_236_ = 0;
struct lean_results_1 _res = {v_msgData_229_, v_tag_236_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_230_))
{
lean_object* v_head_238_; lean_object* v_after_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_254_; 
v_head_238_ = lean_ctor_get(v_macroStack_230_, 0);
lean_inc(v_head_238_);
v_after_239_ = lean_ctor_get(v_head_238_, 1);
v_isSharedCheck_254_ = !lean_is_exclusive(v_head_238_);
if (v_isSharedCheck_254_ == 0)
{
lean_object* v_unused_255_; 
v_unused_255_ = lean_ctor_get(v_head_238_, 0);
lean_dec(v_unused_255_);
v___x_241_ = v_head_238_;
v_isShared_242_ = v_isSharedCheck_254_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_after_239_);
lean_dec(v_head_238_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_254_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; lean_object* v___x_245_; 
v___x_243_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5___closed__0));
if (v_isShared_242_ == 0)
{
lean_ctor_set_tag(v___x_241_, 8);
lean_ctor_set(v___x_241_, 1, v___x_243_);
lean_ctor_set(v___x_241_, 0, v_msgData_229_);
v___x_245_ = v___x_241_;
goto v_reusejp_244_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v_msgData_229_);
lean_ctor_set(v_reuseFailAlloc_253_, 1, v___x_243_);
v___x_245_ = v_reuseFailAlloc_253_;
goto v_reusejp_244_;
}
v_reusejp_244_:
{
lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v_msgData_250_; lean_object* v___x_251_; uint8_t v_tag_252_; 
v___x_246_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2));
v___x_247_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_247_, 0, v___x_245_);
lean_ctor_set(v___x_247_, 1, v___x_246_);
v___x_248_ = l_Lean_MessageData_ofSyntax(v_after_239_);
v___x_249_ = l_Lean_indentD(v___x_248_);
v_msgData_250_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_250_, 0, v___x_247_);
lean_ctor_set(v_msgData_250_, 1, v___x_249_);
v___x_251_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__5(v_msgData_250_, v_macroStack_230_);
v_tag_252_ = 0;
struct lean_results_1 _res = {v___x_251_, v_tag_252_};
return _res;
}
}
}
else
{
uint8_t v_tag_237_; 
v_tag_237_ = 0;
struct lean_results_1 _res = {v_msgData_229_, v_tag_237_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___boxed(lean_object* v_msgData_256_, lean_object* v_macroStack_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
lean_object* v_res_260_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(v_msgData_256_, v_macroStack_257_, v___y_258_);
v_res_260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_260_, 0, _res.v0);
}
lean_dec_ref(v___y_258_);
return v_res_260_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(lean_object* v_msgData_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v___x_267_; lean_object* v_env_268_; uint8_t v___x_269_; lean_object* v_env_270_; lean_object* v___x_271_; lean_object* v_toCold_272_; lean_object* v_mctx_273_; lean_object* v_lctx_274_; lean_object* v_options_275_; lean_object* v___x_276_; lean_object* v___x_277_; uint8_t v_tag_278_; 
v___x_267_ = lean_st_ref_get(v___y_265_);
v_env_268_ = lean_ctor_get(v___x_267_, 0);
lean_inc_ref(v_env_268_);
lean_dec(v___x_267_);
v___x_269_ = 0;
v_env_270_ = l_Lean_Environment_setRecordingDeps(v_env_268_, v___x_269_);
v___x_271_ = lean_st_ref_get(v___y_263_);
v_toCold_272_ = lean_ctor_get(v___y_264_, 0);
v_mctx_273_ = lean_ctor_get(v___x_271_, 0);
lean_inc_ref(v_mctx_273_);
lean_dec(v___x_271_);
v_lctx_274_ = lean_ctor_get(v___y_262_, 2);
v_options_275_ = lean_ctor_get(v_toCold_272_, 2);
lean_inc_ref(v_options_275_);
lean_inc_ref(v_lctx_274_);
v___x_276_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_276_, 0, v_env_270_);
lean_ctor_set(v___x_276_, 1, v_mctx_273_);
lean_ctor_set(v___x_276_, 2, v_lctx_274_);
lean_ctor_set(v___x_276_, 3, v_options_275_);
v___x_277_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
lean_ctor_set(v___x_277_, 1, v_msgData_261_);
v_tag_278_ = 0;
struct lean_results_1 _res = {v___x_277_, v_tag_278_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0___boxed(lean_object* v_msgData_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
lean_object* v_res_285_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v_msgData_279_, v___y_280_, v___y_281_, v___y_282_, v___y_283_);
v_res_285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_285_, 0, _res.v0);
}
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
return v_res_285_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(lean_object* v_msg_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_){
_start:
{
lean_object* v_ref_294_; lean_object* v_macroStack_295_; lean_object* v___x_296_; lean_object* v___y_297_; uint8_t v___y_298_; lean_object* v___y_299_; uint8_t v___y_300_; lean_object* v___x_301_; uint8_t v_tag_302_; 
v_ref_294_ = lean_ctor_get(v___y_291_, 2);
v_macroStack_295_ = lean_ctor_get(v___y_287_, 1);
v___x_296_ = l_Lean_Elab_getBetterRef(v_ref_294_, v_macroStack_295_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v_msg_286_, v___y_289_, v___y_290_, v___y_291_, v___y_292_);
v___y_297_ = _res.v0;
v___y_298_ = _res.v1;
}
lean_inc(v_macroStack_295_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(v___y_297_, v_macroStack_295_, v___y_291_);
v___y_299_ = _res.v0;
v___y_300_ = _res.v1;
}
v___x_301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_301_, 0, v___x_296_);
lean_ctor_set(v___x_301_, 1, v___y_299_);
v_tag_302_ = 1;
struct lean_results_1 _res = {v___x_301_, v_tag_302_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg___boxed(lean_object* v_msg_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_){
_start:
{
lean_object* v_res_311_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v_msg_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_, v___y_309_);
v_res_311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_311_, 0, _res.v0);
}
lean_dec(v___y_309_);
lean_dec_ref(v___y_308_);
lean_dec(v___y_307_);
lean_dec_ref(v___y_306_);
lean_dec(v___y_305_);
lean_dec_ref(v___y_304_);
return v_res_311_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1(void){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__0));
v___x_314_ = l_Lean_stringToMessageData(v___x_313_);
return v___x_314_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3(void){
_start:
{
lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_316_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__2));
v___x_317_ = l_Lean_stringToMessageData(v___x_316_);
return v___x_317_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(lean_object* v_as_318_, size_t v_sz_319_, size_t v_i_320_, lean_object* v_b_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_){
_start:
{
lean_object* v_a_330_; uint8_t v___x_335_; 
v___x_335_ = lean_usize_dec_lt(v_i_320_, v_sz_319_);
if (v___x_335_ == 0)
{
uint8_t v_tag_336_; 
v_tag_336_ = 0;
struct lean_results_1 _res = {v_b_321_, v_tag_336_};
return _res;
}
else
{
lean_object* v_array_337_; lean_object* v_start_338_; lean_object* v_stop_339_; uint8_t v___x_340_; 
v_array_337_ = lean_ctor_get(v_b_321_, 0);
v_start_338_ = lean_ctor_get(v_b_321_, 1);
v_stop_339_ = lean_ctor_get(v_b_321_, 2);
v___x_340_ = lean_nat_dec_lt(v_start_338_, v_stop_339_);
if (v___x_340_ == 0)
{
uint8_t v_tag_341_; 
v_tag_341_ = 0;
struct lean_results_1 _res = {v_b_321_, v_tag_341_};
return _res;
}
else
{
lean_object* v___x_343_; uint8_t v_isShared_344_; uint8_t v_isSharedCheck_364_; 
lean_inc(v_stop_339_);
lean_inc(v_start_338_);
lean_inc_ref(v_array_337_);
v_isSharedCheck_364_ = !lean_is_exclusive(v_b_321_);
if (v_isSharedCheck_364_ == 0)
{
lean_object* v_unused_365_; lean_object* v_unused_366_; lean_object* v_unused_367_; 
v_unused_365_ = lean_ctor_get(v_b_321_, 2);
lean_dec(v_unused_365_);
v_unused_366_ = lean_ctor_get(v_b_321_, 1);
lean_dec(v_unused_366_);
v_unused_367_ = lean_ctor_get(v_b_321_, 0);
lean_dec(v_unused_367_);
v___x_343_ = v_b_321_;
v_isShared_344_ = v_isSharedCheck_364_;
goto v_resetjp_342_;
}
else
{
lean_dec(v_b_321_);
v___x_343_ = lean_box(0);
v_isShared_344_ = v_isSharedCheck_364_;
goto v_resetjp_342_;
}
v_resetjp_342_:
{
lean_object* v_a_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_350_; 
v_a_345_ = lean_array_uget_borrowed(v_as_318_, v_i_320_);
v___x_346_ = lean_array_fget(v_array_337_, v_start_338_);
v___x_347_ = lean_unsigned_to_nat(1u);
v___x_348_ = lean_nat_add(v_start_338_, v___x_347_);
lean_dec(v_start_338_);
if (v_isShared_344_ == 0)
{
lean_ctor_set(v___x_343_, 1, v___x_348_);
v___x_350_ = v___x_343_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v_array_337_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v___x_348_);
lean_ctor_set(v_reuseFailAlloc_363_, 2, v_stop_339_);
v___x_350_ = v_reuseFailAlloc_363_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
lean_object* v___x_351_; lean_object* v___x_352_; uint8_t v___x_353_; 
v___x_351_ = lean_array_get_size(v_a_345_);
v___x_352_ = lean_unsigned_to_nat(0u);
v___x_353_ = lean_nat_dec_eq(v___x_351_, v___x_352_);
if (v___x_353_ == 0)
{
lean_dec(v___x_346_);
v_a_330_ = v___x_350_;
goto v___jp_329_;
}
else
{
lean_object* v_declName_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___y_360_; uint8_t v___y_361_; 
v_declName_354_ = lean_ctor_get(v___x_346_, 3);
lean_inc(v_declName_354_);
lean_dec(v___x_346_);
v___x_355_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1);
v___x_356_ = l_Lean_MessageData_ofName(v_declName_354_);
v___x_357_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_357_, 0, v___x_355_);
lean_ctor_set(v___x_357_, 1, v___x_356_);
v___x_358_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3);
v___x_359_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_359_, 0, v___x_357_);
lean_ctor_set(v___x_359_, 1, v___x_358_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v___x_359_, v___y_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_);
v___y_360_ = _res.v0;
v___y_361_ = _res.v1;
}
if (v___y_361_ == 0)
{
lean_dec(v___y_360_);
v_a_330_ = v___x_350_;
goto v___jp_329_;
}
else
{
uint8_t v_tag_362_; 
lean_dec_ref(v___x_350_);
v_tag_362_ = 1;
struct lean_results_1 _res = {v___y_360_, v_tag_362_};
return _res;
}
}
}
}
}
}
v___jp_329_:
{
size_t v___x_331_; size_t v___x_332_; 
v___x_331_ = ((size_t)1ULL);
v___x_332_ = lean_usize_add(v_i_320_, v___x_331_);
v_i_320_ = v___x_332_;
v_b_321_ = v_a_330_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___boxed(lean_object* v_as_368_, lean_object* v_sz_369_, lean_object* v_i_370_, lean_object* v_b_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
size_t v_sz_boxed_379_; size_t v_i_boxed_380_; lean_object* v_res_381_; 
v_sz_boxed_379_ = lean_unbox_usize(v_sz_369_);
lean_dec(v_sz_369_);
v_i_boxed_380_ = lean_unbox_usize(v_i_370_);
lean_dec(v_i_370_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(v_as_368_, v_sz_boxed_379_, v_i_boxed_380_, v_b_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_);
v_res_381_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_381_, 0, _res.v0);
}
lean_dec(v___y_377_);
lean_dec_ref(v___y_376_);
lean_dec(v___y_375_);
lean_dec_ref(v___y_374_);
lean_dec(v___y_373_);
lean_dec_ref(v___y_372_);
lean_dec_ref(v_as_368_);
return v_res_381_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(lean_object* v___x_382_, size_t v_sz_383_, size_t v_i_384_, lean_object* v_bs_385_, lean_object* v___y_386_, lean_object* v___y_387_){
_start:
{
uint8_t v___x_389_; 
v___x_389_ = lean_usize_dec_lt(v_i_384_, v_sz_383_);
if (v___x_389_ == 0)
{
uint8_t v_tag_390_; 
lean_dec_ref(v___x_382_);
v_tag_390_ = 0;
struct lean_results_1 _res = {v_bs_385_, v_tag_390_};
return _res;
}
else
{
lean_object* v_v_391_; lean_object* v_ref_392_; uint8_t v_kind_393_; lean_object* v_levelParams_394_; lean_object* v_modifiers_395_; lean_object* v_declName_396_; lean_object* v_binders_397_; lean_object* v_numSectionVars_398_; lean_object* v_type_399_; lean_object* v_value_400_; lean_object* v_termination_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_418_; 
v_v_391_ = lean_array_uget(v_bs_385_, v_i_384_);
v_ref_392_ = lean_ctor_get(v_v_391_, 0);
v_kind_393_ = lean_ctor_get_uint8(v_v_391_, sizeof(void*)*9);
v_levelParams_394_ = lean_ctor_get(v_v_391_, 1);
v_modifiers_395_ = lean_ctor_get(v_v_391_, 2);
v_declName_396_ = lean_ctor_get(v_v_391_, 3);
v_binders_397_ = lean_ctor_get(v_v_391_, 4);
v_numSectionVars_398_ = lean_ctor_get(v_v_391_, 5);
v_type_399_ = lean_ctor_get(v_v_391_, 6);
v_value_400_ = lean_ctor_get(v_v_391_, 7);
v_termination_401_ = lean_ctor_get(v_v_391_, 8);
v_isSharedCheck_418_ = !lean_is_exclusive(v_v_391_);
if (v_isSharedCheck_418_ == 0)
{
v___x_403_ = v_v_391_;
v_isShared_404_ = v_isSharedCheck_418_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_termination_401_);
lean_inc(v_value_400_);
lean_inc(v_type_399_);
lean_inc(v_numSectionVars_398_);
lean_inc(v_binders_397_);
lean_inc(v_declName_396_);
lean_inc(v_modifiers_395_);
lean_inc(v_levelParams_394_);
lean_inc(v_ref_392_);
lean_dec(v_v_391_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_418_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v___x_405_; lean_object* v_bs_x27_406_; lean_object* v___y_407_; uint8_t v___y_408_; 
v___x_405_ = lean_unsigned_to_nat(0u);
v_bs_x27_406_ = lean_array_uset(v_bs_385_, v_i_384_, v___x_405_);
lean_inc_ref(v___x_382_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldIfArgIsAppOf(v___x_382_, v_value_400_, v___y_386_, v___y_387_);
v___y_407_ = _res.v0;
v___y_408_ = _res.v1;
}
if (v___y_408_ == 0)
{
lean_object* v___x_410_; 
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 7, v___y_407_);
v___x_410_ = v___x_403_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_416_; 
v_reuseFailAlloc_416_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_416_, 0, v_ref_392_);
lean_ctor_set(v_reuseFailAlloc_416_, 1, v_levelParams_394_);
lean_ctor_set(v_reuseFailAlloc_416_, 2, v_modifiers_395_);
lean_ctor_set(v_reuseFailAlloc_416_, 3, v_declName_396_);
lean_ctor_set(v_reuseFailAlloc_416_, 4, v_binders_397_);
lean_ctor_set(v_reuseFailAlloc_416_, 5, v_numSectionVars_398_);
lean_ctor_set(v_reuseFailAlloc_416_, 6, v_type_399_);
lean_ctor_set(v_reuseFailAlloc_416_, 7, v___y_407_);
lean_ctor_set(v_reuseFailAlloc_416_, 8, v_termination_401_);
lean_ctor_set_uint8(v_reuseFailAlloc_416_, sizeof(void*)*9, v_kind_393_);
v___x_410_ = v_reuseFailAlloc_416_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
size_t v___x_411_; size_t v___x_412_; lean_object* v___x_413_; 
v___x_411_ = ((size_t)1ULL);
v___x_412_ = lean_usize_add(v_i_384_, v___x_411_);
v___x_413_ = lean_array_uset(v_bs_x27_406_, v_i_384_, v___x_410_);
v_i_384_ = v___x_412_;
v_bs_385_ = v___x_413_;
goto _start;
}
}
else
{
uint8_t v_tag_417_; 
lean_dec_ref(v_bs_x27_406_);
lean_del_object(v___x_403_);
lean_dec_ref(v_termination_401_);
lean_dec_ref(v_type_399_);
lean_dec(v_numSectionVars_398_);
lean_dec(v_binders_397_);
lean_dec(v_declName_396_);
lean_dec_ref(v_modifiers_395_);
lean_dec(v_levelParams_394_);
lean_dec(v_ref_392_);
lean_dec_ref(v___x_382_);
v_tag_417_ = 1;
struct lean_results_1 _res = {v___y_407_, v_tag_417_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg___boxed(lean_object* v___x_419_, lean_object* v_sz_420_, lean_object* v_i_421_, lean_object* v_bs_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_){
_start:
{
size_t v_sz_boxed_426_; size_t v_i_boxed_427_; lean_object* v_res_428_; 
v_sz_boxed_426_ = lean_unbox_usize(v_sz_420_);
lean_dec(v_sz_420_);
v_i_boxed_427_ = lean_unbox_usize(v_i_421_);
lean_dec(v_i_421_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(v___x_419_, v_sz_boxed_426_, v_i_boxed_427_, v_bs_422_, v___y_423_, v___y_424_);
v_res_428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_428_, 0, _res.v0);
}
lean_dec(v___y_424_);
lean_dec_ref(v___y_423_);
return v_res_428_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__0(lean_object* v_a_429_, size_t v_sz_430_, size_t v___x_431_, lean_object* v___x_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v___y_440_; uint8_t v___y_441_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(v_a_429_, v_sz_430_, v___x_431_, v___x_432_, v___y_437_, v___y_438_);
v___y_440_ = _res.v0;
v___y_441_ = _res.v1;
}
if (v___y_441_ == 0)
{
lean_object* v___y_442_; uint8_t v___y_443_; 
lean_dec(v___y_440_);
lean_inc_ref(v_a_429_);
{
struct lean_results_1 _res = l_Lean_Elab_getFixedParamPerms(v_a_429_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
v___y_442_ = _res.v0;
v___y_443_ = _res.v1;
}
if (v___y_443_ == 0)
{
lean_object* v___y_444_; uint8_t v___y_445_; 
lean_inc_ref(v_a_429_);
lean_inc(v___y_442_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(v___y_442_, v_sz_430_, v___x_431_, v_a_429_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
v___y_444_ = _res.v0;
v___y_445_ = _res.v1;
}
if (v___y_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; size_t v_sz_449_; lean_object* v___y_450_; uint8_t v___y_451_; 
v___x_446_ = lean_unsigned_to_nat(0u);
v___x_447_ = lean_array_get_size(v_a_429_);
lean_inc_ref(v_a_429_);
v___x_448_ = l_Array_toSubarray___redArg(v_a_429_, v___x_446_, v___x_447_);
v_sz_449_ = lean_array_size(v___y_444_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(v___y_444_, v_sz_449_, v___x_431_, v___x_448_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
if (v___y_451_ == 0)
{
lean_object* v___x_452_; lean_object* v___y_453_; uint8_t v___y_454_; 
lean_dec(v___y_450_);
lean_inc_ref(v_a_429_);
v___x_452_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(v_sz_430_, v___x_431_, v_a_429_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(v___x_452_, v_sz_430_, v___x_431_, v_a_429_, v___y_437_, v___y_438_);
v___y_453_ = _res.v0;
v___y_454_ = _res.v1;
}
if (v___y_454_ == 0)
{
lean_object* v___y_455_; uint8_t v___y_456_; 
lean_inc(v___y_444_);
lean_inc(v___y_442_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_packMutual(v___y_442_, v___y_444_, v___y_453_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
v___y_455_ = _res.v0;
v___y_456_ = _res.v1;
}
if (v___y_456_ == 0)
{
lean_object* v___x_457_; lean_object* v___x_458_; uint8_t v_tag_459_; 
v___x_457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_457_, 0, v___y_444_);
lean_ctor_set(v___x_457_, 1, v___y_455_);
v___x_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_458_, 0, v___y_442_);
lean_ctor_set(v___x_458_, 1, v___x_457_);
v_tag_459_ = 0;
struct lean_results_1 _res = {v___x_458_, v_tag_459_};
return _res;
}
else
{
uint8_t v_tag_460_; 
lean_dec(v___y_444_);
lean_dec(v___y_442_);
v_tag_460_ = 1;
struct lean_results_1 _res = {v___y_455_, v_tag_460_};
return _res;
}
}
else
{
uint8_t v_tag_461_; 
lean_dec(v___y_444_);
lean_dec(v___y_442_);
v_tag_461_ = 1;
struct lean_results_1 _res = {v___y_453_, v_tag_461_};
return _res;
}
}
else
{
uint8_t v_tag_462_; 
lean_dec(v___y_444_);
lean_dec(v___y_442_);
lean_dec_ref(v_a_429_);
v_tag_462_ = 1;
struct lean_results_1 _res = {v___y_450_, v_tag_462_};
return _res;
}
}
else
{
uint8_t v_tag_463_; 
lean_dec(v___y_442_);
lean_dec_ref(v_a_429_);
v_tag_463_ = 1;
struct lean_results_1 _res = {v___y_444_, v_tag_463_};
return _res;
}
}
else
{
uint8_t v_tag_464_; 
lean_dec_ref(v_a_429_);
v_tag_464_ = 1;
struct lean_results_1 _res = {v___y_442_, v_tag_464_};
return _res;
}
}
else
{
uint8_t v_tag_465_; 
lean_dec_ref(v_a_429_);
v_tag_465_ = 1;
struct lean_results_1 _res = {v___y_440_, v_tag_465_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__0___boxed(lean_object* v_a_466_, lean_object* v_sz_467_, lean_object* v___x_468_, lean_object* v___x_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_){
_start:
{
size_t v_sz_boxed_477_; size_t v___x_40714__boxed_478_; lean_object* v_res_479_; 
v_sz_boxed_477_ = lean_unbox_usize(v_sz_467_);
lean_dec(v_sz_467_);
v___x_40714__boxed_478_ = lean_unbox_usize(v___x_468_);
lean_dec(v___x_468_);
{
struct lean_results_1 _res = l_Lean_Elab_wfRecursion___lam__0(v_a_466_, v_sz_boxed_477_, v___x_40714__boxed_478_, v___x_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_, v___y_475_);
v_res_479_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_479_, 0, _res.v0);
}
lean_dec(v___y_475_);
lean_dec_ref(v___y_474_);
lean_dec(v___y_473_);
lean_dec_ref(v___y_472_);
lean_dec(v___y_471_);
lean_dec_ref(v___y_470_);
return v_res_479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__1(lean_object* v_snd_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_){
_start:
{
lean_object* v___y_488_; uint8_t v___y_489_; 
lean_inc_ref(v_snd_480_);
{
struct lean_results_1 _res = l_Lean_Elab_addAsAxiom___redArg(v_snd_480_, v___y_485_, v___y_486_);
v___y_488_ = _res.v0;
v___y_489_ = _res.v1;
}
if (v___y_489_ == 0)
{
lean_object* v_ref_490_; uint8_t v_kind_491_; lean_object* v_levelParams_492_; lean_object* v_modifiers_493_; lean_object* v_declName_494_; lean_object* v_binders_495_; lean_object* v_numSectionVars_496_; lean_object* v_type_497_; lean_object* v_value_498_; lean_object* v_termination_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_512_; 
lean_dec(v___y_488_);
v_ref_490_ = lean_ctor_get(v_snd_480_, 0);
v_kind_491_ = lean_ctor_get_uint8(v_snd_480_, sizeof(void*)*9);
v_levelParams_492_ = lean_ctor_get(v_snd_480_, 1);
v_modifiers_493_ = lean_ctor_get(v_snd_480_, 2);
v_declName_494_ = lean_ctor_get(v_snd_480_, 3);
v_binders_495_ = lean_ctor_get(v_snd_480_, 4);
v_numSectionVars_496_ = lean_ctor_get(v_snd_480_, 5);
v_type_497_ = lean_ctor_get(v_snd_480_, 6);
v_value_498_ = lean_ctor_get(v_snd_480_, 7);
v_termination_499_ = lean_ctor_get(v_snd_480_, 8);
v_isSharedCheck_512_ = !lean_is_exclusive(v_snd_480_);
if (v_isSharedCheck_512_ == 0)
{
v___x_501_ = v_snd_480_;
v_isShared_502_ = v_isSharedCheck_512_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_termination_499_);
lean_inc(v_value_498_);
lean_inc(v_type_497_);
lean_inc(v_numSectionVars_496_);
lean_inc(v_binders_495_);
lean_inc(v_declName_494_);
lean_inc(v_modifiers_493_);
lean_inc(v_levelParams_492_);
lean_inc(v_ref_490_);
lean_dec(v_snd_480_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_512_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v___y_503_; uint8_t v___y_504_; 
{
struct lean_results_1 _res = l_Lean_Elab_WF_preprocess(v_value_498_, v___y_483_, v___y_484_, v___y_485_, v___y_486_);
v___y_503_ = _res.v0;
v___y_504_ = _res.v1;
}
if (v___y_504_ == 0)
{
lean_object* v_expr_505_; lean_object* v___x_507_; 
v_expr_505_ = lean_ctor_get(v___y_503_, 0);
lean_inc_ref(v_expr_505_);
if (v_isShared_502_ == 0)
{
lean_ctor_set(v___x_501_, 7, v_expr_505_);
v___x_507_ = v___x_501_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v_ref_490_);
lean_ctor_set(v_reuseFailAlloc_510_, 1, v_levelParams_492_);
lean_ctor_set(v_reuseFailAlloc_510_, 2, v_modifiers_493_);
lean_ctor_set(v_reuseFailAlloc_510_, 3, v_declName_494_);
lean_ctor_set(v_reuseFailAlloc_510_, 4, v_binders_495_);
lean_ctor_set(v_reuseFailAlloc_510_, 5, v_numSectionVars_496_);
lean_ctor_set(v_reuseFailAlloc_510_, 6, v_type_497_);
lean_ctor_set(v_reuseFailAlloc_510_, 7, v_expr_505_);
lean_ctor_set(v_reuseFailAlloc_510_, 8, v_termination_499_);
lean_ctor_set_uint8(v_reuseFailAlloc_510_, sizeof(void*)*9, v_kind_491_);
v___x_507_ = v_reuseFailAlloc_510_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
lean_object* v___x_508_; uint8_t v_tag_509_; 
v___x_508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_508_, 0, v___x_507_);
lean_ctor_set(v___x_508_, 1, v___y_503_);
v_tag_509_ = 0;
struct lean_results_1 _res = {v___x_508_, v_tag_509_};
return _res;
}
}
else
{
uint8_t v_tag_511_; 
lean_del_object(v___x_501_);
lean_dec_ref(v_termination_499_);
lean_dec_ref(v_type_497_);
lean_dec(v_numSectionVars_496_);
lean_dec(v_binders_495_);
lean_dec(v_declName_494_);
lean_dec_ref(v_modifiers_493_);
lean_dec(v_levelParams_492_);
lean_dec(v_ref_490_);
v_tag_511_ = 1;
struct lean_results_1 _res = {v___y_503_, v_tag_511_};
return _res;
}
}
}
else
{
uint8_t v_tag_513_; 
lean_dec_ref(v_snd_480_);
v_tag_513_ = 1;
struct lean_results_1 _res = {v___y_488_, v_tag_513_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__1___boxed(lean_object* v_snd_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_, lean_object* v___y_521_){
_start:
{
lean_object* v_res_522_; 
{
struct lean_results_1 _res = l_Lean_Elab_wfRecursion___lam__1(v_snd_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_, v___y_520_);
v_res_522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_522_, 0, _res.v0);
}
lean_dec(v___y_520_);
lean_dec_ref(v___y_519_);
lean_dec(v___y_518_);
lean_dec_ref(v___y_517_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
return v_res_522_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__2(lean_object* v___x_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_){
_start:
{
lean_object* v_toCold_534_; lean_object* v_options_535_; uint8_t v_hasTrace_536_; 
v_toCold_534_ = lean_ctor_get(v___y_531_, 0);
v_options_535_ = lean_ctor_get(v_toCold_534_, 2);
v_hasTrace_536_ = lean_ctor_get_uint8(v_options_535_, sizeof(void*)*1);
if (v_hasTrace_536_ == 0)
{
uint8_t v_tag_537_; lean_object* v___x_538_; 
lean_dec(v___x_526_);
v_tag_537_ = 0;
v___x_538_ = lean_box(v_hasTrace_536_);
struct lean_results_1 _res = {v___x_538_, v_tag_537_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_539_; lean_object* v___x_540_; lean_object* v___x_541_; uint8_t v___x_542_; uint8_t v_tag_543_; lean_object* v___x_544_; 
v_inheritedTraceOptions_539_ = lean_ctor_get(v_toCold_534_, 11);
v___x_540_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__2___closed__1));
v___x_541_ = l_Lean_Name_append(v___x_540_, v___x_526_);
v___x_542_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_539_, v_options_535_, v___x_541_);
lean_dec(v___x_541_);
v_tag_543_ = 0;
v___x_544_ = lean_box(v___x_542_);
struct lean_results_1 _res = {v___x_544_, v_tag_543_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__2___boxed(lean_object* v___x_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_){
_start:
{
lean_object* v_res_553_; 
{
struct lean_results_1 _res = l_Lean_Elab_wfRecursion___lam__2(v___x_545_, v___y_546_, v___y_547_, v___y_548_, v___y_549_, v___y_550_, v___y_551_);
v_res_553_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_553_, 0, _res.v0);
}
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v___y_549_);
lean_dec_ref(v___y_548_);
lean_dec(v___y_547_);
lean_dec_ref(v___y_546_);
return v_res_553_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(lean_object* v_cls_557_, lean_object* v_msg_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_){
_start:
{
lean_object* v_ref_564_; lean_object* v___y_565_; uint8_t v___y_566_; lean_object* v___x_567_; lean_object* v_traceState_568_; lean_object* v_env_569_; lean_object* v_nextMacroScope_570_; lean_object* v_ngen_571_; lean_object* v_auxDeclNGen_572_; lean_object* v_cache_573_; lean_object* v_recordedDeps_574_; lean_object* v_messages_575_; lean_object* v_infoState_576_; lean_object* v_snapshotTasks_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_605_; 
v_ref_564_ = lean_ctor_get(v___y_561_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v_msg_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
v___x_567_ = lean_st_ref_take(v___y_562_);
v_traceState_568_ = lean_ctor_get(v___x_567_, 4);
v_env_569_ = lean_ctor_get(v___x_567_, 0);
v_nextMacroScope_570_ = lean_ctor_get(v___x_567_, 1);
v_ngen_571_ = lean_ctor_get(v___x_567_, 2);
v_auxDeclNGen_572_ = lean_ctor_get(v___x_567_, 3);
v_cache_573_ = lean_ctor_get(v___x_567_, 5);
v_recordedDeps_574_ = lean_ctor_get(v___x_567_, 6);
v_messages_575_ = lean_ctor_get(v___x_567_, 7);
v_infoState_576_ = lean_ctor_get(v___x_567_, 8);
v_snapshotTasks_577_ = lean_ctor_get(v___x_567_, 9);
v_isSharedCheck_605_ = !lean_is_exclusive(v___x_567_);
if (v_isSharedCheck_605_ == 0)
{
v___x_579_ = v___x_567_;
v_isShared_580_ = v_isSharedCheck_605_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_snapshotTasks_577_);
lean_inc(v_infoState_576_);
lean_inc(v_messages_575_);
lean_inc(v_recordedDeps_574_);
lean_inc(v_cache_573_);
lean_inc(v_traceState_568_);
lean_inc(v_auxDeclNGen_572_);
lean_inc(v_ngen_571_);
lean_inc(v_nextMacroScope_570_);
lean_inc(v_env_569_);
lean_dec(v___x_567_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_605_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
uint64_t v_tid_581_; lean_object* v_traces_582_; lean_object* v___x_584_; uint8_t v_isShared_585_; uint8_t v_isSharedCheck_604_; 
v_tid_581_ = lean_ctor_get_uint64(v_traceState_568_, sizeof(void*)*1);
v_traces_582_ = lean_ctor_get(v_traceState_568_, 0);
v_isSharedCheck_604_ = !lean_is_exclusive(v_traceState_568_);
if (v_isSharedCheck_604_ == 0)
{
v___x_584_ = v_traceState_568_;
v_isShared_585_ = v_isSharedCheck_604_;
goto v_resetjp_583_;
}
else
{
lean_inc(v_traces_582_);
lean_dec(v_traceState_568_);
v___x_584_ = lean_box(0);
v_isShared_585_ = v_isSharedCheck_604_;
goto v_resetjp_583_;
}
v_resetjp_583_:
{
lean_object* v___x_586_; lean_object* v___x_587_; double v___x_588_; uint8_t v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_597_; 
v___x_586_ = lean_box(0);
v___x_587_ = lean_box(0);
v___x_588_ = lean_float_of_bits(0ULL);
v___x_589_ = 0;
v___x_590_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__0));
v___x_591_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_591_, 0, v_cls_557_);
lean_ctor_set(v___x_591_, 1, v___x_587_);
lean_ctor_set(v___x_591_, 2, v___x_590_);
lean_ctor_set_float(v___x_591_, sizeof(void*)*3, v___x_588_);
lean_ctor_set_float(v___x_591_, sizeof(void*)*3 + 8, v___x_588_);
lean_ctor_set_uint8(v___x_591_, sizeof(void*)*3 + 16, v___x_589_);
v___x_592_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__1));
v___x_593_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_593_, 0, v___x_591_);
lean_ctor_set(v___x_593_, 1, v___y_565_);
lean_ctor_set(v___x_593_, 2, v___x_592_);
lean_inc(v_ref_564_);
v___x_594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_594_, 0, v_ref_564_);
lean_ctor_set(v___x_594_, 1, v___x_593_);
v___x_595_ = l_Lean_PersistentArray_push___redArg(v_traces_582_, v___x_594_);
if (v_isShared_585_ == 0)
{
lean_ctor_set(v___x_584_, 0, v___x_595_);
v___x_597_ = v___x_584_;
goto v_reusejp_596_;
}
else
{
lean_object* v_reuseFailAlloc_603_; 
v_reuseFailAlloc_603_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_603_, 0, v___x_595_);
lean_ctor_set_uint64(v_reuseFailAlloc_603_, sizeof(void*)*1, v_tid_581_);
v___x_597_ = v_reuseFailAlloc_603_;
goto v_reusejp_596_;
}
v_reusejp_596_:
{
lean_object* v___x_599_; 
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 4, v___x_597_);
v___x_599_ = v___x_579_;
goto v_reusejp_598_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_env_569_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v_nextMacroScope_570_);
lean_ctor_set(v_reuseFailAlloc_602_, 2, v_ngen_571_);
lean_ctor_set(v_reuseFailAlloc_602_, 3, v_auxDeclNGen_572_);
lean_ctor_set(v_reuseFailAlloc_602_, 4, v___x_597_);
lean_ctor_set(v_reuseFailAlloc_602_, 5, v_cache_573_);
lean_ctor_set(v_reuseFailAlloc_602_, 6, v_recordedDeps_574_);
lean_ctor_set(v_reuseFailAlloc_602_, 7, v_messages_575_);
lean_ctor_set(v_reuseFailAlloc_602_, 8, v_infoState_576_);
lean_ctor_set(v_reuseFailAlloc_602_, 9, v_snapshotTasks_577_);
v___x_599_ = v_reuseFailAlloc_602_;
goto v_reusejp_598_;
}
v_reusejp_598_:
{
lean_object* v___x_600_; uint8_t v_tag_601_; 
v___x_600_ = lean_st_ref_put(v___y_562_, v___x_599_);
v_tag_601_ = 0;
struct lean_results_1 _res = {v___x_586_, v_tag_601_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___boxed(lean_object* v_cls_606_, lean_object* v_msg_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_){
_start:
{
lean_object* v_res_613_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v_cls_606_, v_msg_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v___y_611_);
lean_dec_ref(v___y_610_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
return v_res_613_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0(void){
_start:
{
lean_object* v___x_614_; lean_object* v___x_615_; 
v___x_614_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0);
v___x_615_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_615_, 0, v___x_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg(){
_start:
{
lean_object* v___x_617_; 
v___x_617_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___boxed(lean_object* v___dummy_618_){
_start:
{
lean_object* v_res_619_; 
v_res_619_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg();
return v_res_619_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_620_; lean_object* v___x_621_; 
v___x_620_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___redArg___closed__0);
v___x_621_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_621_, 0, v___x_620_);
return v___x_621_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1(void){
_start:
{
lean_object* v___x_622_; lean_object* v___x_623_; 
v___x_622_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_623_, 0, v___x_622_);
lean_ctor_set(v___x_623_, 1, v___x_622_);
return v___x_623_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2(void){
_start:
{
lean_object* v___x_624_; 
v___x_624_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg();
return v___x_624_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3(void){
_start:
{
lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_625_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
lean_ctor_set(v___x_626_, 1, v___x_625_);
return v___x_626_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4(void){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_627_ = lean_unsigned_to_nat(0u);
v___x_628_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_629_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
lean_ctor_set(v___x_629_, 2, v___x_627_);
return v___x_629_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5(void){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_630_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0);
v___x_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
lean_ctor_set(v___x_631_, 1, v___x_630_);
return v___x_631_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6(void){
_start:
{
lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; 
v___x_632_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_Elab_wfRecursion_spec__13___closed__0);
v___x_633_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5);
v___x_634_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4);
v___x_635_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3);
v___x_636_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_637_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
v___x_638_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_638_, 0, v___x_637_);
lean_ctor_set(v___x_638_, 1, v___x_636_);
lean_ctor_set(v___x_638_, 2, v___x_635_);
lean_ctor_set(v___x_638_, 3, v___x_636_);
lean_ctor_set(v___x_638_, 4, v___x_636_);
lean_ctor_set(v___x_638_, 5, v___x_636_);
lean_ctor_set(v___x_638_, 6, v___x_634_);
lean_ctor_set(v___x_638_, 7, v___x_633_);
lean_ctor_set(v___x_638_, 8, v___x_632_);
return v___x_638_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(lean_object* v_env_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
lean_object* v___x_643_; lean_object* v_nextMacroScope_644_; lean_object* v_ngen_645_; lean_object* v_auxDeclNGen_646_; lean_object* v_traceState_647_; lean_object* v_recordedDeps_648_; lean_object* v_messages_649_; lean_object* v_infoState_650_; lean_object* v_snapshotTasks_651_; lean_object* v___x_653_; uint8_t v_isShared_654_; uint8_t v_isSharedCheck_677_; 
v___x_643_ = lean_st_ref_take(v___y_641_);
v_nextMacroScope_644_ = lean_ctor_get(v___x_643_, 1);
v_ngen_645_ = lean_ctor_get(v___x_643_, 2);
v_auxDeclNGen_646_ = lean_ctor_get(v___x_643_, 3);
v_traceState_647_ = lean_ctor_get(v___x_643_, 4);
v_recordedDeps_648_ = lean_ctor_get(v___x_643_, 6);
v_messages_649_ = lean_ctor_get(v___x_643_, 7);
v_infoState_650_ = lean_ctor_get(v___x_643_, 8);
v_snapshotTasks_651_ = lean_ctor_get(v___x_643_, 9);
v_isSharedCheck_677_ = !lean_is_exclusive(v___x_643_);
if (v_isSharedCheck_677_ == 0)
{
lean_object* v_unused_678_; lean_object* v_unused_679_; 
v_unused_678_ = lean_ctor_get(v___x_643_, 5);
lean_dec(v_unused_678_);
v_unused_679_ = lean_ctor_get(v___x_643_, 0);
lean_dec(v_unused_679_);
v___x_653_ = v___x_643_;
v_isShared_654_ = v_isSharedCheck_677_;
goto v_resetjp_652_;
}
else
{
lean_inc(v_snapshotTasks_651_);
lean_inc(v_infoState_650_);
lean_inc(v_messages_649_);
lean_inc(v_recordedDeps_648_);
lean_inc(v_traceState_647_);
lean_inc(v_auxDeclNGen_646_);
lean_inc(v_ngen_645_);
lean_inc(v_nextMacroScope_644_);
lean_dec(v___x_643_);
v___x_653_ = lean_box(0);
v_isShared_654_ = v_isSharedCheck_677_;
goto v_resetjp_652_;
}
v_resetjp_652_:
{
lean_object* v___x_655_; lean_object* v___x_657_; 
v___x_655_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1);
if (v_isShared_654_ == 0)
{
lean_ctor_set(v___x_653_, 5, v___x_655_);
lean_ctor_set(v___x_653_, 0, v_env_639_);
v___x_657_ = v___x_653_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_env_639_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v_nextMacroScope_644_);
lean_ctor_set(v_reuseFailAlloc_676_, 2, v_ngen_645_);
lean_ctor_set(v_reuseFailAlloc_676_, 3, v_auxDeclNGen_646_);
lean_ctor_set(v_reuseFailAlloc_676_, 4, v_traceState_647_);
lean_ctor_set(v_reuseFailAlloc_676_, 5, v___x_655_);
lean_ctor_set(v_reuseFailAlloc_676_, 6, v_recordedDeps_648_);
lean_ctor_set(v_reuseFailAlloc_676_, 7, v_messages_649_);
lean_ctor_set(v_reuseFailAlloc_676_, 8, v_infoState_650_);
lean_ctor_set(v_reuseFailAlloc_676_, 9, v_snapshotTasks_651_);
v___x_657_ = v_reuseFailAlloc_676_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v_mctx_660_; lean_object* v_zetaDeltaFVarIds_661_; lean_object* v_postponed_662_; lean_object* v_diag_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_674_; 
v___x_658_ = lean_st_ref_put(v___y_641_, v___x_657_);
v___x_659_ = lean_st_ref_take(v___y_640_);
v_mctx_660_ = lean_ctor_get(v___x_659_, 0);
v_zetaDeltaFVarIds_661_ = lean_ctor_get(v___x_659_, 2);
v_postponed_662_ = lean_ctor_get(v___x_659_, 3);
v_diag_663_ = lean_ctor_get(v___x_659_, 4);
v_isSharedCheck_674_ = !lean_is_exclusive(v___x_659_);
if (v_isSharedCheck_674_ == 0)
{
lean_object* v_unused_675_; 
v_unused_675_ = lean_ctor_get(v___x_659_, 1);
lean_dec(v_unused_675_);
v___x_665_ = v___x_659_;
v_isShared_666_ = v_isSharedCheck_674_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_diag_663_);
lean_inc(v_postponed_662_);
lean_inc(v_zetaDeltaFVarIds_661_);
lean_inc(v_mctx_660_);
lean_dec(v___x_659_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_674_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_670_; 
v___x_667_ = lean_box(0);
v___x_668_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6);
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 1, v___x_668_);
v___x_670_ = v___x_665_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_mctx_660_);
lean_ctor_set(v_reuseFailAlloc_673_, 1, v___x_668_);
lean_ctor_set(v_reuseFailAlloc_673_, 2, v_zetaDeltaFVarIds_661_);
lean_ctor_set(v_reuseFailAlloc_673_, 3, v_postponed_662_);
lean_ctor_set(v_reuseFailAlloc_673_, 4, v_diag_663_);
v___x_670_ = v_reuseFailAlloc_673_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
lean_object* v___x_671_; uint8_t v_tag_672_; 
v___x_671_ = lean_st_ref_put(v___y_640_, v___x_670_);
v_tag_672_ = 0;
struct lean_results_1 _res = {v___x_667_, v_tag_672_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___boxed(lean_object* v_env_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_){
_start:
{
lean_object* v_res_684_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_680_, v___y_681_, v___y_682_);
v_res_684_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_684_, 0, _res.v0);
}
lean_dec(v___y_682_);
lean_dec(v___y_681_);
return v_res_684_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(size_t v_sz_685_, size_t v_i_686_, lean_object* v_bs_687_){
_start:
{
uint8_t v___x_688_; 
v___x_688_ = lean_usize_dec_lt(v_i_686_, v_sz_685_);
if (v___x_688_ == 0)
{
return v_bs_687_;
}
else
{
lean_object* v_v_689_; lean_object* v_termination_690_; lean_object* v_decreasingBy_x3f_691_; lean_object* v___x_692_; lean_object* v_bs_x27_693_; size_t v___x_694_; size_t v___x_695_; lean_object* v___x_696_; 
v_v_689_ = lean_array_uget_borrowed(v_bs_687_, v_i_686_);
v_termination_690_ = lean_ctor_get(v_v_689_, 8);
v_decreasingBy_x3f_691_ = lean_ctor_get(v_termination_690_, 4);
lean_inc(v_decreasingBy_x3f_691_);
v___x_692_ = lean_unsigned_to_nat(0u);
v_bs_x27_693_ = lean_array_uset(v_bs_687_, v_i_686_, v___x_692_);
v___x_694_ = ((size_t)1ULL);
v___x_695_ = lean_usize_add(v_i_686_, v___x_694_);
v___x_696_ = lean_array_uset(v_bs_x27_693_, v_i_686_, v_decreasingBy_x3f_691_);
v_i_686_ = v___x_695_;
v_bs_687_ = v___x_696_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11___boxed(lean_object* v_sz_698_, lean_object* v_i_699_, lean_object* v_bs_700_){
_start:
{
size_t v_sz_boxed_701_; size_t v_i_boxed_702_; lean_object* v_res_703_; 
v_sz_boxed_701_ = lean_unbox_usize(v_sz_698_);
lean_dec(v_sz_698_);
v_i_boxed_702_ = lean_unbox_usize(v_i_699_);
lean_dec(v_i_699_);
v_res_703_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(v_sz_boxed_701_, v_i_boxed_702_, v_bs_700_);
return v_res_703_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0(uint8_t v_suppressElabErrors_711_, lean_object* v_x_712_){
_start:
{
if (lean_obj_tag(v_x_712_) == 1)
{
lean_object* v_pre_713_; 
v_pre_713_ = lean_ctor_get(v_x_712_, 0);
switch(lean_obj_tag(v_pre_713_))
{
case 1:
{
lean_object* v_pre_714_; 
v_pre_714_ = lean_ctor_get(v_pre_713_, 0);
switch(lean_obj_tag(v_pre_714_))
{
case 0:
{
lean_object* v_str_715_; lean_object* v_str_716_; lean_object* v___x_717_; uint8_t v___x_718_; 
v_str_715_ = lean_ctor_get(v_x_712_, 1);
v_str_716_ = lean_ctor_get(v_pre_713_, 1);
v___x_717_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__0));
v___x_718_ = lean_string_dec_eq(v_str_716_, v___x_717_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; uint8_t v___x_720_; 
v___x_719_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__1));
v___x_720_ = lean_string_dec_eq(v_str_716_, v___x_719_);
if (v___x_720_ == 0)
{
return v___x_720_;
}
else
{
lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_721_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__2));
v___x_722_ = lean_string_dec_eq(v_str_715_, v___x_721_);
if (v___x_722_ == 0)
{
return v___x_722_;
}
else
{
return v_suppressElabErrors_711_;
}
}
}
else
{
lean_object* v___x_723_; uint8_t v___x_724_; 
v___x_723_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__3));
v___x_724_ = lean_string_dec_eq(v_str_715_, v___x_723_);
if (v___x_724_ == 0)
{
return v___x_724_;
}
else
{
return v_suppressElabErrors_711_;
}
}
}
case 1:
{
lean_object* v_pre_725_; 
v_pre_725_ = lean_ctor_get(v_pre_714_, 0);
if (lean_obj_tag(v_pre_725_) == 0)
{
lean_object* v_str_726_; lean_object* v_str_727_; lean_object* v_str_728_; lean_object* v___x_729_; uint8_t v___x_730_; 
v_str_726_ = lean_ctor_get(v_x_712_, 1);
v_str_727_ = lean_ctor_get(v_pre_713_, 1);
v_str_728_ = lean_ctor_get(v_pre_714_, 1);
v___x_729_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__4));
v___x_730_ = lean_string_dec_eq(v_str_728_, v___x_729_);
if (v___x_730_ == 0)
{
return v___x_730_;
}
else
{
lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_731_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__5));
v___x_732_ = lean_string_dec_eq(v_str_727_, v___x_731_);
if (v___x_732_ == 0)
{
return v___x_732_;
}
else
{
lean_object* v___x_733_; uint8_t v___x_734_; 
v___x_733_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___closed__6));
v___x_734_ = lean_string_dec_eq(v_str_726_, v___x_733_);
if (v___x_734_ == 0)
{
return v___x_734_;
}
else
{
return v_suppressElabErrors_711_;
}
}
}
}
else
{
uint8_t v___x_735_; 
v___x_735_ = 0;
return v___x_735_;
}
}
default: 
{
uint8_t v___x_736_; 
v___x_736_ = 0;
return v___x_736_;
}
}
}
case 0:
{
lean_object* v_str_737_; lean_object* v___x_738_; uint8_t v___x_739_; 
v_str_737_ = lean_ctor_get(v_x_712_, 1);
v___x_738_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__2___closed__0));
v___x_739_ = lean_string_dec_eq(v_str_737_, v___x_738_);
if (v___x_739_ == 0)
{
return v___x_739_;
}
else
{
return v_suppressElabErrors_711_;
}
}
default: 
{
uint8_t v___x_740_; 
v___x_740_ = 0;
return v___x_740_;
}
}
}
else
{
uint8_t v___x_741_; 
v___x_741_ = 0;
return v___x_741_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_742_, lean_object* v_x_743_){
_start:
{
uint8_t v_suppressElabErrors_boxed_744_; uint8_t v_res_745_; lean_object* v_r_746_; 
v_suppressElabErrors_boxed_744_ = lean_unbox(v_suppressElabErrors_742_);
v_res_745_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0(v_suppressElabErrors_boxed_744_, v_x_743_);
lean_dec(v_x_743_);
v_r_746_ = lean_box(v_res_745_);
return v_r_746_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg(lean_object* v_ref_747_, lean_object* v_msgData_748_, uint8_t v_severity_749_, uint8_t v_isSilent_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
lean_object* v___y_757_; uint8_t v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; lean_object* v___y_761_; lean_object* v___y_762_; uint8_t v___y_763_; lean_object* v_toCold_764_; lean_object* v___y_765_; lean_object* v___y_794_; lean_object* v___y_795_; uint8_t v___y_796_; lean_object* v___y_797_; uint8_t v___y_798_; uint8_t v___y_799_; lean_object* v___y_800_; lean_object* v___y_801_; lean_object* v___y_815_; lean_object* v___y_816_; uint8_t v___y_817_; uint8_t v___y_818_; lean_object* v___y_819_; uint8_t v___y_820_; lean_object* v___y_821_; uint8_t v___y_825_; uint8_t v___y_826_; uint8_t v___x_836_; uint8_t v___y_838_; uint8_t v___x_844_; 
v___x_836_ = 2;
v___x_844_ = l_Lean_instBEqMessageSeverity_beq(v_severity_749_, v___x_836_);
if (v___x_844_ == 0)
{
v___y_838_ = v___x_844_;
goto v___jp_837_;
}
else
{
uint8_t v___x_845_; 
lean_inc_ref(v_msgData_748_);
v___x_845_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_748_);
if (v___x_845_ == 0)
{
v___y_838_ = v___x_845_;
goto v___jp_837_;
}
else
{
lean_object* v___x_846_; uint8_t v_tag_847_; 
lean_dec_ref(v_msgData_748_);
v___x_846_ = lean_box(0);
v_tag_847_ = 0;
struct lean_results_1 _res = {v___x_846_, v_tag_847_};
return _res;
}
}
v___jp_756_:
{
lean_object* v_currNamespace_766_; lean_object* v_openDecls_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; lean_object* v_env_772_; lean_object* v_nextMacroScope_773_; lean_object* v_ngen_774_; lean_object* v_auxDeclNGen_775_; lean_object* v_traceState_776_; lean_object* v_cache_777_; lean_object* v_recordedDeps_778_; lean_object* v_messages_779_; lean_object* v_infoState_780_; lean_object* v_snapshotTasks_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_792_; 
v_currNamespace_766_ = lean_ctor_get(v_toCold_764_, 4);
v_openDecls_767_ = lean_ctor_get(v_toCold_764_, 5);
lean_inc(v_openDecls_767_);
lean_inc(v_currNamespace_766_);
v___x_768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_768_, 0, v_currNamespace_766_);
lean_ctor_set(v___x_768_, 1, v_openDecls_767_);
v___x_769_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_769_, 0, v___x_768_);
lean_ctor_set(v___x_769_, 1, v___y_761_);
lean_inc_ref(v___y_757_);
lean_inc_ref(v___y_762_);
v___x_770_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_770_, 0, v___y_762_);
lean_ctor_set(v___x_770_, 1, v___y_759_);
lean_ctor_set(v___x_770_, 2, v___y_760_);
lean_ctor_set(v___x_770_, 3, v___y_757_);
lean_ctor_set(v___x_770_, 4, v___x_769_);
lean_ctor_set_uint8(v___x_770_, sizeof(void*)*5, v___y_758_);
lean_ctor_set_uint8(v___x_770_, sizeof(void*)*5 + 1, v___y_763_);
lean_ctor_set_uint8(v___x_770_, sizeof(void*)*5 + 2, v_isSilent_750_);
v___x_771_ = lean_st_ref_take(v___y_765_);
v_env_772_ = lean_ctor_get(v___x_771_, 0);
v_nextMacroScope_773_ = lean_ctor_get(v___x_771_, 1);
v_ngen_774_ = lean_ctor_get(v___x_771_, 2);
v_auxDeclNGen_775_ = lean_ctor_get(v___x_771_, 3);
v_traceState_776_ = lean_ctor_get(v___x_771_, 4);
v_cache_777_ = lean_ctor_get(v___x_771_, 5);
v_recordedDeps_778_ = lean_ctor_get(v___x_771_, 6);
v_messages_779_ = lean_ctor_get(v___x_771_, 7);
v_infoState_780_ = lean_ctor_get(v___x_771_, 8);
v_snapshotTasks_781_ = lean_ctor_get(v___x_771_, 9);
v_isSharedCheck_792_ = !lean_is_exclusive(v___x_771_);
if (v_isSharedCheck_792_ == 0)
{
v___x_783_ = v___x_771_;
v_isShared_784_ = v_isSharedCheck_792_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_snapshotTasks_781_);
lean_inc(v_infoState_780_);
lean_inc(v_messages_779_);
lean_inc(v_recordedDeps_778_);
lean_inc(v_cache_777_);
lean_inc(v_traceState_776_);
lean_inc(v_auxDeclNGen_775_);
lean_inc(v_ngen_774_);
lean_inc(v_nextMacroScope_773_);
lean_inc(v_env_772_);
lean_dec(v___x_771_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_792_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_788_; 
v___x_785_ = lean_box(0);
v___x_786_ = l_Lean_MessageLog_add(v___x_770_, v_messages_779_);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 7, v___x_786_);
v___x_788_ = v___x_783_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v_env_772_);
lean_ctor_set(v_reuseFailAlloc_791_, 1, v_nextMacroScope_773_);
lean_ctor_set(v_reuseFailAlloc_791_, 2, v_ngen_774_);
lean_ctor_set(v_reuseFailAlloc_791_, 3, v_auxDeclNGen_775_);
lean_ctor_set(v_reuseFailAlloc_791_, 4, v_traceState_776_);
lean_ctor_set(v_reuseFailAlloc_791_, 5, v_cache_777_);
lean_ctor_set(v_reuseFailAlloc_791_, 6, v_recordedDeps_778_);
lean_ctor_set(v_reuseFailAlloc_791_, 7, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_791_, 8, v_infoState_780_);
lean_ctor_set(v_reuseFailAlloc_791_, 9, v_snapshotTasks_781_);
v___x_788_ = v_reuseFailAlloc_791_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
lean_object* v___x_789_; uint8_t v_tag_790_; 
v___x_789_ = lean_st_ref_put(v___y_765_, v___x_788_);
v_tag_790_ = 0;
struct lean_results_1 _res = {v___x_785_, v_tag_790_};
return _res;
}
}
}
v___jp_793_:
{
lean_object* v_fileName_802_; lean_object* v_fileMap_803_; lean_object* v___x_804_; lean_object* v___y_805_; uint8_t v___y_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
v_fileName_802_ = lean_ctor_get(v___y_797_, 0);
v_fileMap_803_ = lean_ctor_get(v___y_797_, 1);
v___x_804_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_748_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v___x_804_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
v___y_805_ = _res.v0;
v___y_806_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_803_, 2);
v___x_807_ = l_Lean_FileMap_toPosition(v_fileMap_803_, v___y_800_);
lean_dec(v___y_800_);
v___x_808_ = l_Lean_FileMap_toPosition(v_fileMap_803_, v___y_801_);
lean_dec(v___y_801_);
v___x_809_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_809_, 0, v___x_808_);
v___x_810_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg___closed__0));
if (v___y_798_ == 0)
{
lean_dec_ref(v___y_794_);
v___y_757_ = v___x_810_;
v___y_758_ = v___y_796_;
v___y_759_ = v___x_807_;
v___y_760_ = v___x_809_;
v___y_761_ = v___y_805_;
v___y_762_ = v_fileName_802_;
v___y_763_ = v___y_799_;
v_toCold_764_ = v___y_795_;
v___y_765_ = v___y_754_;
goto v___jp_756_;
}
else
{
uint8_t v___x_811_; 
lean_inc(v___y_805_);
v___x_811_ = l_Lean_MessageData_hasTag(v___y_794_, v___y_805_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; uint8_t v_tag_813_; 
lean_dec_ref_known(v___x_809_, 1);
lean_dec_ref(v___x_807_);
lean_dec(v___y_805_);
v___x_812_ = lean_box(0);
v_tag_813_ = 0;
struct lean_results_1 _res = {v___x_812_, v_tag_813_};
return _res;
}
else
{
v___y_757_ = v___x_810_;
v___y_758_ = v___y_796_;
v___y_759_ = v___x_807_;
v___y_760_ = v___x_809_;
v___y_761_ = v___y_805_;
v___y_762_ = v_fileName_802_;
v___y_763_ = v___y_799_;
v_toCold_764_ = v___y_795_;
v___y_765_ = v___y_754_;
goto v___jp_756_;
}
}
}
v___jp_814_:
{
lean_object* v___x_822_; 
v___x_822_ = l_Lean_Syntax_getTailPos_x3f(v___y_819_, v___y_818_);
lean_dec(v___y_819_);
if (!lean_is_scalar(v___x_822_))
{
lean_object* v_val_823_; 
v_val_823_ = lean_ctor_get(v___x_822_, 0);
lean_inc(v_val_823_);
lean_dec_ref_known(v___x_822_, 1);
v___y_794_ = v___y_815_;
v___y_795_ = v___y_816_;
v___y_796_ = v___y_818_;
v___y_797_ = v___y_816_;
v___y_798_ = v___y_817_;
v___y_799_ = v___y_820_;
v___y_800_ = v___y_821_;
v___y_801_ = v_val_823_;
goto v___jp_793_;
}
else
{
lean_inc(v___y_821_);
v___y_794_ = v___y_815_;
v___y_795_ = v___y_816_;
v___y_796_ = v___y_818_;
v___y_797_ = v___y_816_;
v___y_798_ = v___y_817_;
v___y_799_ = v___y_820_;
v___y_800_ = v___y_821_;
v___y_801_ = v___y_821_;
goto v___jp_793_;
}
}
v___jp_824_:
{
lean_object* v_toCold_827_; lean_object* v_ref_828_; uint8_t v_suppressElabErrors_829_; lean_object* v___x_830_; lean_object* v___f_831_; lean_object* v_ref_832_; lean_object* v___x_833_; 
v_toCold_827_ = lean_ctor_get(v___y_753_, 0);
v_ref_828_ = lean_ctor_get(v___y_753_, 2);
v_suppressElabErrors_829_ = lean_ctor_get_uint8(v___y_753_, sizeof(void*)*3 + 2);
v___x_830_ = lean_box(v_suppressElabErrors_829_);
v___f_831_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_831_, 0, v___x_830_);
v_ref_832_ = l_Lean_replaceRef(v_ref_747_, v_ref_828_);
v___x_833_ = l_Lean_Syntax_getPos_x3f(v_ref_832_, v___y_825_);
if (!lean_is_scalar(v___x_833_))
{
lean_object* v_val_835_; 
v_val_835_ = lean_ctor_get(v___x_833_, 0);
lean_inc(v_val_835_);
lean_dec_ref_known(v___x_833_, 1);
v___y_815_ = v___f_831_;
v___y_816_ = v_toCold_827_;
v___y_817_ = v_suppressElabErrors_829_;
v___y_818_ = v___y_825_;
v___y_819_ = v_ref_832_;
v___y_820_ = v___y_826_;
v___y_821_ = v_val_835_;
goto v___jp_814_;
}
else
{
lean_object* v___x_834_; 
v___x_834_ = lean_unsigned_to_nat(0u);
v___y_815_ = v___f_831_;
v___y_816_ = v_toCold_827_;
v___y_817_ = v_suppressElabErrors_829_;
v___y_818_ = v___y_825_;
v___y_819_ = v_ref_832_;
v___y_820_ = v___y_826_;
v___y_821_ = v___x_834_;
goto v___jp_814_;
}
}
v___jp_837_:
{
uint8_t v___x_839_; uint8_t v___x_840_; 
v___x_839_ = 1;
v___x_840_ = l_Lean_instBEqMessageSeverity_beq(v_severity_749_, v___x_839_);
if (v___x_840_ == 0)
{
v___y_825_ = v___y_838_;
v___y_826_ = v_severity_749_;
goto v___jp_824_;
}
else
{
lean_object* v___x_841_; lean_object* v___x_842_; uint8_t v___x_843_; 
v___x_841_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_753_);
v___x_842_ = l_Lean_warningAsError;
v___x_843_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(v___x_841_, v___x_842_);
lean_dec_ref(v___x_841_);
if (v___x_843_ == 0)
{
v___y_825_ = v___y_838_;
v___y_826_ = v_severity_749_;
goto v___jp_824_;
}
else
{
v___y_825_ = v___y_838_;
v___y_826_ = v___x_836_;
goto v___jp_824_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg___boxed(lean_object* v_ref_848_, lean_object* v_msgData_849_, lean_object* v_severity_850_, lean_object* v_isSilent_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
uint8_t v_severity_boxed_857_; uint8_t v_isSilent_boxed_858_; lean_object* v_res_859_; 
v_severity_boxed_857_ = lean_unbox(v_severity_850_);
v_isSilent_boxed_858_ = lean_unbox(v_isSilent_851_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg(v_ref_848_, v_msgData_849_, v_severity_boxed_857_, v_isSilent_boxed_858_, v___y_852_, v___y_853_, v___y_854_, v___y_855_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec(v___y_853_);
lean_dec_ref(v___y_852_);
lean_dec(v_ref_848_);
return v_res_859_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14(lean_object* v_ref_860_, lean_object* v_msgData_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_){
_start:
{
uint8_t v___x_869_; uint8_t v___x_870_; 
v___x_869_ = 1;
v___x_870_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg(v_ref_860_, v_msgData_861_, v___x_869_, v___x_870_, v___y_864_, v___y_865_, v___y_866_, v___y_867_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14___boxed(lean_object* v_ref_873_, lean_object* v_msgData_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
lean_object* v_res_882_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14(v_ref_873_, v_msgData_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
v_res_882_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_882_, 0, _res.v0);
}
lean_dec(v___y_880_);
lean_dec_ref(v___y_879_);
lean_dec(v___y_878_);
lean_dec_ref(v___y_877_);
lean_dec(v___y_876_);
lean_dec_ref(v___y_875_);
lean_dec(v_ref_873_);
return v_res_882_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(lean_object* v___x_891_, lean_object* v_as_892_, size_t v_i_893_, size_t v_stop_894_, lean_object* v_b_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_){
_start:
{
lean_object* v_a_904_; uint8_t v___x_909_; 
v___x_909_ = lean_usize_dec_eq(v_i_893_, v_stop_894_);
if (v___x_909_ == 0)
{
lean_object* v___x_910_; lean_object* v_name_911_; lean_object* v_stx_912_; uint8_t v___y_914_; lean_object* v___x_924_; uint8_t v___x_925_; 
v___x_910_ = lean_array_uget_borrowed(v_as_892_, v_i_893_);
v_name_911_ = lean_ctor_get(v___x_910_, 0);
v_stx_912_ = lean_ctor_get(v___x_910_, 1);
v___x_924_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__3));
v___x_925_ = lean_name_eq(v_name_911_, v___x_924_);
if (v___x_925_ == 0)
{
lean_object* v___x_926_; uint8_t v___x_927_; 
v___x_926_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__5));
v___x_927_ = lean_name_eq(v_name_911_, v___x_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; 
v___x_928_ = lean_box(0);
v_a_904_ = v___x_928_;
goto v___jp_903_;
}
else
{
v___y_914_ = v___x_927_;
goto v___jp_913_;
}
}
else
{
lean_object* v___x_929_; uint8_t v___x_930_; 
v___x_929_ = lean_unsigned_to_nat(0u);
v___x_930_ = lean_nat_dec_lt(v___x_929_, v___x_891_);
v___y_914_ = v___x_930_;
goto v___jp_913_;
}
v___jp_913_:
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___y_922_; uint8_t v___y_923_; 
v___x_915_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__0));
lean_inc(v_name_911_);
v___x_916_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_911_, v___y_914_);
v___x_917_ = lean_string_append(v___x_915_, v___x_916_);
lean_dec_ref(v___x_916_);
v___x_918_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___closed__1));
v___x_919_ = lean_string_append(v___x_917_, v___x_918_);
v___x_920_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_920_, 0, v___x_919_);
v___x_921_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_921_, 0, v___x_920_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14(v_stx_912_, v___x_921_, v___y_896_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_);
v___y_922_ = _res.v0;
v___y_923_ = _res.v1;
}
if (v___y_923_ == 0)
{
v_a_904_ = v___y_922_;
goto v___jp_903_;
}
else
{
struct lean_results_1 _res = {v___y_922_, v___y_923_};
return _res;
}
}
}
else
{
uint8_t v_tag_931_; 
v_tag_931_ = 0;
struct lean_results_1 _res = {v_b_895_, v_tag_931_};
return _res;
}
v___jp_903_:
{
size_t v___x_905_; size_t v___x_906_; 
v___x_905_ = ((size_t)1ULL);
v___x_906_ = lean_usize_add(v_i_893_, v___x_905_);
v_i_893_ = v___x_906_;
v_b_895_ = v_a_904_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___boxed(lean_object* v___x_932_, lean_object* v_as_933_, lean_object* v_i_934_, lean_object* v_stop_935_, lean_object* v_b_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_){
_start:
{
size_t v_i_boxed_944_; size_t v_stop_boxed_945_; lean_object* v_res_946_; 
v_i_boxed_944_ = lean_unbox_usize(v_i_934_);
lean_dec(v_i_934_);
v_stop_boxed_945_ = lean_unbox_usize(v_stop_935_);
lean_dec(v_stop_935_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(v___x_932_, v_as_933_, v_i_boxed_944_, v_stop_boxed_945_, v_b_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_);
v_res_946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_946_, 0, _res.v0);
}
lean_dec(v___y_942_);
lean_dec_ref(v___y_941_);
lean_dec(v___y_940_);
lean_dec_ref(v___y_939_);
lean_dec(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec_ref(v_as_933_);
lean_dec(v___x_932_);
return v_res_946_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16(lean_object* v___x_947_, lean_object* v_as_948_, size_t v_i_949_, size_t v_stop_950_, lean_object* v_b_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_){
_start:
{
lean_object* v_a_960_; uint8_t v___x_965_; 
v___x_965_ = lean_usize_dec_eq(v_i_949_, v_stop_950_);
if (v___x_965_ == 0)
{
lean_object* v___x_966_; lean_object* v_modifiers_967_; lean_object* v_attrs_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; uint8_t v___x_972_; 
v___x_966_ = lean_array_uget_borrowed(v_as_948_, v_i_949_);
v_modifiers_967_ = lean_ctor_get(v___x_966_, 2);
v_attrs_968_ = lean_ctor_get(v_modifiers_967_, 2);
v___x_969_ = lean_unsigned_to_nat(0u);
v___x_970_ = lean_array_get_size(v_attrs_968_);
v___x_971_ = lean_box(0);
v___x_972_ = lean_nat_dec_lt(v___x_969_, v___x_970_);
if (v___x_972_ == 0)
{
v_a_960_ = v___x_971_;
goto v___jp_959_;
}
else
{
size_t v___x_973_; size_t v___x_974_; lean_object* v___y_975_; uint8_t v___y_976_; 
v___x_973_ = ((size_t)0ULL);
v___x_974_ = lean_usize_of_nat(v___x_970_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(v___x_947_, v_attrs_968_, v___x_973_, v___x_974_, v___x_971_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_);
v___y_975_ = _res.v0;
v___y_976_ = _res.v1;
}
if (v___y_976_ == 0)
{
v_a_960_ = v___y_975_;
goto v___jp_959_;
}
else
{
struct lean_results_1 _res = {v___y_975_, v___y_976_};
return _res;
}
}
}
else
{
uint8_t v_tag_977_; 
v_tag_977_ = 0;
struct lean_results_1 _res = {v_b_951_, v_tag_977_};
return _res;
}
v___jp_959_:
{
size_t v___x_961_; size_t v___x_962_; 
v___x_961_ = ((size_t)1ULL);
v___x_962_ = lean_usize_add(v_i_949_, v___x_961_);
v_i_949_ = v___x_962_;
v_b_951_ = v_a_960_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16___boxed(lean_object* v___x_978_, lean_object* v_as_979_, lean_object* v_i_980_, lean_object* v_stop_981_, lean_object* v_b_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_){
_start:
{
size_t v_i_boxed_990_; size_t v_stop_boxed_991_; lean_object* v_res_992_; 
v_i_boxed_990_ = lean_unbox_usize(v_i_980_);
lean_dec(v_i_980_);
v_stop_boxed_991_ = lean_unbox_usize(v_stop_981_);
lean_dec(v_stop_981_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16(v___x_978_, v_as_979_, v_i_boxed_990_, v_stop_boxed_991_, v_b_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
v_res_992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_992_, 0, _res.v0);
}
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
lean_dec_ref(v_as_979_);
lean_dec(v___x_978_);
return v_res_992_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___lam__3___closed__1(void){
_start:
{
lean_object* v___x_994_; lean_object* v___x_995_; 
v___x_994_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__3___closed__0));
v___x_995_ = l_Lean_stringToMessageData(v___x_994_);
return v___x_995_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__3(lean_object* v_snd_996_, size_t v_sz_997_, size_t v___x_998_, lean_object* v_a_999_, lean_object* v_fst_1000_, lean_object* v_fixedArgs_1001_, lean_object* v_fst_1002_, lean_object* v___x_1003_, lean_object* v___x_1004_, lean_object* v___x_1005_, lean_object* v_wfRel_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
lean_object* v___y_1015_; lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v_a_1022_; lean_object* v___y_1027_; lean_object* v___y_1028_; lean_object* v___y_1029_; lean_object* v___y_1030_; lean_object* v___y_1031_; lean_object* v___y_1032_; lean_object* v___y_1104_; lean_object* v___y_1105_; lean_object* v___y_1106_; lean_object* v___y_1107_; lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v_toCold_1120_; lean_object* v_options_1121_; uint8_t v_hasTrace_1122_; 
v_toCold_1120_ = lean_ctor_get(v___y_1011_, 0);
v_options_1121_ = lean_ctor_get(v_toCold_1120_, 2);
v_hasTrace_1122_ = lean_ctor_get_uint8(v_options_1121_, sizeof(void*)*1);
if (v_hasTrace_1122_ == 0)
{
lean_dec(v___x_1005_);
v___y_1104_ = v___y_1007_;
v___y_1105_ = v___y_1008_;
v___y_1106_ = v___y_1009_;
v___y_1107_ = v___y_1010_;
v___y_1108_ = v___y_1011_;
v___y_1109_ = v___y_1012_;
goto v___jp_1103_;
}
else
{
lean_object* v_inheritedTraceOptions_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; uint8_t v___x_1126_; 
v_inheritedTraceOptions_1123_ = lean_ctor_get(v_toCold_1120_, 11);
v___x_1124_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__2___closed__1));
lean_inc(v___x_1005_);
v___x_1125_ = l_Lean_Name_append(v___x_1124_, v___x_1005_);
v___x_1126_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1123_, v_options_1121_, v___x_1125_);
lean_dec(v___x_1125_);
if (v___x_1126_ == 0)
{
lean_dec(v___x_1005_);
v___y_1104_ = v___y_1007_;
v___y_1105_ = v___y_1008_;
v___y_1106_ = v___y_1009_;
v___y_1107_ = v___y_1010_;
v___y_1108_ = v___y_1011_;
v___y_1109_ = v___y_1012_;
goto v___jp_1103_;
}
else
{
lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___y_1130_; uint8_t v___y_1131_; 
v___x_1127_ = lean_obj_once(&l_Lean_Elab_wfRecursion___lam__3___closed__1, &l_Lean_Elab_wfRecursion___lam__3___closed__1_once, _init_l_Lean_Elab_wfRecursion___lam__3___closed__1);
lean_inc_ref(v_wfRel_1006_);
v___x_1128_ = l_Lean_MessageData_ofExpr(v_wfRel_1006_);
v___x_1129_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1127_);
lean_ctor_set(v___x_1129_, 1, v___x_1128_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v___x_1005_, v___x_1129_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_);
v___y_1130_ = _res.v0;
v___y_1131_ = _res.v1;
}
if (v___y_1131_ == 0)
{
lean_dec(v___y_1130_);
v___y_1104_ = v___y_1007_;
v___y_1105_ = v___y_1008_;
v___y_1106_ = v___y_1009_;
v___y_1107_ = v___y_1010_;
v___y_1108_ = v___y_1011_;
v___y_1109_ = v___y_1012_;
goto v___jp_1103_;
}
else
{
uint8_t v_tag_1132_; 
lean_dec_ref(v_wfRel_1006_);
lean_dec_ref(v___x_1003_);
lean_dec_ref(v_fst_1002_);
lean_dec_ref(v_fixedArgs_1001_);
lean_dec_ref(v_fst_1000_);
lean_dec_ref(v_a_999_);
lean_dec_ref(v_snd_996_);
v_tag_1132_ = 1;
struct lean_results_1 _res = {v___y_1130_, v_tag_1132_};
return _res;
}
}
}
v___jp_1014_:
{
lean_object* v___y_1023_; uint8_t v___y_1024_; uint8_t v_tag_1025_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v___y_1017_, v___y_1020_, v___y_1019_);
v___y_1023_ = _res.v0;
v___y_1024_ = _res.v1;
}
lean_dec(v___y_1023_);
v_tag_1025_ = 1;
struct lean_results_1 _res = {v_a_1022_, v_tag_1025_};
return _res;
}
v___jp_1026_:
{
lean_object* v___x_1033_; lean_object* v_env_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; 
v___x_1033_ = lean_st_ref_get(v___y_1032_);
v_env_1034_ = lean_ctor_get(v___x_1033_, 0);
lean_inc_ref(v_env_1034_);
lean_dec(v___x_1033_);
{
struct lean_results_1 _res = l_Lean_Elab_addAsAxiom___redArg(v_snd_996_, v___y_1031_, v___y_1032_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
if (v___y_1036_ == 0)
{
lean_object* v___x_1037_; lean_object* v___y_1038_; uint8_t v___y_1039_; 
lean_dec(v___y_1035_);
v___x_1037_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(v_sz_997_, v___x_998_, v_a_999_);
lean_inc_ref(v_fst_1000_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkFix(v_fst_1000_, v_fixedArgs_1001_, v_fst_1002_, v_wfRel_1006_, v___x_1003_, v___x_1037_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_);
v___y_1038_ = _res.v0;
v___y_1039_ = _res.v1;
}
if (v___y_1039_ == 0)
{
lean_object* v___y_1040_; uint8_t v___y_1041_; 
{
struct lean_results_1 _res = l_Lean_Elab_eraseRecAppSyntaxExpr(v___y_1038_, v___y_1031_, v___y_1032_);
v___y_1040_ = _res.v0;
v___y_1041_ = _res.v1;
}
if (v___y_1041_ == 0)
{
lean_object* v___x_1042_; lean_object* v_env_1043_; lean_object* v___y_1044_; uint8_t v___y_1045_; lean_object* v___y_1046_; uint8_t v___y_1047_; 
v___x_1042_ = lean_st_ref_get(v___y_1032_);
v_env_1043_ = lean_ctor_get(v___x_1042_, 0);
lean_inc_ref_n(v_env_1043_, 2);
lean_dec(v___x_1042_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1034_, v___y_1030_, v___y_1032_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
lean_dec(v___y_1044_);
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDeclsFrom(v_env_1043_, v___y_1040_, v___y_1031_, v___y_1032_);
v___y_1046_ = _res.v0;
v___y_1047_ = _res.v1;
}
if (v___y_1047_ == 0)
{
lean_object* v___x_1048_; lean_object* v_env_1049_; lean_object* v_nextMacroScope_1050_; lean_object* v_ngen_1051_; lean_object* v_auxDeclNGen_1052_; lean_object* v_traceState_1053_; lean_object* v_recordedDeps_1054_; lean_object* v_messages_1055_; lean_object* v_infoState_1056_; lean_object* v_snapshotTasks_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1100_; 
v___x_1048_ = lean_st_ref_take(v___y_1032_);
v_env_1049_ = lean_ctor_get(v___x_1048_, 0);
v_nextMacroScope_1050_ = lean_ctor_get(v___x_1048_, 1);
v_ngen_1051_ = lean_ctor_get(v___x_1048_, 2);
v_auxDeclNGen_1052_ = lean_ctor_get(v___x_1048_, 3);
v_traceState_1053_ = lean_ctor_get(v___x_1048_, 4);
v_recordedDeps_1054_ = lean_ctor_get(v___x_1048_, 6);
v_messages_1055_ = lean_ctor_get(v___x_1048_, 7);
v_infoState_1056_ = lean_ctor_get(v___x_1048_, 8);
v_snapshotTasks_1057_ = lean_ctor_get(v___x_1048_, 9);
v_isSharedCheck_1100_ = !lean_is_exclusive(v___x_1048_);
if (v_isSharedCheck_1100_ == 0)
{
lean_object* v_unused_1101_; 
v_unused_1101_ = lean_ctor_get(v___x_1048_, 5);
lean_dec(v_unused_1101_);
v___x_1059_ = v___x_1048_;
v_isShared_1060_ = v_isSharedCheck_1100_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_snapshotTasks_1057_);
lean_inc(v_infoState_1056_);
lean_inc(v_messages_1055_);
lean_inc(v_recordedDeps_1054_);
lean_inc(v_traceState_1053_);
lean_inc(v_auxDeclNGen_1052_);
lean_inc(v_ngen_1051_);
lean_inc(v_nextMacroScope_1050_);
lean_inc(v_env_1049_);
lean_dec(v___x_1048_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1100_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1064_; 
v___x_1061_ = l_Lean_copyExtraModUses(v_env_1043_, v_env_1049_);
lean_dec_ref(v_env_1043_);
v___x_1062_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1);
if (v_isShared_1060_ == 0)
{
lean_ctor_set(v___x_1059_, 5, v___x_1062_);
lean_ctor_set(v___x_1059_, 0, v___x_1061_);
v___x_1064_ = v___x_1059_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v___x_1061_);
lean_ctor_set(v_reuseFailAlloc_1099_, 1, v_nextMacroScope_1050_);
lean_ctor_set(v_reuseFailAlloc_1099_, 2, v_ngen_1051_);
lean_ctor_set(v_reuseFailAlloc_1099_, 3, v_auxDeclNGen_1052_);
lean_ctor_set(v_reuseFailAlloc_1099_, 4, v_traceState_1053_);
lean_ctor_set(v_reuseFailAlloc_1099_, 5, v___x_1062_);
lean_ctor_set(v_reuseFailAlloc_1099_, 6, v_recordedDeps_1054_);
lean_ctor_set(v_reuseFailAlloc_1099_, 7, v_messages_1055_);
lean_ctor_set(v_reuseFailAlloc_1099_, 8, v_infoState_1056_);
lean_ctor_set(v_reuseFailAlloc_1099_, 9, v_snapshotTasks_1057_);
v___x_1064_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v_mctx_1067_; lean_object* v_zetaDeltaFVarIds_1068_; lean_object* v_postponed_1069_; lean_object* v_diag_1070_; lean_object* v___x_1072_; uint8_t v_isShared_1073_; uint8_t v_isSharedCheck_1097_; 
v___x_1065_ = lean_st_ref_put(v___y_1032_, v___x_1064_);
v___x_1066_ = lean_st_ref_take(v___y_1030_);
v_mctx_1067_ = lean_ctor_get(v___x_1066_, 0);
v_zetaDeltaFVarIds_1068_ = lean_ctor_get(v___x_1066_, 2);
v_postponed_1069_ = lean_ctor_get(v___x_1066_, 3);
v_diag_1070_ = lean_ctor_get(v___x_1066_, 4);
v_isSharedCheck_1097_ = !lean_is_exclusive(v___x_1066_);
if (v_isSharedCheck_1097_ == 0)
{
lean_object* v_unused_1098_; 
v_unused_1098_ = lean_ctor_get(v___x_1066_, 1);
lean_dec(v_unused_1098_);
v___x_1072_ = v___x_1066_;
v_isShared_1073_ = v_isSharedCheck_1097_;
goto v_resetjp_1071_;
}
else
{
lean_inc(v_diag_1070_);
lean_inc(v_postponed_1069_);
lean_inc(v_zetaDeltaFVarIds_1068_);
lean_inc(v_mctx_1067_);
lean_dec(v___x_1066_);
v___x_1072_ = lean_box(0);
v_isShared_1073_ = v_isSharedCheck_1097_;
goto v_resetjp_1071_;
}
v_resetjp_1071_:
{
lean_object* v___x_1074_; lean_object* v___x_1076_; 
v___x_1074_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6);
if (v_isShared_1073_ == 0)
{
lean_ctor_set(v___x_1072_, 1, v___x_1074_);
v___x_1076_ = v___x_1072_;
goto v_reusejp_1075_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v_mctx_1067_);
lean_ctor_set(v_reuseFailAlloc_1096_, 1, v___x_1074_);
lean_ctor_set(v_reuseFailAlloc_1096_, 2, v_zetaDeltaFVarIds_1068_);
lean_ctor_set(v_reuseFailAlloc_1096_, 3, v_postponed_1069_);
lean_ctor_set(v_reuseFailAlloc_1096_, 4, v_diag_1070_);
v___x_1076_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1075_;
}
v_reusejp_1075_:
{
lean_object* v___x_1077_; lean_object* v_ref_1078_; uint8_t v_kind_1079_; lean_object* v_levelParams_1080_; lean_object* v_modifiers_1081_; lean_object* v_declName_1082_; lean_object* v_binders_1083_; lean_object* v_numSectionVars_1084_; lean_object* v_type_1085_; lean_object* v_termination_1086_; lean_object* v___x_1088_; uint8_t v_isShared_1089_; uint8_t v_isSharedCheck_1094_; 
v___x_1077_ = lean_st_ref_put(v___y_1030_, v___x_1076_);
v_ref_1078_ = lean_ctor_get(v_fst_1000_, 0);
v_kind_1079_ = lean_ctor_get_uint8(v_fst_1000_, sizeof(void*)*9);
v_levelParams_1080_ = lean_ctor_get(v_fst_1000_, 1);
v_modifiers_1081_ = lean_ctor_get(v_fst_1000_, 2);
v_declName_1082_ = lean_ctor_get(v_fst_1000_, 3);
v_binders_1083_ = lean_ctor_get(v_fst_1000_, 4);
v_numSectionVars_1084_ = lean_ctor_get(v_fst_1000_, 5);
v_type_1085_ = lean_ctor_get(v_fst_1000_, 6);
v_termination_1086_ = lean_ctor_get(v_fst_1000_, 8);
v_isSharedCheck_1094_ = !lean_is_exclusive(v_fst_1000_);
if (v_isSharedCheck_1094_ == 0)
{
lean_object* v_unused_1095_; 
v_unused_1095_ = lean_ctor_get(v_fst_1000_, 7);
lean_dec(v_unused_1095_);
v___x_1088_ = v_fst_1000_;
v_isShared_1089_ = v_isSharedCheck_1094_;
goto v_resetjp_1087_;
}
else
{
lean_inc(v_termination_1086_);
lean_inc(v_type_1085_);
lean_inc(v_numSectionVars_1084_);
lean_inc(v_binders_1083_);
lean_inc(v_declName_1082_);
lean_inc(v_modifiers_1081_);
lean_inc(v_levelParams_1080_);
lean_inc(v_ref_1078_);
lean_dec(v_fst_1000_);
v___x_1088_ = lean_box(0);
v_isShared_1089_ = v_isSharedCheck_1094_;
goto v_resetjp_1087_;
}
v_resetjp_1087_:
{
lean_object* v___x_1091_; 
if (v_isShared_1089_ == 0)
{
lean_ctor_set(v___x_1088_, 7, v___y_1046_);
v___x_1091_ = v___x_1088_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1093_; 
v_reuseFailAlloc_1093_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_1093_, 0, v_ref_1078_);
lean_ctor_set(v_reuseFailAlloc_1093_, 1, v_levelParams_1080_);
lean_ctor_set(v_reuseFailAlloc_1093_, 2, v_modifiers_1081_);
lean_ctor_set(v_reuseFailAlloc_1093_, 3, v_declName_1082_);
lean_ctor_set(v_reuseFailAlloc_1093_, 4, v_binders_1083_);
lean_ctor_set(v_reuseFailAlloc_1093_, 5, v_numSectionVars_1084_);
lean_ctor_set(v_reuseFailAlloc_1093_, 6, v_type_1085_);
lean_ctor_set(v_reuseFailAlloc_1093_, 7, v___y_1046_);
lean_ctor_set(v_reuseFailAlloc_1093_, 8, v_termination_1086_);
lean_ctor_set_uint8(v_reuseFailAlloc_1093_, sizeof(void*)*9, v_kind_1079_);
v___x_1091_ = v_reuseFailAlloc_1093_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
uint8_t v_tag_1092_; 
v_tag_1092_ = 0;
struct lean_results_1 _res = {v___x_1091_, v_tag_1092_};
return _res;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1102_; 
lean_dec_ref(v_env_1043_);
lean_dec_ref(v_fst_1000_);
v_tag_1102_ = 1;
struct lean_results_1 _res = {v___y_1046_, v_tag_1102_};
return _res;
}
}
else
{
lean_dec_ref(v_fst_1000_);
v___y_1015_ = v___y_1031_;
v___y_1016_ = v___y_1028_;
v___y_1017_ = v_env_1034_;
v___y_1018_ = v___y_1027_;
v___y_1019_ = v___y_1032_;
v___y_1020_ = v___y_1030_;
v___y_1021_ = v___y_1029_;
v_a_1022_ = v___y_1040_;
goto v___jp_1014_;
}
}
else
{
lean_dec_ref(v_fst_1000_);
v___y_1015_ = v___y_1031_;
v___y_1016_ = v___y_1028_;
v___y_1017_ = v_env_1034_;
v___y_1018_ = v___y_1027_;
v___y_1019_ = v___y_1032_;
v___y_1020_ = v___y_1030_;
v___y_1021_ = v___y_1029_;
v_a_1022_ = v___y_1038_;
goto v___jp_1014_;
}
}
else
{
lean_dec_ref(v_wfRel_1006_);
lean_dec_ref(v___x_1003_);
lean_dec_ref(v_fst_1002_);
lean_dec_ref(v_fixedArgs_1001_);
lean_dec_ref(v_fst_1000_);
lean_dec_ref(v_a_999_);
v___y_1015_ = v___y_1031_;
v___y_1016_ = v___y_1028_;
v___y_1017_ = v_env_1034_;
v___y_1018_ = v___y_1027_;
v___y_1019_ = v___y_1032_;
v___y_1020_ = v___y_1030_;
v___y_1021_ = v___y_1029_;
v_a_1022_ = v___y_1035_;
goto v___jp_1014_;
}
}
v___jp_1103_:
{
lean_object* v___y_1110_; uint8_t v___y_1111_; 
lean_inc_ref(v_wfRel_1006_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_isNatLtWF(v_wfRel_1006_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_);
v___y_1110_ = _res.v0;
v___y_1111_ = _res.v1;
}
if (v___y_1111_ == 0)
{
if (!lean_is_scalar(v___y_1110_))
{
lean_dec_ref_known(v___y_1110_, 1);
v___y_1027_ = v___y_1104_;
v___y_1028_ = v___y_1105_;
v___y_1029_ = v___y_1106_;
v___y_1030_ = v___y_1107_;
v___y_1031_ = v___y_1108_;
v___y_1032_ = v___y_1109_;
goto v___jp_1026_;
}
else
{
lean_object* v___x_1112_; lean_object* v___x_1113_; uint8_t v___x_1114_; 
v___x_1112_ = lean_unsigned_to_nat(0u);
v___x_1113_ = lean_array_get_size(v_a_999_);
v___x_1114_ = lean_nat_dec_lt(v___x_1112_, v___x_1113_);
if (v___x_1114_ == 0)
{
v___y_1027_ = v___y_1104_;
v___y_1028_ = v___y_1105_;
v___y_1029_ = v___y_1106_;
v___y_1030_ = v___y_1107_;
v___y_1031_ = v___y_1108_;
v___y_1032_ = v___y_1109_;
goto v___jp_1026_;
}
else
{
size_t v___x_1115_; lean_object* v___y_1116_; uint8_t v___y_1117_; 
v___x_1115_ = lean_usize_of_nat(v___x_1113_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__16(v___x_1113_, v_a_999_, v___x_998_, v___x_1115_, v___x_1004_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_);
v___y_1116_ = _res.v0;
v___y_1117_ = _res.v1;
}
if (v___y_1117_ == 0)
{
lean_dec(v___y_1116_);
v___y_1027_ = v___y_1104_;
v___y_1028_ = v___y_1105_;
v___y_1029_ = v___y_1106_;
v___y_1030_ = v___y_1107_;
v___y_1031_ = v___y_1108_;
v___y_1032_ = v___y_1109_;
goto v___jp_1026_;
}
else
{
uint8_t v_tag_1118_; 
lean_dec_ref(v_wfRel_1006_);
lean_dec_ref(v___x_1003_);
lean_dec_ref(v_fst_1002_);
lean_dec_ref(v_fixedArgs_1001_);
lean_dec_ref(v_fst_1000_);
lean_dec_ref(v_a_999_);
lean_dec_ref(v_snd_996_);
v_tag_1118_ = 1;
struct lean_results_1 _res = {v___y_1116_, v_tag_1118_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1119_; 
lean_dec_ref(v_wfRel_1006_);
lean_dec_ref(v___x_1003_);
lean_dec_ref(v_fst_1002_);
lean_dec_ref(v_fixedArgs_1001_);
lean_dec_ref(v_fst_1000_);
lean_dec_ref(v_a_999_);
lean_dec_ref(v_snd_996_);
v_tag_1119_ = 1;
struct lean_results_1 _res = {v___y_1110_, v_tag_1119_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__3___boxed(lean_object** _args){
lean_object* v_snd_1133_ = _args[0];
lean_object* v_sz_1134_ = _args[1];
lean_object* v___x_1135_ = _args[2];
lean_object* v_a_1136_ = _args[3];
lean_object* v_fst_1137_ = _args[4];
lean_object* v_fixedArgs_1138_ = _args[5];
lean_object* v_fst_1139_ = _args[6];
lean_object* v___x_1140_ = _args[7];
lean_object* v___x_1141_ = _args[8];
lean_object* v___x_1142_ = _args[9];
lean_object* v_wfRel_1143_ = _args[10];
lean_object* v___y_1144_ = _args[11];
lean_object* v___y_1145_ = _args[12];
lean_object* v___y_1146_ = _args[13];
lean_object* v___y_1147_ = _args[14];
lean_object* v___y_1148_ = _args[15];
lean_object* v___y_1149_ = _args[16];
lean_object* v___y_1150_ = _args[17];
_start:
{
size_t v_sz_boxed_1151_; size_t v___x_41660__boxed_1152_; lean_object* v_res_1153_; 
v_sz_boxed_1151_ = lean_unbox_usize(v_sz_1134_);
lean_dec(v_sz_1134_);
v___x_41660__boxed_1152_ = lean_unbox_usize(v___x_1135_);
lean_dec(v___x_1135_);
{
struct lean_results_1 _res = l_Lean_Elab_wfRecursion___lam__3(v_snd_1133_, v_sz_boxed_1151_, v___x_41660__boxed_1152_, v_a_1136_, v_fst_1137_, v_fixedArgs_1138_, v_fst_1139_, v___x_1140_, v___x_1141_, v___x_1142_, v_wfRel_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_);
v_res_1153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1153_, 0, _res.v0);
}
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec_ref(v___y_1146_);
lean_dec(v___y_1145_);
lean_dec_ref(v___y_1144_);
return v_res_1153_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(size_t v_sz_1154_, size_t v_i_1155_, lean_object* v_bs_1156_){
_start:
{
uint8_t v___x_1157_; 
v___x_1157_ = lean_usize_dec_lt(v_i_1155_, v_sz_1154_);
if (v___x_1157_ == 0)
{
return v_bs_1156_;
}
else
{
lean_object* v_v_1158_; lean_object* v_declName_1159_; lean_object* v___x_1160_; lean_object* v_bs_x27_1161_; size_t v___x_1162_; size_t v___x_1163_; lean_object* v___x_1164_; 
v_v_1158_ = lean_array_uget_borrowed(v_bs_1156_, v_i_1155_);
v_declName_1159_ = lean_ctor_get(v_v_1158_, 3);
lean_inc(v_declName_1159_);
v___x_1160_ = lean_unsigned_to_nat(0u);
v_bs_x27_1161_ = lean_array_uset(v_bs_1156_, v_i_1155_, v___x_1160_);
v___x_1162_ = ((size_t)1ULL);
v___x_1163_ = lean_usize_add(v_i_1155_, v___x_1162_);
v___x_1164_ = lean_array_uset(v_bs_x27_1161_, v_i_1155_, v_declName_1159_);
v_i_1155_ = v___x_1163_;
v_bs_1156_ = v___x_1164_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9___boxed(lean_object* v_sz_1166_, lean_object* v_i_1167_, lean_object* v_bs_1168_){
_start:
{
size_t v_sz_boxed_1169_; size_t v_i_boxed_1170_; lean_object* v_res_1171_; 
v_sz_boxed_1169_ = lean_unbox_usize(v_sz_1166_);
lean_dec(v_sz_1166_);
v_i_boxed_1170_ = lean_unbox_usize(v_i_1167_);
lean_dec(v_i_1167_);
v_res_1171_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(v_sz_boxed_1169_, v_i_boxed_1170_, v_bs_1168_);
return v_res_1171_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___lam__4___closed__1(void){
_start:
{
lean_object* v___x_1173_; lean_object* v___x_1174_; 
v___x_1173_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__4___closed__0));
v___x_1174_ = l_Lean_stringToMessageData(v___x_1173_);
return v___x_1174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__4(size_t v_sz_1175_, size_t v___x_1176_, lean_object* v_a_1177_, lean_object* v_snd_1178_, lean_object* v_fst_1179_, lean_object* v_fst_1180_, lean_object* v___x_1181_, lean_object* v___x_1182_, lean_object* v_declName_1183_, lean_object* v_fst_1184_, lean_object* v_wf_1185_, lean_object* v_fixedArgs_1186_, lean_object* v_type_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
lean_object* v___y_1195_; uint8_t v___y_1196_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfForall(v_type_1187_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
v___y_1195_ = _res.v0;
v___y_1196_ = _res.v1;
}
if (v___y_1196_ == 0)
{
lean_object* v___y_1198_; lean_object* v___y_1199_; lean_object* v___y_1200_; lean_object* v___y_1201_; lean_object* v___y_1202_; lean_object* v___y_1203_; uint8_t v___x_1211_; 
v___x_1211_ = l_Lean_Expr_isForall(v___y_1195_);
if (v___x_1211_ == 0)
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___y_1215_; uint8_t v___y_1216_; uint8_t v_tag_1217_; 
lean_dec_ref(v_fixedArgs_1186_);
lean_dec_ref(v_wf_1185_);
lean_dec_ref(v_fst_1184_);
lean_dec(v_declName_1183_);
lean_dec(v___x_1182_);
lean_dec_ref(v_fst_1180_);
lean_dec_ref(v_fst_1179_);
lean_dec_ref(v_snd_1178_);
lean_dec_ref(v_a_1177_);
v___x_1212_ = lean_obj_once(&l_Lean_Elab_wfRecursion___lam__4___closed__1, &l_Lean_Elab_wfRecursion___lam__4___closed__1_once, _init_l_Lean_Elab_wfRecursion___lam__4___closed__1);
v___x_1213_ = l_Lean_MessageData_ofExpr(v___y_1195_);
v___x_1214_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1214_, 0, v___x_1212_);
lean_ctor_set(v___x_1214_, 1, v___x_1213_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v___x_1214_, v___y_1188_, v___y_1189_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_);
v___y_1215_ = _res.v0;
v___y_1216_ = _res.v1;
}
v_tag_1217_ = 1;
struct lean_results_1 _res = {v___y_1215_, v_tag_1217_};
return _res;
}
else
{
v___y_1198_ = v___y_1188_;
v___y_1199_ = v___y_1189_;
v___y_1200_ = v___y_1190_;
v___y_1201_ = v___y_1191_;
v___y_1202_ = v___y_1192_;
v___y_1203_ = v___y_1193_;
goto v___jp_1197_;
}
v___jp_1197_:
{
lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___f_1208_; 
v___x_1204_ = l_Lean_Expr_bindingDomain_x21(v___y_1195_);
lean_dec(v___y_1195_);
lean_inc_ref(v_a_1177_);
v___x_1205_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(v_sz_1175_, v___x_1176_, v_a_1177_);
v___x_1206_ = lean_box_usize(v_sz_1175_);
v___x_1207_ = lean_box_usize(v___x_1176_);
lean_inc_ref(v___x_1205_);
lean_inc_ref(v_fst_1180_);
lean_inc_ref(v_fixedArgs_1186_);
v___f_1208_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__3___boxed), 18, 10);
lean_closure_set(v___f_1208_, 0, v_snd_1178_);
lean_closure_set(v___f_1208_, 1, v___x_1206_);
lean_closure_set(v___f_1208_, 2, v___x_1207_);
lean_closure_set(v___f_1208_, 3, v_a_1177_);
lean_closure_set(v___f_1208_, 4, v_fst_1179_);
lean_closure_set(v___f_1208_, 5, v_fixedArgs_1186_);
lean_closure_set(v___f_1208_, 6, v_fst_1180_);
lean_closure_set(v___f_1208_, 7, v___x_1205_);
lean_closure_set(v___f_1208_, 8, v___x_1181_);
lean_closure_set(v___f_1208_, 9, v___x_1182_);
return l_Lean_Elab_WF_elabWFRel___redArg(v___x_1205_, v_declName_1183_, v_fst_1184_, v_fixedArgs_1186_, v_fst_1180_, v___x_1204_, v_wf_1185_, v___f_1208_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
}
}
else
{
uint8_t v_tag_1218_; 
lean_dec_ref(v_fixedArgs_1186_);
lean_dec_ref(v_wf_1185_);
lean_dec_ref(v_fst_1184_);
lean_dec(v_declName_1183_);
lean_dec(v___x_1182_);
lean_dec_ref(v_fst_1180_);
lean_dec_ref(v_fst_1179_);
lean_dec_ref(v_snd_1178_);
lean_dec_ref(v_a_1177_);
v_tag_1218_ = 1;
struct lean_results_1 _res = {v___y_1195_, v_tag_1218_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__4___boxed(lean_object** _args){
lean_object* v_sz_1219_ = _args[0];
lean_object* v___x_1220_ = _args[1];
lean_object* v_a_1221_ = _args[2];
lean_object* v_snd_1222_ = _args[3];
lean_object* v_fst_1223_ = _args[4];
lean_object* v_fst_1224_ = _args[5];
lean_object* v___x_1225_ = _args[6];
lean_object* v___x_1226_ = _args[7];
lean_object* v_declName_1227_ = _args[8];
lean_object* v_fst_1228_ = _args[9];
lean_object* v_wf_1229_ = _args[10];
lean_object* v_fixedArgs_1230_ = _args[11];
lean_object* v_type_1231_ = _args[12];
lean_object* v___y_1232_ = _args[13];
lean_object* v___y_1233_ = _args[14];
lean_object* v___y_1234_ = _args[15];
lean_object* v___y_1235_ = _args[16];
lean_object* v___y_1236_ = _args[17];
lean_object* v___y_1237_ = _args[18];
lean_object* v___y_1238_ = _args[19];
_start:
{
size_t v_sz_boxed_1239_; size_t v___x_41916__boxed_1240_; lean_object* v_res_1241_; 
v_sz_boxed_1239_ = lean_unbox_usize(v_sz_1219_);
lean_dec(v_sz_1219_);
v___x_41916__boxed_1240_ = lean_unbox_usize(v___x_1220_);
lean_dec(v___x_1220_);
{
struct lean_results_1 _res = l_Lean_Elab_wfRecursion___lam__4(v_sz_boxed_1239_, v___x_41916__boxed_1240_, v_a_1221_, v_snd_1222_, v_fst_1223_, v_fst_1224_, v___x_1225_, v___x_1226_, v_declName_1227_, v_fst_1228_, v_wf_1229_, v_fixedArgs_1230_, v_type_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_);
v_res_1241_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1241_, 0, _res.v0);
}
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec(v___y_1235_);
lean_dec_ref(v___y_1234_);
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
return v_res_1241_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion___lam__5(lean_object* v_a_1242_, lean_object* v_fst_1243_, lean_object* v_fst_1244_, lean_object* v_fst_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_){
_start:
{
return l_Lean_Elab_WF_guessLex(v_a_1242_, v_fst_1243_, v_fst_1244_, v_fst_1245_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__5___boxed(lean_object* v_a_1255_, lean_object* v_fst_1256_, lean_object* v_fst_1257_, lean_object* v_fst_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_){
_start:
{
lean_object* v_res_1266_; 
{
struct lean_results_1 _res = l_Lean_Elab_wfRecursion___lam__5(v_a_1255_, v_fst_1256_, v_fst_1257_, v_fst_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_);
v_res_1266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1266_, 0, _res.v0);
}
lean_dec(v___y_1264_);
lean_dec_ref(v___y_1263_);
lean_dec(v___y_1262_);
lean_dec_ref(v___y_1261_);
lean_dec(v___y_1260_);
lean_dec_ref(v___y_1259_);
return v_res_1266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(lean_object* v_env_1267_, lean_object* v_x_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v___x_1276_; lean_object* v_env_1277_; lean_object* v_a_1279_; lean_object* v___y_1283_; uint8_t v___y_1284_; lean_object* v___x_1285_; 
v___x_1276_ = lean_st_ref_get(v___y_1274_);
v_env_1277_ = lean_ctor_get(v___x_1276_, 0);
lean_inc_ref(v_env_1277_);
lean_dec(v___x_1276_);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1267_, v___y_1272_, v___y_1274_);
v___y_1283_ = _res.v0;
v___y_1284_ = _res.v1;
}
lean_dec(v___y_1283_);
lean_inc(v___y_1274_);
lean_inc_ref(v___y_1273_);
lean_inc(v___y_1272_);
lean_inc_ref(v___y_1271_);
lean_inc(v___y_1270_);
lean_inc_ref(v___y_1269_);
v___x_1285_ = lean_apply_7(v_x_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_, lean_box(0));
if (lean_ptr_tag(v___x_1285_) == 0)
{
lean_object* v_a_1286_; lean_object* v___y_1287_; uint8_t v___y_1288_; uint8_t v_tag_1289_; 
v_a_1286_ = lean_ctor_get(v___x_1285_, 0);
lean_inc(v_a_1286_);
lean_dec_ref_known(v___x_1285_, 1);
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1277_, v___y_1272_, v___y_1274_);
v___y_1287_ = _res.v0;
v___y_1288_ = _res.v1;
}
lean_dec(v___y_1287_);
v_tag_1289_ = 0;
struct lean_results_1 _res = {v_a_1286_, v_tag_1289_};
return _res;
}
else
{
lean_object* v_a_1290_; 
v_a_1290_ = lean_ctor_get(v___x_1285_, 0);
lean_inc(v_a_1290_);
lean_dec_ref_known(v___x_1285_, 1);
v_a_1279_ = v_a_1290_;
goto v___jp_1278_;
}
v___jp_1278_:
{
lean_object* v___y_1280_; uint8_t v___y_1281_; uint8_t v_tag_1282_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1277_, v___y_1272_, v___y_1274_);
v___y_1280_ = _res.v0;
v___y_1281_ = _res.v1;
}
lean_dec(v___y_1280_);
v_tag_1282_ = 1;
struct lean_results_1 _res = {v_a_1279_, v_tag_1282_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg___boxed(lean_object* v_env_1291_, lean_object* v_x_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_){
_start:
{
lean_object* v_res_1300_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v_env_1291_, v_x_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_, v___y_1297_, v___y_1298_);
v_res_1300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1300_, 0, _res.v0);
}
lean_dec(v___y_1298_);
lean_dec_ref(v___y_1297_);
lean_dec(v___y_1296_);
lean_dec_ref(v___y_1295_);
lean_dec(v___y_1294_);
lean_dec_ref(v___y_1293_);
return v_res_1300_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg(size_t v_sz_1301_, size_t v_i_1302_, lean_object* v_bs_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_){
_start:
{
uint8_t v___x_1309_; 
v___x_1309_ = lean_usize_dec_lt(v_i_1302_, v_sz_1301_);
if (v___x_1309_ == 0)
{
uint8_t v_tag_1310_; 
v_tag_1310_ = 0;
struct lean_results_1 _res = {v_bs_1303_, v_tag_1310_};
return _res;
}
else
{
uint8_t v___x_1311_; lean_object* v_v_1312_; lean_object* v___x_1313_; lean_object* v_bs_x27_1314_; lean_object* v___y_1315_; uint8_t v___y_1316_; 
v___x_1311_ = 0;
v_v_1312_ = lean_array_uget(v_bs_1303_, v_i_1302_);
v___x_1313_ = lean_unsigned_to_nat(0u);
v_bs_x27_1314_ = lean_array_uset(v_bs_1303_, v_i_1302_, v___x_1313_);
{
struct lean_results_1 _res = l_Lean_Elab_Mutual_cleanPreDef(v_v_1312_, v___x_1311_, v___y_1304_, v___y_1305_, v___y_1306_, v___y_1307_);
v___y_1315_ = _res.v0;
v___y_1316_ = _res.v1;
}
if (v___y_1316_ == 0)
{
size_t v___x_1317_; size_t v___x_1318_; lean_object* v___x_1319_; 
v___x_1317_ = ((size_t)1ULL);
v___x_1318_ = lean_usize_add(v_i_1302_, v___x_1317_);
v___x_1319_ = lean_array_uset(v_bs_x27_1314_, v_i_1302_, v___y_1315_);
v_i_1302_ = v___x_1318_;
v_bs_1303_ = v___x_1319_;
goto _start;
}
else
{
uint8_t v_tag_1322_; 
lean_dec_ref(v_bs_x27_1314_);
v_tag_1322_ = 1;
struct lean_results_1 _res = {v___y_1315_, v_tag_1322_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg___boxed(lean_object* v_sz_1323_, lean_object* v_i_1324_, lean_object* v_bs_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_){
_start:
{
size_t v_sz_boxed_1331_; size_t v_i_boxed_1332_; lean_object* v_res_1333_; 
v_sz_boxed_1331_ = lean_unbox_usize(v_sz_1323_);
lean_dec(v_sz_1323_);
v_i_boxed_1332_ = lean_unbox_usize(v_i_1324_);
lean_dec(v_i_1324_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg(v_sz_boxed_1331_, v_i_boxed_1332_, v_bs_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_);
v_res_1333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1333_, 0, _res.v0);
}
lean_dec(v___y_1329_);
lean_dec_ref(v___y_1328_);
lean_dec(v___y_1327_);
lean_dec_ref(v___y_1326_);
return v_res_1333_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(size_t v_sz_1334_, size_t v_i_1335_, lean_object* v_bs_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_){
_start:
{
uint8_t v___x_1340_; 
v___x_1340_ = lean_usize_dec_lt(v_i_1335_, v_sz_1334_);
if (v___x_1340_ == 0)
{
uint8_t v_tag_1341_; 
v_tag_1341_ = 0;
struct lean_results_1 _res = {v_bs_1336_, v_tag_1341_};
return _res;
}
else
{
lean_object* v_v_1342_; lean_object* v_ref_1343_; uint8_t v_kind_1344_; lean_object* v_levelParams_1345_; lean_object* v_modifiers_1346_; lean_object* v_declName_1347_; lean_object* v_binders_1348_; lean_object* v_numSectionVars_1349_; lean_object* v_type_1350_; lean_object* v_value_1351_; lean_object* v_termination_1352_; lean_object* v___x_1354_; uint8_t v_isShared_1355_; uint8_t v_isSharedCheck_1369_; 
v_v_1342_ = lean_array_uget(v_bs_1336_, v_i_1335_);
v_ref_1343_ = lean_ctor_get(v_v_1342_, 0);
v_kind_1344_ = lean_ctor_get_uint8(v_v_1342_, sizeof(void*)*9);
v_levelParams_1345_ = lean_ctor_get(v_v_1342_, 1);
v_modifiers_1346_ = lean_ctor_get(v_v_1342_, 2);
v_declName_1347_ = lean_ctor_get(v_v_1342_, 3);
v_binders_1348_ = lean_ctor_get(v_v_1342_, 4);
v_numSectionVars_1349_ = lean_ctor_get(v_v_1342_, 5);
v_type_1350_ = lean_ctor_get(v_v_1342_, 6);
v_value_1351_ = lean_ctor_get(v_v_1342_, 7);
v_termination_1352_ = lean_ctor_get(v_v_1342_, 8);
v_isSharedCheck_1369_ = !lean_is_exclusive(v_v_1342_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1354_ = v_v_1342_;
v_isShared_1355_ = v_isSharedCheck_1369_;
goto v_resetjp_1353_;
}
else
{
lean_inc(v_termination_1352_);
lean_inc(v_value_1351_);
lean_inc(v_type_1350_);
lean_inc(v_numSectionVars_1349_);
lean_inc(v_binders_1348_);
lean_inc(v_declName_1347_);
lean_inc(v_modifiers_1346_);
lean_inc(v_levelParams_1345_);
lean_inc(v_ref_1343_);
lean_dec(v_v_1342_);
v___x_1354_ = lean_box(0);
v_isShared_1355_ = v_isSharedCheck_1369_;
goto v_resetjp_1353_;
}
v_resetjp_1353_:
{
lean_object* v___x_1356_; lean_object* v_bs_x27_1357_; lean_object* v___y_1358_; uint8_t v___y_1359_; 
v___x_1356_ = lean_unsigned_to_nat(0u);
v_bs_x27_1357_ = lean_array_uset(v_bs_1336_, v_i_1335_, v___x_1356_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_floatRecApp(v_value_1351_, v___y_1337_, v___y_1338_);
v___y_1358_ = _res.v0;
v___y_1359_ = _res.v1;
}
if (v___y_1359_ == 0)
{
lean_object* v___x_1361_; 
if (v_isShared_1355_ == 0)
{
lean_ctor_set(v___x_1354_, 7, v___y_1358_);
v___x_1361_ = v___x_1354_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_ref_1343_);
lean_ctor_set(v_reuseFailAlloc_1367_, 1, v_levelParams_1345_);
lean_ctor_set(v_reuseFailAlloc_1367_, 2, v_modifiers_1346_);
lean_ctor_set(v_reuseFailAlloc_1367_, 3, v_declName_1347_);
lean_ctor_set(v_reuseFailAlloc_1367_, 4, v_binders_1348_);
lean_ctor_set(v_reuseFailAlloc_1367_, 5, v_numSectionVars_1349_);
lean_ctor_set(v_reuseFailAlloc_1367_, 6, v_type_1350_);
lean_ctor_set(v_reuseFailAlloc_1367_, 7, v___y_1358_);
lean_ctor_set(v_reuseFailAlloc_1367_, 8, v_termination_1352_);
lean_ctor_set_uint8(v_reuseFailAlloc_1367_, sizeof(void*)*9, v_kind_1344_);
v___x_1361_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
size_t v___x_1362_; size_t v___x_1363_; lean_object* v___x_1364_; 
v___x_1362_ = ((size_t)1ULL);
v___x_1363_ = lean_usize_add(v_i_1335_, v___x_1362_);
v___x_1364_ = lean_array_uset(v_bs_x27_1357_, v_i_1335_, v___x_1361_);
v_i_1335_ = v___x_1363_;
v_bs_1336_ = v___x_1364_;
goto _start;
}
}
else
{
uint8_t v_tag_1368_; 
lean_dec_ref(v_bs_x27_1357_);
lean_del_object(v___x_1354_);
lean_dec_ref(v_termination_1352_);
lean_dec_ref(v_type_1350_);
lean_dec(v_numSectionVars_1349_);
lean_dec(v_binders_1348_);
lean_dec(v_declName_1347_);
lean_dec_ref(v_modifiers_1346_);
lean_dec(v_levelParams_1345_);
lean_dec(v_ref_1343_);
v_tag_1368_ = 1;
struct lean_results_1 _res = {v___y_1358_, v_tag_1368_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg___boxed(lean_object* v_sz_1370_, lean_object* v_i_1371_, lean_object* v_bs_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_){
_start:
{
size_t v_sz_boxed_1376_; size_t v_i_boxed_1377_; lean_object* v_res_1378_; 
v_sz_boxed_1376_ = lean_unbox_usize(v_sz_1370_);
lean_dec(v_sz_1370_);
v_i_boxed_1377_ = lean_unbox_usize(v_i_1371_);
lean_dec(v_i_1371_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(v_sz_boxed_1376_, v_i_boxed_1377_, v_bs_1372_, v___y_1373_, v___y_1374_);
v_res_1378_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1378_, 0, _res.v0);
}
lean_dec(v___y_1374_);
lean_dec_ref(v___y_1373_);
return v_res_1378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0(lean_object* v___y_1379_, uint8_t v_isExporting_1380_, lean_object* v___x_1381_, lean_object* v___y_1382_, lean_object* v___x_1383_, lean_object* v_a_x3f_1384_){
_start:
{
lean_object* v___x_1386_; lean_object* v_env_1387_; lean_object* v_nextMacroScope_1388_; lean_object* v_ngen_1389_; lean_object* v_auxDeclNGen_1390_; lean_object* v_traceState_1391_; lean_object* v_recordedDeps_1392_; lean_object* v_messages_1393_; lean_object* v_infoState_1394_; lean_object* v_snapshotTasks_1395_; lean_object* v___x_1397_; uint8_t v_isShared_1398_; uint8_t v_isSharedCheck_1420_; 
v___x_1386_ = lean_st_ref_take(v___y_1379_);
v_env_1387_ = lean_ctor_get(v___x_1386_, 0);
v_nextMacroScope_1388_ = lean_ctor_get(v___x_1386_, 1);
v_ngen_1389_ = lean_ctor_get(v___x_1386_, 2);
v_auxDeclNGen_1390_ = lean_ctor_get(v___x_1386_, 3);
v_traceState_1391_ = lean_ctor_get(v___x_1386_, 4);
v_recordedDeps_1392_ = lean_ctor_get(v___x_1386_, 6);
v_messages_1393_ = lean_ctor_get(v___x_1386_, 7);
v_infoState_1394_ = lean_ctor_get(v___x_1386_, 8);
v_snapshotTasks_1395_ = lean_ctor_get(v___x_1386_, 9);
v_isSharedCheck_1420_ = !lean_is_exclusive(v___x_1386_);
if (v_isSharedCheck_1420_ == 0)
{
lean_object* v_unused_1421_; 
v_unused_1421_ = lean_ctor_get(v___x_1386_, 5);
lean_dec(v_unused_1421_);
v___x_1397_ = v___x_1386_;
v_isShared_1398_ = v_isSharedCheck_1420_;
goto v_resetjp_1396_;
}
else
{
lean_inc(v_snapshotTasks_1395_);
lean_inc(v_infoState_1394_);
lean_inc(v_messages_1393_);
lean_inc(v_recordedDeps_1392_);
lean_inc(v_traceState_1391_);
lean_inc(v_auxDeclNGen_1390_);
lean_inc(v_ngen_1389_);
lean_inc(v_nextMacroScope_1388_);
lean_inc(v_env_1387_);
lean_dec(v___x_1386_);
v___x_1397_ = lean_box(0);
v_isShared_1398_ = v_isSharedCheck_1420_;
goto v_resetjp_1396_;
}
v_resetjp_1396_:
{
lean_object* v___x_1399_; lean_object* v___x_1401_; 
v___x_1399_ = l_Lean_Environment_setExporting(v_env_1387_, v_isExporting_1380_);
if (v_isShared_1398_ == 0)
{
lean_ctor_set(v___x_1397_, 5, v___x_1381_);
lean_ctor_set(v___x_1397_, 0, v___x_1399_);
v___x_1401_ = v___x_1397_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1419_; 
v_reuseFailAlloc_1419_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1419_, 0, v___x_1399_);
lean_ctor_set(v_reuseFailAlloc_1419_, 1, v_nextMacroScope_1388_);
lean_ctor_set(v_reuseFailAlloc_1419_, 2, v_ngen_1389_);
lean_ctor_set(v_reuseFailAlloc_1419_, 3, v_auxDeclNGen_1390_);
lean_ctor_set(v_reuseFailAlloc_1419_, 4, v_traceState_1391_);
lean_ctor_set(v_reuseFailAlloc_1419_, 5, v___x_1381_);
lean_ctor_set(v_reuseFailAlloc_1419_, 6, v_recordedDeps_1392_);
lean_ctor_set(v_reuseFailAlloc_1419_, 7, v_messages_1393_);
lean_ctor_set(v_reuseFailAlloc_1419_, 8, v_infoState_1394_);
lean_ctor_set(v_reuseFailAlloc_1419_, 9, v_snapshotTasks_1395_);
v___x_1401_ = v_reuseFailAlloc_1419_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v_mctx_1404_; lean_object* v_zetaDeltaFVarIds_1405_; lean_object* v_postponed_1406_; lean_object* v_diag_1407_; lean_object* v___x_1409_; uint8_t v_isShared_1410_; uint8_t v_isSharedCheck_1417_; 
v___x_1402_ = lean_st_ref_put(v___y_1379_, v___x_1401_);
v___x_1403_ = lean_st_ref_take(v___y_1382_);
v_mctx_1404_ = lean_ctor_get(v___x_1403_, 0);
v_zetaDeltaFVarIds_1405_ = lean_ctor_get(v___x_1403_, 2);
v_postponed_1406_ = lean_ctor_get(v___x_1403_, 3);
v_diag_1407_ = lean_ctor_get(v___x_1403_, 4);
v_isSharedCheck_1417_ = !lean_is_exclusive(v___x_1403_);
if (v_isSharedCheck_1417_ == 0)
{
lean_object* v_unused_1418_; 
v_unused_1418_ = lean_ctor_get(v___x_1403_, 1);
lean_dec(v_unused_1418_);
v___x_1409_ = v___x_1403_;
v_isShared_1410_ = v_isSharedCheck_1417_;
goto v_resetjp_1408_;
}
else
{
lean_inc(v_diag_1407_);
lean_inc(v_postponed_1406_);
lean_inc(v_zetaDeltaFVarIds_1405_);
lean_inc(v_mctx_1404_);
lean_dec(v___x_1403_);
v___x_1409_ = lean_box(0);
v_isShared_1410_ = v_isSharedCheck_1417_;
goto v_resetjp_1408_;
}
v_resetjp_1408_:
{
lean_object* v___x_1411_; lean_object* v___x_1413_; 
v___x_1411_ = lean_box(0);
if (v_isShared_1410_ == 0)
{
lean_ctor_set(v___x_1409_, 1, v___x_1383_);
v___x_1413_ = v___x_1409_;
goto v_reusejp_1412_;
}
else
{
lean_object* v_reuseFailAlloc_1416_; 
v_reuseFailAlloc_1416_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1416_, 0, v_mctx_1404_);
lean_ctor_set(v_reuseFailAlloc_1416_, 1, v___x_1383_);
lean_ctor_set(v_reuseFailAlloc_1416_, 2, v_zetaDeltaFVarIds_1405_);
lean_ctor_set(v_reuseFailAlloc_1416_, 3, v_postponed_1406_);
lean_ctor_set(v_reuseFailAlloc_1416_, 4, v_diag_1407_);
v___x_1413_ = v_reuseFailAlloc_1416_;
goto v_reusejp_1412_;
}
v_reusejp_1412_:
{
lean_object* v___x_1414_; uint8_t v_tag_1415_; 
v___x_1414_ = lean_st_ref_put(v___y_1382_, v___x_1413_);
v_tag_1415_ = 0;
struct lean_results_1 _res = {v___x_1411_, v_tag_1415_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0___boxed(lean_object* v___y_1422_, lean_object* v_isExporting_1423_, lean_object* v___x_1424_, lean_object* v___y_1425_, lean_object* v___x_1426_, lean_object* v_a_x3f_1427_, lean_object* v___y_1428_){
_start:
{
uint8_t v_isExporting_boxed_1429_; lean_object* v_res_1430_; 
v_isExporting_boxed_1429_ = lean_unbox(v_isExporting_1423_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0(v___y_1422_, v_isExporting_boxed_1429_, v___x_1424_, v___y_1425_, v___x_1426_, v_a_x3f_1427_);
v_res_1430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1430_, 0, _res.v0);
}
lean_dec(v_a_x3f_1427_);
lean_dec(v___y_1425_);
lean_dec(v___y_1422_);
return v_res_1430_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg(lean_object* v_x_1431_, uint8_t v_isExporting_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
lean_object* v___x_1440_; lean_object* v_env_1441_; lean_object* v___x_1442_; uint8_t v_isModule_1443_; 
v___x_1440_ = lean_st_ref_get(v___y_1438_);
v_env_1441_ = lean_ctor_get(v___x_1440_, 0);
lean_inc_ref(v_env_1441_);
lean_dec(v___x_1440_);
v___x_1442_ = l_Lean_Environment_header(v_env_1441_);
v_isModule_1443_ = lean_ctor_get_uint8(v___x_1442_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1442_);
if (v_isModule_1443_ == 0)
{
lean_object* v___x_1444_; 
lean_dec_ref(v_env_1441_);
lean_inc(v___y_1438_);
lean_inc_ref(v___y_1437_);
lean_inc(v___y_1436_);
lean_inc_ref(v___y_1435_);
lean_inc(v___y_1434_);
lean_inc_ref(v___y_1433_);
v___x_1444_ = lean_apply_7(v_x_1431_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1444_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1444_);
lean_dec_ref(v___x_1444_);
return _res;
}
else
{
uint8_t v_isExporting_1445_; 
v_isExporting_1445_ = lean_ctor_get_uint8(v_env_1441_, sizeof(void*)*13);
lean_dec_ref(v_env_1441_);
if (v_isExporting_1432_ == 0)
{
if (v_isExporting_1445_ == 0)
{
lean_object* v___x_1500_; 
lean_inc(v___y_1438_);
lean_inc_ref(v___y_1437_);
lean_inc(v___y_1436_);
lean_inc_ref(v___y_1435_);
lean_inc(v___y_1434_);
lean_inc_ref(v___y_1433_);
v___x_1500_ = lean_apply_7(v_x_1431_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1500_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1500_);
lean_dec_ref(v___x_1500_);
return _res;
}
else
{
goto v___jp_1446_;
}
}
else
{
if (v_isExporting_1445_ == 0)
{
goto v___jp_1446_;
}
else
{
lean_object* v___x_1501_; 
lean_inc(v___y_1438_);
lean_inc_ref(v___y_1437_);
lean_inc(v___y_1436_);
lean_inc_ref(v___y_1435_);
lean_inc(v___y_1434_);
lean_inc_ref(v___y_1433_);
v___x_1501_ = lean_apply_7(v_x_1431_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1501_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1501_);
lean_dec_ref(v___x_1501_);
return _res;
}
}
v___jp_1446_:
{
lean_object* v___x_1447_; lean_object* v_env_1448_; lean_object* v_nextMacroScope_1449_; lean_object* v_ngen_1450_; lean_object* v_auxDeclNGen_1451_; lean_object* v_traceState_1452_; lean_object* v_recordedDeps_1453_; lean_object* v_messages_1454_; lean_object* v_infoState_1455_; lean_object* v_snapshotTasks_1456_; lean_object* v___x_1458_; uint8_t v_isShared_1459_; uint8_t v_isSharedCheck_1498_; 
v___x_1447_ = lean_st_ref_take(v___y_1438_);
v_env_1448_ = lean_ctor_get(v___x_1447_, 0);
v_nextMacroScope_1449_ = lean_ctor_get(v___x_1447_, 1);
v_ngen_1450_ = lean_ctor_get(v___x_1447_, 2);
v_auxDeclNGen_1451_ = lean_ctor_get(v___x_1447_, 3);
v_traceState_1452_ = lean_ctor_get(v___x_1447_, 4);
v_recordedDeps_1453_ = lean_ctor_get(v___x_1447_, 6);
v_messages_1454_ = lean_ctor_get(v___x_1447_, 7);
v_infoState_1455_ = lean_ctor_get(v___x_1447_, 8);
v_snapshotTasks_1456_ = lean_ctor_get(v___x_1447_, 9);
v_isSharedCheck_1498_ = !lean_is_exclusive(v___x_1447_);
if (v_isSharedCheck_1498_ == 0)
{
lean_object* v_unused_1499_; 
v_unused_1499_ = lean_ctor_get(v___x_1447_, 5);
lean_dec(v_unused_1499_);
v___x_1458_ = v___x_1447_;
v_isShared_1459_ = v_isSharedCheck_1498_;
goto v_resetjp_1457_;
}
else
{
lean_inc(v_snapshotTasks_1456_);
lean_inc(v_infoState_1455_);
lean_inc(v_messages_1454_);
lean_inc(v_recordedDeps_1453_);
lean_inc(v_traceState_1452_);
lean_inc(v_auxDeclNGen_1451_);
lean_inc(v_ngen_1450_);
lean_inc(v_nextMacroScope_1449_);
lean_inc(v_env_1448_);
lean_dec(v___x_1447_);
v___x_1458_ = lean_box(0);
v_isShared_1459_ = v_isSharedCheck_1498_;
goto v_resetjp_1457_;
}
v_resetjp_1457_:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1463_; 
v___x_1460_ = l_Lean_Environment_setExporting(v_env_1448_, v_isExporting_1432_);
v___x_1461_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1);
if (v_isShared_1459_ == 0)
{
lean_ctor_set(v___x_1458_, 5, v___x_1461_);
lean_ctor_set(v___x_1458_, 0, v___x_1460_);
v___x_1463_ = v___x_1458_;
goto v_reusejp_1462_;
}
else
{
lean_object* v_reuseFailAlloc_1497_; 
v_reuseFailAlloc_1497_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1497_, 0, v___x_1460_);
lean_ctor_set(v_reuseFailAlloc_1497_, 1, v_nextMacroScope_1449_);
lean_ctor_set(v_reuseFailAlloc_1497_, 2, v_ngen_1450_);
lean_ctor_set(v_reuseFailAlloc_1497_, 3, v_auxDeclNGen_1451_);
lean_ctor_set(v_reuseFailAlloc_1497_, 4, v_traceState_1452_);
lean_ctor_set(v_reuseFailAlloc_1497_, 5, v___x_1461_);
lean_ctor_set(v_reuseFailAlloc_1497_, 6, v_recordedDeps_1453_);
lean_ctor_set(v_reuseFailAlloc_1497_, 7, v_messages_1454_);
lean_ctor_set(v_reuseFailAlloc_1497_, 8, v_infoState_1455_);
lean_ctor_set(v_reuseFailAlloc_1497_, 9, v_snapshotTasks_1456_);
v___x_1463_ = v_reuseFailAlloc_1497_;
goto v_reusejp_1462_;
}
v_reusejp_1462_:
{
lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v_mctx_1466_; lean_object* v_zetaDeltaFVarIds_1467_; lean_object* v_postponed_1468_; lean_object* v_diag_1469_; lean_object* v___x_1471_; uint8_t v_isShared_1472_; uint8_t v_isSharedCheck_1495_; 
v___x_1464_ = lean_st_ref_put(v___y_1438_, v___x_1463_);
v___x_1465_ = lean_st_ref_take(v___y_1436_);
v_mctx_1466_ = lean_ctor_get(v___x_1465_, 0);
v_zetaDeltaFVarIds_1467_ = lean_ctor_get(v___x_1465_, 2);
v_postponed_1468_ = lean_ctor_get(v___x_1465_, 3);
v_diag_1469_ = lean_ctor_get(v___x_1465_, 4);
v_isSharedCheck_1495_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1495_ == 0)
{
lean_object* v_unused_1496_; 
v_unused_1496_ = lean_ctor_get(v___x_1465_, 1);
lean_dec(v_unused_1496_);
v___x_1471_ = v___x_1465_;
v_isShared_1472_ = v_isSharedCheck_1495_;
goto v_resetjp_1470_;
}
else
{
lean_inc(v_diag_1469_);
lean_inc(v_postponed_1468_);
lean_inc(v_zetaDeltaFVarIds_1467_);
lean_inc(v_mctx_1466_);
lean_dec(v___x_1465_);
v___x_1471_ = lean_box(0);
v_isShared_1472_ = v_isSharedCheck_1495_;
goto v_resetjp_1470_;
}
v_resetjp_1470_:
{
lean_object* v___x_1473_; lean_object* v___x_1475_; 
v___x_1473_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__6);
if (v_isShared_1472_ == 0)
{
lean_ctor_set(v___x_1471_, 1, v___x_1473_);
v___x_1475_ = v___x_1471_;
goto v_reusejp_1474_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v_mctx_1466_);
lean_ctor_set(v_reuseFailAlloc_1494_, 1, v___x_1473_);
lean_ctor_set(v_reuseFailAlloc_1494_, 2, v_zetaDeltaFVarIds_1467_);
lean_ctor_set(v_reuseFailAlloc_1494_, 3, v_postponed_1468_);
lean_ctor_set(v_reuseFailAlloc_1494_, 4, v_diag_1469_);
v___x_1475_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1474_;
}
v_reusejp_1474_:
{
lean_object* v___x_1476_; lean_object* v_r_1477_; 
v___x_1476_ = lean_st_ref_put(v___y_1436_, v___x_1475_);
lean_inc(v___y_1438_);
lean_inc_ref(v___y_1437_);
lean_inc(v___y_1436_);
lean_inc_ref(v___y_1435_);
lean_inc(v___y_1434_);
lean_inc_ref(v___y_1433_);
v_r_1477_ = lean_apply_7(v_x_1431_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_, lean_box(0));
if (lean_ptr_tag(v_r_1477_) == 0)
{
lean_object* v_a_1478_; lean_object* v___x_1480_; uint8_t v_isShared_1481_; uint8_t v_isSharedCheck_1488_; 
v_a_1478_ = lean_ctor_get(v_r_1477_, 0);
v_isSharedCheck_1488_ = !lean_is_exclusive(v_r_1477_);
if (v_isSharedCheck_1488_ == 0)
{
v___x_1480_ = v_r_1477_;
v_isShared_1481_ = v_isSharedCheck_1488_;
goto v_resetjp_1479_;
}
else
{
lean_inc(v_a_1478_);
lean_dec(v_r_1477_);
v___x_1480_ = lean_box(0);
v_isShared_1481_ = v_isSharedCheck_1488_;
goto v_resetjp_1479_;
}
v_resetjp_1479_:
{
lean_object* v___x_1483_; 
lean_inc(v_a_1478_);
if (v_isShared_1481_ == 0)
{
lean_ctor_set_tag(v___x_1480_, 1);
v___x_1483_ = v___x_1480_;
goto v_reusejp_1482_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v_a_1478_);
v___x_1483_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1482_;
}
v_reusejp_1482_:
{
lean_object* v___y_1484_; uint8_t v___y_1485_; uint8_t v_tag_1486_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0(v___y_1438_, v_isExporting_1445_, v___x_1461_, v___y_1436_, v___x_1473_, v___x_1483_);
v___y_1484_ = _res.v0;
v___y_1485_ = _res.v1;
}
lean_dec_ref(v___x_1483_);
lean_dec(v___y_1484_);
v_tag_1486_ = 0;
struct lean_results_1 _res = {v_a_1478_, v_tag_1486_};
return _res;
}
}
}
else
{
lean_object* v_a_1489_; lean_object* v___x_1490_; lean_object* v___y_1491_; uint8_t v___y_1492_; uint8_t v_tag_1493_; 
v_a_1489_ = lean_ctor_get(v_r_1477_, 0);
lean_inc(v_a_1489_);
lean_dec_ref_known(v_r_1477_, 1);
v___x_1490_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___lam__0(v___y_1438_, v_isExporting_1445_, v___x_1461_, v___y_1436_, v___x_1473_, v___x_1490_);
v___y_1491_ = _res.v0;
v___y_1492_ = _res.v1;
}
lean_dec(v___y_1491_);
v_tag_1493_ = 1;
struct lean_results_1 _res = {v_a_1489_, v_tag_1493_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg___boxed(lean_object* v_x_1502_, lean_object* v_isExporting_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
uint8_t v_isExporting_boxed_1511_; lean_object* v_res_1512_; 
v_isExporting_boxed_1511_ = lean_unbox(v_isExporting_1503_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg(v_x_1502_, v_isExporting_boxed_1511_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_);
v_res_1512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1512_, 0, _res.v0);
}
lean_dec(v___y_1509_);
lean_dec_ref(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec_ref(v___y_1506_);
lean_dec(v___y_1505_);
lean_dec_ref(v___y_1504_);
return v_res_1512_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg(lean_object* v_x_1513_, uint8_t v_when_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_){
_start:
{
if (v_when_1514_ == 0)
{
lean_object* v___x_1522_; 
lean_inc(v___y_1520_);
lean_inc_ref(v___y_1519_);
lean_inc(v___y_1518_);
lean_inc_ref(v___y_1517_);
lean_inc(v___y_1516_);
lean_inc_ref(v___y_1515_);
v___x_1522_ = lean_apply_7(v_x_1513_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1522_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1522_);
lean_dec_ref(v___x_1522_);
return _res;
}
else
{
uint8_t v___x_1523_; 
v___x_1523_ = 0;
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg(v_x_1513_, v___x_1523_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg___boxed(lean_object* v_x_1526_, lean_object* v_when_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_){
_start:
{
uint8_t v_when_boxed_1535_; lean_object* v_res_1536_; 
v_when_boxed_1535_ = lean_unbox(v_when_1527_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg(v_x_1526_, v_when_boxed_1535_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_);
v_res_1536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1536_, 0, _res.v0);
}
lean_dec(v___y_1533_);
lean_dec_ref(v___y_1532_);
lean_dec(v___y_1531_);
lean_dec_ref(v___y_1530_);
lean_dec(v___y_1529_);
lean_dec_ref(v___y_1528_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(size_t v_sz_1537_, size_t v_i_1538_, lean_object* v_bs_1539_){
_start:
{
uint8_t v___x_1540_; 
v___x_1540_ = lean_usize_dec_lt(v_i_1538_, v_sz_1537_);
if (v___x_1540_ == 0)
{
lean_object* v___x_1541_; 
v___x_1541_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1541_, 0, v_bs_1539_);
return v___x_1541_;
}
else
{
lean_object* v_v_1542_; 
v_v_1542_ = lean_array_uget_borrowed(v_bs_1539_, v_i_1538_);
if (!lean_is_scalar(v_v_1542_))
{
lean_object* v_val_1544_; lean_object* v___x_1545_; lean_object* v_bs_x27_1546_; size_t v___x_1547_; size_t v___x_1548_; lean_object* v___x_1549_; 
v_val_1544_ = lean_ctor_get(v_v_1542_, 0);
lean_inc(v_val_1544_);
v___x_1545_ = lean_unsigned_to_nat(0u);
v_bs_x27_1546_ = lean_array_uset(v_bs_1539_, v_i_1538_, v___x_1545_);
v___x_1547_ = ((size_t)1ULL);
v___x_1548_ = lean_usize_add(v_i_1538_, v___x_1547_);
v___x_1549_ = lean_array_uset(v_bs_x27_1546_, v_i_1538_, v_val_1544_);
v_i_1538_ = v___x_1548_;
v_bs_1539_ = v___x_1549_;
goto _start;
}
else
{
lean_object* v___x_1543_; 
lean_dec_ref(v_bs_1539_);
v___x_1543_ = lean_box(0);
return v___x_1543_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1___boxed(lean_object* v_sz_1551_, lean_object* v_i_1552_, lean_object* v_bs_1553_){
_start:
{
size_t v_sz_boxed_1554_; size_t v_i_boxed_1555_; lean_object* v_res_1556_; 
v_sz_boxed_1554_ = lean_unbox_usize(v_sz_1551_);
lean_dec(v_sz_1551_);
v_i_boxed_1555_ = lean_unbox_usize(v_i_1552_);
lean_dec(v_i_1552_);
v_res_1556_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(v_sz_boxed_1554_, v_i_boxed_1555_, v_bs_1553_);
return v_res_1556_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg(lean_object* v___x_1557_, lean_object* v_as_1558_, size_t v_sz_1559_, size_t v_i_1560_, lean_object* v_b_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_){
_start:
{
lean_object* v_a_1568_; uint8_t v___x_1573_; 
v___x_1573_ = lean_usize_dec_lt(v_i_1560_, v_sz_1559_);
if (v___x_1573_ == 0)
{
uint8_t v_tag_1574_; 
lean_dec(v___x_1557_);
v_tag_1574_ = 0;
struct lean_results_1 _res = {v_b_1561_, v_tag_1574_};
return _res;
}
else
{
lean_object* v_a_1575_; uint8_t v_kind_1576_; lean_object* v_declName_1577_; lean_object* v_type_1578_; lean_object* v___x_1579_; uint8_t v___x_1580_; 
v_a_1575_ = lean_array_uget_borrowed(v_as_1558_, v_i_1560_);
v_kind_1576_ = lean_ctor_get_uint8(v_a_1575_, sizeof(void*)*9);
v_declName_1577_ = lean_ctor_get(v_a_1575_, 3);
v_type_1578_ = lean_ctor_get(v_a_1575_, 6);
v___x_1579_ = lean_box(0);
v___x_1580_ = lean_name_eq(v_declName_1577_, v___x_1557_);
if (v___x_1580_ == 0)
{
uint8_t v___x_1581_; 
v___x_1581_ = l_Lean_Elab_DefKind_isTheorem(v_kind_1576_);
if (v___x_1581_ == 0)
{
lean_object* v___y_1582_; uint8_t v___y_1583_; 
lean_inc_ref(v_type_1578_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_1578_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1582_ = _res.v0;
v___y_1583_ = _res.v1;
}
if (v___y_1583_ == 0)
{
uint8_t v___x_1584_; 
v___x_1584_ = lean_unbox(v___y_1582_);
lean_dec(v___y_1582_);
if (v___x_1584_ == 0)
{
lean_object* v___y_1585_; uint8_t v___y_1586_; 
lean_inc(v___x_1557_);
lean_inc(v_a_1575_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkBinaryUnfoldEq(v_a_1575_, v___x_1557_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_);
v___y_1585_ = _res.v0;
v___y_1586_ = _res.v1;
}
if (v___y_1586_ == 0)
{
lean_dec(v___y_1585_);
v_a_1568_ = v___x_1579_;
goto v___jp_1567_;
}
else
{
lean_dec(v___x_1557_);
struct lean_results_1 _res = {v___y_1585_, v___y_1586_};
return _res;
}
}
else
{
v_a_1568_ = v___x_1579_;
goto v___jp_1567_;
}
}
else
{
uint8_t v_tag_1587_; 
lean_dec(v___x_1557_);
v_tag_1587_ = 1;
struct lean_results_1 _res = {v___y_1582_, v_tag_1587_};
return _res;
}
}
else
{
v_a_1568_ = v___x_1579_;
goto v___jp_1567_;
}
}
else
{
v_a_1568_ = v___x_1579_;
goto v___jp_1567_;
}
}
v___jp_1567_:
{
size_t v___x_1569_; size_t v___x_1570_; 
v___x_1569_ = ((size_t)1ULL);
v___x_1570_ = lean_usize_add(v_i_1560_, v___x_1569_);
v_i_1560_ = v___x_1570_;
v_b_1561_ = v_a_1568_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg___boxed(lean_object* v___x_1588_, lean_object* v_as_1589_, lean_object* v_sz_1590_, lean_object* v_i_1591_, lean_object* v_b_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
size_t v_sz_boxed_1598_; size_t v_i_boxed_1599_; lean_object* v_res_1600_; 
v_sz_boxed_1598_ = lean_unbox_usize(v_sz_1590_);
lean_dec(v_sz_1590_);
v_i_boxed_1599_ = lean_unbox_usize(v_i_1591_);
lean_dec(v_i_1591_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg(v___x_1588_, v_as_1589_, v_sz_boxed_1598_, v_i_boxed_1599_, v_b_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_);
v_res_1600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1600_, 0, _res.v0);
}
lean_dec(v___y_1596_);
lean_dec_ref(v___y_1595_);
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec_ref(v_as_1589_);
return v_res_1600_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__4(void){
_start:
{
lean_object* v___x_1608_; lean_object* v___x_1609_; 
v___x_1608_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__3));
v___x_1609_ = l_Lean_stringToMessageData(v___x_1608_);
return v___x_1609_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__6(void){
_start:
{
lean_object* v___x_1611_; lean_object* v___x_1612_; 
v___x_1611_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__5));
v___x_1612_ = l_Lean_stringToMessageData(v___x_1611_);
return v___x_1612_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__8(void){
_start:
{
lean_object* v___x_1614_; lean_object* v___x_1615_; 
v___x_1614_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__7));
v___x_1615_ = l_Lean_stringToMessageData(v___x_1614_);
return v___x_1615_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__10(void){
_start:
{
lean_object* v___x_1617_; lean_object* v___x_1618_; 
v___x_1617_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__9));
v___x_1618_ = l_Lean_stringToMessageData(v___x_1617_);
return v___x_1618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_wfRecursion(lean_object* v_docCtx_1621_, lean_object* v_preDefs_1622_, lean_object* v_termMeasure_x3fs_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_){
_start:
{
size_t v_sz_1631_; size_t v___x_1632_; lean_object* v_termMeasures_x3f_1633_; size_t v_sz_1634_; lean_object* v___y_1635_; uint8_t v___y_1636_; 
v_sz_1631_ = lean_array_size(v_termMeasure_x3fs_1623_);
v___x_1632_ = ((size_t)0ULL);
v_termMeasures_x3f_1633_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(v_sz_1631_, v___x_1632_, v_termMeasure_x3fs_1623_);
v_sz_1634_ = lean_array_size(v_preDefs_1622_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(v_sz_1634_, v___x_1632_, v_preDefs_1622_, v_a_1628_, v_a_1629_);
v___y_1635_ = _res.v0;
v___y_1636_ = _res.v1;
}
if (v___y_1636_ == 0)
{
lean_object* v___x_1637_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; size_t v_sz_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___f_1657_; lean_object* v___x_1658_; lean_object* v_env_1659_; lean_object* v___x_1660_; lean_object* v___y_1661_; uint8_t v___y_1662_; 
v___x_1637_ = lean_box(0);
v_sz_1654_ = lean_array_size(v___y_1635_);
v___x_1655_ = lean_box_usize(v_sz_1654_);
v___x_1656_ = ((lean_object*)(l_Lean_Elab_wfRecursion___boxed__const__1));
lean_inc(v___y_1635_);
v___f_1657_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1657_, 0, v___y_1635_);
lean_closure_set(v___f_1657_, 1, v___x_1655_);
lean_closure_set(v___f_1657_, 2, v___x_1656_);
lean_closure_set(v___f_1657_, 3, v___x_1637_);
v___x_1658_ = lean_st_ref_get(v_a_1629_);
v_env_1659_ = lean_ctor_get(v___x_1658_, 0);
lean_inc_ref(v_env_1659_);
lean_dec(v___x_1658_);
v___x_1660_ = l_Lean_Environment_unlockAsync(v_env_1659_);
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v___x_1660_, v___f_1657_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_);
v___y_1661_ = _res.v0;
v___y_1662_ = _res.v1;
}
if (v___y_1662_ == 0)
{
lean_object* v_snd_1663_; lean_object* v_fst_1664_; lean_object* v___x_1666_; uint8_t v_isShared_1667_; uint8_t v_isSharedCheck_1808_; 
v_snd_1663_ = lean_ctor_get(v___y_1661_, 1);
v_fst_1664_ = lean_ctor_get(v___y_1661_, 0);
v_isSharedCheck_1808_ = !lean_is_exclusive(v___y_1661_);
if (v_isSharedCheck_1808_ == 0)
{
v___x_1666_ = v___y_1661_;
v_isShared_1667_ = v_isSharedCheck_1808_;
goto v_resetjp_1665_;
}
else
{
lean_inc(v_snd_1663_);
lean_inc(v_fst_1664_);
lean_dec(v___y_1661_);
v___x_1666_ = lean_box(0);
v_isShared_1667_ = v_isSharedCheck_1808_;
goto v_resetjp_1665_;
}
v_resetjp_1665_:
{
lean_object* v_fst_1668_; lean_object* v_snd_1669_; lean_object* v___x_1671_; uint8_t v_isShared_1672_; uint8_t v_isSharedCheck_1807_; 
v_fst_1668_ = lean_ctor_get(v_snd_1663_, 0);
v_snd_1669_ = lean_ctor_get(v_snd_1663_, 1);
v_isSharedCheck_1807_ = !lean_is_exclusive(v_snd_1663_);
if (v_isSharedCheck_1807_ == 0)
{
v___x_1671_ = v_snd_1663_;
v_isShared_1672_ = v_isSharedCheck_1807_;
goto v_resetjp_1670_;
}
else
{
lean_inc(v_snd_1669_);
lean_inc(v_fst_1668_);
lean_dec(v_snd_1663_);
v___x_1671_ = lean_box(0);
v_isShared_1672_ = v_isSharedCheck_1807_;
goto v_resetjp_1670_;
}
v_resetjp_1670_:
{
uint8_t v___y_1674_; lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v___y_1677_; lean_object* v___y_1678_; lean_object* v___y_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1682_; lean_object* v___f_1709_; lean_object* v___x_1710_; lean_object* v___y_1712_; lean_object* v___y_1713_; lean_object* v_wf_1714_; lean_object* v___y_1715_; lean_object* v___y_1716_; lean_object* v___y_1717_; lean_object* v___y_1718_; lean_object* v___y_1719_; lean_object* v___y_1720_; lean_object* v___y_1751_; lean_object* v___y_1752_; lean_object* v___y_1753_; lean_object* v___y_1754_; lean_object* v___y_1755_; lean_object* v___y_1756_; lean_object* v___y_1757_; lean_object* v___y_1758_; lean_object* v___y_1759_; lean_object* v___y_1766_; lean_object* v___y_1767_; lean_object* v___y_1768_; lean_object* v___y_1769_; lean_object* v___y_1770_; lean_object* v___y_1771_; lean_object* v___y_1797_; uint8_t v___y_1798_; uint8_t v___x_1799_; 
lean_inc(v_snd_1669_);
v___f_1709_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__1___boxed), 8, 1);
lean_closure_set(v___f_1709_, 0, v_snd_1669_);
v___x_1710_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__2));
{
struct lean_results_1 _res = l_Lean_Elab_wfRecursion___lam__2(v___x_1710_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_);
v___y_1797_ = _res.v0;
v___y_1798_ = _res.v1;
}
v___x_1799_ = lean_unbox(v___y_1797_);
lean_dec(v___y_1797_);
if (v___x_1799_ == 0)
{
v___y_1766_ = v_a_1624_;
v___y_1767_ = v_a_1625_;
v___y_1768_ = v_a_1626_;
v___y_1769_ = v_a_1627_;
v___y_1770_ = v_a_1628_;
v___y_1771_ = v_a_1629_;
goto v___jp_1765_;
}
else
{
lean_object* v_value_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___y_1805_; uint8_t v___y_1806_; 
v_value_1800_ = lean_ctor_get(v_snd_1669_, 7);
v___x_1801_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__10, &l_Lean_Elab_wfRecursion___closed__10_once, _init_l_Lean_Elab_wfRecursion___closed__10);
lean_inc_ref(v_value_1800_);
v___x_1802_ = l_Lean_MessageData_ofExpr(v_value_1800_);
v___x_1803_ = l_Lean_indentD(v___x_1802_);
v___x_1804_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1804_, 0, v___x_1801_);
lean_ctor_set(v___x_1804_, 1, v___x_1803_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v___x_1710_, v___x_1804_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_);
v___y_1805_ = _res.v0;
v___y_1806_ = _res.v1;
}
if (v___y_1806_ == 0)
{
lean_dec(v___y_1805_);
v___y_1766_ = v_a_1624_;
v___y_1767_ = v_a_1625_;
v___y_1768_ = v_a_1626_;
v___y_1769_ = v_a_1627_;
v___y_1770_ = v_a_1628_;
v___y_1771_ = v_a_1629_;
goto v___jp_1765_;
}
else
{
lean_dec_ref(v___f_1709_);
lean_del_object(v___x_1671_);
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_del_object(v___x_1666_);
lean_dec(v_fst_1664_);
lean_dec(v___y_1635_);
lean_dec(v_termMeasures_x3f_1633_);
lean_dec_ref(v_docCtx_1621_);
struct lean_results_1 _res = {v___y_1805_, v___y_1806_};
return _res;
}
}
v___jp_1673_:
{
lean_object* v___y_1683_; uint8_t v___y_1684_; 
lean_inc_ref(v___y_1676_);
lean_inc(v___y_1635_);
lean_inc(v_fst_1668_);
lean_inc(v_fst_1664_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_preDefsFromUnaryNonRec(v_fst_1664_, v_fst_1668_, v___y_1635_, v___y_1676_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1683_ = _res.v0;
v___y_1684_ = _res.v1;
}
if (v___y_1684_ == 0)
{
lean_object* v___y_1685_; uint8_t v___y_1686_; 
lean_inc_ref(v___y_1676_);
lean_inc(v___y_1635_);
lean_inc_ref(v_docCtx_1621_);
{
struct lean_results_1 _res = l_Lean_Elab_Mutual_addPreDefsFromUnary(v_docCtx_1621_, v___y_1635_, v___y_1683_, v___y_1676_, v___y_1674_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1685_ = _res.v0;
v___y_1686_ = _res.v1;
}
lean_dec(v___y_1683_);
if (v___y_1686_ == 0)
{
lean_object* v___y_1687_; uint8_t v___y_1688_; 
lean_dec(v___y_1685_);
lean_inc(v___y_1635_);
{
struct lean_results_1 _res = l_Lean_Elab_addAndCompilePartialRec(v_docCtx_1621_, v___y_1635_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1687_ = _res.v0;
v___y_1688_ = _res.v1;
}
if (v___y_1688_ == 0)
{
lean_object* v___y_1689_; uint8_t v___y_1690_; 
lean_dec(v___y_1687_);
{
struct lean_results_1 _res = l_Lean_Elab_Mutual_cleanPreDef(v_snd_1669_, v___y_1674_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1689_ = _res.v0;
v___y_1690_ = _res.v1;
}
if (v___y_1690_ == 0)
{
lean_object* v___y_1691_; uint8_t v___y_1692_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg(v_sz_1654_, v___x_1632_, v___y_1635_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1691_ = _res.v0;
v___y_1692_ = _res.v1;
}
if (v___y_1692_ == 0)
{
lean_object* v_declName_1693_; lean_object* v___y_1694_; uint8_t v___y_1695_; 
v_declName_1693_ = lean_ctor_get(v___y_1676_, 3);
lean_inc_n(v_declName_1693_, 2);
lean_dec_ref(v___y_1676_);
lean_inc(v___y_1691_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_registerEqnsInfo(v___y_1691_, v_declName_1693_, v_fst_1664_, v_fst_1668_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1694_ = _res.v0;
v___y_1695_ = _res.v1;
}
if (v___y_1695_ == 0)
{
lean_object* v_declName_1696_; lean_object* v_type_1697_; lean_object* v___y_1698_; uint8_t v___y_1699_; 
lean_dec(v___y_1694_);
v_declName_1696_ = lean_ctor_get(v___y_1689_, 3);
v_type_1697_ = lean_ctor_get(v___y_1689_, 6);
lean_inc(v_declName_1696_);
{
struct lean_results_1 _res = l_Lean_Meta_markAsRecursive___redArg(v_declName_1696_, v___y_1682_);
v___y_1698_ = _res.v0;
v___y_1699_ = _res.v1;
}
if (v___y_1699_ == 0)
{
lean_object* v___y_1700_; uint8_t v___y_1701_; 
lean_dec(v___y_1698_);
lean_inc_ref(v_type_1697_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_1697_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1700_ = _res.v0;
v___y_1701_ = _res.v1;
}
if (v___y_1701_ == 0)
{
uint8_t v___x_1702_; 
v___x_1702_ = lean_unbox(v___y_1700_);
lean_dec(v___y_1700_);
if (v___x_1702_ == 0)
{
lean_object* v___y_1703_; uint8_t v___y_1704_; 
lean_inc(v_declName_1693_);
{
struct lean_results_1 _res = l_Lean_Elab_WF_mkUnfoldEq(v___y_1689_, v_declName_1693_, v___y_1675_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1703_ = _res.v0;
v___y_1704_ = _res.v1;
}
if (v___y_1704_ == 0)
{
lean_dec(v___y_1703_);
v___y_1639_ = v___y_1691_;
v___y_1640_ = v_declName_1693_;
v___y_1641_ = v___y_1677_;
v___y_1642_ = v___y_1678_;
v___y_1643_ = v___y_1679_;
v___y_1644_ = v___y_1680_;
v___y_1645_ = v___y_1681_;
v___y_1646_ = v___y_1682_;
goto v___jp_1638_;
}
else
{
lean_dec(v_declName_1693_);
lean_dec(v___y_1691_);
struct lean_results_1 _res = {v___y_1703_, v___y_1704_};
return _res;
}
}
else
{
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1675_);
v___y_1639_ = v___y_1691_;
v___y_1640_ = v_declName_1693_;
v___y_1641_ = v___y_1677_;
v___y_1642_ = v___y_1678_;
v___y_1643_ = v___y_1679_;
v___y_1644_ = v___y_1680_;
v___y_1645_ = v___y_1681_;
v___y_1646_ = v___y_1682_;
goto v___jp_1638_;
}
}
else
{
uint8_t v_tag_1705_; 
lean_dec(v_declName_1693_);
lean_dec(v___y_1691_);
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1675_);
v_tag_1705_ = 1;
struct lean_results_1 _res = {v___y_1700_, v_tag_1705_};
return _res;
}
}
else
{
lean_dec(v_declName_1693_);
lean_dec(v___y_1691_);
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1675_);
struct lean_results_1 _res = {v___y_1698_, v___y_1699_};
return _res;
}
}
else
{
lean_dec(v_declName_1693_);
lean_dec(v___y_1691_);
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1675_);
struct lean_results_1 _res = {v___y_1694_, v___y_1695_};
return _res;
}
}
else
{
uint8_t v_tag_1706_; 
lean_dec(v___y_1689_);
lean_dec_ref(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec(v_fst_1668_);
lean_dec(v_fst_1664_);
v_tag_1706_ = 1;
struct lean_results_1 _res = {v___y_1691_, v_tag_1706_};
return _res;
}
}
else
{
uint8_t v_tag_1707_; 
lean_dec_ref(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec(v_fst_1668_);
lean_dec(v_fst_1664_);
lean_dec(v___y_1635_);
v_tag_1707_ = 1;
struct lean_results_1 _res = {v___y_1689_, v_tag_1707_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_dec(v_fst_1664_);
lean_dec(v___y_1635_);
struct lean_results_1 _res = {v___y_1687_, v___y_1688_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_dec(v_fst_1664_);
lean_dec(v___y_1635_);
lean_dec_ref(v_docCtx_1621_);
struct lean_results_1 _res = {v___y_1685_, v___y_1686_};
return _res;
}
}
else
{
uint8_t v_tag_1708_; 
lean_dec_ref(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_dec(v_fst_1664_);
lean_dec(v___y_1635_);
lean_dec_ref(v_docCtx_1621_);
v_tag_1708_ = 1;
struct lean_results_1 _res = {v___y_1683_, v_tag_1708_};
return _res;
}
}
v___jp_1711_:
{
lean_object* v_declName_1721_; lean_object* v_type_1722_; lean_object* v_numFixed_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___f_1726_; lean_object* v___x_1727_; uint8_t v___x_1728_; lean_object* v___y_1729_; uint8_t v___y_1730_; 
v_declName_1721_ = lean_ctor_get(v_snd_1669_, 3);
v_type_1722_ = lean_ctor_get(v_snd_1669_, 6);
v_numFixed_1723_ = lean_ctor_get(v_fst_1664_, 0);
v___x_1724_ = lean_box_usize(v_sz_1654_);
v___x_1725_ = ((lean_object*)(l_Lean_Elab_wfRecursion___boxed__const__1));
lean_inc(v_fst_1664_);
lean_inc(v_declName_1721_);
lean_inc(v_fst_1668_);
lean_inc(v_snd_1669_);
lean_inc(v___y_1635_);
v___f_1726_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__4___boxed), 20, 11);
lean_closure_set(v___f_1726_, 0, v___x_1724_);
lean_closure_set(v___f_1726_, 1, v___x_1725_);
lean_closure_set(v___f_1726_, 2, v___y_1635_);
lean_closure_set(v___f_1726_, 3, v_snd_1669_);
lean_closure_set(v___f_1726_, 4, v___y_1712_);
lean_closure_set(v___f_1726_, 5, v_fst_1668_);
lean_closure_set(v___f_1726_, 6, v___x_1637_);
lean_closure_set(v___f_1726_, 7, v___x_1710_);
lean_closure_set(v___f_1726_, 8, v_declName_1721_);
lean_closure_set(v___f_1726_, 9, v_fst_1664_);
lean_closure_set(v___f_1726_, 10, v_wf_1714_);
lean_inc(v_numFixed_1723_);
v___x_1727_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1727_, 0, v_numFixed_1723_);
v___x_1728_ = 0;
lean_inc_ref(v_type_1722_);
{
struct lean_results_1 _res = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__18___redArg(v_type_1722_, v___x_1727_, v___f_1726_, v___x_1728_, v___x_1728_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
v___y_1729_ = _res.v0;
v___y_1730_ = _res.v1;
}
if (v___y_1730_ == 0)
{
lean_object* v___y_1731_; uint8_t v___y_1732_; uint8_t v___x_1733_; 
{
struct lean_results_1 _res = l_Lean_Elab_wfRecursion___lam__2(v___x_1710_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
v___y_1731_ = _res.v0;
v___y_1732_ = _res.v1;
}
v___x_1733_ = lean_unbox(v___y_1731_);
lean_dec(v___y_1731_);
if (v___x_1733_ == 0)
{
lean_del_object(v___x_1671_);
lean_del_object(v___x_1666_);
v___y_1674_ = v___x_1728_;
v___y_1675_ = v___y_1713_;
v___y_1676_ = v___y_1729_;
v___y_1677_ = v___y_1715_;
v___y_1678_ = v___y_1716_;
v___y_1679_ = v___y_1717_;
v___y_1680_ = v___y_1718_;
v___y_1681_ = v___y_1719_;
v___y_1682_ = v___y_1720_;
goto v___jp_1673_;
}
else
{
lean_object* v_declName_1734_; lean_object* v_value_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1739_; 
v_declName_1734_ = lean_ctor_get(v___y_1729_, 3);
v_value_1735_ = lean_ctor_get(v___y_1729_, 7);
v___x_1736_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__4, &l_Lean_Elab_wfRecursion___closed__4_once, _init_l_Lean_Elab_wfRecursion___closed__4);
lean_inc(v_declName_1734_);
v___x_1737_ = l_Lean_MessageData_ofName(v_declName_1734_);
if (v_isShared_1672_ == 0)
{
lean_ctor_set_tag(v___x_1671_, 8);
lean_ctor_set(v___x_1671_, 1, v___x_1737_);
lean_ctor_set(v___x_1671_, 0, v___x_1736_);
v___x_1739_ = v___x_1671_;
goto v_reusejp_1738_;
}
else
{
lean_object* v_reuseFailAlloc_1748_; 
v_reuseFailAlloc_1748_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1748_, 0, v___x_1736_);
lean_ctor_set(v_reuseFailAlloc_1748_, 1, v___x_1737_);
v___x_1739_ = v_reuseFailAlloc_1748_;
goto v_reusejp_1738_;
}
v_reusejp_1738_:
{
lean_object* v___x_1740_; lean_object* v___x_1742_; 
v___x_1740_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__6, &l_Lean_Elab_wfRecursion___closed__6_once, _init_l_Lean_Elab_wfRecursion___closed__6);
if (v_isShared_1667_ == 0)
{
lean_ctor_set_tag(v___x_1666_, 8);
lean_ctor_set(v___x_1666_, 1, v___x_1740_);
lean_ctor_set(v___x_1666_, 0, v___x_1739_);
v___x_1742_ = v___x_1666_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1747_; 
v_reuseFailAlloc_1747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1747_, 0, v___x_1739_);
lean_ctor_set(v_reuseFailAlloc_1747_, 1, v___x_1740_);
v___x_1742_ = v_reuseFailAlloc_1747_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___y_1745_; uint8_t v___y_1746_; 
lean_inc_ref(v_value_1735_);
v___x_1743_ = l_Lean_MessageData_ofExpr(v_value_1735_);
v___x_1744_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1744_, 0, v___x_1742_);
lean_ctor_set(v___x_1744_, 1, v___x_1743_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v___x_1710_, v___x_1744_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_);
v___y_1745_ = _res.v0;
v___y_1746_ = _res.v1;
}
if (v___y_1746_ == 0)
{
lean_dec(v___y_1745_);
v___y_1674_ = v___x_1728_;
v___y_1675_ = v___y_1713_;
v___y_1676_ = v___y_1729_;
v___y_1677_ = v___y_1715_;
v___y_1678_ = v___y_1716_;
v___y_1679_ = v___y_1717_;
v___y_1680_ = v___y_1718_;
v___y_1681_ = v___y_1719_;
v___y_1682_ = v___y_1720_;
goto v___jp_1673_;
}
else
{
lean_dec(v___y_1729_);
lean_dec_ref(v___y_1713_);
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_dec(v_fst_1664_);
lean_dec(v___y_1635_);
lean_dec_ref(v_docCtx_1621_);
struct lean_results_1 _res = {v___y_1745_, v___y_1746_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1749_; 
lean_dec_ref(v___y_1713_);
lean_del_object(v___x_1671_);
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_del_object(v___x_1666_);
lean_dec(v_fst_1664_);
lean_dec(v___y_1635_);
lean_dec_ref(v_docCtx_1621_);
v_tag_1749_ = 1;
struct lean_results_1 _res = {v___y_1729_, v_tag_1749_};
return _res;
}
}
v___jp_1750_:
{
if (lean_obj_tag(v_termMeasures_x3f_1633_) == 1)
{
lean_object* v_val_1760_; 
lean_dec_ref(v___y_1753_);
v_val_1760_ = lean_ctor_get(v_termMeasures_x3f_1633_, 0);
lean_inc(v_val_1760_);
lean_dec_ref_known(v_termMeasures_x3f_1633_, 1);
v___y_1712_ = v___y_1751_;
v___y_1713_ = v___y_1752_;
v_wf_1714_ = v_val_1760_;
v___y_1715_ = v___y_1754_;
v___y_1716_ = v___y_1755_;
v___y_1717_ = v___y_1756_;
v___y_1718_ = v___y_1757_;
v___y_1719_ = v___y_1758_;
v___y_1720_ = v___y_1759_;
goto v___jp_1711_;
}
else
{
uint8_t v___x_1761_; lean_object* v___y_1762_; uint8_t v___y_1763_; 
lean_dec(v_termMeasures_x3f_1633_);
v___x_1761_ = 1;
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg(v___y_1753_, v___x_1761_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_);
v___y_1762_ = _res.v0;
v___y_1763_ = _res.v1;
}
if (v___y_1763_ == 0)
{
v___y_1712_ = v___y_1751_;
v___y_1713_ = v___y_1752_;
v_wf_1714_ = v___y_1762_;
v___y_1715_ = v___y_1754_;
v___y_1716_ = v___y_1755_;
v___y_1717_ = v___y_1756_;
v___y_1718_ = v___y_1757_;
v___y_1719_ = v___y_1758_;
v___y_1720_ = v___y_1759_;
goto v___jp_1711_;
}
else
{
uint8_t v_tag_1764_; 
lean_dec_ref(v___y_1752_);
lean_dec_ref(v___y_1751_);
lean_del_object(v___x_1671_);
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_del_object(v___x_1666_);
lean_dec(v_fst_1664_);
lean_dec(v___y_1635_);
lean_dec_ref(v_docCtx_1621_);
v_tag_1764_ = 1;
struct lean_results_1 _res = {v___y_1762_, v_tag_1764_};
return _res;
}
}
}
v___jp_1765_:
{
lean_object* v___x_1772_; lean_object* v_env_1773_; lean_object* v___x_1774_; lean_object* v___y_1775_; uint8_t v___y_1776_; 
v___x_1772_ = lean_st_ref_get(v___y_1771_);
v_env_1773_ = lean_ctor_get(v___x_1772_, 0);
lean_inc_ref(v_env_1773_);
lean_dec(v___x_1772_);
v___x_1774_ = l_Lean_Environment_unlockAsync(v_env_1773_);
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v___x_1774_, v___f_1709_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_);
v___y_1775_ = _res.v0;
v___y_1776_ = _res.v1;
}
if (v___y_1776_ == 0)
{
lean_object* v_fst_1777_; lean_object* v_snd_1778_; lean_object* v___x_1780_; uint8_t v_isShared_1781_; uint8_t v_isSharedCheck_1795_; 
v_fst_1777_ = lean_ctor_get(v___y_1775_, 0);
v_snd_1778_ = lean_ctor_get(v___y_1775_, 1);
v_isSharedCheck_1795_ = !lean_is_exclusive(v___y_1775_);
if (v_isSharedCheck_1795_ == 0)
{
v___x_1780_ = v___y_1775_;
v_isShared_1781_ = v_isSharedCheck_1795_;
goto v_resetjp_1779_;
}
else
{
lean_inc(v_snd_1778_);
lean_inc(v_fst_1777_);
lean_dec(v___y_1775_);
v___x_1780_ = lean_box(0);
v_isShared_1781_ = v_isSharedCheck_1795_;
goto v_resetjp_1779_;
}
v_resetjp_1779_:
{
lean_object* v___f_1782_; lean_object* v___y_1783_; uint8_t v___y_1784_; uint8_t v___x_1785_; 
lean_inc(v_fst_1668_);
lean_inc(v_fst_1664_);
lean_inc(v_fst_1777_);
lean_inc(v___y_1635_);
v___f_1782_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__5___boxed), 11, 4);
lean_closure_set(v___f_1782_, 0, v___y_1635_);
lean_closure_set(v___f_1782_, 1, v_fst_1777_);
lean_closure_set(v___f_1782_, 2, v_fst_1664_);
lean_closure_set(v___f_1782_, 3, v_fst_1668_);
{
struct lean_results_1 _res = l_Lean_Elab_wfRecursion___lam__2(v___x_1710_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_);
v___y_1783_ = _res.v0;
v___y_1784_ = _res.v1;
}
v___x_1785_ = lean_unbox(v___y_1783_);
lean_dec(v___y_1783_);
if (v___x_1785_ == 0)
{
lean_del_object(v___x_1780_);
v___y_1751_ = v_fst_1777_;
v___y_1752_ = v_snd_1778_;
v___y_1753_ = v___f_1782_;
v___y_1754_ = v___y_1766_;
v___y_1755_ = v___y_1767_;
v___y_1756_ = v___y_1768_;
v___y_1757_ = v___y_1769_;
v___y_1758_ = v___y_1770_;
v___y_1759_ = v___y_1771_;
goto v___jp_1750_;
}
else
{
lean_object* v_value_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1791_; 
v_value_1786_ = lean_ctor_get(v_snd_1669_, 7);
v___x_1787_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__8, &l_Lean_Elab_wfRecursion___closed__8_once, _init_l_Lean_Elab_wfRecursion___closed__8);
lean_inc_ref(v_value_1786_);
v___x_1788_ = l_Lean_MessageData_ofExpr(v_value_1786_);
v___x_1789_ = l_Lean_indentD(v___x_1788_);
if (v_isShared_1781_ == 0)
{
lean_ctor_set_tag(v___x_1780_, 8);
lean_ctor_set(v___x_1780_, 1, v___x_1789_);
lean_ctor_set(v___x_1780_, 0, v___x_1787_);
v___x_1791_ = v___x_1780_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1794_; 
v_reuseFailAlloc_1794_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1794_, 0, v___x_1787_);
lean_ctor_set(v_reuseFailAlloc_1794_, 1, v___x_1789_);
v___x_1791_ = v_reuseFailAlloc_1794_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
lean_object* v___y_1792_; uint8_t v___y_1793_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v___x_1710_, v___x_1791_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_);
v___y_1792_ = _res.v0;
v___y_1793_ = _res.v1;
}
if (v___y_1793_ == 0)
{
lean_dec(v___y_1792_);
v___y_1751_ = v_fst_1777_;
v___y_1752_ = v_snd_1778_;
v___y_1753_ = v___f_1782_;
v___y_1754_ = v___y_1766_;
v___y_1755_ = v___y_1767_;
v___y_1756_ = v___y_1768_;
v___y_1757_ = v___y_1769_;
v___y_1758_ = v___y_1770_;
v___y_1759_ = v___y_1771_;
goto v___jp_1750_;
}
else
{
lean_dec_ref(v___f_1782_);
lean_dec(v_snd_1778_);
lean_dec(v_fst_1777_);
lean_del_object(v___x_1671_);
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_del_object(v___x_1666_);
lean_dec(v_fst_1664_);
lean_dec(v___y_1635_);
lean_dec(v_termMeasures_x3f_1633_);
lean_dec_ref(v_docCtx_1621_);
struct lean_results_1 _res = {v___y_1792_, v___y_1793_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1796_; 
lean_del_object(v___x_1671_);
lean_dec(v_snd_1669_);
lean_dec(v_fst_1668_);
lean_del_object(v___x_1666_);
lean_dec(v_fst_1664_);
lean_dec(v___y_1635_);
lean_dec(v_termMeasures_x3f_1633_);
lean_dec_ref(v_docCtx_1621_);
v_tag_1796_ = 1;
struct lean_results_1 _res = {v___y_1775_, v_tag_1796_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1809_; 
lean_dec(v___y_1635_);
lean_dec(v_termMeasures_x3f_1633_);
lean_dec_ref(v_docCtx_1621_);
v_tag_1809_ = 1;
struct lean_results_1 _res = {v___y_1661_, v_tag_1809_};
return _res;
}
v___jp_1638_:
{
size_t v_sz_1647_; lean_object* v___y_1648_; uint8_t v___y_1649_; 
v_sz_1647_ = lean_array_size(v___y_1639_);
lean_inc(v___y_1640_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg(v___y_1640_, v___y_1639_, v_sz_1647_, v___x_1632_, v___x_1637_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_);
v___y_1648_ = _res.v0;
v___y_1649_ = _res.v1;
}
if (v___y_1649_ == 0)
{
lean_object* v___y_1650_; uint8_t v___y_1651_; 
lean_dec(v___y_1648_);
{
struct lean_results_1 _res = l_Lean_enableRealizationsForConst(v___y_1640_, v___y_1645_, v___y_1646_);
v___y_1650_ = _res.v0;
v___y_1651_ = _res.v1;
}
if (v___y_1651_ == 0)
{
lean_dec(v___y_1650_);
return l_Lean_Elab_Mutual_addPreDefAttributes(v___y_1639_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_);
}
else
{
lean_dec_ref(v___y_1639_);
struct lean_results_1 _res = {v___y_1650_, v___y_1651_};
return _res;
}
}
else
{
lean_dec(v___y_1640_);
lean_dec_ref(v___y_1639_);
struct lean_results_1 _res = {v___y_1648_, v___y_1649_};
return _res;
}
}
}
else
{
uint8_t v_tag_1810_; 
lean_dec(v_termMeasures_x3f_1633_);
lean_dec_ref(v_docCtx_1621_);
v_tag_1810_ = 1;
struct lean_results_1 _res = {v___y_1635_, v_tag_1810_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___boxed(lean_object* v_docCtx_1811_, lean_object* v_preDefs_1812_, lean_object* v_termMeasure_x3fs_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_){
_start:
{
lean_object* v_res_1821_; 
{
struct lean_results_1 _res = l_Lean_Elab_wfRecursion(v_docCtx_1811_, v_preDefs_1812_, v_termMeasure_x3fs_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_);
v_res_1821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1821_, 0, _res.v0);
}
lean_dec(v_a_1819_);
lean_dec_ref(v_a_1818_);
lean_dec(v_a_1817_);
lean_dec_ref(v_a_1816_);
lean_dec(v_a_1815_);
lean_dec_ref(v_a_1814_);
return v_res_1821_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0(lean_object* v_00_u03b1_1822_, lean_object* v_msg_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_, lean_object* v___y_1829_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v_msg_1823_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_, v___y_1828_, v___y_1829_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___boxed(lean_object* v_00_u03b1_1833_, lean_object* v_msg_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_){
_start:
{
lean_object* v_res_1842_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0(v_00_u03b1_1833_, v_msg_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v_res_1842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1842_, 0, _res.v0);
}
lean_dec(v___y_1840_);
lean_dec_ref(v___y_1839_);
lean_dec(v___y_1838_);
lean_dec_ref(v___y_1837_);
lean_dec(v___y_1836_);
lean_dec_ref(v___y_1835_);
return v_res_1842_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2(size_t v_sz_1843_, size_t v_i_1844_, lean_object* v_bs_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(v_sz_1843_, v_i_1844_, v_bs_1845_, v___y_1850_, v___y_1851_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___boxed(lean_object* v_sz_1855_, lean_object* v_i_1856_, lean_object* v_bs_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_){
_start:
{
size_t v_sz_boxed_1865_; size_t v_i_boxed_1866_; lean_object* v_res_1867_; 
v_sz_boxed_1865_ = lean_unbox_usize(v_sz_1855_);
lean_dec(v_sz_1855_);
v_i_boxed_1866_ = lean_unbox_usize(v_i_1856_);
lean_dec(v_i_1856_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2(v_sz_boxed_1865_, v_i_boxed_1866_, v_bs_1857_, v___y_1858_, v___y_1859_, v___y_1860_, v___y_1861_, v___y_1862_, v___y_1863_);
v_res_1867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1867_, 0, _res.v0);
}
lean_dec(v___y_1863_);
lean_dec_ref(v___y_1862_);
lean_dec(v___y_1861_);
lean_dec_ref(v___y_1860_);
lean_dec(v___y_1859_);
lean_dec_ref(v___y_1858_);
return v_res_1867_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3(lean_object* v_as_1868_, size_t v_sz_1869_, size_t v_i_1870_, lean_object* v_b_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(v_as_1868_, v_sz_1869_, v_i_1870_, v_b_1871_, v___y_1876_, v___y_1877_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___boxed(lean_object* v_as_1881_, lean_object* v_sz_1882_, lean_object* v_i_1883_, lean_object* v_b_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_){
_start:
{
size_t v_sz_boxed_1892_; size_t v_i_boxed_1893_; lean_object* v_res_1894_; 
v_sz_boxed_1892_ = lean_unbox_usize(v_sz_1882_);
lean_dec(v_sz_1882_);
v_i_boxed_1893_ = lean_unbox_usize(v_i_1883_);
lean_dec(v_i_1883_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3(v_as_1881_, v_sz_boxed_1892_, v_i_boxed_1893_, v_b_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_);
v_res_1894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1894_, 0, _res.v0);
}
lean_dec(v___y_1890_);
lean_dec_ref(v___y_1889_);
lean_dec(v___y_1888_);
lean_dec_ref(v___y_1887_);
lean_dec(v___y_1886_);
lean_dec_ref(v___y_1885_);
lean_dec_ref(v_as_1881_);
return v_res_1894_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4(lean_object* v_a_1895_, lean_object* v_as_1896_, size_t v_sz_1897_, size_t v_i_1898_, lean_object* v_bs_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(v_a_1895_, v_sz_1897_, v_i_1898_, v_bs_1899_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___boxed(lean_object* v_a_1909_, lean_object* v_as_1910_, lean_object* v_sz_1911_, lean_object* v_i_1912_, lean_object* v_bs_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_){
_start:
{
size_t v_sz_boxed_1921_; size_t v_i_boxed_1922_; lean_object* v_res_1923_; 
v_sz_boxed_1921_ = lean_unbox_usize(v_sz_1911_);
lean_dec(v_sz_1911_);
v_i_boxed_1922_ = lean_unbox_usize(v_i_1912_);
lean_dec(v_i_1912_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4(v_a_1909_, v_as_1910_, v_sz_boxed_1921_, v_i_boxed_1922_, v_bs_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_);
v_res_1923_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1923_, 0, _res.v0);
}
lean_dec(v___y_1919_);
lean_dec_ref(v___y_1918_);
lean_dec(v___y_1917_);
lean_dec_ref(v___y_1916_);
lean_dec(v___y_1915_);
lean_dec_ref(v___y_1914_);
lean_dec_ref(v_as_1910_);
return v_res_1923_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7(lean_object* v___x_1924_, size_t v_sz_1925_, size_t v_i_1926_, lean_object* v_bs_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(v___x_1924_, v_sz_1925_, v_i_1926_, v_bs_1927_, v___y_1932_, v___y_1933_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___boxed(lean_object* v___x_1937_, lean_object* v_sz_1938_, lean_object* v_i_1939_, lean_object* v_bs_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_){
_start:
{
size_t v_sz_boxed_1948_; size_t v_i_boxed_1949_; lean_object* v_res_1950_; 
v_sz_boxed_1948_ = lean_unbox_usize(v_sz_1938_);
lean_dec(v_sz_1938_);
v_i_boxed_1949_ = lean_unbox_usize(v_i_1939_);
lean_dec(v_i_1939_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7(v___x_1937_, v_sz_boxed_1948_, v_i_boxed_1949_, v_bs_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_, v___y_1946_);
v_res_1950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1950_, 0, _res.v0);
}
lean_dec(v___y_1946_);
lean_dec_ref(v___y_1945_);
lean_dec(v___y_1944_);
lean_dec_ref(v___y_1943_);
lean_dec(v___y_1942_);
lean_dec_ref(v___y_1941_);
return v_res_1950_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8(lean_object* v_00_u03b1_1951_, lean_object* v_env_1952_, lean_object* v_x_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_){
_start:
{
return l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v_env_1952_, v_x_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_);
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___boxed(lean_object* v_00_u03b1_1963_, lean_object* v_env_1964_, lean_object* v_x_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_, lean_object* v___y_1968_, lean_object* v___y_1969_, lean_object* v___y_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_){
_start:
{
lean_object* v_res_1973_; 
{
struct lean_results_1 _res = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8(v_00_u03b1_1963_, v_env_1964_, v_x_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_, v___y_1970_, v___y_1971_);
v_res_1973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1973_, 0, _res.v0);
}
lean_dec(v___y_1971_);
lean_dec_ref(v___y_1970_);
lean_dec(v___y_1969_);
lean_dec_ref(v___y_1968_);
lean_dec(v___y_1967_);
lean_dec_ref(v___y_1966_);
return v_res_1973_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10(lean_object* v_env_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_){
_start:
{
return l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1974_, v___y_1978_, v___y_1980_);
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___boxed(lean_object* v_env_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_){
_start:
{
lean_object* v_res_1992_; 
{
struct lean_results_1 _res = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10(v_env_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_, v___y_1990_);
v_res_1992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1992_, 0, _res.v0);
}
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
lean_dec(v___y_1988_);
lean_dec_ref(v___y_1987_);
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
return v_res_1992_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14(lean_object* v_00_u03b2_1993_){
_start:
{
lean_object* v___x_1994_; 
v___x_1994_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
return v___x_1994_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg(){
_start:
{
lean_object* v___x_1996_; 
v___x_1996_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
return v___x_1996_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg___boxed(lean_object* v___dummy_1997_){
_start:
{
lean_object* v_res_1998_; 
v_res_1998_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg();
return v_res_1998_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12(lean_object* v_00_u03b2_1999_){
_start:
{
lean_object* v___x_2000_; 
v___x_2000_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
return v___x_2000_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17(lean_object* v_cls_2001_, lean_object* v_msg_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
return l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___redArg(v_cls_2001_, v_msg_2002_, v___y_2005_, v___y_2006_, v___y_2007_, v___y_2008_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17___boxed(lean_object* v_cls_2012_, lean_object* v_msg_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_){
_start:
{
lean_object* v_res_2021_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__17(v_cls_2012_, v_msg_2013_, v___y_2014_, v___y_2015_, v___y_2016_, v___y_2017_, v___y_2018_, v___y_2019_);
v_res_2021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2021_, 0, _res.v0);
}
lean_dec(v___y_2019_);
lean_dec_ref(v___y_2018_);
lean_dec(v___y_2017_);
lean_dec_ref(v___y_2016_);
lean_dec(v___y_2015_);
lean_dec_ref(v___y_2014_);
return v_res_2021_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19(size_t v_sz_2022_, size_t v_i_2023_, lean_object* v_bs_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___redArg(v_sz_2022_, v_i_2023_, v_bs_2024_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19___boxed(lean_object* v_sz_2034_, lean_object* v_i_2035_, lean_object* v_bs_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_){
_start:
{
size_t v_sz_boxed_2044_; size_t v_i_boxed_2045_; lean_object* v_res_2046_; 
v_sz_boxed_2044_ = lean_unbox_usize(v_sz_2034_);
lean_dec(v_sz_2034_);
v_i_boxed_2045_ = lean_unbox_usize(v_i_2035_);
lean_dec(v_i_2035_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__19(v_sz_boxed_2044_, v_i_boxed_2045_, v_bs_2036_, v___y_2037_, v___y_2038_, v___y_2039_, v___y_2040_, v___y_2041_, v___y_2042_);
v_res_2046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2046_, 0, _res.v0);
}
lean_dec(v___y_2042_);
lean_dec_ref(v___y_2041_);
lean_dec(v___y_2040_);
lean_dec_ref(v___y_2039_);
lean_dec(v___y_2038_);
lean_dec_ref(v___y_2037_);
return v_res_2046_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20(lean_object* v___x_2047_, lean_object* v_as_2048_, size_t v_sz_2049_, size_t v_i_2050_, lean_object* v_b_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___redArg(v___x_2047_, v_as_2048_, v_sz_2049_, v_i_2050_, v_b_2051_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20___boxed(lean_object* v___x_2061_, lean_object* v_as_2062_, lean_object* v_sz_2063_, lean_object* v_i_2064_, lean_object* v_b_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_){
_start:
{
size_t v_sz_boxed_2073_; size_t v_i_boxed_2074_; lean_object* v_res_2075_; 
v_sz_boxed_2073_ = lean_unbox_usize(v_sz_2063_);
lean_dec(v_sz_2063_);
v_i_boxed_2074_ = lean_unbox_usize(v_i_2064_);
lean_dec(v_i_2064_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__20(v___x_2061_, v_as_2062_, v_sz_boxed_2073_, v_i_boxed_2074_, v_b_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_);
v_res_2075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2075_, 0, _res.v0);
}
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec_ref(v___y_2066_);
lean_dec_ref(v_as_2062_);
return v_res_2075_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21(lean_object* v_00_u03b1_2076_, lean_object* v_x_2077_, uint8_t v_when_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_){
_start:
{
return l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___redArg(v_x_2077_, v_when_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21___boxed(lean_object* v_00_u03b1_2088_, lean_object* v_x_2089_, lean_object* v_when_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_){
_start:
{
uint8_t v_when_boxed_2098_; lean_object* v_res_2099_; 
v_when_boxed_2098_ = lean_unbox(v_when_2090_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21(v_00_u03b1_2088_, v_x_2089_, v_when_boxed_2098_, v___y_2091_, v___y_2092_, v___y_2093_, v___y_2094_, v___y_2095_, v___y_2096_);
v_res_2099_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2099_, 0, _res.v0);
}
lean_dec(v___y_2096_);
lean_dec_ref(v___y_2095_);
lean_dec(v___y_2094_);
lean_dec_ref(v___y_2093_);
lean_dec(v___y_2092_);
lean_dec_ref(v___y_2091_);
return v_res_2099_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1(lean_object* v_msgData_2100_, lean_object* v_macroStack_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(v_msgData_2100_, v_macroStack_2101_, v___y_2106_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___boxed(lean_object* v_msgData_2111_, lean_object* v_macroStack_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_){
_start:
{
lean_object* v_res_2120_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1(v_msgData_2111_, v_macroStack_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_);
v_res_2120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2120_, 0, _res.v0);
}
lean_dec(v___y_2118_);
lean_dec_ref(v___y_2117_);
lean_dec(v___y_2116_);
lean_dec_ref(v___y_2115_);
lean_dec(v___y_2114_);
lean_dec_ref(v___y_2113_);
return v_res_2120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17(lean_object* v_ref_2121_, lean_object* v_msgData_2122_, uint8_t v_severity_2123_, uint8_t v_isSilent_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_){
_start:
{
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___redArg(v_ref_2121_, v_msgData_2122_, v_severity_2123_, v_isSilent_2124_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17___boxed(lean_object* v_ref_2134_, lean_object* v_msgData_2135_, lean_object* v_severity_2136_, lean_object* v_isSilent_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_){
_start:
{
uint8_t v_severity_boxed_2145_; uint8_t v_isSilent_boxed_2146_; lean_object* v_res_2147_; 
v_severity_boxed_2145_ = lean_unbox(v_severity_2136_);
v_isSilent_boxed_2146_ = lean_unbox(v_isSilent_2137_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__14_spec__17(v_ref_2134_, v_msgData_2135_, v_severity_boxed_2145_, v_isSilent_boxed_2146_, v___y_2138_, v___y_2139_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_);
v_res_2147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2147_, 0, _res.v0);
}
lean_dec(v___y_2143_);
lean_dec_ref(v___y_2142_);
lean_dec(v___y_2141_);
lean_dec_ref(v___y_2140_);
lean_dec(v___y_2139_);
lean_dec_ref(v___y_2138_);
lean_dec(v_ref_2134_);
return v_res_2147_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25(lean_object* v_00_u03b1_2148_, lean_object* v_x_2149_, uint8_t v_isExporting_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_){
_start:
{
return l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___redArg(v_x_2149_, v_isExporting_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25___boxed(lean_object* v_00_u03b1_2160_, lean_object* v_x_2161_, lean_object* v_isExporting_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_){
_start:
{
uint8_t v_isExporting_boxed_2170_; lean_object* v_res_2171_; 
v_isExporting_boxed_2170_ = lean_unbox(v_isExporting_2162_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__21_spec__25(v_00_u03b1_2160_, v_x_2161_, v_isExporting_boxed_2170_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_, v___y_2168_);
v_res_2171_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2171_, 0, _res.v0);
}
lean_dec(v___y_2168_);
lean_dec_ref(v___y_2167_);
lean_dec(v___y_2166_);
lean_dec_ref(v___y_2165_);
lean_dec(v___y_2164_);
lean_dec_ref(v___y_2163_);
return v_res_2171_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2242_; uint8_t v___x_2243_; lean_object* v___x_2244_; 
v___x_2242_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__2));
v___x_2243_ = 0;
v___x_2244_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_2242_, v___x_2243_, v___x_2244_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2____boxed(lean_object* v_a_2247_){
_start:
{
lean_object* v_res_2248_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_();
v_res_2248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2248_, 0, _res.v0);
}
return v_res_2248_;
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
res = l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2____boxed(lean_box(0));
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
