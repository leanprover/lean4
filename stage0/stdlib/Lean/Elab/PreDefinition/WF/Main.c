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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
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
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_Meta_unfoldIfArgIsAppOf(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_packMutual(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Elab_WF_mkFix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_eraseRecAppSyntaxExpr(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_unfoldDeclsFrom(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_copyExtraModUses(lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_isNatLtWF(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
double lean_float_of_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Mutual_cleanPreDef(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_WF_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__0;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__2_value;
static lean_once_cell_t l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__3;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*);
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
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "marking functions defined by well-founded recursion as `"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "` is not effective"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "reducible"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__2_value),LEAN_SCALAR_PTR_LITERAL(29, 67, 225, 118, 155, 2, 197, 97)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "semireducible"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__4_value),LEAN_SCALAR_PTR_LITERAL(106, 254, 211, 230, 8, 182, 79, 36)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__5_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__1;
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
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___closed__0;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_wfRecursion___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_Lean_Elab_wfRecursion___closed__0 = (const lean_object*)&l_Lean_Elab_wfRecursion___closed__0_value;
static const lean_string_object l_Lean_Elab_wfRecursion___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "wf"};
static const lean_object* l_Lean_Elab_wfRecursion___closed__1 = (const lean_object*)&l_Lean_Elab_wfRecursion___closed__1_value;
static const lean_ctor_object l_Lean_Elab_wfRecursion___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(13, 84, 199, 228, 250, 36, 60, 178)}};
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
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__0_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__1_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__2_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__4_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__3_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 59, 67, 7, 118, 215, 141, 75)}};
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
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__13_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__12_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(136, 8, 70, 241, 95, 177, 39, 230)}};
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
static const lean_ctor_object l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__19_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__18_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2__value),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(47, 119, 48, 4, 113, 111, 251, 171)}};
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
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg___lam__0(lean_object* v_k_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v_b_4_, lean_object* v_c_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
lean_object* v___x_11_; 
lean_inc(v___y_9_);
lean_inc_ref(v___y_8_);
lean_inc(v___y_7_);
lean_inc_ref(v___y_6_);
lean_inc(v___y_3_);
lean_inc_ref(v___y_2_);
v___x_11_ = lean_apply_9(v_k_1_, v_b_4_, v_c_5_, v___y_2_, v___y_3_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, lean_box(0));
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg___lam__0___boxed(lean_object* v_k_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v_b_15_, lean_object* v_c_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_){
_start:
{
lean_object* v_res_22_; 
v_res_22_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg___lam__0(v_k_12_, v___y_13_, v___y_14_, v_b_15_, v_c_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_);
lean_dec(v___y_20_);
lean_dec_ref(v___y_19_);
lean_dec(v___y_18_);
lean_dec_ref(v___y_17_);
lean_dec(v___y_14_);
lean_dec_ref(v___y_13_);
return v_res_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg(lean_object* v_type_23_, lean_object* v_maxFVars_x3f_24_, lean_object* v_k_25_, uint8_t v_cleanupAnnotations_26_, uint8_t v_whnfType_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_){
_start:
{
lean_object* v___f_35_; lean_object* v___x_36_; 
lean_inc(v___y_29_);
lean_inc_ref(v___y_28_);
v___f_35_ = lean_alloc_closure((void*)(l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg___lam__0___boxed), 10, 3);
lean_closure_set(v___f_35_, 0, v_k_25_);
lean_closure_set(v___f_35_, 1, v___y_28_);
lean_closure_set(v___f_35_, 2, v___y_29_);
v___x_36_ = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingAux(lean_box(0), v_type_23_, v_maxFVars_x3f_24_, v___f_35_, v_cleanupAnnotations_26_, v_whnfType_27_, v___y_30_, v___y_31_, v___y_32_, v___y_33_);
if (lean_obj_tag(v___x_36_) == 0)
{
return v___x_36_;
}
else
{
lean_object* v_a_37_; lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_44_; 
v_a_37_ = lean_ctor_get(v___x_36_, 0);
v_isSharedCheck_44_ = !lean_is_exclusive(v___x_36_);
if (v_isSharedCheck_44_ == 0)
{
v___x_39_ = v___x_36_;
v_isShared_40_ = v_isSharedCheck_44_;
goto v_resetjp_38_;
}
else
{
lean_inc(v_a_37_);
lean_dec(v___x_36_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_44_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v___x_42_; 
if (v_isShared_40_ == 0)
{
v___x_42_ = v___x_39_;
goto v_reusejp_41_;
}
else
{
lean_object* v_reuseFailAlloc_43_; 
v_reuseFailAlloc_43_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_43_, 0, v_a_37_);
v___x_42_ = v_reuseFailAlloc_43_;
goto v_reusejp_41_;
}
v_reusejp_41_:
{
return v___x_42_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg___boxed(lean_object* v_type_45_, lean_object* v_maxFVars_x3f_46_, lean_object* v_k_47_, lean_object* v_cleanupAnnotations_48_, lean_object* v_whnfType_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_57_; uint8_t v_whnfType_boxed_58_; lean_object* v_res_59_; 
v_cleanupAnnotations_boxed_57_ = lean_unbox(v_cleanupAnnotations_48_);
v_whnfType_boxed_58_ = lean_unbox(v_whnfType_49_);
v_res_59_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg(v_type_45_, v_maxFVars_x3f_46_, v_k_47_, v_cleanupAnnotations_boxed_57_, v_whnfType_boxed_58_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_);
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17(lean_object* v_00_u03b1_60_, lean_object* v_type_61_, lean_object* v_maxFVars_x3f_62_, lean_object* v_k_63_, uint8_t v_cleanupAnnotations_64_, uint8_t v_whnfType_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg(v_type_61_, v_maxFVars_x3f_62_, v_k_63_, v_cleanupAnnotations_64_, v_whnfType_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___boxed(lean_object* v_00_u03b1_74_, lean_object* v_type_75_, lean_object* v_maxFVars_x3f_76_, lean_object* v_k_77_, lean_object* v_cleanupAnnotations_78_, lean_object* v_whnfType_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_87_; uint8_t v_whnfType_boxed_88_; lean_object* v_res_89_; 
v_cleanupAnnotations_boxed_87_ = lean_unbox(v_cleanupAnnotations_78_);
v_whnfType_boxed_88_ = lean_unbox(v_whnfType_79_);
v_res_89_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17(v_00_u03b1_74_, v_type_75_, v_maxFVars_x3f_76_, v_k_77_, v_cleanupAnnotations_boxed_87_, v_whnfType_boxed_88_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
lean_dec(v___y_83_);
lean_dec_ref(v___y_82_);
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
return v_res_89_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(lean_object* v_as_90_, size_t v_sz_91_, size_t v_i_92_, lean_object* v_b_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
uint8_t v___x_97_; 
v___x_97_ = lean_usize_dec_lt(v_i_92_, v_sz_91_);
if (v___x_97_ == 0)
{
lean_object* v___x_98_; 
v___x_98_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_98_, 0, v_b_93_);
return v___x_98_;
}
else
{
lean_object* v___x_99_; lean_object* v_a_100_; lean_object* v___x_101_; 
v___x_99_ = lean_box(0);
v_a_100_ = lean_array_uget_borrowed(v_as_90_, v_i_92_);
lean_inc(v_a_100_);
v___x_101_ = l_Lean_Elab_addAsAxiom___redArg(v_a_100_, v___y_94_, v___y_95_);
if (lean_obj_tag(v___x_101_) == 0)
{
size_t v___x_102_; size_t v___x_103_; 
lean_dec_ref_known(v___x_101_, 1);
v___x_102_ = ((size_t)1ULL);
v___x_103_ = lean_usize_add(v_i_92_, v___x_102_);
v_i_92_ = v___x_103_;
v_b_93_ = v___x_99_;
goto _start;
}
else
{
return v___x_101_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg___boxed(lean_object* v_as_105_, lean_object* v_sz_106_, lean_object* v_i_107_, lean_object* v_b_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_){
_start:
{
size_t v_sz_boxed_112_; size_t v_i_boxed_113_; lean_object* v_res_114_; 
v_sz_boxed_112_ = lean_unbox_usize(v_sz_106_);
lean_dec(v_sz_106_);
v_i_boxed_113_ = lean_unbox_usize(v_i_107_);
lean_dec(v_i_107_);
v_res_114_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(v_as_105_, v_sz_boxed_112_, v_i_boxed_113_, v_b_108_, v___y_109_, v___y_110_);
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
lean_dec_ref(v_as_105_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(size_t v_sz_115_, size_t v_i_116_, lean_object* v_bs_117_){
_start:
{
uint8_t v___x_118_; 
v___x_118_ = lean_usize_dec_lt(v_i_116_, v_sz_115_);
if (v___x_118_ == 0)
{
return v_bs_117_;
}
else
{
lean_object* v_v_119_; lean_object* v_declName_120_; lean_object* v_numSectionVars_121_; lean_object* v___x_122_; lean_object* v_bs_x27_123_; lean_object* v___x_124_; size_t v___x_125_; size_t v___x_126_; lean_object* v___x_127_; 
v_v_119_ = lean_array_uget_borrowed(v_bs_117_, v_i_116_);
v_declName_120_ = lean_ctor_get(v_v_119_, 3);
lean_inc(v_declName_120_);
v_numSectionVars_121_ = lean_ctor_get(v_v_119_, 5);
lean_inc(v_numSectionVars_121_);
v___x_122_ = lean_unsigned_to_nat(0u);
v_bs_x27_123_ = lean_array_uset(v_bs_117_, v_i_116_, v___x_122_);
v___x_124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_124_, 0, v_declName_120_);
lean_ctor_set(v___x_124_, 1, v_numSectionVars_121_);
v___x_125_ = ((size_t)1ULL);
v___x_126_ = lean_usize_add(v_i_116_, v___x_125_);
v___x_127_ = lean_array_uset(v_bs_x27_123_, v_i_116_, v___x_124_);
v_i_116_ = v___x_126_;
v_bs_117_ = v___x_127_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6___boxed(lean_object* v_sz_129_, lean_object* v_i_130_, lean_object* v_bs_131_){
_start:
{
size_t v_sz_boxed_132_; size_t v_i_boxed_133_; lean_object* v_res_134_; 
v_sz_boxed_132_ = lean_unbox_usize(v_sz_129_);
lean_dec(v_sz_129_);
v_i_boxed_133_ = lean_unbox_usize(v_i_130_);
lean_dec(v_i_130_);
v_res_134_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(v_sz_boxed_132_, v_i_boxed_133_, v_bs_131_);
return v_res_134_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(lean_object* v_a_135_, size_t v_sz_136_, size_t v_i_137_, lean_object* v_bs_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_){
_start:
{
uint8_t v___x_144_; 
v___x_144_ = lean_usize_dec_lt(v_i_137_, v_sz_136_);
if (v___x_144_ == 0)
{
lean_object* v___x_145_; 
lean_dec_ref(v_a_135_);
v___x_145_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_145_, 0, v_bs_138_);
return v___x_145_;
}
else
{
lean_object* v_v_146_; lean_object* v___x_147_; lean_object* v_bs_x27_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v_v_146_ = lean_array_uget(v_bs_138_, v_i_137_);
v___x_147_ = lean_unsigned_to_nat(0u);
v_bs_x27_148_ = lean_array_uset(v_bs_138_, v_i_137_, v___x_147_);
v___x_149_ = lean_usize_to_nat(v_i_137_);
lean_inc_ref(v_a_135_);
v___x_150_ = l_Lean_Elab_WF_varyingVarNames(v_a_135_, v___x_149_, v_v_146_, v___y_139_, v___y_140_, v___y_141_, v___y_142_);
if (lean_obj_tag(v___x_150_) == 0)
{
lean_object* v_a_151_; size_t v___x_152_; size_t v___x_153_; lean_object* v___x_154_; 
v_a_151_ = lean_ctor_get(v___x_150_, 0);
lean_inc(v_a_151_);
lean_dec_ref_known(v___x_150_, 1);
v___x_152_ = ((size_t)1ULL);
v___x_153_ = lean_usize_add(v_i_137_, v___x_152_);
v___x_154_ = lean_array_uset(v_bs_x27_148_, v_i_137_, v_a_151_);
v_i_137_ = v___x_153_;
v_bs_138_ = v___x_154_;
goto _start;
}
else
{
lean_object* v_a_156_; lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_163_; 
lean_dec_ref(v_bs_x27_148_);
lean_dec_ref(v_a_135_);
v_a_156_ = lean_ctor_get(v___x_150_, 0);
v_isSharedCheck_163_ = !lean_is_exclusive(v___x_150_);
if (v_isSharedCheck_163_ == 0)
{
v___x_158_ = v___x_150_;
v_isShared_159_ = v_isSharedCheck_163_;
goto v_resetjp_157_;
}
else
{
lean_inc(v_a_156_);
lean_dec(v___x_150_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_163_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_161_; 
if (v_isShared_159_ == 0)
{
v___x_161_ = v___x_158_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_162_; 
v_reuseFailAlloc_162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_162_, 0, v_a_156_);
v___x_161_ = v_reuseFailAlloc_162_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
return v___x_161_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg___boxed(lean_object* v_a_164_, lean_object* v_sz_165_, lean_object* v_i_166_, lean_object* v_bs_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_){
_start:
{
size_t v_sz_boxed_173_; size_t v_i_boxed_174_; lean_object* v_res_175_; 
v_sz_boxed_173_ = lean_unbox_usize(v_sz_165_);
lean_dec(v_sz_165_);
v_i_boxed_174_ = lean_unbox_usize(v_i_166_);
lean_dec(v_i_166_);
v_res_175_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(v_a_164_, v_sz_boxed_173_, v_i_boxed_174_, v_bs_167_, v___y_168_, v___y_169_, v___y_170_, v___y_171_);
lean_dec(v___y_171_);
lean_dec_ref(v___y_170_);
lean_dec(v___y_169_);
lean_dec_ref(v___y_168_);
return v_res_175_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__0(void){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_176_ = lean_box(1);
v___x_177_ = l_Lean_MessageData_ofFormat(v___x_176_);
return v___x_177_;
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__3(void){
_start:
{
lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_181_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__2));
v___x_182_ = l_Lean_MessageData_ofFormat(v___x_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(lean_object* v_x_183_, lean_object* v_x_184_){
_start:
{
if (lean_obj_tag(v_x_184_) == 0)
{
return v_x_183_;
}
else
{
lean_object* v_head_185_; lean_object* v_tail_186_; lean_object* v___x_188_; uint8_t v_isShared_189_; uint8_t v_isSharedCheck_208_; 
v_head_185_ = lean_ctor_get(v_x_184_, 0);
v_tail_186_ = lean_ctor_get(v_x_184_, 1);
v_isSharedCheck_208_ = !lean_is_exclusive(v_x_184_);
if (v_isSharedCheck_208_ == 0)
{
v___x_188_ = v_x_184_;
v_isShared_189_ = v_isSharedCheck_208_;
goto v_resetjp_187_;
}
else
{
lean_inc(v_tail_186_);
lean_inc(v_head_185_);
lean_dec(v_x_184_);
v___x_188_ = lean_box(0);
v_isShared_189_ = v_isSharedCheck_208_;
goto v_resetjp_187_;
}
v_resetjp_187_:
{
lean_object* v_before_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_206_; 
v_before_190_ = lean_ctor_get(v_head_185_, 0);
v_isSharedCheck_206_ = !lean_is_exclusive(v_head_185_);
if (v_isSharedCheck_206_ == 0)
{
lean_object* v_unused_207_; 
v_unused_207_ = lean_ctor_get(v_head_185_, 1);
lean_dec(v_unused_207_);
v___x_192_ = v_head_185_;
v_isShared_193_ = v_isSharedCheck_206_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_before_190_);
lean_dec(v_head_185_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_206_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___x_194_; lean_object* v___x_196_; 
v___x_194_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__0);
if (v_isShared_193_ == 0)
{
lean_ctor_set_tag(v___x_192_, 7);
lean_ctor_set(v___x_192_, 1, v___x_194_);
lean_ctor_set(v___x_192_, 0, v_x_183_);
v___x_196_ = v___x_192_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v_x_183_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v___x_194_);
v___x_196_ = v_reuseFailAlloc_205_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_197_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__3, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__3_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__3);
if (v_isShared_189_ == 0)
{
lean_ctor_set_tag(v___x_188_, 7);
lean_ctor_set(v___x_188_, 1, v___x_197_);
lean_ctor_set(v___x_188_, 0, v___x_196_);
v___x_199_ = v___x_188_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v___x_196_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v___x_197_);
v___x_199_ = v_reuseFailAlloc_204_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_200_ = l_Lean_MessageData_ofSyntax(v_before_190_);
v___x_201_ = l_Lean_indentD(v___x_200_);
v___x_202_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_199_);
lean_ctor_set(v___x_202_, 1, v___x_201_);
v_x_183_ = v___x_202_;
v_x_184_ = v_tail_186_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__3(lean_object* v_opts_209_, lean_object* v_opt_210_){
_start:
{
lean_object* v_name_211_; lean_object* v_defValue_212_; lean_object* v_map_213_; lean_object* v___x_214_; 
v_name_211_ = lean_ctor_get(v_opt_210_, 0);
v_defValue_212_ = lean_ctor_get(v_opt_210_, 1);
v_map_213_ = lean_ctor_get(v_opts_209_, 0);
v___x_214_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_213_, v_name_211_);
if (lean_obj_tag(v___x_214_) == 0)
{
uint8_t v___x_215_; 
v___x_215_ = lean_unbox(v_defValue_212_);
return v___x_215_;
}
else
{
lean_object* v_val_216_; 
v_val_216_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_val_216_);
lean_dec_ref_known(v___x_214_, 1);
if (lean_obj_tag(v_val_216_) == 1)
{
uint8_t v_v_217_; 
v_v_217_ = lean_ctor_get_uint8(v_val_216_, 0);
lean_dec_ref_known(v_val_216_, 0);
return v_v_217_;
}
else
{
uint8_t v___x_218_; 
lean_dec(v_val_216_);
v___x_218_ = lean_unbox(v_defValue_212_);
return v___x_218_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__3___boxed(lean_object* v_opts_219_, lean_object* v_opt_220_){
_start:
{
uint8_t v_res_221_; lean_object* v_r_222_; 
v_res_221_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__3(v_opts_219_, v_opt_220_);
lean_dec_ref(v_opt_220_);
lean_dec_ref(v_opts_219_);
v_r_222_ = lean_box(v_res_221_);
return v_r_222_;
}
}
static lean_object* _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__1));
v___x_227_ = l_Lean_MessageData_ofFormat(v___x_226_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(lean_object* v_msgData_228_, lean_object* v_macroStack_229_, lean_object* v___y_230_){
_start:
{
lean_object* v___x_232_; lean_object* v___x_233_; uint8_t v___x_234_; 
v___x_232_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_230_);
v___x_233_ = l_Lean_Elab_pp_macroStack;
v___x_234_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__3(v___x_232_, v___x_233_);
lean_dec_ref(v___x_232_);
if (v___x_234_ == 0)
{
lean_object* v___x_235_; 
lean_dec(v_macroStack_229_);
v___x_235_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_235_, 0, v_msgData_228_);
return v___x_235_;
}
else
{
if (lean_obj_tag(v_macroStack_229_) == 0)
{
lean_object* v___x_236_; 
v___x_236_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_236_, 0, v_msgData_228_);
return v___x_236_;
}
else
{
lean_object* v_head_237_; lean_object* v_after_238_; lean_object* v___x_240_; uint8_t v_isShared_241_; uint8_t v_isSharedCheck_253_; 
v_head_237_ = lean_ctor_get(v_macroStack_229_, 0);
lean_inc(v_head_237_);
v_after_238_ = lean_ctor_get(v_head_237_, 1);
v_isSharedCheck_253_ = !lean_is_exclusive(v_head_237_);
if (v_isSharedCheck_253_ == 0)
{
lean_object* v_unused_254_; 
v_unused_254_ = lean_ctor_get(v_head_237_, 0);
lean_dec(v_unused_254_);
v___x_240_ = v_head_237_;
v_isShared_241_ = v_isSharedCheck_253_;
goto v_resetjp_239_;
}
else
{
lean_inc(v_after_238_);
lean_dec(v_head_237_);
v___x_240_ = lean_box(0);
v_isShared_241_ = v_isSharedCheck_253_;
goto v_resetjp_239_;
}
v_resetjp_239_:
{
lean_object* v___x_242_; lean_object* v___x_244_; 
v___x_242_ = lean_obj_once(&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__0, &l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__0_once, _init_l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4___closed__0);
if (v_isShared_241_ == 0)
{
lean_ctor_set_tag(v___x_240_, 7);
lean_ctor_set(v___x_240_, 1, v___x_242_);
lean_ctor_set(v___x_240_, 0, v_msgData_228_);
v___x_244_ = v___x_240_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_msgData_228_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v___x_242_);
v___x_244_ = v_reuseFailAlloc_252_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v_msgData_249_; lean_object* v___x_250_; lean_object* v___x_251_; 
v___x_245_ = lean_obj_once(&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2, &l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2_once, _init_l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___closed__2);
v___x_246_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_246_, 0, v___x_244_);
lean_ctor_set(v___x_246_, 1, v___x_245_);
v___x_247_ = l_Lean_MessageData_ofSyntax(v_after_238_);
v___x_248_ = l_Lean_indentD(v___x_247_);
v_msgData_249_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_msgData_249_, 0, v___x_246_);
lean_ctor_set(v_msgData_249_, 1, v___x_248_);
v___x_250_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__4(v_msgData_249_, v_macroStack_229_);
v___x_251_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_251_, 0, v___x_250_);
return v___x_251_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg___boxed(lean_object* v_msgData_255_, lean_object* v_macroStack_256_, lean_object* v___y_257_, lean_object* v___y_258_){
_start:
{
lean_object* v_res_259_; 
v_res_259_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(v_msgData_255_, v_macroStack_256_, v___y_257_);
lean_dec_ref(v___y_257_);
return v_res_259_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(lean_object* v_msgData_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
lean_object* v___x_266_; lean_object* v_env_267_; uint8_t v___x_268_; lean_object* v_env_269_; lean_object* v___x_270_; lean_object* v_toCold_271_; lean_object* v_mctx_272_; lean_object* v_lctx_273_; lean_object* v_options_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_266_ = lean_st_ref_get(v___y_264_);
v_env_267_ = lean_ctor_get(v___x_266_, 0);
lean_inc_ref(v_env_267_);
lean_dec(v___x_266_);
v___x_268_ = 0;
v_env_269_ = l_Lean_Environment_setRecordingDeps(v_env_267_, v___x_268_);
v___x_270_ = lean_st_ref_get(v___y_262_);
v_toCold_271_ = lean_ctor_get(v___y_263_, 0);
v_mctx_272_ = lean_ctor_get(v___x_270_, 0);
lean_inc_ref(v_mctx_272_);
lean_dec(v___x_270_);
v_lctx_273_ = lean_ctor_get(v___y_261_, 2);
v_options_274_ = lean_ctor_get(v_toCold_271_, 2);
lean_inc_ref(v_options_274_);
lean_inc_ref(v_lctx_273_);
v___x_275_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_275_, 0, v_env_269_);
lean_ctor_set(v___x_275_, 1, v_mctx_272_);
lean_ctor_set(v___x_275_, 2, v_lctx_273_);
lean_ctor_set(v___x_275_, 3, v_options_274_);
v___x_276_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_276_, 0, v___x_275_);
lean_ctor_set(v___x_276_, 1, v_msgData_260_);
v___x_277_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_277_, 0, v___x_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0___boxed(lean_object* v_msgData_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_){
_start:
{
lean_object* v_res_284_; 
v_res_284_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v_msgData_278_, v___y_279_, v___y_280_, v___y_281_, v___y_282_);
lean_dec(v___y_282_);
lean_dec_ref(v___y_281_);
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(lean_object* v_msg_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
lean_object* v_ref_293_; lean_object* v_macroStack_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v_a_297_; lean_object* v___x_298_; lean_object* v_a_299_; lean_object* v___x_301_; uint8_t v_isShared_302_; uint8_t v_isSharedCheck_307_; 
v_ref_293_ = lean_ctor_get(v___y_290_, 2);
v_macroStack_294_ = lean_ctor_get(v___y_286_, 1);
v___x_295_ = l_Lean_Elab_getBetterRef(v_ref_293_, v_macroStack_294_);
v___x_296_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v_msg_285_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
v_a_297_ = lean_ctor_get(v___x_296_, 0);
lean_inc(v_a_297_);
lean_dec_ref(v___x_296_);
lean_inc(v_macroStack_294_);
v___x_298_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(v_a_297_, v_macroStack_294_, v___y_290_);
v_a_299_ = lean_ctor_get(v___x_298_, 0);
v_isSharedCheck_307_ = !lean_is_exclusive(v___x_298_);
if (v_isSharedCheck_307_ == 0)
{
v___x_301_ = v___x_298_;
v_isShared_302_ = v_isSharedCheck_307_;
goto v_resetjp_300_;
}
else
{
lean_inc(v_a_299_);
lean_dec(v___x_298_);
v___x_301_ = lean_box(0);
v_isShared_302_ = v_isSharedCheck_307_;
goto v_resetjp_300_;
}
v_resetjp_300_:
{
lean_object* v___x_303_; lean_object* v___x_305_; 
v___x_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_303_, 0, v___x_295_);
lean_ctor_set(v___x_303_, 1, v_a_299_);
if (v_isShared_302_ == 0)
{
lean_ctor_set_tag(v___x_301_, 1);
lean_ctor_set(v___x_301_, 0, v___x_303_);
v___x_305_ = v___x_301_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_303_);
v___x_305_ = v_reuseFailAlloc_306_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
return v___x_305_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg___boxed(lean_object* v_msg_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_){
_start:
{
lean_object* v_res_316_; 
v_res_316_ = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v_msg_308_, v___y_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_, v___y_314_);
lean_dec(v___y_314_);
lean_dec_ref(v___y_313_);
lean_dec(v___y_312_);
lean_dec_ref(v___y_311_);
lean_dec(v___y_310_);
lean_dec_ref(v___y_309_);
return v_res_316_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1(void){
_start:
{
lean_object* v___x_318_; lean_object* v___x_319_; 
v___x_318_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__0));
v___x_319_ = l_Lean_stringToMessageData(v___x_318_);
return v___x_319_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3(void){
_start:
{
lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_321_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__2));
v___x_322_ = l_Lean_stringToMessageData(v___x_321_);
return v___x_322_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(lean_object* v_as_323_, size_t v_sz_324_, size_t v_i_325_, lean_object* v_b_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_){
_start:
{
lean_object* v_a_335_; uint8_t v___x_339_; 
v___x_339_ = lean_usize_dec_lt(v_i_325_, v_sz_324_);
if (v___x_339_ == 0)
{
lean_object* v___x_340_; 
v___x_340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_340_, 0, v_b_326_);
return v___x_340_;
}
else
{
lean_object* v_array_341_; lean_object* v_start_342_; lean_object* v_stop_343_; uint8_t v___x_344_; 
v_array_341_ = lean_ctor_get(v_b_326_, 0);
v_start_342_ = lean_ctor_get(v_b_326_, 1);
v_stop_343_ = lean_ctor_get(v_b_326_, 2);
v___x_344_ = lean_nat_dec_lt(v_start_342_, v_stop_343_);
if (v___x_344_ == 0)
{
lean_object* v___x_345_; 
v___x_345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_345_, 0, v_b_326_);
return v___x_345_;
}
else
{
lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_374_; 
lean_inc(v_stop_343_);
lean_inc(v_start_342_);
lean_inc_ref(v_array_341_);
v_isSharedCheck_374_ = !lean_is_exclusive(v_b_326_);
if (v_isSharedCheck_374_ == 0)
{
lean_object* v_unused_375_; lean_object* v_unused_376_; lean_object* v_unused_377_; 
v_unused_375_ = lean_ctor_get(v_b_326_, 2);
lean_dec(v_unused_375_);
v_unused_376_ = lean_ctor_get(v_b_326_, 1);
lean_dec(v_unused_376_);
v_unused_377_ = lean_ctor_get(v_b_326_, 0);
lean_dec(v_unused_377_);
v___x_347_ = v_b_326_;
v_isShared_348_ = v_isSharedCheck_374_;
goto v_resetjp_346_;
}
else
{
lean_dec(v_b_326_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_374_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v_a_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_354_; 
v_a_349_ = lean_array_uget_borrowed(v_as_323_, v_i_325_);
v___x_350_ = lean_array_fget(v_array_341_, v_start_342_);
v___x_351_ = lean_unsigned_to_nat(1u);
v___x_352_ = lean_nat_add(v_start_342_, v___x_351_);
lean_dec(v_start_342_);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 1, v___x_352_);
v___x_354_ = v___x_347_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_373_; 
v_reuseFailAlloc_373_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_373_, 0, v_array_341_);
lean_ctor_set(v_reuseFailAlloc_373_, 1, v___x_352_);
lean_ctor_set(v_reuseFailAlloc_373_, 2, v_stop_343_);
v___x_354_ = v_reuseFailAlloc_373_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
lean_object* v___x_355_; lean_object* v___x_356_; uint8_t v___x_357_; 
v___x_355_ = lean_array_get_size(v_a_349_);
v___x_356_ = lean_unsigned_to_nat(0u);
v___x_357_ = lean_nat_dec_eq(v___x_355_, v___x_356_);
if (v___x_357_ == 0)
{
lean_dec(v___x_350_);
v_a_335_ = v___x_354_;
goto v___jp_334_;
}
else
{
lean_object* v_declName_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v_declName_358_ = lean_ctor_get(v___x_350_, 3);
lean_inc(v_declName_358_);
lean_dec(v___x_350_);
v___x_359_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__1);
v___x_360_ = l_Lean_MessageData_ofName(v_declName_358_);
v___x_361_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_359_);
lean_ctor_set(v___x_361_, 1, v___x_360_);
v___x_362_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___closed__3);
v___x_363_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_363_, 0, v___x_361_);
lean_ctor_set(v___x_363_, 1, v___x_362_);
v___x_364_ = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v___x_363_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_);
if (lean_obj_tag(v___x_364_) == 0)
{
lean_dec_ref_known(v___x_364_, 1);
v_a_335_ = v___x_354_;
goto v___jp_334_;
}
else
{
lean_object* v_a_365_; lean_object* v___x_367_; uint8_t v_isShared_368_; uint8_t v_isSharedCheck_372_; 
lean_dec_ref(v___x_354_);
v_a_365_ = lean_ctor_get(v___x_364_, 0);
v_isSharedCheck_372_ = !lean_is_exclusive(v___x_364_);
if (v_isSharedCheck_372_ == 0)
{
v___x_367_ = v___x_364_;
v_isShared_368_ = v_isSharedCheck_372_;
goto v_resetjp_366_;
}
else
{
lean_inc(v_a_365_);
lean_dec(v___x_364_);
v___x_367_ = lean_box(0);
v_isShared_368_ = v_isSharedCheck_372_;
goto v_resetjp_366_;
}
v_resetjp_366_:
{
lean_object* v___x_370_; 
if (v_isShared_368_ == 0)
{
v___x_370_ = v___x_367_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v_a_365_);
v___x_370_ = v_reuseFailAlloc_371_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
return v___x_370_;
}
}
}
}
}
}
}
}
v___jp_334_:
{
size_t v___x_336_; size_t v___x_337_; 
v___x_336_ = ((size_t)1ULL);
v___x_337_ = lean_usize_add(v_i_325_, v___x_336_);
v_i_325_ = v___x_337_;
v_b_326_ = v_a_335_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5___boxed(lean_object* v_as_378_, lean_object* v_sz_379_, lean_object* v_i_380_, lean_object* v_b_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_){
_start:
{
size_t v_sz_boxed_389_; size_t v_i_boxed_390_; lean_object* v_res_391_; 
v_sz_boxed_389_ = lean_unbox_usize(v_sz_379_);
lean_dec(v_sz_379_);
v_i_boxed_390_ = lean_unbox_usize(v_i_380_);
lean_dec(v_i_380_);
v_res_391_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(v_as_378_, v_sz_boxed_389_, v_i_boxed_390_, v_b_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec_ref(v_as_378_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(lean_object* v___x_392_, size_t v_sz_393_, size_t v_i_394_, lean_object* v_bs_395_, lean_object* v___y_396_, lean_object* v___y_397_){
_start:
{
uint8_t v___x_399_; 
v___x_399_ = lean_usize_dec_lt(v_i_394_, v_sz_393_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; 
lean_dec_ref(v___x_392_);
v___x_400_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_400_, 0, v_bs_395_);
return v___x_400_;
}
else
{
lean_object* v_v_401_; lean_object* v_ref_402_; uint8_t v_kind_403_; lean_object* v_levelParams_404_; lean_object* v_modifiers_405_; lean_object* v_declName_406_; lean_object* v_binders_407_; lean_object* v_numSectionVars_408_; lean_object* v_type_409_; lean_object* v_value_410_; lean_object* v_termination_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_434_; 
v_v_401_ = lean_array_uget(v_bs_395_, v_i_394_);
v_ref_402_ = lean_ctor_get(v_v_401_, 0);
v_kind_403_ = lean_ctor_get_uint8(v_v_401_, sizeof(void*)*9);
v_levelParams_404_ = lean_ctor_get(v_v_401_, 1);
v_modifiers_405_ = lean_ctor_get(v_v_401_, 2);
v_declName_406_ = lean_ctor_get(v_v_401_, 3);
v_binders_407_ = lean_ctor_get(v_v_401_, 4);
v_numSectionVars_408_ = lean_ctor_get(v_v_401_, 5);
v_type_409_ = lean_ctor_get(v_v_401_, 6);
v_value_410_ = lean_ctor_get(v_v_401_, 7);
v_termination_411_ = lean_ctor_get(v_v_401_, 8);
v_isSharedCheck_434_ = !lean_is_exclusive(v_v_401_);
if (v_isSharedCheck_434_ == 0)
{
v___x_413_ = v_v_401_;
v_isShared_414_ = v_isSharedCheck_434_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_termination_411_);
lean_inc(v_value_410_);
lean_inc(v_type_409_);
lean_inc(v_numSectionVars_408_);
lean_inc(v_binders_407_);
lean_inc(v_declName_406_);
lean_inc(v_modifiers_405_);
lean_inc(v_levelParams_404_);
lean_inc(v_ref_402_);
lean_dec(v_v_401_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_434_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v___x_415_; lean_object* v_bs_x27_416_; lean_object* v___x_417_; 
v___x_415_ = lean_unsigned_to_nat(0u);
v_bs_x27_416_ = lean_array_uset(v_bs_395_, v_i_394_, v___x_415_);
lean_inc_ref(v___x_392_);
v___x_417_ = l_Lean_Meta_unfoldIfArgIsAppOf(v___x_392_, v_value_410_, v___y_396_, v___y_397_);
if (lean_obj_tag(v___x_417_) == 0)
{
lean_object* v_a_418_; lean_object* v___x_420_; 
v_a_418_ = lean_ctor_get(v___x_417_, 0);
lean_inc(v_a_418_);
lean_dec_ref_known(v___x_417_, 1);
if (v_isShared_414_ == 0)
{
lean_ctor_set(v___x_413_, 7, v_a_418_);
v___x_420_ = v___x_413_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v_ref_402_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_levelParams_404_);
lean_ctor_set(v_reuseFailAlloc_425_, 2, v_modifiers_405_);
lean_ctor_set(v_reuseFailAlloc_425_, 3, v_declName_406_);
lean_ctor_set(v_reuseFailAlloc_425_, 4, v_binders_407_);
lean_ctor_set(v_reuseFailAlloc_425_, 5, v_numSectionVars_408_);
lean_ctor_set(v_reuseFailAlloc_425_, 6, v_type_409_);
lean_ctor_set(v_reuseFailAlloc_425_, 7, v_a_418_);
lean_ctor_set(v_reuseFailAlloc_425_, 8, v_termination_411_);
lean_ctor_set_uint8(v_reuseFailAlloc_425_, sizeof(void*)*9, v_kind_403_);
v___x_420_ = v_reuseFailAlloc_425_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
size_t v___x_421_; size_t v___x_422_; lean_object* v___x_423_; 
v___x_421_ = ((size_t)1ULL);
v___x_422_ = lean_usize_add(v_i_394_, v___x_421_);
v___x_423_ = lean_array_uset(v_bs_x27_416_, v_i_394_, v___x_420_);
v_i_394_ = v___x_422_;
v_bs_395_ = v___x_423_;
goto _start;
}
}
else
{
lean_object* v_a_426_; lean_object* v___x_428_; uint8_t v_isShared_429_; uint8_t v_isSharedCheck_433_; 
lean_dec_ref(v_bs_x27_416_);
lean_del_object(v___x_413_);
lean_dec_ref(v_termination_411_);
lean_dec_ref(v_type_409_);
lean_dec(v_numSectionVars_408_);
lean_dec(v_binders_407_);
lean_dec(v_declName_406_);
lean_dec_ref(v_modifiers_405_);
lean_dec(v_levelParams_404_);
lean_dec(v_ref_402_);
lean_dec_ref(v___x_392_);
v_a_426_ = lean_ctor_get(v___x_417_, 0);
v_isSharedCheck_433_ = !lean_is_exclusive(v___x_417_);
if (v_isSharedCheck_433_ == 0)
{
v___x_428_ = v___x_417_;
v_isShared_429_ = v_isSharedCheck_433_;
goto v_resetjp_427_;
}
else
{
lean_inc(v_a_426_);
lean_dec(v___x_417_);
v___x_428_ = lean_box(0);
v_isShared_429_ = v_isSharedCheck_433_;
goto v_resetjp_427_;
}
v_resetjp_427_:
{
lean_object* v___x_431_; 
if (v_isShared_429_ == 0)
{
v___x_431_ = v___x_428_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v_a_426_);
v___x_431_ = v_reuseFailAlloc_432_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
return v___x_431_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg___boxed(lean_object* v___x_435_, lean_object* v_sz_436_, lean_object* v_i_437_, lean_object* v_bs_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_){
_start:
{
size_t v_sz_boxed_442_; size_t v_i_boxed_443_; lean_object* v_res_444_; 
v_sz_boxed_442_ = lean_unbox_usize(v_sz_436_);
lean_dec(v_sz_436_);
v_i_boxed_443_ = lean_unbox_usize(v_i_437_);
lean_dec(v_i_437_);
v_res_444_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(v___x_435_, v_sz_boxed_442_, v_i_boxed_443_, v_bs_438_, v___y_439_, v___y_440_);
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__0(lean_object* v_a_445_, size_t v_sz_446_, size_t v___x_447_, lean_object* v___x_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(v_a_445_, v_sz_446_, v___x_447_, v___x_448_, v___y_453_, v___y_454_);
if (lean_obj_tag(v___x_456_) == 0)
{
lean_object* v___x_457_; 
lean_dec_ref_known(v___x_456_, 1);
lean_inc_ref(v_a_445_);
v___x_457_ = l_Lean_Elab_getFixedParamPerms(v_a_445_, v___y_451_, v___y_452_, v___y_453_, v___y_454_);
if (lean_obj_tag(v___x_457_) == 0)
{
lean_object* v_a_458_; lean_object* v___x_459_; 
v_a_458_ = lean_ctor_get(v___x_457_, 0);
lean_inc_n(v_a_458_, 2);
lean_dec_ref_known(v___x_457_, 1);
lean_inc_ref(v_a_445_);
v___x_459_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(v_a_458_, v_sz_446_, v___x_447_, v_a_445_, v___y_451_, v___y_452_, v___y_453_, v___y_454_);
if (lean_obj_tag(v___x_459_) == 0)
{
lean_object* v_a_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; size_t v_sz_464_; lean_object* v___x_465_; 
v_a_460_ = lean_ctor_get(v___x_459_, 0);
lean_inc(v_a_460_);
lean_dec_ref_known(v___x_459_, 1);
v___x_461_ = lean_unsigned_to_nat(0u);
v___x_462_ = lean_array_get_size(v_a_445_);
lean_inc_ref(v_a_445_);
v___x_463_ = l_Array_toSubarray___redArg(v_a_445_, v___x_461_, v___x_462_);
v_sz_464_ = lean_array_size(v_a_460_);
v___x_465_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__5(v_a_460_, v_sz_464_, v___x_447_, v___x_463_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_);
if (lean_obj_tag(v___x_465_) == 0)
{
lean_object* v___x_466_; lean_object* v___x_467_; 
lean_dec_ref_known(v___x_465_, 1);
lean_inc_ref(v_a_445_);
v___x_466_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__6(v_sz_446_, v___x_447_, v_a_445_);
v___x_467_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(v___x_466_, v_sz_446_, v___x_447_, v_a_445_, v___y_453_, v___y_454_);
if (lean_obj_tag(v___x_467_) == 0)
{
lean_object* v_a_468_; lean_object* v___x_469_; 
v_a_468_ = lean_ctor_get(v___x_467_, 0);
lean_inc(v_a_468_);
lean_dec_ref_known(v___x_467_, 1);
lean_inc(v_a_460_);
lean_inc(v_a_458_);
v___x_469_ = l_Lean_Elab_WF_packMutual(v_a_458_, v_a_460_, v_a_468_, v___y_451_, v___y_452_, v___y_453_, v___y_454_);
if (lean_obj_tag(v___x_469_) == 0)
{
lean_object* v_a_470_; lean_object* v___x_472_; uint8_t v_isShared_473_; uint8_t v_isSharedCheck_479_; 
v_a_470_ = lean_ctor_get(v___x_469_, 0);
v_isSharedCheck_479_ = !lean_is_exclusive(v___x_469_);
if (v_isSharedCheck_479_ == 0)
{
v___x_472_ = v___x_469_;
v_isShared_473_ = v_isSharedCheck_479_;
goto v_resetjp_471_;
}
else
{
lean_inc(v_a_470_);
lean_dec(v___x_469_);
v___x_472_ = lean_box(0);
v_isShared_473_ = v_isSharedCheck_479_;
goto v_resetjp_471_;
}
v_resetjp_471_:
{
lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_477_; 
v___x_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_474_, 0, v_a_460_);
lean_ctor_set(v___x_474_, 1, v_a_470_);
v___x_475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_475_, 0, v_a_458_);
lean_ctor_set(v___x_475_, 1, v___x_474_);
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 0, v___x_475_);
v___x_477_ = v___x_472_;
goto v_reusejp_476_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v___x_475_);
v___x_477_ = v_reuseFailAlloc_478_;
goto v_reusejp_476_;
}
v_reusejp_476_:
{
return v___x_477_;
}
}
}
else
{
lean_object* v_a_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_487_; 
lean_dec(v_a_460_);
lean_dec(v_a_458_);
v_a_480_ = lean_ctor_get(v___x_469_, 0);
v_isSharedCheck_487_ = !lean_is_exclusive(v___x_469_);
if (v_isSharedCheck_487_ == 0)
{
v___x_482_ = v___x_469_;
v_isShared_483_ = v_isSharedCheck_487_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_a_480_);
lean_dec(v___x_469_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_487_;
goto v_resetjp_481_;
}
v_resetjp_481_:
{
lean_object* v___x_485_; 
if (v_isShared_483_ == 0)
{
v___x_485_ = v___x_482_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_486_; 
v_reuseFailAlloc_486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_486_, 0, v_a_480_);
v___x_485_ = v_reuseFailAlloc_486_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
return v___x_485_;
}
}
}
}
else
{
lean_object* v_a_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_495_; 
lean_dec(v_a_460_);
lean_dec(v_a_458_);
v_a_488_ = lean_ctor_get(v___x_467_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v___x_467_);
if (v_isSharedCheck_495_ == 0)
{
v___x_490_ = v___x_467_;
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_a_488_);
lean_dec(v___x_467_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_495_;
goto v_resetjp_489_;
}
v_resetjp_489_:
{
lean_object* v___x_493_; 
if (v_isShared_491_ == 0)
{
v___x_493_ = v___x_490_;
goto v_reusejp_492_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_a_488_);
v___x_493_ = v_reuseFailAlloc_494_;
goto v_reusejp_492_;
}
v_reusejp_492_:
{
return v___x_493_;
}
}
}
}
else
{
lean_object* v_a_496_; lean_object* v___x_498_; uint8_t v_isShared_499_; uint8_t v_isSharedCheck_503_; 
lean_dec(v_a_460_);
lean_dec(v_a_458_);
lean_dec_ref(v_a_445_);
v_a_496_ = lean_ctor_get(v___x_465_, 0);
v_isSharedCheck_503_ = !lean_is_exclusive(v___x_465_);
if (v_isSharedCheck_503_ == 0)
{
v___x_498_ = v___x_465_;
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
else
{
lean_inc(v_a_496_);
lean_dec(v___x_465_);
v___x_498_ = lean_box(0);
v_isShared_499_ = v_isSharedCheck_503_;
goto v_resetjp_497_;
}
v_resetjp_497_:
{
lean_object* v___x_501_; 
if (v_isShared_499_ == 0)
{
v___x_501_ = v___x_498_;
goto v_reusejp_500_;
}
else
{
lean_object* v_reuseFailAlloc_502_; 
v_reuseFailAlloc_502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_502_, 0, v_a_496_);
v___x_501_ = v_reuseFailAlloc_502_;
goto v_reusejp_500_;
}
v_reusejp_500_:
{
return v___x_501_;
}
}
}
}
else
{
lean_object* v_a_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_511_; 
lean_dec(v_a_458_);
lean_dec_ref(v_a_445_);
v_a_504_ = lean_ctor_get(v___x_459_, 0);
v_isSharedCheck_511_ = !lean_is_exclusive(v___x_459_);
if (v_isSharedCheck_511_ == 0)
{
v___x_506_ = v___x_459_;
v_isShared_507_ = v_isSharedCheck_511_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_a_504_);
lean_dec(v___x_459_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_511_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v___x_509_; 
if (v_isShared_507_ == 0)
{
v___x_509_ = v___x_506_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v_a_504_);
v___x_509_ = v_reuseFailAlloc_510_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
return v___x_509_;
}
}
}
}
else
{
lean_object* v_a_512_; lean_object* v___x_514_; uint8_t v_isShared_515_; uint8_t v_isSharedCheck_519_; 
lean_dec_ref(v_a_445_);
v_a_512_ = lean_ctor_get(v___x_457_, 0);
v_isSharedCheck_519_ = !lean_is_exclusive(v___x_457_);
if (v_isSharedCheck_519_ == 0)
{
v___x_514_ = v___x_457_;
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_a_512_);
lean_dec(v___x_457_);
v___x_514_ = lean_box(0);
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
v_resetjp_513_:
{
lean_object* v___x_517_; 
if (v_isShared_515_ == 0)
{
v___x_517_ = v___x_514_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_518_; 
v_reuseFailAlloc_518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_518_, 0, v_a_512_);
v___x_517_ = v_reuseFailAlloc_518_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
return v___x_517_;
}
}
}
}
else
{
lean_object* v_a_520_; lean_object* v___x_522_; uint8_t v_isShared_523_; uint8_t v_isSharedCheck_527_; 
lean_dec_ref(v_a_445_);
v_a_520_ = lean_ctor_get(v___x_456_, 0);
v_isSharedCheck_527_ = !lean_is_exclusive(v___x_456_);
if (v_isSharedCheck_527_ == 0)
{
v___x_522_ = v___x_456_;
v_isShared_523_ = v_isSharedCheck_527_;
goto v_resetjp_521_;
}
else
{
lean_inc(v_a_520_);
lean_dec(v___x_456_);
v___x_522_ = lean_box(0);
v_isShared_523_ = v_isSharedCheck_527_;
goto v_resetjp_521_;
}
v_resetjp_521_:
{
lean_object* v___x_525_; 
if (v_isShared_523_ == 0)
{
v___x_525_ = v___x_522_;
goto v_reusejp_524_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_a_520_);
v___x_525_ = v_reuseFailAlloc_526_;
goto v_reusejp_524_;
}
v_reusejp_524_:
{
return v___x_525_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__0___boxed(lean_object* v_a_528_, lean_object* v_sz_529_, lean_object* v___x_530_, lean_object* v___x_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_){
_start:
{
size_t v_sz_boxed_539_; size_t v___x_45067__boxed_540_; lean_object* v_res_541_; 
v_sz_boxed_539_ = lean_unbox_usize(v_sz_529_);
lean_dec(v_sz_529_);
v___x_45067__boxed_540_ = lean_unbox_usize(v___x_530_);
lean_dec(v___x_530_);
v_res_541_ = l_Lean_Elab_wfRecursion___lam__0(v_a_528_, v_sz_boxed_539_, v___x_45067__boxed_540_, v___x_531_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_);
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__1(lean_object* v_snd_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_){
_start:
{
lean_object* v___x_550_; 
lean_inc_ref(v_snd_542_);
v___x_550_ = l_Lean_Elab_addAsAxiom___redArg(v_snd_542_, v___y_547_, v___y_548_);
if (lean_obj_tag(v___x_550_) == 0)
{
lean_object* v_ref_551_; uint8_t v_kind_552_; lean_object* v_levelParams_553_; lean_object* v_modifiers_554_; lean_object* v_declName_555_; lean_object* v_binders_556_; lean_object* v_numSectionVars_557_; lean_object* v_type_558_; lean_object* v_value_559_; lean_object* v_termination_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_586_; 
lean_dec_ref_known(v___x_550_, 1);
v_ref_551_ = lean_ctor_get(v_snd_542_, 0);
v_kind_552_ = lean_ctor_get_uint8(v_snd_542_, sizeof(void*)*9);
v_levelParams_553_ = lean_ctor_get(v_snd_542_, 1);
v_modifiers_554_ = lean_ctor_get(v_snd_542_, 2);
v_declName_555_ = lean_ctor_get(v_snd_542_, 3);
v_binders_556_ = lean_ctor_get(v_snd_542_, 4);
v_numSectionVars_557_ = lean_ctor_get(v_snd_542_, 5);
v_type_558_ = lean_ctor_get(v_snd_542_, 6);
v_value_559_ = lean_ctor_get(v_snd_542_, 7);
v_termination_560_ = lean_ctor_get(v_snd_542_, 8);
v_isSharedCheck_586_ = !lean_is_exclusive(v_snd_542_);
if (v_isSharedCheck_586_ == 0)
{
v___x_562_ = v_snd_542_;
v_isShared_563_ = v_isSharedCheck_586_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_termination_560_);
lean_inc(v_value_559_);
lean_inc(v_type_558_);
lean_inc(v_numSectionVars_557_);
lean_inc(v_binders_556_);
lean_inc(v_declName_555_);
lean_inc(v_modifiers_554_);
lean_inc(v_levelParams_553_);
lean_inc(v_ref_551_);
lean_dec(v_snd_542_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_586_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v___x_564_; 
v___x_564_ = l_Lean_Elab_WF_preprocess(v_value_559_, v___y_545_, v___y_546_, v___y_547_, v___y_548_);
if (lean_obj_tag(v___x_564_) == 0)
{
lean_object* v_a_565_; lean_object* v___x_567_; uint8_t v_isShared_568_; uint8_t v_isSharedCheck_577_; 
v_a_565_ = lean_ctor_get(v___x_564_, 0);
v_isSharedCheck_577_ = !lean_is_exclusive(v___x_564_);
if (v_isSharedCheck_577_ == 0)
{
v___x_567_ = v___x_564_;
v_isShared_568_ = v_isSharedCheck_577_;
goto v_resetjp_566_;
}
else
{
lean_inc(v_a_565_);
lean_dec(v___x_564_);
v___x_567_ = lean_box(0);
v_isShared_568_ = v_isSharedCheck_577_;
goto v_resetjp_566_;
}
v_resetjp_566_:
{
lean_object* v_expr_569_; lean_object* v___x_571_; 
v_expr_569_ = lean_ctor_get(v_a_565_, 0);
lean_inc_ref(v_expr_569_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 7, v_expr_569_);
v___x_571_ = v___x_562_;
goto v_reusejp_570_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v_ref_551_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v_levelParams_553_);
lean_ctor_set(v_reuseFailAlloc_576_, 2, v_modifiers_554_);
lean_ctor_set(v_reuseFailAlloc_576_, 3, v_declName_555_);
lean_ctor_set(v_reuseFailAlloc_576_, 4, v_binders_556_);
lean_ctor_set(v_reuseFailAlloc_576_, 5, v_numSectionVars_557_);
lean_ctor_set(v_reuseFailAlloc_576_, 6, v_type_558_);
lean_ctor_set(v_reuseFailAlloc_576_, 7, v_expr_569_);
lean_ctor_set(v_reuseFailAlloc_576_, 8, v_termination_560_);
lean_ctor_set_uint8(v_reuseFailAlloc_576_, sizeof(void*)*9, v_kind_552_);
v___x_571_ = v_reuseFailAlloc_576_;
goto v_reusejp_570_;
}
v_reusejp_570_:
{
lean_object* v___x_572_; lean_object* v___x_574_; 
v___x_572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
lean_ctor_set(v___x_572_, 1, v_a_565_);
if (v_isShared_568_ == 0)
{
lean_ctor_set(v___x_567_, 0, v___x_572_);
v___x_574_ = v___x_567_;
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
lean_object* v_a_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_585_; 
lean_del_object(v___x_562_);
lean_dec_ref(v_termination_560_);
lean_dec_ref(v_type_558_);
lean_dec(v_numSectionVars_557_);
lean_dec(v_binders_556_);
lean_dec(v_declName_555_);
lean_dec_ref(v_modifiers_554_);
lean_dec(v_levelParams_553_);
lean_dec(v_ref_551_);
v_a_578_ = lean_ctor_get(v___x_564_, 0);
v_isSharedCheck_585_ = !lean_is_exclusive(v___x_564_);
if (v_isSharedCheck_585_ == 0)
{
v___x_580_ = v___x_564_;
v_isShared_581_ = v_isSharedCheck_585_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_a_578_);
lean_dec(v___x_564_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_585_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
lean_object* v___x_583_; 
if (v_isShared_581_ == 0)
{
v___x_583_ = v___x_580_;
goto v_reusejp_582_;
}
else
{
lean_object* v_reuseFailAlloc_584_; 
v_reuseFailAlloc_584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_584_, 0, v_a_578_);
v___x_583_ = v_reuseFailAlloc_584_;
goto v_reusejp_582_;
}
v_reusejp_582_:
{
return v___x_583_;
}
}
}
}
}
else
{
lean_object* v_a_587_; lean_object* v___x_589_; uint8_t v_isShared_590_; uint8_t v_isSharedCheck_594_; 
lean_dec_ref(v_snd_542_);
v_a_587_ = lean_ctor_get(v___x_550_, 0);
v_isSharedCheck_594_ = !lean_is_exclusive(v___x_550_);
if (v_isSharedCheck_594_ == 0)
{
v___x_589_ = v___x_550_;
v_isShared_590_ = v_isSharedCheck_594_;
goto v_resetjp_588_;
}
else
{
lean_inc(v_a_587_);
lean_dec(v___x_550_);
v___x_589_ = lean_box(0);
v_isShared_590_ = v_isSharedCheck_594_;
goto v_resetjp_588_;
}
v_resetjp_588_:
{
lean_object* v___x_592_; 
if (v_isShared_590_ == 0)
{
v___x_592_ = v___x_589_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_a_587_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__1___boxed(lean_object* v_snd_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = l_Lean_Elab_wfRecursion___lam__1(v_snd_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__2(lean_object* v___x_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
lean_object* v_toCold_615_; lean_object* v_options_616_; uint8_t v_hasTrace_617_; 
v_toCold_615_ = lean_ctor_get(v___y_612_, 0);
v_options_616_ = lean_ctor_get(v_toCold_615_, 2);
v_hasTrace_617_ = lean_ctor_get_uint8(v_options_616_, sizeof(void*)*1);
if (v_hasTrace_617_ == 0)
{
lean_object* v___x_618_; lean_object* v___x_619_; 
lean_dec(v___x_607_);
v___x_618_ = lean_box(v_hasTrace_617_);
v___x_619_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
return v___x_619_;
}
else
{
lean_object* v_inheritedTraceOptions_620_; lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; 
v_inheritedTraceOptions_620_ = lean_ctor_get(v_toCold_615_, 11);
v___x_621_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__2___closed__1));
v___x_622_ = l_Lean_Name_append(v___x_621_, v___x_607_);
v___x_623_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_620_, v_options_616_, v___x_622_);
lean_dec(v___x_622_);
v___x_624_ = lean_box(v___x_623_);
v___x_625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_625_, 0, v___x_624_);
return v___x_625_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__2___boxed(lean_object* v___x_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_){
_start:
{
lean_object* v_res_634_; 
v_res_634_ = l_Lean_Elab_wfRecursion___lam__2(v___x_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_);
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
lean_dec(v___y_628_);
lean_dec_ref(v___y_627_);
return v_res_634_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0(uint8_t v_suppressElabErrors_642_, lean_object* v_x_643_){
_start:
{
if (lean_obj_tag(v_x_643_) == 1)
{
lean_object* v_pre_644_; 
v_pre_644_ = lean_ctor_get(v_x_643_, 0);
switch(lean_obj_tag(v_pre_644_))
{
case 1:
{
lean_object* v_pre_645_; 
v_pre_645_ = lean_ctor_get(v_pre_644_, 0);
switch(lean_obj_tag(v_pre_645_))
{
case 0:
{
lean_object* v_str_646_; lean_object* v_str_647_; lean_object* v___x_648_; uint8_t v___x_649_; 
v_str_646_ = lean_ctor_get(v_x_643_, 1);
v_str_647_ = lean_ctor_get(v_pre_644_, 1);
v___x_648_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__0));
v___x_649_ = lean_string_dec_eq(v_str_647_, v___x_648_);
if (v___x_649_ == 0)
{
lean_object* v___x_650_; uint8_t v___x_651_; 
v___x_650_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__1));
v___x_651_ = lean_string_dec_eq(v_str_647_, v___x_650_);
if (v___x_651_ == 0)
{
return v___x_651_;
}
else
{
lean_object* v___x_652_; uint8_t v___x_653_; 
v___x_652_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__2));
v___x_653_ = lean_string_dec_eq(v_str_646_, v___x_652_);
if (v___x_653_ == 0)
{
return v___x_653_;
}
else
{
return v_suppressElabErrors_642_;
}
}
}
else
{
lean_object* v___x_654_; uint8_t v___x_655_; 
v___x_654_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__3));
v___x_655_ = lean_string_dec_eq(v_str_646_, v___x_654_);
if (v___x_655_ == 0)
{
return v___x_655_;
}
else
{
return v_suppressElabErrors_642_;
}
}
}
case 1:
{
lean_object* v_pre_656_; 
v_pre_656_ = lean_ctor_get(v_pre_645_, 0);
if (lean_obj_tag(v_pre_656_) == 0)
{
lean_object* v_str_657_; lean_object* v_str_658_; lean_object* v_str_659_; lean_object* v___x_660_; uint8_t v___x_661_; 
v_str_657_ = lean_ctor_get(v_x_643_, 1);
v_str_658_ = lean_ctor_get(v_pre_644_, 1);
v_str_659_ = lean_ctor_get(v_pre_645_, 1);
v___x_660_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__4));
v___x_661_ = lean_string_dec_eq(v_str_659_, v___x_660_);
if (v___x_661_ == 0)
{
return v___x_661_;
}
else
{
lean_object* v___x_662_; uint8_t v___x_663_; 
v___x_662_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__5));
v___x_663_ = lean_string_dec_eq(v_str_658_, v___x_662_);
if (v___x_663_ == 0)
{
return v___x_663_;
}
else
{
lean_object* v___x_664_; uint8_t v___x_665_; 
v___x_664_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___closed__6));
v___x_665_ = lean_string_dec_eq(v_str_657_, v___x_664_);
if (v___x_665_ == 0)
{
return v___x_665_;
}
else
{
return v_suppressElabErrors_642_;
}
}
}
}
else
{
uint8_t v___x_666_; 
v___x_666_ = 0;
return v___x_666_;
}
}
default: 
{
uint8_t v___x_667_; 
v___x_667_ = 0;
return v___x_667_;
}
}
}
case 0:
{
lean_object* v_str_668_; lean_object* v___x_669_; uint8_t v___x_670_; 
v_str_668_ = lean_ctor_get(v_x_643_, 1);
v___x_669_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__2___closed__0));
v___x_670_ = lean_string_dec_eq(v_str_668_, v___x_669_);
if (v___x_670_ == 0)
{
return v___x_670_;
}
else
{
return v_suppressElabErrors_642_;
}
}
default: 
{
uint8_t v___x_671_; 
v___x_671_ = 0;
return v___x_671_;
}
}
}
else
{
uint8_t v___x_672_; 
v___x_672_ = 0;
return v___x_672_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_673_, lean_object* v_x_674_){
_start:
{
uint8_t v_suppressElabErrors_boxed_675_; uint8_t v_res_676_; lean_object* v_r_677_; 
v_suppressElabErrors_boxed_675_ = lean_unbox(v_suppressElabErrors_673_);
v_res_676_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0(v_suppressElabErrors_boxed_675_, v_x_674_);
lean_dec(v_x_674_);
v_r_677_ = lean_box(v_res_676_);
return v_r_677_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg(lean_object* v_ref_679_, lean_object* v_msgData_680_, uint8_t v_severity_681_, uint8_t v_isSilent_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
lean_object* v___y_689_; uint8_t v___y_690_; lean_object* v___y_691_; lean_object* v___y_692_; lean_object* v___y_693_; lean_object* v___y_694_; uint8_t v___y_695_; lean_object* v_toCold_696_; lean_object* v___y_697_; lean_object* v___y_726_; lean_object* v___y_727_; uint8_t v___y_728_; uint8_t v___y_729_; lean_object* v___y_730_; lean_object* v___y_731_; uint8_t v___y_732_; lean_object* v___y_733_; lean_object* v___y_753_; uint8_t v___y_754_; lean_object* v___y_755_; uint8_t v___y_756_; lean_object* v___y_757_; uint8_t v___y_758_; lean_object* v___y_759_; uint8_t v___y_763_; uint8_t v___y_764_; uint8_t v___x_774_; uint8_t v___y_776_; uint8_t v___x_782_; 
v___x_774_ = 2;
v___x_782_ = l_Lean_instBEqMessageSeverity_beq(v_severity_681_, v___x_774_);
if (v___x_782_ == 0)
{
v___y_776_ = v___x_782_;
goto v___jp_775_;
}
else
{
uint8_t v___x_783_; 
lean_inc_ref(v_msgData_680_);
v___x_783_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_680_);
if (v___x_783_ == 0)
{
v___y_776_ = v___x_783_;
goto v___jp_775_;
}
else
{
lean_object* v___x_784_; lean_object* v___x_785_; 
lean_dec_ref(v_msgData_680_);
v___x_784_ = lean_box(0);
v___x_785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_785_, 0, v___x_784_);
return v___x_785_;
}
}
v___jp_688_:
{
lean_object* v_currNamespace_698_; lean_object* v_openDecls_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v_env_704_; lean_object* v_nextMacroScope_705_; lean_object* v_ngen_706_; lean_object* v_auxDeclNGen_707_; lean_object* v_traceState_708_; lean_object* v_cache_709_; lean_object* v_recordedDeps_710_; lean_object* v_messages_711_; lean_object* v_infoState_712_; lean_object* v_snapshotTasks_713_; lean_object* v___x_715_; uint8_t v_isShared_716_; uint8_t v_isSharedCheck_724_; 
v_currNamespace_698_ = lean_ctor_get(v_toCold_696_, 4);
v_openDecls_699_ = lean_ctor_get(v_toCold_696_, 5);
lean_inc(v_openDecls_699_);
lean_inc(v_currNamespace_698_);
v___x_700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_700_, 0, v_currNamespace_698_);
lean_ctor_set(v___x_700_, 1, v_openDecls_699_);
v___x_701_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_701_, 0, v___x_700_);
lean_ctor_set(v___x_701_, 1, v___y_694_);
lean_inc_ref(v___y_693_);
lean_inc_ref(v___y_692_);
v___x_702_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_702_, 0, v___y_692_);
lean_ctor_set(v___x_702_, 1, v___y_689_);
lean_ctor_set(v___x_702_, 2, v___y_691_);
lean_ctor_set(v___x_702_, 3, v___y_693_);
lean_ctor_set(v___x_702_, 4, v___x_701_);
lean_ctor_set_uint8(v___x_702_, sizeof(void*)*5, v___y_695_);
lean_ctor_set_uint8(v___x_702_, sizeof(void*)*5 + 1, v___y_690_);
lean_ctor_set_uint8(v___x_702_, sizeof(void*)*5 + 2, v_isSilent_682_);
v___x_703_ = lean_st_ref_take(v___y_697_);
v_env_704_ = lean_ctor_get(v___x_703_, 0);
v_nextMacroScope_705_ = lean_ctor_get(v___x_703_, 1);
v_ngen_706_ = lean_ctor_get(v___x_703_, 2);
v_auxDeclNGen_707_ = lean_ctor_get(v___x_703_, 3);
v_traceState_708_ = lean_ctor_get(v___x_703_, 4);
v_cache_709_ = lean_ctor_get(v___x_703_, 5);
v_recordedDeps_710_ = lean_ctor_get(v___x_703_, 6);
v_messages_711_ = lean_ctor_get(v___x_703_, 7);
v_infoState_712_ = lean_ctor_get(v___x_703_, 8);
v_snapshotTasks_713_ = lean_ctor_get(v___x_703_, 9);
v_isSharedCheck_724_ = !lean_is_exclusive(v___x_703_);
if (v_isSharedCheck_724_ == 0)
{
v___x_715_ = v___x_703_;
v_isShared_716_ = v_isSharedCheck_724_;
goto v_resetjp_714_;
}
else
{
lean_inc(v_snapshotTasks_713_);
lean_inc(v_infoState_712_);
lean_inc(v_messages_711_);
lean_inc(v_recordedDeps_710_);
lean_inc(v_cache_709_);
lean_inc(v_traceState_708_);
lean_inc(v_auxDeclNGen_707_);
lean_inc(v_ngen_706_);
lean_inc(v_nextMacroScope_705_);
lean_inc(v_env_704_);
lean_dec(v___x_703_);
v___x_715_ = lean_box(0);
v_isShared_716_ = v_isSharedCheck_724_;
goto v_resetjp_714_;
}
v_resetjp_714_:
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_720_; 
v___x_717_ = lean_box(0);
v___x_718_ = l_Lean_MessageLog_add(v___x_702_, v_messages_711_);
if (v_isShared_716_ == 0)
{
lean_ctor_set(v___x_715_, 7, v___x_718_);
v___x_720_ = v___x_715_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_env_704_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_nextMacroScope_705_);
lean_ctor_set(v_reuseFailAlloc_723_, 2, v_ngen_706_);
lean_ctor_set(v_reuseFailAlloc_723_, 3, v_auxDeclNGen_707_);
lean_ctor_set(v_reuseFailAlloc_723_, 4, v_traceState_708_);
lean_ctor_set(v_reuseFailAlloc_723_, 5, v_cache_709_);
lean_ctor_set(v_reuseFailAlloc_723_, 6, v_recordedDeps_710_);
lean_ctor_set(v_reuseFailAlloc_723_, 7, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_723_, 8, v_infoState_712_);
lean_ctor_set(v_reuseFailAlloc_723_, 9, v_snapshotTasks_713_);
v___x_720_ = v_reuseFailAlloc_723_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_721_ = lean_st_ref_put(v___y_697_, v___x_720_);
v___x_722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_722_, 0, v___x_717_);
return v___x_722_;
}
}
}
v___jp_725_:
{
lean_object* v_fileName_734_; lean_object* v_fileMap_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v_a_738_; lean_object* v___x_740_; uint8_t v_isShared_741_; uint8_t v_isSharedCheck_751_; 
v_fileName_734_ = lean_ctor_get(v___y_731_, 0);
v_fileMap_735_ = lean_ctor_get(v___y_731_, 1);
v___x_736_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_680_);
v___x_737_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v___x_736_, v___y_683_, v___y_684_, v___y_685_, v___y_686_);
v_a_738_ = lean_ctor_get(v___x_737_, 0);
v_isSharedCheck_751_ = !lean_is_exclusive(v___x_737_);
if (v_isSharedCheck_751_ == 0)
{
v___x_740_ = v___x_737_;
v_isShared_741_ = v_isSharedCheck_751_;
goto v_resetjp_739_;
}
else
{
lean_inc(v_a_738_);
lean_dec(v___x_737_);
v___x_740_ = lean_box(0);
v_isShared_741_ = v_isSharedCheck_751_;
goto v_resetjp_739_;
}
v_resetjp_739_:
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
lean_inc_ref_n(v_fileMap_735_, 2);
v___x_742_ = l_Lean_FileMap_toPosition(v_fileMap_735_, v___y_730_);
lean_dec(v___y_730_);
v___x_743_ = l_Lean_FileMap_toPosition(v_fileMap_735_, v___y_733_);
lean_dec(v___y_733_);
v___x_744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_744_, 0, v___x_743_);
v___x_745_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___closed__0));
if (v___y_729_ == 0)
{
lean_del_object(v___x_740_);
lean_dec_ref(v___y_726_);
v___y_689_ = v___x_742_;
v___y_690_ = v___y_728_;
v___y_691_ = v___x_744_;
v___y_692_ = v_fileName_734_;
v___y_693_ = v___x_745_;
v___y_694_ = v_a_738_;
v___y_695_ = v___y_732_;
v_toCold_696_ = v___y_727_;
v___y_697_ = v___y_686_;
goto v___jp_688_;
}
else
{
uint8_t v___x_746_; 
lean_inc(v_a_738_);
v___x_746_ = l_Lean_MessageData_hasTag(v___y_726_, v_a_738_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; lean_object* v___x_749_; 
lean_dec_ref_known(v___x_744_, 1);
lean_dec_ref(v___x_742_);
lean_dec(v_a_738_);
v___x_747_ = lean_box(0);
if (v_isShared_741_ == 0)
{
lean_ctor_set(v___x_740_, 0, v___x_747_);
v___x_749_ = v___x_740_;
goto v_reusejp_748_;
}
else
{
lean_object* v_reuseFailAlloc_750_; 
v_reuseFailAlloc_750_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_750_, 0, v___x_747_);
v___x_749_ = v_reuseFailAlloc_750_;
goto v_reusejp_748_;
}
v_reusejp_748_:
{
return v___x_749_;
}
}
else
{
lean_del_object(v___x_740_);
v___y_689_ = v___x_742_;
v___y_690_ = v___y_728_;
v___y_691_ = v___x_744_;
v___y_692_ = v_fileName_734_;
v___y_693_ = v___x_745_;
v___y_694_ = v_a_738_;
v___y_695_ = v___y_732_;
v_toCold_696_ = v___y_727_;
v___y_697_ = v___y_686_;
goto v___jp_688_;
}
}
}
}
v___jp_752_:
{
lean_object* v___x_760_; 
v___x_760_ = l_Lean_Syntax_getTailPos_x3f(v___y_757_, v___y_758_);
lean_dec(v___y_757_);
if (lean_obj_tag(v___x_760_) == 0)
{
lean_inc(v___y_759_);
v___y_726_ = v___y_753_;
v___y_727_ = v___y_755_;
v___y_728_ = v___y_756_;
v___y_729_ = v___y_754_;
v___y_730_ = v___y_759_;
v___y_731_ = v___y_755_;
v___y_732_ = v___y_758_;
v___y_733_ = v___y_759_;
goto v___jp_725_;
}
else
{
lean_object* v_val_761_; 
v_val_761_ = lean_ctor_get(v___x_760_, 0);
lean_inc(v_val_761_);
lean_dec_ref_known(v___x_760_, 1);
v___y_726_ = v___y_753_;
v___y_727_ = v___y_755_;
v___y_728_ = v___y_756_;
v___y_729_ = v___y_754_;
v___y_730_ = v___y_759_;
v___y_731_ = v___y_755_;
v___y_732_ = v___y_758_;
v___y_733_ = v_val_761_;
goto v___jp_725_;
}
}
v___jp_762_:
{
lean_object* v_toCold_765_; lean_object* v_ref_766_; uint8_t v_suppressElabErrors_767_; lean_object* v___x_768_; lean_object* v___f_769_; lean_object* v_ref_770_; lean_object* v___x_771_; 
v_toCold_765_ = lean_ctor_get(v___y_685_, 0);
v_ref_766_ = lean_ctor_get(v___y_685_, 2);
v_suppressElabErrors_767_ = lean_ctor_get_uint8(v___y_685_, sizeof(void*)*3 + 2);
v___x_768_ = lean_box(v_suppressElabErrors_767_);
v___f_769_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_769_, 0, v___x_768_);
v_ref_770_ = l_Lean_replaceRef(v_ref_679_, v_ref_766_);
v___x_771_ = l_Lean_Syntax_getPos_x3f(v_ref_770_, v___y_763_);
if (lean_obj_tag(v___x_771_) == 0)
{
lean_object* v___x_772_; 
v___x_772_ = lean_unsigned_to_nat(0u);
v___y_753_ = v___f_769_;
v___y_754_ = v_suppressElabErrors_767_;
v___y_755_ = v_toCold_765_;
v___y_756_ = v___y_764_;
v___y_757_ = v_ref_770_;
v___y_758_ = v___y_763_;
v___y_759_ = v___x_772_;
goto v___jp_752_;
}
else
{
lean_object* v_val_773_; 
v_val_773_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_val_773_);
lean_dec_ref_known(v___x_771_, 1);
v___y_753_ = v___f_769_;
v___y_754_ = v_suppressElabErrors_767_;
v___y_755_ = v_toCold_765_;
v___y_756_ = v___y_764_;
v___y_757_ = v_ref_770_;
v___y_758_ = v___y_763_;
v___y_759_ = v_val_773_;
goto v___jp_752_;
}
}
v___jp_775_:
{
uint8_t v___x_777_; uint8_t v___x_778_; 
v___x_777_ = 1;
v___x_778_ = l_Lean_instBEqMessageSeverity_beq(v_severity_681_, v___x_777_);
if (v___x_778_ == 0)
{
v___y_763_ = v___y_776_;
v___y_764_ = v_severity_681_;
goto v___jp_762_;
}
else
{
lean_object* v___x_779_; lean_object* v___x_780_; uint8_t v___x_781_; 
v___x_779_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_685_);
v___x_780_ = l_Lean_warningAsError;
v___x_781_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1_spec__3(v___x_779_, v___x_780_);
lean_dec_ref(v___x_779_);
if (v___x_781_ == 0)
{
v___y_763_ = v___y_776_;
v___y_764_ = v_severity_681_;
goto v___jp_762_;
}
else
{
v___y_763_ = v___y_776_;
v___y_764_ = v___x_774_;
goto v___jp_762_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___boxed(lean_object* v_ref_786_, lean_object* v_msgData_787_, lean_object* v_severity_788_, lean_object* v_isSilent_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
uint8_t v_severity_boxed_795_; uint8_t v_isSilent_boxed_796_; lean_object* v_res_797_; 
v_severity_boxed_795_ = lean_unbox(v_severity_788_);
v_isSilent_boxed_796_ = lean_unbox(v_isSilent_789_);
v_res_797_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg(v_ref_786_, v_msgData_787_, v_severity_boxed_795_, v_isSilent_boxed_796_, v___y_790_, v___y_791_, v___y_792_, v___y_793_);
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
lean_dec(v_ref_786_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13(lean_object* v_ref_798_, lean_object* v_msgData_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_){
_start:
{
uint8_t v___x_807_; uint8_t v___x_808_; lean_object* v___x_809_; 
v___x_807_ = 1;
v___x_808_ = 0;
v___x_809_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg(v_ref_798_, v_msgData_799_, v___x_807_, v___x_808_, v___y_802_, v___y_803_, v___y_804_, v___y_805_);
return v___x_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13___boxed(lean_object* v_ref_810_, lean_object* v_msgData_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13(v_ref_810_, v_msgData_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_);
lean_dec(v___y_817_);
lean_dec_ref(v___y_816_);
lean_dec(v___y_815_);
lean_dec_ref(v___y_814_);
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec(v_ref_810_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14(lean_object* v___x_828_, lean_object* v_as_829_, size_t v_i_830_, size_t v_stop_831_, lean_object* v_b_832_, lean_object* v___y_833_, lean_object* v___y_834_, lean_object* v___y_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_){
_start:
{
lean_object* v_a_841_; uint8_t v___x_845_; 
v___x_845_ = lean_usize_dec_eq(v_i_830_, v_stop_831_);
if (v___x_845_ == 0)
{
lean_object* v___x_846_; lean_object* v_name_847_; lean_object* v_stx_848_; uint8_t v___y_850_; lean_object* v___x_860_; uint8_t v___x_861_; 
v___x_846_ = lean_array_uget_borrowed(v_as_829_, v_i_830_);
v_name_847_ = lean_ctor_get(v___x_846_, 0);
v_stx_848_ = lean_ctor_get(v___x_846_, 1);
v___x_860_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__3));
v___x_861_ = lean_name_eq(v_name_847_, v___x_860_);
if (v___x_861_ == 0)
{
lean_object* v___x_862_; uint8_t v___x_863_; 
v___x_862_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__5));
v___x_863_ = lean_name_eq(v_name_847_, v___x_862_);
if (v___x_863_ == 0)
{
lean_object* v___x_864_; 
v___x_864_ = lean_box(0);
v_a_841_ = v___x_864_;
goto v___jp_840_;
}
else
{
v___y_850_ = v___x_863_;
goto v___jp_849_;
}
}
else
{
lean_object* v___x_865_; uint8_t v___x_866_; 
v___x_865_ = lean_unsigned_to_nat(0u);
v___x_866_ = lean_nat_dec_lt(v___x_865_, v___x_828_);
v___y_850_ = v___x_866_;
goto v___jp_849_;
}
v___jp_849_:
{
lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; 
v___x_851_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__0));
lean_inc(v_name_847_);
v___x_852_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_847_, v___y_850_);
v___x_853_ = lean_string_append(v___x_851_, v___x_852_);
lean_dec_ref(v___x_852_);
v___x_854_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___closed__1));
v___x_855_ = lean_string_append(v___x_853_, v___x_854_);
v___x_856_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_856_, 0, v___x_855_);
v___x_857_ = l_Lean_MessageData_ofFormat(v___x_856_);
v___x_858_ = l_Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13(v_stx_848_, v___x_857_, v___y_833_, v___y_834_, v___y_835_, v___y_836_, v___y_837_, v___y_838_);
if (lean_obj_tag(v___x_858_) == 0)
{
lean_object* v_a_859_; 
v_a_859_ = lean_ctor_get(v___x_858_, 0);
lean_inc(v_a_859_);
lean_dec_ref_known(v___x_858_, 1);
v_a_841_ = v_a_859_;
goto v___jp_840_;
}
else
{
return v___x_858_;
}
}
}
else
{
lean_object* v___x_867_; 
v___x_867_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_867_, 0, v_b_832_);
return v___x_867_;
}
v___jp_840_:
{
size_t v___x_842_; size_t v___x_843_; 
v___x_842_ = ((size_t)1ULL);
v___x_843_ = lean_usize_add(v_i_830_, v___x_842_);
v_i_830_ = v___x_843_;
v_b_832_ = v_a_841_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14___boxed(lean_object* v___x_868_, lean_object* v_as_869_, lean_object* v_i_870_, lean_object* v_stop_871_, lean_object* v_b_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_){
_start:
{
size_t v_i_boxed_880_; size_t v_stop_boxed_881_; lean_object* v_res_882_; 
v_i_boxed_880_ = lean_unbox_usize(v_i_870_);
lean_dec(v_i_870_);
v_stop_boxed_881_ = lean_unbox_usize(v_stop_871_);
lean_dec(v_stop_871_);
v_res_882_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14(v___x_868_, v_as_869_, v_i_boxed_880_, v_stop_boxed_881_, v_b_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
lean_dec(v___y_878_);
lean_dec_ref(v___y_877_);
lean_dec(v___y_876_);
lean_dec_ref(v___y_875_);
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec_ref(v_as_869_);
lean_dec(v___x_868_);
return v_res_882_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(lean_object* v___x_883_, lean_object* v_as_884_, size_t v_i_885_, size_t v_stop_886_, lean_object* v_b_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_){
_start:
{
lean_object* v_a_896_; uint8_t v___x_900_; 
v___x_900_ = lean_usize_dec_eq(v_i_885_, v_stop_886_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; lean_object* v_modifiers_902_; lean_object* v_attrs_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; uint8_t v___x_907_; 
v___x_901_ = lean_array_uget_borrowed(v_as_884_, v_i_885_);
v_modifiers_902_ = lean_ctor_get(v___x_901_, 2);
v_attrs_903_ = lean_ctor_get(v_modifiers_902_, 2);
v___x_904_ = lean_unsigned_to_nat(0u);
v___x_905_ = lean_array_get_size(v_attrs_903_);
v___x_906_ = lean_box(0);
v___x_907_ = lean_nat_dec_lt(v___x_904_, v___x_905_);
if (v___x_907_ == 0)
{
v_a_896_ = v___x_906_;
goto v___jp_895_;
}
else
{
size_t v___x_908_; size_t v___x_909_; lean_object* v___x_910_; 
v___x_908_ = ((size_t)0ULL);
v___x_909_ = lean_usize_of_nat(v___x_905_);
v___x_910_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__14(v___x_883_, v_attrs_903_, v___x_908_, v___x_909_, v___x_906_, v___y_888_, v___y_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_);
if (lean_obj_tag(v___x_910_) == 0)
{
lean_object* v_a_911_; 
v_a_911_ = lean_ctor_get(v___x_910_, 0);
lean_inc(v_a_911_);
lean_dec_ref_known(v___x_910_, 1);
v_a_896_ = v_a_911_;
goto v___jp_895_;
}
else
{
return v___x_910_;
}
}
}
else
{
lean_object* v___x_912_; 
v___x_912_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_912_, 0, v_b_887_);
return v___x_912_;
}
v___jp_895_:
{
size_t v___x_897_; size_t v___x_898_; 
v___x_897_ = ((size_t)1ULL);
v___x_898_ = lean_usize_add(v_i_885_, v___x_897_);
v_i_885_ = v___x_898_;
v_b_887_ = v_a_896_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15___boxed(lean_object* v___x_913_, lean_object* v_as_914_, lean_object* v_i_915_, lean_object* v_stop_916_, lean_object* v_b_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_){
_start:
{
size_t v_i_boxed_925_; size_t v_stop_boxed_926_; lean_object* v_res_927_; 
v_i_boxed_925_ = lean_unbox_usize(v_i_915_);
lean_dec(v_i_915_);
v_stop_boxed_926_ = lean_unbox_usize(v_stop_916_);
lean_dec(v_stop_916_);
v_res_927_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(v___x_913_, v_as_914_, v_i_boxed_925_, v_stop_boxed_926_, v_b_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_, v___y_923_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
lean_dec(v___y_921_);
lean_dec_ref(v___y_920_);
lean_dec(v___y_919_);
lean_dec_ref(v___y_918_);
lean_dec_ref(v_as_914_);
lean_dec(v___x_913_);
return v_res_927_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0(void){
_start:
{
lean_object* v___x_928_; 
v___x_928_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_928_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__1(void){
_start:
{
lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_929_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0);
v___x_930_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_930_, 0, v___x_929_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg(){
_start:
{
lean_object* v___x_932_; 
v___x_932_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__1);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___boxed(lean_object* v___dummy_933_){
_start:
{
lean_object* v_res_934_; 
v_res_934_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg();
return v_res_934_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_935_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg___closed__0);
v___x_936_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_936_, 0, v___x_935_);
return v___x_936_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1(void){
_start:
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_938_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_938_, 0, v___x_937_);
lean_ctor_set(v___x_938_, 1, v___x_937_);
return v___x_938_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2(void){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14___redArg();
return v___x_939_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3(void){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; 
v___x_940_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_941_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_941_, 0, v___x_940_);
lean_ctor_set(v___x_941_, 1, v___x_940_);
return v___x_941_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4(void){
_start:
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; 
v___x_942_ = lean_unsigned_to_nat(0u);
v___x_943_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_944_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_944_, 0, v___x_943_);
lean_ctor_set(v___x_944_, 1, v___x_943_);
lean_ctor_set(v___x_944_, 2, v___x_942_);
return v___x_944_;
}
}
static lean_object* _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5(void){
_start:
{
lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_945_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__4);
v___x_946_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__3);
v___x_947_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__0);
v___x_948_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
v___x_949_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_949_, 0, v___x_948_);
lean_ctor_set(v___x_949_, 1, v___x_947_);
lean_ctor_set(v___x_949_, 2, v___x_946_);
lean_ctor_set(v___x_949_, 3, v___x_947_);
lean_ctor_set(v___x_949_, 4, v___x_947_);
lean_ctor_set(v___x_949_, 5, v___x_947_);
lean_ctor_set(v___x_949_, 6, v___x_945_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(lean_object* v_env_950_, lean_object* v___y_951_, lean_object* v___y_952_){
_start:
{
lean_object* v___x_954_; lean_object* v_nextMacroScope_955_; lean_object* v_ngen_956_; lean_object* v_auxDeclNGen_957_; lean_object* v_traceState_958_; lean_object* v_recordedDeps_959_; lean_object* v_messages_960_; lean_object* v_infoState_961_; lean_object* v_snapshotTasks_962_; lean_object* v___x_964_; uint8_t v_isShared_965_; uint8_t v_isSharedCheck_988_; 
v___x_954_ = lean_st_ref_take(v___y_952_);
v_nextMacroScope_955_ = lean_ctor_get(v___x_954_, 1);
v_ngen_956_ = lean_ctor_get(v___x_954_, 2);
v_auxDeclNGen_957_ = lean_ctor_get(v___x_954_, 3);
v_traceState_958_ = lean_ctor_get(v___x_954_, 4);
v_recordedDeps_959_ = lean_ctor_get(v___x_954_, 6);
v_messages_960_ = lean_ctor_get(v___x_954_, 7);
v_infoState_961_ = lean_ctor_get(v___x_954_, 8);
v_snapshotTasks_962_ = lean_ctor_get(v___x_954_, 9);
v_isSharedCheck_988_ = !lean_is_exclusive(v___x_954_);
if (v_isSharedCheck_988_ == 0)
{
lean_object* v_unused_989_; lean_object* v_unused_990_; 
v_unused_989_ = lean_ctor_get(v___x_954_, 5);
lean_dec(v_unused_989_);
v_unused_990_ = lean_ctor_get(v___x_954_, 0);
lean_dec(v_unused_990_);
v___x_964_ = v___x_954_;
v_isShared_965_ = v_isSharedCheck_988_;
goto v_resetjp_963_;
}
else
{
lean_inc(v_snapshotTasks_962_);
lean_inc(v_infoState_961_);
lean_inc(v_messages_960_);
lean_inc(v_recordedDeps_959_);
lean_inc(v_traceState_958_);
lean_inc(v_auxDeclNGen_957_);
lean_inc(v_ngen_956_);
lean_inc(v_nextMacroScope_955_);
lean_dec(v___x_954_);
v___x_964_ = lean_box(0);
v_isShared_965_ = v_isSharedCheck_988_;
goto v_resetjp_963_;
}
v_resetjp_963_:
{
lean_object* v___x_966_; lean_object* v___x_968_; 
v___x_966_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1);
if (v_isShared_965_ == 0)
{
lean_ctor_set(v___x_964_, 5, v___x_966_);
lean_ctor_set(v___x_964_, 0, v_env_950_);
v___x_968_ = v___x_964_;
goto v_reusejp_967_;
}
else
{
lean_object* v_reuseFailAlloc_987_; 
v_reuseFailAlloc_987_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_987_, 0, v_env_950_);
lean_ctor_set(v_reuseFailAlloc_987_, 1, v_nextMacroScope_955_);
lean_ctor_set(v_reuseFailAlloc_987_, 2, v_ngen_956_);
lean_ctor_set(v_reuseFailAlloc_987_, 3, v_auxDeclNGen_957_);
lean_ctor_set(v_reuseFailAlloc_987_, 4, v_traceState_958_);
lean_ctor_set(v_reuseFailAlloc_987_, 5, v___x_966_);
lean_ctor_set(v_reuseFailAlloc_987_, 6, v_recordedDeps_959_);
lean_ctor_set(v_reuseFailAlloc_987_, 7, v_messages_960_);
lean_ctor_set(v_reuseFailAlloc_987_, 8, v_infoState_961_);
lean_ctor_set(v_reuseFailAlloc_987_, 9, v_snapshotTasks_962_);
v___x_968_ = v_reuseFailAlloc_987_;
goto v_reusejp_967_;
}
v_reusejp_967_:
{
lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v_mctx_971_; lean_object* v_zetaDeltaFVarIds_972_; lean_object* v_postponed_973_; lean_object* v_diag_974_; lean_object* v___x_976_; uint8_t v_isShared_977_; uint8_t v_isSharedCheck_985_; 
v___x_969_ = lean_st_ref_put(v___y_952_, v___x_968_);
v___x_970_ = lean_st_ref_take(v___y_951_);
v_mctx_971_ = lean_ctor_get(v___x_970_, 0);
v_zetaDeltaFVarIds_972_ = lean_ctor_get(v___x_970_, 2);
v_postponed_973_ = lean_ctor_get(v___x_970_, 3);
v_diag_974_ = lean_ctor_get(v___x_970_, 4);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_970_);
if (v_isSharedCheck_985_ == 0)
{
lean_object* v_unused_986_; 
v_unused_986_ = lean_ctor_get(v___x_970_, 1);
lean_dec(v_unused_986_);
v___x_976_ = v___x_970_;
v_isShared_977_ = v_isSharedCheck_985_;
goto v_resetjp_975_;
}
else
{
lean_inc(v_diag_974_);
lean_inc(v_postponed_973_);
lean_inc(v_zetaDeltaFVarIds_972_);
lean_inc(v_mctx_971_);
lean_dec(v___x_970_);
v___x_976_ = lean_box(0);
v_isShared_977_ = v_isSharedCheck_985_;
goto v_resetjp_975_;
}
v_resetjp_975_:
{
lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_981_; 
v___x_978_ = lean_box(0);
v___x_979_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5);
if (v_isShared_977_ == 0)
{
lean_ctor_set(v___x_976_, 1, v___x_979_);
v___x_981_ = v___x_976_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_984_; 
v_reuseFailAlloc_984_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_984_, 0, v_mctx_971_);
lean_ctor_set(v_reuseFailAlloc_984_, 1, v___x_979_);
lean_ctor_set(v_reuseFailAlloc_984_, 2, v_zetaDeltaFVarIds_972_);
lean_ctor_set(v_reuseFailAlloc_984_, 3, v_postponed_973_);
lean_ctor_set(v_reuseFailAlloc_984_, 4, v_diag_974_);
v___x_981_ = v_reuseFailAlloc_984_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
lean_object* v___x_982_; lean_object* v___x_983_; 
v___x_982_ = lean_st_ref_put(v___y_951_, v___x_981_);
v___x_983_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_983_, 0, v___x_978_);
return v___x_983_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___boxed(lean_object* v_env_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_){
_start:
{
lean_object* v_res_995_; 
v_res_995_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_991_, v___y_992_, v___y_993_);
lean_dec(v___y_993_);
lean_dec(v___y_992_);
return v_res_995_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(size_t v_sz_996_, size_t v_i_997_, lean_object* v_bs_998_){
_start:
{
uint8_t v___x_999_; 
v___x_999_ = lean_usize_dec_lt(v_i_997_, v_sz_996_);
if (v___x_999_ == 0)
{
return v_bs_998_;
}
else
{
lean_object* v_v_1000_; lean_object* v_termination_1001_; lean_object* v_decreasingBy_x3f_1002_; lean_object* v___x_1003_; lean_object* v_bs_x27_1004_; size_t v___x_1005_; size_t v___x_1006_; lean_object* v___x_1007_; 
v_v_1000_ = lean_array_uget_borrowed(v_bs_998_, v_i_997_);
v_termination_1001_ = lean_ctor_get(v_v_1000_, 8);
v_decreasingBy_x3f_1002_ = lean_ctor_get(v_termination_1001_, 4);
lean_inc(v_decreasingBy_x3f_1002_);
v___x_1003_ = lean_unsigned_to_nat(0u);
v_bs_x27_1004_ = lean_array_uset(v_bs_998_, v_i_997_, v___x_1003_);
v___x_1005_ = ((size_t)1ULL);
v___x_1006_ = lean_usize_add(v_i_997_, v___x_1005_);
v___x_1007_ = lean_array_uset(v_bs_x27_1004_, v_i_997_, v_decreasingBy_x3f_1002_);
v_i_997_ = v___x_1006_;
v_bs_998_ = v___x_1007_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11___boxed(lean_object* v_sz_1009_, lean_object* v_i_1010_, lean_object* v_bs_1011_){
_start:
{
size_t v_sz_boxed_1012_; size_t v_i_boxed_1013_; lean_object* v_res_1014_; 
v_sz_boxed_1012_ = lean_unbox_usize(v_sz_1009_);
lean_dec(v_sz_1009_);
v_i_boxed_1013_ = lean_unbox_usize(v_i_1010_);
lean_dec(v_i_1010_);
v_res_1014_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(v_sz_boxed_1012_, v_i_boxed_1013_, v_bs_1011_);
return v_res_1014_;
}
}
static double _init_l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___closed__0(void){
_start:
{
lean_object* v___x_1015_; double v___x_1016_; 
v___x_1015_ = lean_unsigned_to_nat(0u);
v___x_1016_ = lean_float_of_nat(v___x_1015_);
return v___x_1016_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg(lean_object* v_cls_1019_, lean_object* v_msg_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
lean_object* v_ref_1026_; lean_object* v___x_1027_; lean_object* v_a_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1073_; 
v_ref_1026_ = lean_ctor_get(v___y_1023_, 2);
v___x_1027_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__0(v_msg_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
v_a_1028_ = lean_ctor_get(v___x_1027_, 0);
v_isSharedCheck_1073_ = !lean_is_exclusive(v___x_1027_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1030_ = v___x_1027_;
v_isShared_1031_ = v_isSharedCheck_1073_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_a_1028_);
lean_dec(v___x_1027_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1073_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v___x_1032_; lean_object* v_traceState_1033_; lean_object* v_env_1034_; lean_object* v_nextMacroScope_1035_; lean_object* v_ngen_1036_; lean_object* v_auxDeclNGen_1037_; lean_object* v_cache_1038_; lean_object* v_recordedDeps_1039_; lean_object* v_messages_1040_; lean_object* v_infoState_1041_; lean_object* v_snapshotTasks_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1072_; 
v___x_1032_ = lean_st_ref_take(v___y_1024_);
v_traceState_1033_ = lean_ctor_get(v___x_1032_, 4);
v_env_1034_ = lean_ctor_get(v___x_1032_, 0);
v_nextMacroScope_1035_ = lean_ctor_get(v___x_1032_, 1);
v_ngen_1036_ = lean_ctor_get(v___x_1032_, 2);
v_auxDeclNGen_1037_ = lean_ctor_get(v___x_1032_, 3);
v_cache_1038_ = lean_ctor_get(v___x_1032_, 5);
v_recordedDeps_1039_ = lean_ctor_get(v___x_1032_, 6);
v_messages_1040_ = lean_ctor_get(v___x_1032_, 7);
v_infoState_1041_ = lean_ctor_get(v___x_1032_, 8);
v_snapshotTasks_1042_ = lean_ctor_get(v___x_1032_, 9);
v_isSharedCheck_1072_ = !lean_is_exclusive(v___x_1032_);
if (v_isSharedCheck_1072_ == 0)
{
v___x_1044_ = v___x_1032_;
v_isShared_1045_ = v_isSharedCheck_1072_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_snapshotTasks_1042_);
lean_inc(v_infoState_1041_);
lean_inc(v_messages_1040_);
lean_inc(v_recordedDeps_1039_);
lean_inc(v_cache_1038_);
lean_inc(v_traceState_1033_);
lean_inc(v_auxDeclNGen_1037_);
lean_inc(v_ngen_1036_);
lean_inc(v_nextMacroScope_1035_);
lean_inc(v_env_1034_);
lean_dec(v___x_1032_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1072_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
uint64_t v_tid_1046_; lean_object* v_traces_1047_; lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1071_; 
v_tid_1046_ = lean_ctor_get_uint64(v_traceState_1033_, sizeof(void*)*1);
v_traces_1047_ = lean_ctor_get(v_traceState_1033_, 0);
v_isSharedCheck_1071_ = !lean_is_exclusive(v_traceState_1033_);
if (v_isSharedCheck_1071_ == 0)
{
v___x_1049_ = v_traceState_1033_;
v_isShared_1050_ = v_isSharedCheck_1071_;
goto v_resetjp_1048_;
}
else
{
lean_inc(v_traces_1047_);
lean_dec(v_traceState_1033_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1071_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
lean_object* v___x_1051_; lean_object* v___x_1052_; double v___x_1053_; uint8_t v___x_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1062_; 
v___x_1051_ = lean_box(0);
v___x_1052_ = lean_box(0);
v___x_1053_ = lean_float_once(&l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___closed__0, &l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___closed__0_once, _init_l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___closed__0);
v___x_1054_ = 0;
v___x_1055_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg___closed__0));
v___x_1056_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1056_, 0, v_cls_1019_);
lean_ctor_set(v___x_1056_, 1, v___x_1052_);
lean_ctor_set(v___x_1056_, 2, v___x_1055_);
lean_ctor_set_float(v___x_1056_, sizeof(void*)*3, v___x_1053_);
lean_ctor_set_float(v___x_1056_, sizeof(void*)*3 + 8, v___x_1053_);
lean_ctor_set_uint8(v___x_1056_, sizeof(void*)*3 + 16, v___x_1054_);
v___x_1057_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___closed__1));
v___x_1058_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1058_, 0, v___x_1056_);
lean_ctor_set(v___x_1058_, 1, v_a_1028_);
lean_ctor_set(v___x_1058_, 2, v___x_1057_);
lean_inc(v_ref_1026_);
v___x_1059_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1059_, 0, v_ref_1026_);
lean_ctor_set(v___x_1059_, 1, v___x_1058_);
v___x_1060_ = l_Lean_PersistentArray_push___redArg(v_traces_1047_, v___x_1059_);
if (v_isShared_1050_ == 0)
{
lean_ctor_set(v___x_1049_, 0, v___x_1060_);
v___x_1062_ = v___x_1049_;
goto v_reusejp_1061_;
}
else
{
lean_object* v_reuseFailAlloc_1070_; 
v_reuseFailAlloc_1070_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1070_, 0, v___x_1060_);
lean_ctor_set_uint64(v_reuseFailAlloc_1070_, sizeof(void*)*1, v_tid_1046_);
v___x_1062_ = v_reuseFailAlloc_1070_;
goto v_reusejp_1061_;
}
v_reusejp_1061_:
{
lean_object* v___x_1064_; 
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 4, v___x_1062_);
v___x_1064_ = v___x_1044_;
goto v_reusejp_1063_;
}
else
{
lean_object* v_reuseFailAlloc_1069_; 
v_reuseFailAlloc_1069_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1069_, 0, v_env_1034_);
lean_ctor_set(v_reuseFailAlloc_1069_, 1, v_nextMacroScope_1035_);
lean_ctor_set(v_reuseFailAlloc_1069_, 2, v_ngen_1036_);
lean_ctor_set(v_reuseFailAlloc_1069_, 3, v_auxDeclNGen_1037_);
lean_ctor_set(v_reuseFailAlloc_1069_, 4, v___x_1062_);
lean_ctor_set(v_reuseFailAlloc_1069_, 5, v_cache_1038_);
lean_ctor_set(v_reuseFailAlloc_1069_, 6, v_recordedDeps_1039_);
lean_ctor_set(v_reuseFailAlloc_1069_, 7, v_messages_1040_);
lean_ctor_set(v_reuseFailAlloc_1069_, 8, v_infoState_1041_);
lean_ctor_set(v_reuseFailAlloc_1069_, 9, v_snapshotTasks_1042_);
v___x_1064_ = v_reuseFailAlloc_1069_;
goto v_reusejp_1063_;
}
v_reusejp_1063_:
{
lean_object* v___x_1065_; lean_object* v___x_1067_; 
v___x_1065_ = lean_st_ref_put(v___y_1024_, v___x_1064_);
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 0, v___x_1051_);
v___x_1067_ = v___x_1030_;
goto v_reusejp_1066_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v___x_1051_);
v___x_1067_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1066_;
}
v_reusejp_1066_:
{
return v___x_1067_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg___boxed(lean_object* v_cls_1074_, lean_object* v_msg_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
lean_object* v_res_1081_; 
v_res_1081_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg(v_cls_1074_, v_msg_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_);
lean_dec(v___y_1079_);
lean_dec_ref(v___y_1078_);
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
return v_res_1081_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1083_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__3___closed__0));
v___x_1084_ = l_Lean_stringToMessageData(v___x_1083_);
return v___x_1084_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__3(lean_object* v_snd_1085_, size_t v_sz_1086_, size_t v___x_1087_, lean_object* v_a_1088_, lean_object* v_fst_1089_, lean_object* v_fixedArgs_1090_, lean_object* v_fst_1091_, lean_object* v___x_1092_, lean_object* v___x_1093_, lean_object* v___x_1094_, lean_object* v_wfRel_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v___y_1104_; lean_object* v___y_1105_; lean_object* v___y_1106_; lean_object* v___y_1107_; lean_object* v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1110_; lean_object* v_a_1111_; lean_object* v___y_1122_; lean_object* v___y_1123_; lean_object* v___y_1124_; lean_object* v___y_1125_; lean_object* v___y_1126_; lean_object* v___y_1127_; lean_object* v___y_1213_; lean_object* v___y_1214_; lean_object* v___y_1215_; lean_object* v___y_1216_; lean_object* v___y_1217_; lean_object* v___y_1218_; lean_object* v_toCold_1242_; lean_object* v_options_1243_; uint8_t v_hasTrace_1244_; 
v_toCold_1242_ = lean_ctor_get(v___y_1100_, 0);
v_options_1243_ = lean_ctor_get(v_toCold_1242_, 2);
v_hasTrace_1244_ = lean_ctor_get_uint8(v_options_1243_, sizeof(void*)*1);
if (v_hasTrace_1244_ == 0)
{
lean_dec(v___x_1094_);
v___y_1213_ = v___y_1096_;
v___y_1214_ = v___y_1097_;
v___y_1215_ = v___y_1098_;
v___y_1216_ = v___y_1099_;
v___y_1217_ = v___y_1100_;
v___y_1218_ = v___y_1101_;
goto v___jp_1212_;
}
else
{
lean_object* v_inheritedTraceOptions_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; uint8_t v___x_1248_; 
v_inheritedTraceOptions_1245_ = lean_ctor_get(v_toCold_1242_, 11);
v___x_1246_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__2___closed__1));
lean_inc(v___x_1094_);
v___x_1247_ = l_Lean_Name_append(v___x_1246_, v___x_1094_);
v___x_1248_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1245_, v_options_1243_, v___x_1247_);
lean_dec(v___x_1247_);
if (v___x_1248_ == 0)
{
lean_dec(v___x_1094_);
v___y_1213_ = v___y_1096_;
v___y_1214_ = v___y_1097_;
v___y_1215_ = v___y_1098_;
v___y_1216_ = v___y_1099_;
v___y_1217_ = v___y_1100_;
v___y_1218_ = v___y_1101_;
goto v___jp_1212_;
}
else
{
lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; 
v___x_1249_ = lean_obj_once(&l_Lean_Elab_wfRecursion___lam__3___closed__1, &l_Lean_Elab_wfRecursion___lam__3___closed__1_once, _init_l_Lean_Elab_wfRecursion___lam__3___closed__1);
lean_inc_ref(v_wfRel_1095_);
v___x_1250_ = l_Lean_MessageData_ofExpr(v_wfRel_1095_);
v___x_1251_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1251_, 0, v___x_1249_);
lean_ctor_set(v___x_1251_, 1, v___x_1250_);
v___x_1252_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg(v___x_1094_, v___x_1251_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
if (lean_obj_tag(v___x_1252_) == 0)
{
lean_dec_ref_known(v___x_1252_, 1);
v___y_1213_ = v___y_1096_;
v___y_1214_ = v___y_1097_;
v___y_1215_ = v___y_1098_;
v___y_1216_ = v___y_1099_;
v___y_1217_ = v___y_1100_;
v___y_1218_ = v___y_1101_;
goto v___jp_1212_;
}
else
{
lean_object* v_a_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1260_; 
lean_dec_ref(v_wfRel_1095_);
lean_dec_ref(v___x_1092_);
lean_dec_ref(v_fst_1091_);
lean_dec_ref(v_fixedArgs_1090_);
lean_dec_ref(v_fst_1089_);
lean_dec_ref(v_a_1088_);
lean_dec_ref(v_snd_1085_);
v_a_1253_ = lean_ctor_get(v___x_1252_, 0);
v_isSharedCheck_1260_ = !lean_is_exclusive(v___x_1252_);
if (v_isSharedCheck_1260_ == 0)
{
v___x_1255_ = v___x_1252_;
v_isShared_1256_ = v_isSharedCheck_1260_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_a_1253_);
lean_dec(v___x_1252_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1260_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v___x_1258_; 
if (v_isShared_1256_ == 0)
{
v___x_1258_ = v___x_1255_;
goto v_reusejp_1257_;
}
else
{
lean_object* v_reuseFailAlloc_1259_; 
v_reuseFailAlloc_1259_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1259_, 0, v_a_1253_);
v___x_1258_ = v_reuseFailAlloc_1259_;
goto v_reusejp_1257_;
}
v_reusejp_1257_:
{
return v___x_1258_;
}
}
}
}
}
v___jp_1103_:
{
lean_object* v___x_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1119_; 
v___x_1112_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v___y_1108_, v___y_1107_, v___y_1105_);
v_isSharedCheck_1119_ = !lean_is_exclusive(v___x_1112_);
if (v_isSharedCheck_1119_ == 0)
{
lean_object* v_unused_1120_; 
v_unused_1120_ = lean_ctor_get(v___x_1112_, 0);
lean_dec(v_unused_1120_);
v___x_1114_ = v___x_1112_;
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
else
{
lean_dec(v___x_1112_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
lean_object* v___x_1117_; 
if (v_isShared_1115_ == 0)
{
lean_ctor_set_tag(v___x_1114_, 1);
lean_ctor_set(v___x_1114_, 0, v_a_1111_);
v___x_1117_ = v___x_1114_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_a_1111_);
v___x_1117_ = v_reuseFailAlloc_1118_;
goto v_reusejp_1116_;
}
v_reusejp_1116_:
{
return v___x_1117_;
}
}
}
v___jp_1121_:
{
lean_object* v___x_1128_; lean_object* v_env_1129_; lean_object* v___x_1130_; 
v___x_1128_ = lean_st_ref_get(v___y_1127_);
v_env_1129_ = lean_ctor_get(v___x_1128_, 0);
lean_inc_ref(v_env_1129_);
lean_dec(v___x_1128_);
v___x_1130_ = l_Lean_Elab_addAsAxiom___redArg(v_snd_1085_, v___y_1126_, v___y_1127_);
if (lean_obj_tag(v___x_1130_) == 0)
{
lean_object* v___x_1131_; lean_object* v___x_1132_; 
lean_dec_ref_known(v___x_1130_, 1);
v___x_1131_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__11(v_sz_1086_, v___x_1087_, v_a_1088_);
lean_inc_ref(v_fst_1089_);
v___x_1132_ = l_Lean_Elab_WF_mkFix(v_fst_1089_, v_fixedArgs_1090_, v_fst_1091_, v_wfRel_1095_, v___x_1092_, v___x_1131_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
if (lean_obj_tag(v___x_1132_) == 0)
{
lean_object* v_a_1133_; lean_object* v___x_1134_; 
v_a_1133_ = lean_ctor_get(v___x_1132_, 0);
lean_inc(v_a_1133_);
lean_dec_ref_known(v___x_1132_, 1);
v___x_1134_ = l_Lean_Elab_eraseRecAppSyntaxExpr(v_a_1133_, v___y_1126_, v___y_1127_);
if (lean_obj_tag(v___x_1134_) == 0)
{
lean_object* v_a_1135_; lean_object* v___x_1136_; lean_object* v_env_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; 
v_a_1135_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_a_1135_);
lean_dec_ref_known(v___x_1134_, 1);
v___x_1136_ = lean_st_ref_get(v___y_1127_);
v_env_1137_ = lean_ctor_get(v___x_1136_, 0);
lean_inc_ref_n(v_env_1137_, 2);
lean_dec(v___x_1136_);
v___x_1138_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1129_, v___y_1125_, v___y_1127_);
lean_dec_ref(v___x_1138_);
v___x_1139_ = l_Lean_Meta_unfoldDeclsFrom(v_env_1137_, v_a_1135_, v___y_1126_, v___y_1127_);
if (lean_obj_tag(v___x_1139_) == 0)
{
lean_object* v_a_1140_; lean_object* v___x_1142_; uint8_t v_isShared_1143_; uint8_t v_isSharedCheck_1200_; 
v_a_1140_ = lean_ctor_get(v___x_1139_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1139_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1142_ = v___x_1139_;
v_isShared_1143_ = v_isSharedCheck_1200_;
goto v_resetjp_1141_;
}
else
{
lean_inc(v_a_1140_);
lean_dec(v___x_1139_);
v___x_1142_ = lean_box(0);
v_isShared_1143_ = v_isSharedCheck_1200_;
goto v_resetjp_1141_;
}
v_resetjp_1141_:
{
lean_object* v___x_1144_; lean_object* v_env_1145_; lean_object* v_nextMacroScope_1146_; lean_object* v_ngen_1147_; lean_object* v_auxDeclNGen_1148_; lean_object* v_traceState_1149_; lean_object* v_recordedDeps_1150_; lean_object* v_messages_1151_; lean_object* v_infoState_1152_; lean_object* v_snapshotTasks_1153_; lean_object* v___x_1155_; uint8_t v_isShared_1156_; uint8_t v_isSharedCheck_1198_; 
v___x_1144_ = lean_st_ref_take(v___y_1127_);
v_env_1145_ = lean_ctor_get(v___x_1144_, 0);
v_nextMacroScope_1146_ = lean_ctor_get(v___x_1144_, 1);
v_ngen_1147_ = lean_ctor_get(v___x_1144_, 2);
v_auxDeclNGen_1148_ = lean_ctor_get(v___x_1144_, 3);
v_traceState_1149_ = lean_ctor_get(v___x_1144_, 4);
v_recordedDeps_1150_ = lean_ctor_get(v___x_1144_, 6);
v_messages_1151_ = lean_ctor_get(v___x_1144_, 7);
v_infoState_1152_ = lean_ctor_get(v___x_1144_, 8);
v_snapshotTasks_1153_ = lean_ctor_get(v___x_1144_, 9);
v_isSharedCheck_1198_ = !lean_is_exclusive(v___x_1144_);
if (v_isSharedCheck_1198_ == 0)
{
lean_object* v_unused_1199_; 
v_unused_1199_ = lean_ctor_get(v___x_1144_, 5);
lean_dec(v_unused_1199_);
v___x_1155_ = v___x_1144_;
v_isShared_1156_ = v_isSharedCheck_1198_;
goto v_resetjp_1154_;
}
else
{
lean_inc(v_snapshotTasks_1153_);
lean_inc(v_infoState_1152_);
lean_inc(v_messages_1151_);
lean_inc(v_recordedDeps_1150_);
lean_inc(v_traceState_1149_);
lean_inc(v_auxDeclNGen_1148_);
lean_inc(v_ngen_1147_);
lean_inc(v_nextMacroScope_1146_);
lean_inc(v_env_1145_);
lean_dec(v___x_1144_);
v___x_1155_ = lean_box(0);
v_isShared_1156_ = v_isSharedCheck_1198_;
goto v_resetjp_1154_;
}
v_resetjp_1154_:
{
lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1160_; 
v___x_1157_ = l_Lean_copyExtraModUses(v_env_1137_, v_env_1145_);
v___x_1158_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1);
if (v_isShared_1156_ == 0)
{
lean_ctor_set(v___x_1155_, 5, v___x_1158_);
lean_ctor_set(v___x_1155_, 0, v___x_1157_);
v___x_1160_ = v___x_1155_;
goto v_reusejp_1159_;
}
else
{
lean_object* v_reuseFailAlloc_1197_; 
v_reuseFailAlloc_1197_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1197_, 0, v___x_1157_);
lean_ctor_set(v_reuseFailAlloc_1197_, 1, v_nextMacroScope_1146_);
lean_ctor_set(v_reuseFailAlloc_1197_, 2, v_ngen_1147_);
lean_ctor_set(v_reuseFailAlloc_1197_, 3, v_auxDeclNGen_1148_);
lean_ctor_set(v_reuseFailAlloc_1197_, 4, v_traceState_1149_);
lean_ctor_set(v_reuseFailAlloc_1197_, 5, v___x_1158_);
lean_ctor_set(v_reuseFailAlloc_1197_, 6, v_recordedDeps_1150_);
lean_ctor_set(v_reuseFailAlloc_1197_, 7, v_messages_1151_);
lean_ctor_set(v_reuseFailAlloc_1197_, 8, v_infoState_1152_);
lean_ctor_set(v_reuseFailAlloc_1197_, 9, v_snapshotTasks_1153_);
v___x_1160_ = v_reuseFailAlloc_1197_;
goto v_reusejp_1159_;
}
v_reusejp_1159_:
{
lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v_mctx_1163_; lean_object* v_zetaDeltaFVarIds_1164_; lean_object* v_postponed_1165_; lean_object* v_diag_1166_; lean_object* v___x_1168_; uint8_t v_isShared_1169_; uint8_t v_isSharedCheck_1195_; 
v___x_1161_ = lean_st_ref_put(v___y_1127_, v___x_1160_);
v___x_1162_ = lean_st_ref_take(v___y_1125_);
v_mctx_1163_ = lean_ctor_get(v___x_1162_, 0);
v_zetaDeltaFVarIds_1164_ = lean_ctor_get(v___x_1162_, 2);
v_postponed_1165_ = lean_ctor_get(v___x_1162_, 3);
v_diag_1166_ = lean_ctor_get(v___x_1162_, 4);
v_isSharedCheck_1195_ = !lean_is_exclusive(v___x_1162_);
if (v_isSharedCheck_1195_ == 0)
{
lean_object* v_unused_1196_; 
v_unused_1196_ = lean_ctor_get(v___x_1162_, 1);
lean_dec(v_unused_1196_);
v___x_1168_ = v___x_1162_;
v_isShared_1169_ = v_isSharedCheck_1195_;
goto v_resetjp_1167_;
}
else
{
lean_inc(v_diag_1166_);
lean_inc(v_postponed_1165_);
lean_inc(v_zetaDeltaFVarIds_1164_);
lean_inc(v_mctx_1163_);
lean_dec(v___x_1162_);
v___x_1168_ = lean_box(0);
v_isShared_1169_ = v_isSharedCheck_1195_;
goto v_resetjp_1167_;
}
v_resetjp_1167_:
{
lean_object* v___x_1170_; lean_object* v___x_1172_; 
v___x_1170_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5);
if (v_isShared_1169_ == 0)
{
lean_ctor_set(v___x_1168_, 1, v___x_1170_);
v___x_1172_ = v___x_1168_;
goto v_reusejp_1171_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v_mctx_1163_);
lean_ctor_set(v_reuseFailAlloc_1194_, 1, v___x_1170_);
lean_ctor_set(v_reuseFailAlloc_1194_, 2, v_zetaDeltaFVarIds_1164_);
lean_ctor_set(v_reuseFailAlloc_1194_, 3, v_postponed_1165_);
lean_ctor_set(v_reuseFailAlloc_1194_, 4, v_diag_1166_);
v___x_1172_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1171_;
}
v_reusejp_1171_:
{
lean_object* v___x_1173_; lean_object* v_ref_1174_; uint8_t v_kind_1175_; lean_object* v_levelParams_1176_; lean_object* v_modifiers_1177_; lean_object* v_declName_1178_; lean_object* v_binders_1179_; lean_object* v_numSectionVars_1180_; lean_object* v_type_1181_; lean_object* v_termination_1182_; lean_object* v___x_1184_; uint8_t v_isShared_1185_; uint8_t v_isSharedCheck_1192_; 
v___x_1173_ = lean_st_ref_put(v___y_1125_, v___x_1172_);
v_ref_1174_ = lean_ctor_get(v_fst_1089_, 0);
v_kind_1175_ = lean_ctor_get_uint8(v_fst_1089_, sizeof(void*)*9);
v_levelParams_1176_ = lean_ctor_get(v_fst_1089_, 1);
v_modifiers_1177_ = lean_ctor_get(v_fst_1089_, 2);
v_declName_1178_ = lean_ctor_get(v_fst_1089_, 3);
v_binders_1179_ = lean_ctor_get(v_fst_1089_, 4);
v_numSectionVars_1180_ = lean_ctor_get(v_fst_1089_, 5);
v_type_1181_ = lean_ctor_get(v_fst_1089_, 6);
v_termination_1182_ = lean_ctor_get(v_fst_1089_, 8);
v_isSharedCheck_1192_ = !lean_is_exclusive(v_fst_1089_);
if (v_isSharedCheck_1192_ == 0)
{
lean_object* v_unused_1193_; 
v_unused_1193_ = lean_ctor_get(v_fst_1089_, 7);
lean_dec(v_unused_1193_);
v___x_1184_ = v_fst_1089_;
v_isShared_1185_ = v_isSharedCheck_1192_;
goto v_resetjp_1183_;
}
else
{
lean_inc(v_termination_1182_);
lean_inc(v_type_1181_);
lean_inc(v_numSectionVars_1180_);
lean_inc(v_binders_1179_);
lean_inc(v_declName_1178_);
lean_inc(v_modifiers_1177_);
lean_inc(v_levelParams_1176_);
lean_inc(v_ref_1174_);
lean_dec(v_fst_1089_);
v___x_1184_ = lean_box(0);
v_isShared_1185_ = v_isSharedCheck_1192_;
goto v_resetjp_1183_;
}
v_resetjp_1183_:
{
lean_object* v___x_1187_; 
if (v_isShared_1185_ == 0)
{
lean_ctor_set(v___x_1184_, 7, v_a_1140_);
v___x_1187_ = v___x_1184_;
goto v_reusejp_1186_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_ref_1174_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v_levelParams_1176_);
lean_ctor_set(v_reuseFailAlloc_1191_, 2, v_modifiers_1177_);
lean_ctor_set(v_reuseFailAlloc_1191_, 3, v_declName_1178_);
lean_ctor_set(v_reuseFailAlloc_1191_, 4, v_binders_1179_);
lean_ctor_set(v_reuseFailAlloc_1191_, 5, v_numSectionVars_1180_);
lean_ctor_set(v_reuseFailAlloc_1191_, 6, v_type_1181_);
lean_ctor_set(v_reuseFailAlloc_1191_, 7, v_a_1140_);
lean_ctor_set(v_reuseFailAlloc_1191_, 8, v_termination_1182_);
lean_ctor_set_uint8(v_reuseFailAlloc_1191_, sizeof(void*)*9, v_kind_1175_);
v___x_1187_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1186_;
}
v_reusejp_1186_:
{
lean_object* v___x_1189_; 
if (v_isShared_1143_ == 0)
{
lean_ctor_set(v___x_1142_, 0, v___x_1187_);
v___x_1189_ = v___x_1142_;
goto v_reusejp_1188_;
}
else
{
lean_object* v_reuseFailAlloc_1190_; 
v_reuseFailAlloc_1190_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1190_, 0, v___x_1187_);
v___x_1189_ = v_reuseFailAlloc_1190_;
goto v_reusejp_1188_;
}
v_reusejp_1188_:
{
return v___x_1189_;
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
lean_object* v_a_1201_; lean_object* v___x_1203_; uint8_t v_isShared_1204_; uint8_t v_isSharedCheck_1208_; 
lean_dec_ref(v_env_1137_);
lean_dec_ref(v_fst_1089_);
v_a_1201_ = lean_ctor_get(v___x_1139_, 0);
v_isSharedCheck_1208_ = !lean_is_exclusive(v___x_1139_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1203_ = v___x_1139_;
v_isShared_1204_ = v_isSharedCheck_1208_;
goto v_resetjp_1202_;
}
else
{
lean_inc(v_a_1201_);
lean_dec(v___x_1139_);
v___x_1203_ = lean_box(0);
v_isShared_1204_ = v_isSharedCheck_1208_;
goto v_resetjp_1202_;
}
v_resetjp_1202_:
{
lean_object* v___x_1206_; 
if (v_isShared_1204_ == 0)
{
v___x_1206_ = v___x_1203_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_a_1201_);
v___x_1206_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
return v___x_1206_;
}
}
}
}
else
{
lean_object* v_a_1209_; 
lean_dec_ref(v_fst_1089_);
v_a_1209_ = lean_ctor_get(v___x_1134_, 0);
lean_inc(v_a_1209_);
lean_dec_ref_known(v___x_1134_, 1);
v___y_1104_ = v___y_1122_;
v___y_1105_ = v___y_1127_;
v___y_1106_ = v___y_1123_;
v___y_1107_ = v___y_1125_;
v___y_1108_ = v_env_1129_;
v___y_1109_ = v___y_1126_;
v___y_1110_ = v___y_1124_;
v_a_1111_ = v_a_1209_;
goto v___jp_1103_;
}
}
else
{
lean_object* v_a_1210_; 
lean_dec_ref(v_fst_1089_);
v_a_1210_ = lean_ctor_get(v___x_1132_, 0);
lean_inc(v_a_1210_);
lean_dec_ref_known(v___x_1132_, 1);
v___y_1104_ = v___y_1122_;
v___y_1105_ = v___y_1127_;
v___y_1106_ = v___y_1123_;
v___y_1107_ = v___y_1125_;
v___y_1108_ = v_env_1129_;
v___y_1109_ = v___y_1126_;
v___y_1110_ = v___y_1124_;
v_a_1111_ = v_a_1210_;
goto v___jp_1103_;
}
}
else
{
lean_object* v_a_1211_; 
lean_dec_ref(v_wfRel_1095_);
lean_dec_ref(v___x_1092_);
lean_dec_ref(v_fst_1091_);
lean_dec_ref(v_fixedArgs_1090_);
lean_dec_ref(v_fst_1089_);
lean_dec_ref(v_a_1088_);
v_a_1211_ = lean_ctor_get(v___x_1130_, 0);
lean_inc(v_a_1211_);
lean_dec_ref_known(v___x_1130_, 1);
v___y_1104_ = v___y_1122_;
v___y_1105_ = v___y_1127_;
v___y_1106_ = v___y_1123_;
v___y_1107_ = v___y_1125_;
v___y_1108_ = v_env_1129_;
v___y_1109_ = v___y_1126_;
v___y_1110_ = v___y_1124_;
v_a_1111_ = v_a_1211_;
goto v___jp_1103_;
}
}
v___jp_1212_:
{
lean_object* v___x_1219_; 
lean_inc_ref(v_wfRel_1095_);
v___x_1219_ = l_Lean_Elab_WF_isNatLtWF(v_wfRel_1095_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_);
if (lean_obj_tag(v___x_1219_) == 0)
{
lean_object* v_a_1220_; 
v_a_1220_ = lean_ctor_get(v___x_1219_, 0);
lean_inc(v_a_1220_);
lean_dec_ref_known(v___x_1219_, 1);
if (lean_obj_tag(v_a_1220_) == 0)
{
lean_object* v___x_1221_; lean_object* v___x_1222_; uint8_t v___x_1223_; 
v___x_1221_ = lean_unsigned_to_nat(0u);
v___x_1222_ = lean_array_get_size(v_a_1088_);
v___x_1223_ = lean_nat_dec_lt(v___x_1221_, v___x_1222_);
if (v___x_1223_ == 0)
{
v___y_1122_ = v___y_1213_;
v___y_1123_ = v___y_1214_;
v___y_1124_ = v___y_1215_;
v___y_1125_ = v___y_1216_;
v___y_1126_ = v___y_1217_;
v___y_1127_ = v___y_1218_;
goto v___jp_1121_;
}
else
{
size_t v___x_1224_; lean_object* v___x_1225_; 
v___x_1224_ = lean_usize_of_nat(v___x_1222_);
v___x_1225_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_wfRecursion_spec__15(v___x_1222_, v_a_1088_, v___x_1087_, v___x_1224_, v___x_1093_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_);
if (lean_obj_tag(v___x_1225_) == 0)
{
lean_dec_ref_known(v___x_1225_, 1);
v___y_1122_ = v___y_1213_;
v___y_1123_ = v___y_1214_;
v___y_1124_ = v___y_1215_;
v___y_1125_ = v___y_1216_;
v___y_1126_ = v___y_1217_;
v___y_1127_ = v___y_1218_;
goto v___jp_1121_;
}
else
{
lean_object* v_a_1226_; lean_object* v___x_1228_; uint8_t v_isShared_1229_; uint8_t v_isSharedCheck_1233_; 
lean_dec_ref(v_wfRel_1095_);
lean_dec_ref(v___x_1092_);
lean_dec_ref(v_fst_1091_);
lean_dec_ref(v_fixedArgs_1090_);
lean_dec_ref(v_fst_1089_);
lean_dec_ref(v_a_1088_);
lean_dec_ref(v_snd_1085_);
v_a_1226_ = lean_ctor_get(v___x_1225_, 0);
v_isSharedCheck_1233_ = !lean_is_exclusive(v___x_1225_);
if (v_isSharedCheck_1233_ == 0)
{
v___x_1228_ = v___x_1225_;
v_isShared_1229_ = v_isSharedCheck_1233_;
goto v_resetjp_1227_;
}
else
{
lean_inc(v_a_1226_);
lean_dec(v___x_1225_);
v___x_1228_ = lean_box(0);
v_isShared_1229_ = v_isSharedCheck_1233_;
goto v_resetjp_1227_;
}
v_resetjp_1227_:
{
lean_object* v___x_1231_; 
if (v_isShared_1229_ == 0)
{
v___x_1231_ = v___x_1228_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1232_; 
v_reuseFailAlloc_1232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1232_, 0, v_a_1226_);
v___x_1231_ = v_reuseFailAlloc_1232_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
return v___x_1231_;
}
}
}
}
}
else
{
lean_dec_ref_known(v_a_1220_, 1);
v___y_1122_ = v___y_1213_;
v___y_1123_ = v___y_1214_;
v___y_1124_ = v___y_1215_;
v___y_1125_ = v___y_1216_;
v___y_1126_ = v___y_1217_;
v___y_1127_ = v___y_1218_;
goto v___jp_1121_;
}
}
else
{
lean_object* v_a_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1241_; 
lean_dec_ref(v_wfRel_1095_);
lean_dec_ref(v___x_1092_);
lean_dec_ref(v_fst_1091_);
lean_dec_ref(v_fixedArgs_1090_);
lean_dec_ref(v_fst_1089_);
lean_dec_ref(v_a_1088_);
lean_dec_ref(v_snd_1085_);
v_a_1234_ = lean_ctor_get(v___x_1219_, 0);
v_isSharedCheck_1241_ = !lean_is_exclusive(v___x_1219_);
if (v_isSharedCheck_1241_ == 0)
{
v___x_1236_ = v___x_1219_;
v_isShared_1237_ = v_isSharedCheck_1241_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_a_1234_);
lean_dec(v___x_1219_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1241_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___x_1239_; 
if (v_isShared_1237_ == 0)
{
v___x_1239_ = v___x_1236_;
goto v_reusejp_1238_;
}
else
{
lean_object* v_reuseFailAlloc_1240_; 
v_reuseFailAlloc_1240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1240_, 0, v_a_1234_);
v___x_1239_ = v_reuseFailAlloc_1240_;
goto v_reusejp_1238_;
}
v_reusejp_1238_:
{
return v___x_1239_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__3___boxed(lean_object** _args){
lean_object* v_snd_1261_ = _args[0];
lean_object* v_sz_1262_ = _args[1];
lean_object* v___x_1263_ = _args[2];
lean_object* v_a_1264_ = _args[3];
lean_object* v_fst_1265_ = _args[4];
lean_object* v_fixedArgs_1266_ = _args[5];
lean_object* v_fst_1267_ = _args[6];
lean_object* v___x_1268_ = _args[7];
lean_object* v___x_1269_ = _args[8];
lean_object* v___x_1270_ = _args[9];
lean_object* v_wfRel_1271_ = _args[10];
lean_object* v___y_1272_ = _args[11];
lean_object* v___y_1273_ = _args[12];
lean_object* v___y_1274_ = _args[13];
lean_object* v___y_1275_ = _args[14];
lean_object* v___y_1276_ = _args[15];
lean_object* v___y_1277_ = _args[16];
lean_object* v___y_1278_ = _args[17];
_start:
{
size_t v_sz_boxed_1279_; size_t v___x_46100__boxed_1280_; lean_object* v_res_1281_; 
v_sz_boxed_1279_ = lean_unbox_usize(v_sz_1262_);
lean_dec(v_sz_1262_);
v___x_46100__boxed_1280_ = lean_unbox_usize(v___x_1263_);
lean_dec(v___x_1263_);
v_res_1281_ = l_Lean_Elab_wfRecursion___lam__3(v_snd_1261_, v_sz_boxed_1279_, v___x_46100__boxed_1280_, v_a_1264_, v_fst_1265_, v_fixedArgs_1266_, v_fst_1267_, v___x_1268_, v___x_1269_, v___x_1270_, v_wfRel_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
return v_res_1281_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(size_t v_sz_1282_, size_t v_i_1283_, lean_object* v_bs_1284_){
_start:
{
uint8_t v___x_1285_; 
v___x_1285_ = lean_usize_dec_lt(v_i_1283_, v_sz_1282_);
if (v___x_1285_ == 0)
{
return v_bs_1284_;
}
else
{
lean_object* v_v_1286_; lean_object* v_declName_1287_; lean_object* v___x_1288_; lean_object* v_bs_x27_1289_; size_t v___x_1290_; size_t v___x_1291_; lean_object* v___x_1292_; 
v_v_1286_ = lean_array_uget_borrowed(v_bs_1284_, v_i_1283_);
v_declName_1287_ = lean_ctor_get(v_v_1286_, 3);
lean_inc(v_declName_1287_);
v___x_1288_ = lean_unsigned_to_nat(0u);
v_bs_x27_1289_ = lean_array_uset(v_bs_1284_, v_i_1283_, v___x_1288_);
v___x_1290_ = ((size_t)1ULL);
v___x_1291_ = lean_usize_add(v_i_1283_, v___x_1290_);
v___x_1292_ = lean_array_uset(v_bs_x27_1289_, v_i_1283_, v_declName_1287_);
v_i_1283_ = v___x_1291_;
v_bs_1284_ = v___x_1292_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9___boxed(lean_object* v_sz_1294_, lean_object* v_i_1295_, lean_object* v_bs_1296_){
_start:
{
size_t v_sz_boxed_1297_; size_t v_i_boxed_1298_; lean_object* v_res_1299_; 
v_sz_boxed_1297_ = lean_unbox_usize(v_sz_1294_);
lean_dec(v_sz_1294_);
v_i_boxed_1298_ = lean_unbox_usize(v_i_1295_);
lean_dec(v_i_1295_);
v_res_1299_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(v_sz_boxed_1297_, v_i_boxed_1298_, v_bs_1296_);
return v_res_1299_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___lam__4___closed__1(void){
_start:
{
lean_object* v___x_1301_; lean_object* v___x_1302_; 
v___x_1301_ = ((lean_object*)(l_Lean_Elab_wfRecursion___lam__4___closed__0));
v___x_1302_ = l_Lean_stringToMessageData(v___x_1301_);
return v___x_1302_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__4(size_t v_sz_1303_, size_t v___x_1304_, lean_object* v_a_1305_, lean_object* v_snd_1306_, lean_object* v_fst_1307_, lean_object* v_fst_1308_, lean_object* v___x_1309_, lean_object* v___x_1310_, lean_object* v_declName_1311_, lean_object* v_fst_1312_, lean_object* v_wf_1313_, lean_object* v_fixedArgs_1314_, lean_object* v_type_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_){
_start:
{
lean_object* v___x_1323_; 
v___x_1323_ = l_Lean_Meta_whnfForall(v_type_1315_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
if (lean_obj_tag(v___x_1323_) == 0)
{
lean_object* v_a_1324_; lean_object* v___y_1326_; lean_object* v___y_1327_; lean_object* v___y_1328_; lean_object* v___y_1329_; lean_object* v___y_1330_; lean_object* v___y_1331_; uint8_t v___x_1338_; 
v_a_1324_ = lean_ctor_get(v___x_1323_, 0);
lean_inc(v_a_1324_);
lean_dec_ref_known(v___x_1323_, 1);
v___x_1338_ = l_Lean_Expr_isForall(v_a_1324_);
if (v___x_1338_ == 0)
{
lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v_a_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1350_; 
lean_dec_ref(v_fixedArgs_1314_);
lean_dec_ref(v_wf_1313_);
lean_dec_ref(v_fst_1312_);
lean_dec(v_declName_1311_);
lean_dec(v___x_1310_);
lean_dec_ref(v_fst_1308_);
lean_dec_ref(v_fst_1307_);
lean_dec_ref(v_snd_1306_);
lean_dec_ref(v_a_1305_);
v___x_1339_ = lean_obj_once(&l_Lean_Elab_wfRecursion___lam__4___closed__1, &l_Lean_Elab_wfRecursion___lam__4___closed__1_once, _init_l_Lean_Elab_wfRecursion___lam__4___closed__1);
v___x_1340_ = l_Lean_MessageData_ofExpr(v_a_1324_);
v___x_1341_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1341_, 0, v___x_1339_);
lean_ctor_set(v___x_1341_, 1, v___x_1340_);
v___x_1342_ = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v___x_1341_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v_a_1343_ = lean_ctor_get(v___x_1342_, 0);
v_isSharedCheck_1350_ = !lean_is_exclusive(v___x_1342_);
if (v_isSharedCheck_1350_ == 0)
{
v___x_1345_ = v___x_1342_;
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_a_1343_);
lean_dec(v___x_1342_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1350_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1348_; 
if (v_isShared_1346_ == 0)
{
v___x_1348_ = v___x_1345_;
goto v_reusejp_1347_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v_a_1343_);
v___x_1348_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1347_;
}
v_reusejp_1347_:
{
return v___x_1348_;
}
}
}
else
{
v___y_1326_ = v___y_1316_;
v___y_1327_ = v___y_1317_;
v___y_1328_ = v___y_1318_;
v___y_1329_ = v___y_1319_;
v___y_1330_ = v___y_1320_;
v___y_1331_ = v___y_1321_;
goto v___jp_1325_;
}
v___jp_1325_:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___f_1336_; lean_object* v___x_1337_; 
v___x_1332_ = l_Lean_Expr_bindingDomain_x21(v_a_1324_);
lean_dec(v_a_1324_);
lean_inc_ref(v_a_1305_);
v___x_1333_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__9(v_sz_1303_, v___x_1304_, v_a_1305_);
v___x_1334_ = lean_box_usize(v_sz_1303_);
v___x_1335_ = lean_box_usize(v___x_1304_);
lean_inc_ref(v___x_1333_);
lean_inc_ref(v_fst_1308_);
lean_inc_ref(v_fixedArgs_1314_);
v___f_1336_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__3___boxed), 18, 10);
lean_closure_set(v___f_1336_, 0, v_snd_1306_);
lean_closure_set(v___f_1336_, 1, v___x_1334_);
lean_closure_set(v___f_1336_, 2, v___x_1335_);
lean_closure_set(v___f_1336_, 3, v_a_1305_);
lean_closure_set(v___f_1336_, 4, v_fst_1307_);
lean_closure_set(v___f_1336_, 5, v_fixedArgs_1314_);
lean_closure_set(v___f_1336_, 6, v_fst_1308_);
lean_closure_set(v___f_1336_, 7, v___x_1333_);
lean_closure_set(v___f_1336_, 8, v___x_1309_);
lean_closure_set(v___f_1336_, 9, v___x_1310_);
v___x_1337_ = l_Lean_Elab_WF_elabWFRel___redArg(v___x_1333_, v_declName_1311_, v_fst_1312_, v_fixedArgs_1314_, v_fst_1308_, v___x_1332_, v_wf_1313_, v___f_1336_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_);
return v___x_1337_;
}
}
else
{
lean_object* v_a_1351_; lean_object* v___x_1353_; uint8_t v_isShared_1354_; uint8_t v_isSharedCheck_1358_; 
lean_dec_ref(v_fixedArgs_1314_);
lean_dec_ref(v_wf_1313_);
lean_dec_ref(v_fst_1312_);
lean_dec(v_declName_1311_);
lean_dec(v___x_1310_);
lean_dec_ref(v_fst_1308_);
lean_dec_ref(v_fst_1307_);
lean_dec_ref(v_snd_1306_);
lean_dec_ref(v_a_1305_);
v_a_1351_ = lean_ctor_get(v___x_1323_, 0);
v_isSharedCheck_1358_ = !lean_is_exclusive(v___x_1323_);
if (v_isSharedCheck_1358_ == 0)
{
v___x_1353_ = v___x_1323_;
v_isShared_1354_ = v_isSharedCheck_1358_;
goto v_resetjp_1352_;
}
else
{
lean_inc(v_a_1351_);
lean_dec(v___x_1323_);
v___x_1353_ = lean_box(0);
v_isShared_1354_ = v_isSharedCheck_1358_;
goto v_resetjp_1352_;
}
v_resetjp_1352_:
{
lean_object* v___x_1356_; 
if (v_isShared_1354_ == 0)
{
v___x_1356_ = v___x_1353_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1357_; 
v_reuseFailAlloc_1357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1357_, 0, v_a_1351_);
v___x_1356_ = v_reuseFailAlloc_1357_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
return v___x_1356_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__4___boxed(lean_object** _args){
lean_object* v_sz_1359_ = _args[0];
lean_object* v___x_1360_ = _args[1];
lean_object* v_a_1361_ = _args[2];
lean_object* v_snd_1362_ = _args[3];
lean_object* v_fst_1363_ = _args[4];
lean_object* v_fst_1364_ = _args[5];
lean_object* v___x_1365_ = _args[6];
lean_object* v___x_1366_ = _args[7];
lean_object* v_declName_1367_ = _args[8];
lean_object* v_fst_1368_ = _args[9];
lean_object* v_wf_1369_ = _args[10];
lean_object* v_fixedArgs_1370_ = _args[11];
lean_object* v_type_1371_ = _args[12];
lean_object* v___y_1372_ = _args[13];
lean_object* v___y_1373_ = _args[14];
lean_object* v___y_1374_ = _args[15];
lean_object* v___y_1375_ = _args[16];
lean_object* v___y_1376_ = _args[17];
lean_object* v___y_1377_ = _args[18];
lean_object* v___y_1378_ = _args[19];
_start:
{
size_t v_sz_boxed_1379_; size_t v___x_46433__boxed_1380_; lean_object* v_res_1381_; 
v_sz_boxed_1379_ = lean_unbox_usize(v_sz_1359_);
lean_dec(v_sz_1359_);
v___x_46433__boxed_1380_ = lean_unbox_usize(v___x_1360_);
lean_dec(v___x_1360_);
v_res_1381_ = l_Lean_Elab_wfRecursion___lam__4(v_sz_boxed_1379_, v___x_46433__boxed_1380_, v_a_1361_, v_snd_1362_, v_fst_1363_, v_fst_1364_, v___x_1365_, v___x_1366_, v_declName_1367_, v_fst_1368_, v_wf_1369_, v_fixedArgs_1370_, v_type_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_, v___y_1377_);
lean_dec(v___y_1377_);
lean_dec_ref(v___y_1376_);
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__5(lean_object* v_a_1382_, lean_object* v_fst_1383_, lean_object* v_fst_1384_, lean_object* v_fst_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_){
_start:
{
lean_object* v___x_1393_; 
v___x_1393_ = l_Lean_Elab_WF_guessLex(v_a_1382_, v_fst_1383_, v_fst_1384_, v_fst_1385_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_);
return v___x_1393_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___lam__5___boxed(lean_object* v_a_1394_, lean_object* v_fst_1395_, lean_object* v_fst_1396_, lean_object* v_fst_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_){
_start:
{
lean_object* v_res_1405_; 
v_res_1405_ = l_Lean_Elab_wfRecursion___lam__5(v_a_1394_, v_fst_1395_, v_fst_1396_, v_fst_1397_, v___y_1398_, v___y_1399_, v___y_1400_, v___y_1401_, v___y_1402_, v___y_1403_);
lean_dec(v___y_1403_);
lean_dec_ref(v___y_1402_);
lean_dec(v___y_1401_);
lean_dec_ref(v___y_1400_);
lean_dec(v___y_1399_);
lean_dec_ref(v___y_1398_);
return v_res_1405_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(lean_object* v_env_1406_, lean_object* v_x_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_){
_start:
{
lean_object* v___x_1415_; lean_object* v_env_1416_; lean_object* v_a_1418_; lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1415_ = lean_st_ref_get(v___y_1413_);
v_env_1416_ = lean_ctor_get(v___x_1415_, 0);
lean_inc_ref(v_env_1416_);
lean_dec(v___x_1415_);
v___x_1428_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1406_, v___y_1411_, v___y_1413_);
lean_dec_ref(v___x_1428_);
lean_inc(v___y_1413_);
lean_inc_ref(v___y_1412_);
lean_inc(v___y_1411_);
lean_inc_ref(v___y_1410_);
lean_inc(v___y_1409_);
lean_inc_ref(v___y_1408_);
v___x_1429_ = lean_apply_7(v_x_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, lean_box(0));
if (lean_obj_tag(v___x_1429_) == 0)
{
lean_object* v_a_1430_; lean_object* v___x_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1438_; 
v_a_1430_ = lean_ctor_get(v___x_1429_, 0);
lean_inc(v_a_1430_);
lean_dec_ref_known(v___x_1429_, 1);
v___x_1431_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1416_, v___y_1411_, v___y_1413_);
v_isSharedCheck_1438_ = !lean_is_exclusive(v___x_1431_);
if (v_isSharedCheck_1438_ == 0)
{
lean_object* v_unused_1439_; 
v_unused_1439_ = lean_ctor_get(v___x_1431_, 0);
lean_dec(v_unused_1439_);
v___x_1433_ = v___x_1431_;
v_isShared_1434_ = v_isSharedCheck_1438_;
goto v_resetjp_1432_;
}
else
{
lean_dec(v___x_1431_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1438_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1436_; 
if (v_isShared_1434_ == 0)
{
lean_ctor_set(v___x_1433_, 0, v_a_1430_);
v___x_1436_ = v___x_1433_;
goto v_reusejp_1435_;
}
else
{
lean_object* v_reuseFailAlloc_1437_; 
v_reuseFailAlloc_1437_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1437_, 0, v_a_1430_);
v___x_1436_ = v_reuseFailAlloc_1437_;
goto v_reusejp_1435_;
}
v_reusejp_1435_:
{
return v___x_1436_;
}
}
}
else
{
lean_object* v_a_1440_; 
v_a_1440_ = lean_ctor_get(v___x_1429_, 0);
lean_inc(v_a_1440_);
lean_dec_ref_known(v___x_1429_, 1);
v_a_1418_ = v_a_1440_;
goto v___jp_1417_;
}
v___jp_1417_:
{
lean_object* v___x_1419_; lean_object* v___x_1421_; uint8_t v_isShared_1422_; uint8_t v_isSharedCheck_1426_; 
v___x_1419_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_1416_, v___y_1411_, v___y_1413_);
v_isSharedCheck_1426_ = !lean_is_exclusive(v___x_1419_);
if (v_isSharedCheck_1426_ == 0)
{
lean_object* v_unused_1427_; 
v_unused_1427_ = lean_ctor_get(v___x_1419_, 0);
lean_dec(v_unused_1427_);
v___x_1421_ = v___x_1419_;
v_isShared_1422_ = v_isSharedCheck_1426_;
goto v_resetjp_1420_;
}
else
{
lean_dec(v___x_1419_);
v___x_1421_ = lean_box(0);
v_isShared_1422_ = v_isSharedCheck_1426_;
goto v_resetjp_1420_;
}
v_resetjp_1420_:
{
lean_object* v___x_1424_; 
if (v_isShared_1422_ == 0)
{
lean_ctor_set_tag(v___x_1421_, 1);
lean_ctor_set(v___x_1421_, 0, v_a_1418_);
v___x_1424_ = v___x_1421_;
goto v_reusejp_1423_;
}
else
{
lean_object* v_reuseFailAlloc_1425_; 
v_reuseFailAlloc_1425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1425_, 0, v_a_1418_);
v___x_1424_ = v_reuseFailAlloc_1425_;
goto v_reusejp_1423_;
}
v_reusejp_1423_:
{
return v___x_1424_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg___boxed(lean_object* v_env_1441_, lean_object* v_x_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v_res_1450_; 
v_res_1450_ = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v_env_1441_, v_x_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_);
lean_dec(v___y_1448_);
lean_dec_ref(v___y_1447_);
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec(v___y_1444_);
lean_dec_ref(v___y_1443_);
return v_res_1450_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18___redArg(size_t v_sz_1451_, size_t v_i_1452_, lean_object* v_bs_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_){
_start:
{
uint8_t v___x_1459_; 
v___x_1459_ = lean_usize_dec_lt(v_i_1452_, v_sz_1451_);
if (v___x_1459_ == 0)
{
lean_object* v___x_1460_; 
v___x_1460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1460_, 0, v_bs_1453_);
return v___x_1460_;
}
else
{
uint8_t v___x_1461_; lean_object* v_v_1462_; lean_object* v___x_1463_; lean_object* v_bs_x27_1464_; lean_object* v___x_1465_; 
v___x_1461_ = 0;
v_v_1462_ = lean_array_uget(v_bs_1453_, v_i_1452_);
v___x_1463_ = lean_unsigned_to_nat(0u);
v_bs_x27_1464_ = lean_array_uset(v_bs_1453_, v_i_1452_, v___x_1463_);
v___x_1465_ = l_Lean_Elab_Mutual_cleanPreDef(v_v_1462_, v___x_1461_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_);
if (lean_obj_tag(v___x_1465_) == 0)
{
lean_object* v_a_1466_; size_t v___x_1467_; size_t v___x_1468_; lean_object* v___x_1469_; 
v_a_1466_ = lean_ctor_get(v___x_1465_, 0);
lean_inc(v_a_1466_);
lean_dec_ref_known(v___x_1465_, 1);
v___x_1467_ = ((size_t)1ULL);
v___x_1468_ = lean_usize_add(v_i_1452_, v___x_1467_);
v___x_1469_ = lean_array_uset(v_bs_x27_1464_, v_i_1452_, v_a_1466_);
v_i_1452_ = v___x_1468_;
v_bs_1453_ = v___x_1469_;
goto _start;
}
else
{
lean_object* v_a_1471_; lean_object* v___x_1473_; uint8_t v_isShared_1474_; uint8_t v_isSharedCheck_1478_; 
lean_dec_ref(v_bs_x27_1464_);
v_a_1471_ = lean_ctor_get(v___x_1465_, 0);
v_isSharedCheck_1478_ = !lean_is_exclusive(v___x_1465_);
if (v_isSharedCheck_1478_ == 0)
{
v___x_1473_ = v___x_1465_;
v_isShared_1474_ = v_isSharedCheck_1478_;
goto v_resetjp_1472_;
}
else
{
lean_inc(v_a_1471_);
lean_dec(v___x_1465_);
v___x_1473_ = lean_box(0);
v_isShared_1474_ = v_isSharedCheck_1478_;
goto v_resetjp_1472_;
}
v_resetjp_1472_:
{
lean_object* v___x_1476_; 
if (v_isShared_1474_ == 0)
{
v___x_1476_ = v___x_1473_;
goto v_reusejp_1475_;
}
else
{
lean_object* v_reuseFailAlloc_1477_; 
v_reuseFailAlloc_1477_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1477_, 0, v_a_1471_);
v___x_1476_ = v_reuseFailAlloc_1477_;
goto v_reusejp_1475_;
}
v_reusejp_1475_:
{
return v___x_1476_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18___redArg___boxed(lean_object* v_sz_1479_, lean_object* v_i_1480_, lean_object* v_bs_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_){
_start:
{
size_t v_sz_boxed_1487_; size_t v_i_boxed_1488_; lean_object* v_res_1489_; 
v_sz_boxed_1487_ = lean_unbox_usize(v_sz_1479_);
lean_dec(v_sz_1479_);
v_i_boxed_1488_ = lean_unbox_usize(v_i_1480_);
lean_dec(v_i_1480_);
v_res_1489_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18___redArg(v_sz_boxed_1487_, v_i_boxed_1488_, v_bs_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_);
lean_dec(v___y_1485_);
lean_dec_ref(v___y_1484_);
lean_dec(v___y_1483_);
lean_dec_ref(v___y_1482_);
return v_res_1489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19___redArg(lean_object* v___x_1490_, lean_object* v_as_1491_, size_t v_sz_1492_, size_t v_i_1493_, lean_object* v_b_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
lean_object* v_a_1501_; uint8_t v___x_1505_; 
v___x_1505_ = lean_usize_dec_lt(v_i_1493_, v_sz_1492_);
if (v___x_1505_ == 0)
{
lean_object* v___x_1506_; 
lean_dec(v___x_1490_);
v___x_1506_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1506_, 0, v_b_1494_);
return v___x_1506_;
}
else
{
lean_object* v_a_1507_; uint8_t v_kind_1508_; lean_object* v_declName_1509_; lean_object* v_type_1510_; lean_object* v___x_1511_; uint8_t v___x_1512_; 
v_a_1507_ = lean_array_uget_borrowed(v_as_1491_, v_i_1493_);
v_kind_1508_ = lean_ctor_get_uint8(v_a_1507_, sizeof(void*)*9);
v_declName_1509_ = lean_ctor_get(v_a_1507_, 3);
v_type_1510_ = lean_ctor_get(v_a_1507_, 6);
v___x_1511_ = lean_box(0);
v___x_1512_ = lean_name_eq(v_declName_1509_, v___x_1490_);
if (v___x_1512_ == 0)
{
uint8_t v___x_1513_; 
v___x_1513_ = l_Lean_Elab_DefKind_isTheorem(v_kind_1508_);
if (v___x_1513_ == 0)
{
lean_object* v___x_1514_; 
lean_inc_ref(v_type_1510_);
v___x_1514_ = l_Lean_Meta_isProp(v_type_1510_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
if (lean_obj_tag(v___x_1514_) == 0)
{
lean_object* v_a_1515_; uint8_t v___x_1516_; 
v_a_1515_ = lean_ctor_get(v___x_1514_, 0);
lean_inc(v_a_1515_);
lean_dec_ref_known(v___x_1514_, 1);
v___x_1516_ = lean_unbox(v_a_1515_);
lean_dec(v_a_1515_);
if (v___x_1516_ == 0)
{
lean_object* v___x_1517_; 
lean_inc(v___x_1490_);
lean_inc(v_a_1507_);
v___x_1517_ = l_Lean_Elab_WF_mkBinaryUnfoldEq(v_a_1507_, v___x_1490_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
if (lean_obj_tag(v___x_1517_) == 0)
{
lean_dec_ref_known(v___x_1517_, 1);
v_a_1501_ = v___x_1511_;
goto v___jp_1500_;
}
else
{
lean_dec(v___x_1490_);
return v___x_1517_;
}
}
else
{
v_a_1501_ = v___x_1511_;
goto v___jp_1500_;
}
}
else
{
lean_object* v_a_1518_; lean_object* v___x_1520_; uint8_t v_isShared_1521_; uint8_t v_isSharedCheck_1525_; 
lean_dec(v___x_1490_);
v_a_1518_ = lean_ctor_get(v___x_1514_, 0);
v_isSharedCheck_1525_ = !lean_is_exclusive(v___x_1514_);
if (v_isSharedCheck_1525_ == 0)
{
v___x_1520_ = v___x_1514_;
v_isShared_1521_ = v_isSharedCheck_1525_;
goto v_resetjp_1519_;
}
else
{
lean_inc(v_a_1518_);
lean_dec(v___x_1514_);
v___x_1520_ = lean_box(0);
v_isShared_1521_ = v_isSharedCheck_1525_;
goto v_resetjp_1519_;
}
v_resetjp_1519_:
{
lean_object* v___x_1523_; 
if (v_isShared_1521_ == 0)
{
v___x_1523_ = v___x_1520_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v_a_1518_);
v___x_1523_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
return v___x_1523_;
}
}
}
}
else
{
v_a_1501_ = v___x_1511_;
goto v___jp_1500_;
}
}
else
{
v_a_1501_ = v___x_1511_;
goto v___jp_1500_;
}
}
v___jp_1500_:
{
size_t v___x_1502_; size_t v___x_1503_; 
v___x_1502_ = ((size_t)1ULL);
v___x_1503_ = lean_usize_add(v_i_1493_, v___x_1502_);
v_i_1493_ = v___x_1503_;
v_b_1494_ = v_a_1501_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19___redArg___boxed(lean_object* v___x_1526_, lean_object* v_as_1527_, lean_object* v_sz_1528_, lean_object* v_i_1529_, lean_object* v_b_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_){
_start:
{
size_t v_sz_boxed_1536_; size_t v_i_boxed_1537_; lean_object* v_res_1538_; 
v_sz_boxed_1536_ = lean_unbox_usize(v_sz_1528_);
lean_dec(v_sz_1528_);
v_i_boxed_1537_ = lean_unbox_usize(v_i_1529_);
lean_dec(v_i_1529_);
v_res_1538_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19___redArg(v___x_1526_, v_as_1527_, v_sz_boxed_1536_, v_i_boxed_1537_, v_b_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_);
lean_dec(v___y_1534_);
lean_dec_ref(v___y_1533_);
lean_dec(v___y_1532_);
lean_dec_ref(v___y_1531_);
lean_dec_ref(v_as_1527_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(size_t v_sz_1539_, size_t v_i_1540_, lean_object* v_bs_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
uint8_t v___x_1545_; 
v___x_1545_ = lean_usize_dec_lt(v_i_1540_, v_sz_1539_);
if (v___x_1545_ == 0)
{
lean_object* v___x_1546_; 
v___x_1546_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1546_, 0, v_bs_1541_);
return v___x_1546_;
}
else
{
lean_object* v_v_1547_; lean_object* v_ref_1548_; uint8_t v_kind_1549_; lean_object* v_levelParams_1550_; lean_object* v_modifiers_1551_; lean_object* v_declName_1552_; lean_object* v_binders_1553_; lean_object* v_numSectionVars_1554_; lean_object* v_type_1555_; lean_object* v_value_1556_; lean_object* v_termination_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1580_; 
v_v_1547_ = lean_array_uget(v_bs_1541_, v_i_1540_);
v_ref_1548_ = lean_ctor_get(v_v_1547_, 0);
v_kind_1549_ = lean_ctor_get_uint8(v_v_1547_, sizeof(void*)*9);
v_levelParams_1550_ = lean_ctor_get(v_v_1547_, 1);
v_modifiers_1551_ = lean_ctor_get(v_v_1547_, 2);
v_declName_1552_ = lean_ctor_get(v_v_1547_, 3);
v_binders_1553_ = lean_ctor_get(v_v_1547_, 4);
v_numSectionVars_1554_ = lean_ctor_get(v_v_1547_, 5);
v_type_1555_ = lean_ctor_get(v_v_1547_, 6);
v_value_1556_ = lean_ctor_get(v_v_1547_, 7);
v_termination_1557_ = lean_ctor_get(v_v_1547_, 8);
v_isSharedCheck_1580_ = !lean_is_exclusive(v_v_1547_);
if (v_isSharedCheck_1580_ == 0)
{
v___x_1559_ = v_v_1547_;
v_isShared_1560_ = v_isSharedCheck_1580_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_termination_1557_);
lean_inc(v_value_1556_);
lean_inc(v_type_1555_);
lean_inc(v_numSectionVars_1554_);
lean_inc(v_binders_1553_);
lean_inc(v_declName_1552_);
lean_inc(v_modifiers_1551_);
lean_inc(v_levelParams_1550_);
lean_inc(v_ref_1548_);
lean_dec(v_v_1547_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1580_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___x_1561_; lean_object* v_bs_x27_1562_; lean_object* v___x_1563_; 
v___x_1561_ = lean_unsigned_to_nat(0u);
v_bs_x27_1562_ = lean_array_uset(v_bs_1541_, v_i_1540_, v___x_1561_);
v___x_1563_ = l_Lean_Elab_WF_floatRecApp(v_value_1556_, v___y_1542_, v___y_1543_);
if (lean_obj_tag(v___x_1563_) == 0)
{
lean_object* v_a_1564_; lean_object* v___x_1566_; 
v_a_1564_ = lean_ctor_get(v___x_1563_, 0);
lean_inc(v_a_1564_);
lean_dec_ref_known(v___x_1563_, 1);
if (v_isShared_1560_ == 0)
{
lean_ctor_set(v___x_1559_, 7, v_a_1564_);
v___x_1566_ = v___x_1559_;
goto v_reusejp_1565_;
}
else
{
lean_object* v_reuseFailAlloc_1571_; 
v_reuseFailAlloc_1571_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_1571_, 0, v_ref_1548_);
lean_ctor_set(v_reuseFailAlloc_1571_, 1, v_levelParams_1550_);
lean_ctor_set(v_reuseFailAlloc_1571_, 2, v_modifiers_1551_);
lean_ctor_set(v_reuseFailAlloc_1571_, 3, v_declName_1552_);
lean_ctor_set(v_reuseFailAlloc_1571_, 4, v_binders_1553_);
lean_ctor_set(v_reuseFailAlloc_1571_, 5, v_numSectionVars_1554_);
lean_ctor_set(v_reuseFailAlloc_1571_, 6, v_type_1555_);
lean_ctor_set(v_reuseFailAlloc_1571_, 7, v_a_1564_);
lean_ctor_set(v_reuseFailAlloc_1571_, 8, v_termination_1557_);
lean_ctor_set_uint8(v_reuseFailAlloc_1571_, sizeof(void*)*9, v_kind_1549_);
v___x_1566_ = v_reuseFailAlloc_1571_;
goto v_reusejp_1565_;
}
v_reusejp_1565_:
{
size_t v___x_1567_; size_t v___x_1568_; lean_object* v___x_1569_; 
v___x_1567_ = ((size_t)1ULL);
v___x_1568_ = lean_usize_add(v_i_1540_, v___x_1567_);
v___x_1569_ = lean_array_uset(v_bs_x27_1562_, v_i_1540_, v___x_1566_);
v_i_1540_ = v___x_1568_;
v_bs_1541_ = v___x_1569_;
goto _start;
}
}
else
{
lean_object* v_a_1572_; lean_object* v___x_1574_; uint8_t v_isShared_1575_; uint8_t v_isSharedCheck_1579_; 
lean_dec_ref(v_bs_x27_1562_);
lean_del_object(v___x_1559_);
lean_dec_ref(v_termination_1557_);
lean_dec_ref(v_type_1555_);
lean_dec(v_numSectionVars_1554_);
lean_dec(v_binders_1553_);
lean_dec(v_declName_1552_);
lean_dec_ref(v_modifiers_1551_);
lean_dec(v_levelParams_1550_);
lean_dec(v_ref_1548_);
v_a_1572_ = lean_ctor_get(v___x_1563_, 0);
v_isSharedCheck_1579_ = !lean_is_exclusive(v___x_1563_);
if (v_isSharedCheck_1579_ == 0)
{
v___x_1574_ = v___x_1563_;
v_isShared_1575_ = v_isSharedCheck_1579_;
goto v_resetjp_1573_;
}
else
{
lean_inc(v_a_1572_);
lean_dec(v___x_1563_);
v___x_1574_ = lean_box(0);
v_isShared_1575_ = v_isSharedCheck_1579_;
goto v_resetjp_1573_;
}
v_resetjp_1573_:
{
lean_object* v___x_1577_; 
if (v_isShared_1575_ == 0)
{
v___x_1577_ = v___x_1574_;
goto v_reusejp_1576_;
}
else
{
lean_object* v_reuseFailAlloc_1578_; 
v_reuseFailAlloc_1578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1578_, 0, v_a_1572_);
v___x_1577_ = v_reuseFailAlloc_1578_;
goto v_reusejp_1576_;
}
v_reusejp_1576_:
{
return v___x_1577_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg___boxed(lean_object* v_sz_1581_, lean_object* v_i_1582_, lean_object* v_bs_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_){
_start:
{
size_t v_sz_boxed_1587_; size_t v_i_boxed_1588_; lean_object* v_res_1589_; 
v_sz_boxed_1587_ = lean_unbox_usize(v_sz_1581_);
lean_dec(v_sz_1581_);
v_i_boxed_1588_ = lean_unbox_usize(v_i_1582_);
lean_dec(v_i_1582_);
v_res_1589_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(v_sz_boxed_1587_, v_i_boxed_1588_, v_bs_1583_, v___y_1584_, v___y_1585_);
lean_dec(v___y_1585_);
lean_dec_ref(v___y_1584_);
return v_res_1589_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg___lam__0(lean_object* v___y_1590_, uint8_t v_isExporting_1591_, lean_object* v___x_1592_, lean_object* v___y_1593_, lean_object* v___x_1594_, lean_object* v_a_x3f_1595_){
_start:
{
lean_object* v___x_1597_; lean_object* v_env_1598_; lean_object* v_nextMacroScope_1599_; lean_object* v_ngen_1600_; lean_object* v_auxDeclNGen_1601_; lean_object* v_traceState_1602_; lean_object* v_recordedDeps_1603_; lean_object* v_messages_1604_; lean_object* v_infoState_1605_; lean_object* v_snapshotTasks_1606_; lean_object* v___x_1608_; uint8_t v_isShared_1609_; uint8_t v_isSharedCheck_1631_; 
v___x_1597_ = lean_st_ref_take(v___y_1590_);
v_env_1598_ = lean_ctor_get(v___x_1597_, 0);
v_nextMacroScope_1599_ = lean_ctor_get(v___x_1597_, 1);
v_ngen_1600_ = lean_ctor_get(v___x_1597_, 2);
v_auxDeclNGen_1601_ = lean_ctor_get(v___x_1597_, 3);
v_traceState_1602_ = lean_ctor_get(v___x_1597_, 4);
v_recordedDeps_1603_ = lean_ctor_get(v___x_1597_, 6);
v_messages_1604_ = lean_ctor_get(v___x_1597_, 7);
v_infoState_1605_ = lean_ctor_get(v___x_1597_, 8);
v_snapshotTasks_1606_ = lean_ctor_get(v___x_1597_, 9);
v_isSharedCheck_1631_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1631_ == 0)
{
lean_object* v_unused_1632_; 
v_unused_1632_ = lean_ctor_get(v___x_1597_, 5);
lean_dec(v_unused_1632_);
v___x_1608_ = v___x_1597_;
v_isShared_1609_ = v_isSharedCheck_1631_;
goto v_resetjp_1607_;
}
else
{
lean_inc(v_snapshotTasks_1606_);
lean_inc(v_infoState_1605_);
lean_inc(v_messages_1604_);
lean_inc(v_recordedDeps_1603_);
lean_inc(v_traceState_1602_);
lean_inc(v_auxDeclNGen_1601_);
lean_inc(v_ngen_1600_);
lean_inc(v_nextMacroScope_1599_);
lean_inc(v_env_1598_);
lean_dec(v___x_1597_);
v___x_1608_ = lean_box(0);
v_isShared_1609_ = v_isSharedCheck_1631_;
goto v_resetjp_1607_;
}
v_resetjp_1607_:
{
lean_object* v___x_1610_; lean_object* v___x_1612_; 
v___x_1610_ = l_Lean_Environment_setExporting(v_env_1598_, v_isExporting_1591_);
if (v_isShared_1609_ == 0)
{
lean_ctor_set(v___x_1608_, 5, v___x_1592_);
lean_ctor_set(v___x_1608_, 0, v___x_1610_);
v___x_1612_ = v___x_1608_;
goto v_reusejp_1611_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v___x_1610_);
lean_ctor_set(v_reuseFailAlloc_1630_, 1, v_nextMacroScope_1599_);
lean_ctor_set(v_reuseFailAlloc_1630_, 2, v_ngen_1600_);
lean_ctor_set(v_reuseFailAlloc_1630_, 3, v_auxDeclNGen_1601_);
lean_ctor_set(v_reuseFailAlloc_1630_, 4, v_traceState_1602_);
lean_ctor_set(v_reuseFailAlloc_1630_, 5, v___x_1592_);
lean_ctor_set(v_reuseFailAlloc_1630_, 6, v_recordedDeps_1603_);
lean_ctor_set(v_reuseFailAlloc_1630_, 7, v_messages_1604_);
lean_ctor_set(v_reuseFailAlloc_1630_, 8, v_infoState_1605_);
lean_ctor_set(v_reuseFailAlloc_1630_, 9, v_snapshotTasks_1606_);
v___x_1612_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1611_;
}
v_reusejp_1611_:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v_mctx_1615_; lean_object* v_zetaDeltaFVarIds_1616_; lean_object* v_postponed_1617_; lean_object* v_diag_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1628_; 
v___x_1613_ = lean_st_ref_put(v___y_1590_, v___x_1612_);
v___x_1614_ = lean_st_ref_take(v___y_1593_);
v_mctx_1615_ = lean_ctor_get(v___x_1614_, 0);
v_zetaDeltaFVarIds_1616_ = lean_ctor_get(v___x_1614_, 2);
v_postponed_1617_ = lean_ctor_get(v___x_1614_, 3);
v_diag_1618_ = lean_ctor_get(v___x_1614_, 4);
v_isSharedCheck_1628_ = !lean_is_exclusive(v___x_1614_);
if (v_isSharedCheck_1628_ == 0)
{
lean_object* v_unused_1629_; 
v_unused_1629_ = lean_ctor_get(v___x_1614_, 1);
lean_dec(v_unused_1629_);
v___x_1620_ = v___x_1614_;
v_isShared_1621_ = v_isSharedCheck_1628_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_diag_1618_);
lean_inc(v_postponed_1617_);
lean_inc(v_zetaDeltaFVarIds_1616_);
lean_inc(v_mctx_1615_);
lean_dec(v___x_1614_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1628_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1622_; lean_object* v___x_1624_; 
v___x_1622_ = lean_box(0);
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 1, v___x_1594_);
v___x_1624_ = v___x_1620_;
goto v_reusejp_1623_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v_mctx_1615_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v___x_1594_);
lean_ctor_set(v_reuseFailAlloc_1627_, 2, v_zetaDeltaFVarIds_1616_);
lean_ctor_set(v_reuseFailAlloc_1627_, 3, v_postponed_1617_);
lean_ctor_set(v_reuseFailAlloc_1627_, 4, v_diag_1618_);
v___x_1624_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1623_;
}
v_reusejp_1623_:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1625_ = lean_st_ref_put(v___y_1593_, v___x_1624_);
v___x_1626_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1626_, 0, v___x_1622_);
return v___x_1626_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg___lam__0___boxed(lean_object* v___y_1633_, lean_object* v_isExporting_1634_, lean_object* v___x_1635_, lean_object* v___y_1636_, lean_object* v___x_1637_, lean_object* v_a_x3f_1638_, lean_object* v___y_1639_){
_start:
{
uint8_t v_isExporting_boxed_1640_; lean_object* v_res_1641_; 
v_isExporting_boxed_1640_ = lean_unbox(v_isExporting_1634_);
v_res_1641_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg___lam__0(v___y_1633_, v_isExporting_boxed_1640_, v___x_1635_, v___y_1636_, v___x_1637_, v_a_x3f_1638_);
lean_dec(v_a_x3f_1638_);
lean_dec(v___y_1636_);
lean_dec(v___y_1633_);
return v_res_1641_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg(lean_object* v_x_1642_, uint8_t v_isExporting_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_){
_start:
{
lean_object* v___x_1651_; lean_object* v_env_1652_; lean_object* v___x_1653_; uint8_t v_isModule_1654_; 
v___x_1651_ = lean_st_ref_get(v___y_1649_);
v_env_1652_ = lean_ctor_get(v___x_1651_, 0);
lean_inc_ref(v_env_1652_);
lean_dec(v___x_1651_);
v___x_1653_ = l_Lean_Environment_header(v_env_1652_);
v_isModule_1654_ = lean_ctor_get_uint8(v___x_1653_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1653_);
if (v_isModule_1654_ == 0)
{
lean_object* v___x_1655_; 
lean_dec_ref(v_env_1652_);
lean_inc(v___y_1649_);
lean_inc_ref(v___y_1648_);
lean_inc(v___y_1647_);
lean_inc_ref(v___y_1646_);
lean_inc(v___y_1645_);
lean_inc_ref(v___y_1644_);
v___x_1655_ = lean_apply_7(v_x_1642_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, lean_box(0));
return v___x_1655_;
}
else
{
uint8_t v_isExporting_1656_; 
v_isExporting_1656_ = lean_ctor_get_uint8(v_env_1652_, sizeof(void*)*13);
lean_dec_ref(v_env_1652_);
if (v_isExporting_1643_ == 0)
{
if (v_isExporting_1656_ == 0)
{
lean_object* v___x_1723_; 
lean_inc(v___y_1649_);
lean_inc_ref(v___y_1648_);
lean_inc(v___y_1647_);
lean_inc_ref(v___y_1646_);
lean_inc(v___y_1645_);
lean_inc_ref(v___y_1644_);
v___x_1723_ = lean_apply_7(v_x_1642_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, lean_box(0));
return v___x_1723_;
}
else
{
goto v___jp_1657_;
}
}
else
{
if (v_isExporting_1656_ == 0)
{
goto v___jp_1657_;
}
else
{
lean_object* v___x_1724_; 
lean_inc(v___y_1649_);
lean_inc_ref(v___y_1648_);
lean_inc(v___y_1647_);
lean_inc_ref(v___y_1646_);
lean_inc(v___y_1645_);
lean_inc_ref(v___y_1644_);
v___x_1724_ = lean_apply_7(v_x_1642_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, lean_box(0));
return v___x_1724_;
}
}
v___jp_1657_:
{
lean_object* v___x_1658_; lean_object* v_env_1659_; lean_object* v_nextMacroScope_1660_; lean_object* v_ngen_1661_; lean_object* v_auxDeclNGen_1662_; lean_object* v_traceState_1663_; lean_object* v_recordedDeps_1664_; lean_object* v_messages_1665_; lean_object* v_infoState_1666_; lean_object* v_snapshotTasks_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1721_; 
v___x_1658_ = lean_st_ref_take(v___y_1649_);
v_env_1659_ = lean_ctor_get(v___x_1658_, 0);
v_nextMacroScope_1660_ = lean_ctor_get(v___x_1658_, 1);
v_ngen_1661_ = lean_ctor_get(v___x_1658_, 2);
v_auxDeclNGen_1662_ = lean_ctor_get(v___x_1658_, 3);
v_traceState_1663_ = lean_ctor_get(v___x_1658_, 4);
v_recordedDeps_1664_ = lean_ctor_get(v___x_1658_, 6);
v_messages_1665_ = lean_ctor_get(v___x_1658_, 7);
v_infoState_1666_ = lean_ctor_get(v___x_1658_, 8);
v_snapshotTasks_1667_ = lean_ctor_get(v___x_1658_, 9);
v_isSharedCheck_1721_ = !lean_is_exclusive(v___x_1658_);
if (v_isSharedCheck_1721_ == 0)
{
lean_object* v_unused_1722_; 
v_unused_1722_ = lean_ctor_get(v___x_1658_, 5);
lean_dec(v_unused_1722_);
v___x_1669_ = v___x_1658_;
v_isShared_1670_ = v_isSharedCheck_1721_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_snapshotTasks_1667_);
lean_inc(v_infoState_1666_);
lean_inc(v_messages_1665_);
lean_inc(v_recordedDeps_1664_);
lean_inc(v_traceState_1663_);
lean_inc(v_auxDeclNGen_1662_);
lean_inc(v_ngen_1661_);
lean_inc(v_nextMacroScope_1660_);
lean_inc(v_env_1659_);
lean_dec(v___x_1658_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1721_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1674_; 
v___x_1671_ = l_Lean_Environment_setExporting(v_env_1659_, v_isExporting_1643_);
v___x_1672_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__1);
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 5, v___x_1672_);
lean_ctor_set(v___x_1669_, 0, v___x_1671_);
v___x_1674_ = v___x_1669_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1720_; 
v_reuseFailAlloc_1720_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1720_, 0, v___x_1671_);
lean_ctor_set(v_reuseFailAlloc_1720_, 1, v_nextMacroScope_1660_);
lean_ctor_set(v_reuseFailAlloc_1720_, 2, v_ngen_1661_);
lean_ctor_set(v_reuseFailAlloc_1720_, 3, v_auxDeclNGen_1662_);
lean_ctor_set(v_reuseFailAlloc_1720_, 4, v_traceState_1663_);
lean_ctor_set(v_reuseFailAlloc_1720_, 5, v___x_1672_);
lean_ctor_set(v_reuseFailAlloc_1720_, 6, v_recordedDeps_1664_);
lean_ctor_set(v_reuseFailAlloc_1720_, 7, v_messages_1665_);
lean_ctor_set(v_reuseFailAlloc_1720_, 8, v_infoState_1666_);
lean_ctor_set(v_reuseFailAlloc_1720_, 9, v_snapshotTasks_1667_);
v___x_1674_ = v_reuseFailAlloc_1720_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v_mctx_1677_; lean_object* v_zetaDeltaFVarIds_1678_; lean_object* v_postponed_1679_; lean_object* v_diag_1680_; lean_object* v___x_1682_; uint8_t v_isShared_1683_; uint8_t v_isSharedCheck_1718_; 
v___x_1675_ = lean_st_ref_put(v___y_1649_, v___x_1674_);
v___x_1676_ = lean_st_ref_take(v___y_1647_);
v_mctx_1677_ = lean_ctor_get(v___x_1676_, 0);
v_zetaDeltaFVarIds_1678_ = lean_ctor_get(v___x_1676_, 2);
v_postponed_1679_ = lean_ctor_get(v___x_1676_, 3);
v_diag_1680_ = lean_ctor_get(v___x_1676_, 4);
v_isSharedCheck_1718_ = !lean_is_exclusive(v___x_1676_);
if (v_isSharedCheck_1718_ == 0)
{
lean_object* v_unused_1719_; 
v_unused_1719_ = lean_ctor_get(v___x_1676_, 1);
lean_dec(v_unused_1719_);
v___x_1682_ = v___x_1676_;
v_isShared_1683_ = v_isSharedCheck_1718_;
goto v_resetjp_1681_;
}
else
{
lean_inc(v_diag_1680_);
lean_inc(v_postponed_1679_);
lean_inc(v_zetaDeltaFVarIds_1678_);
lean_inc(v_mctx_1677_);
lean_dec(v___x_1676_);
v___x_1682_ = lean_box(0);
v_isShared_1683_ = v_isSharedCheck_1718_;
goto v_resetjp_1681_;
}
v_resetjp_1681_:
{
lean_object* v___x_1684_; lean_object* v___x_1686_; 
v___x_1684_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__5);
if (v_isShared_1683_ == 0)
{
lean_ctor_set(v___x_1682_, 1, v___x_1684_);
v___x_1686_ = v___x_1682_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v_mctx_1677_);
lean_ctor_set(v_reuseFailAlloc_1717_, 1, v___x_1684_);
lean_ctor_set(v_reuseFailAlloc_1717_, 2, v_zetaDeltaFVarIds_1678_);
lean_ctor_set(v_reuseFailAlloc_1717_, 3, v_postponed_1679_);
lean_ctor_set(v_reuseFailAlloc_1717_, 4, v_diag_1680_);
v___x_1686_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
lean_object* v___x_1687_; lean_object* v_r_1688_; 
v___x_1687_ = lean_st_ref_put(v___y_1647_, v___x_1686_);
lean_inc(v___y_1649_);
lean_inc_ref(v___y_1648_);
lean_inc(v___y_1647_);
lean_inc_ref(v___y_1646_);
lean_inc(v___y_1645_);
lean_inc_ref(v___y_1644_);
v_r_1688_ = lean_apply_7(v_x_1642_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, lean_box(0));
if (lean_obj_tag(v_r_1688_) == 0)
{
lean_object* v_a_1689_; lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1705_; 
v_a_1689_ = lean_ctor_get(v_r_1688_, 0);
v_isSharedCheck_1705_ = !lean_is_exclusive(v_r_1688_);
if (v_isSharedCheck_1705_ == 0)
{
v___x_1691_ = v_r_1688_;
v_isShared_1692_ = v_isSharedCheck_1705_;
goto v_resetjp_1690_;
}
else
{
lean_inc(v_a_1689_);
lean_dec(v_r_1688_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1705_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
lean_object* v___x_1694_; 
lean_inc(v_a_1689_);
if (v_isShared_1692_ == 0)
{
lean_ctor_set_tag(v___x_1691_, 1);
v___x_1694_ = v___x_1691_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_a_1689_);
v___x_1694_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
lean_object* v___x_1695_; lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1702_; 
v___x_1695_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg___lam__0(v___y_1649_, v_isExporting_1656_, v___x_1672_, v___y_1647_, v___x_1684_, v___x_1694_);
lean_dec_ref(v___x_1694_);
v_isSharedCheck_1702_ = !lean_is_exclusive(v___x_1695_);
if (v_isSharedCheck_1702_ == 0)
{
lean_object* v_unused_1703_; 
v_unused_1703_ = lean_ctor_get(v___x_1695_, 0);
lean_dec(v_unused_1703_);
v___x_1697_ = v___x_1695_;
v_isShared_1698_ = v_isSharedCheck_1702_;
goto v_resetjp_1696_;
}
else
{
lean_dec(v___x_1695_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1702_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v___x_1700_; 
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 0, v_a_1689_);
v___x_1700_ = v___x_1697_;
goto v_reusejp_1699_;
}
else
{
lean_object* v_reuseFailAlloc_1701_; 
v_reuseFailAlloc_1701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1701_, 0, v_a_1689_);
v___x_1700_ = v_reuseFailAlloc_1701_;
goto v_reusejp_1699_;
}
v_reusejp_1699_:
{
return v___x_1700_;
}
}
}
}
}
else
{
lean_object* v_a_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1710_; uint8_t v_isShared_1711_; uint8_t v_isSharedCheck_1715_; 
v_a_1706_ = lean_ctor_get(v_r_1688_, 0);
lean_inc(v_a_1706_);
lean_dec_ref_known(v_r_1688_, 1);
v___x_1707_ = lean_box(0);
v___x_1708_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg___lam__0(v___y_1649_, v_isExporting_1656_, v___x_1672_, v___y_1647_, v___x_1684_, v___x_1707_);
v_isSharedCheck_1715_ = !lean_is_exclusive(v___x_1708_);
if (v_isSharedCheck_1715_ == 0)
{
lean_object* v_unused_1716_; 
v_unused_1716_ = lean_ctor_get(v___x_1708_, 0);
lean_dec(v_unused_1716_);
v___x_1710_ = v___x_1708_;
v_isShared_1711_ = v_isSharedCheck_1715_;
goto v_resetjp_1709_;
}
else
{
lean_dec(v___x_1708_);
v___x_1710_ = lean_box(0);
v_isShared_1711_ = v_isSharedCheck_1715_;
goto v_resetjp_1709_;
}
v_resetjp_1709_:
{
lean_object* v___x_1713_; 
if (v_isShared_1711_ == 0)
{
lean_ctor_set_tag(v___x_1710_, 1);
lean_ctor_set(v___x_1710_, 0, v_a_1706_);
v___x_1713_ = v___x_1710_;
goto v_reusejp_1712_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_a_1706_);
v___x_1713_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1712_;
}
v_reusejp_1712_:
{
return v___x_1713_;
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg___boxed(lean_object* v_x_1725_, lean_object* v_isExporting_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_){
_start:
{
uint8_t v_isExporting_boxed_1734_; lean_object* v_res_1735_; 
v_isExporting_boxed_1734_ = lean_unbox(v_isExporting_1726_);
v_res_1735_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg(v_x_1725_, v_isExporting_boxed_1734_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_, v___y_1732_);
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
lean_dec(v___y_1730_);
lean_dec_ref(v___y_1729_);
lean_dec(v___y_1728_);
lean_dec_ref(v___y_1727_);
return v_res_1735_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20___redArg(lean_object* v_x_1736_, uint8_t v_when_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_){
_start:
{
if (v_when_1737_ == 0)
{
lean_object* v___x_1745_; 
lean_inc(v___y_1743_);
lean_inc_ref(v___y_1742_);
lean_inc(v___y_1741_);
lean_inc_ref(v___y_1740_);
lean_inc(v___y_1739_);
lean_inc_ref(v___y_1738_);
v___x_1745_ = lean_apply_7(v_x_1736_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, lean_box(0));
return v___x_1745_;
}
else
{
uint8_t v___x_1746_; lean_object* v___x_1747_; 
v___x_1746_ = 0;
v___x_1747_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg(v_x_1736_, v___x_1746_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_);
return v___x_1747_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20___redArg___boxed(lean_object* v_x_1748_, lean_object* v_when_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_){
_start:
{
uint8_t v_when_boxed_1757_; lean_object* v_res_1758_; 
v_when_boxed_1757_ = lean_unbox(v_when_1749_);
v_res_1758_ = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20___redArg(v_x_1748_, v_when_boxed_1757_, v___y_1750_, v___y_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_);
lean_dec(v___y_1755_);
lean_dec_ref(v___y_1754_);
lean_dec(v___y_1753_);
lean_dec_ref(v___y_1752_);
lean_dec(v___y_1751_);
lean_dec_ref(v___y_1750_);
return v_res_1758_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(size_t v_sz_1759_, size_t v_i_1760_, lean_object* v_bs_1761_){
_start:
{
uint8_t v___x_1762_; 
v___x_1762_ = lean_usize_dec_lt(v_i_1760_, v_sz_1759_);
if (v___x_1762_ == 0)
{
lean_object* v___x_1763_; 
v___x_1763_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1763_, 0, v_bs_1761_);
return v___x_1763_;
}
else
{
lean_object* v_v_1764_; 
v_v_1764_ = lean_array_uget_borrowed(v_bs_1761_, v_i_1760_);
if (lean_obj_tag(v_v_1764_) == 0)
{
lean_object* v___x_1765_; 
lean_dec_ref(v_bs_1761_);
v___x_1765_ = lean_box(0);
return v___x_1765_;
}
else
{
lean_object* v_val_1766_; lean_object* v___x_1767_; lean_object* v_bs_x27_1768_; size_t v___x_1769_; size_t v___x_1770_; lean_object* v___x_1771_; 
v_val_1766_ = lean_ctor_get(v_v_1764_, 0);
lean_inc(v_val_1766_);
v___x_1767_ = lean_unsigned_to_nat(0u);
v_bs_x27_1768_ = lean_array_uset(v_bs_1761_, v_i_1760_, v___x_1767_);
v___x_1769_ = ((size_t)1ULL);
v___x_1770_ = lean_usize_add(v_i_1760_, v___x_1769_);
v___x_1771_ = lean_array_uset(v_bs_x27_1768_, v_i_1760_, v_val_1766_);
v_i_1760_ = v___x_1770_;
v_bs_1761_ = v___x_1771_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1___boxed(lean_object* v_sz_1773_, lean_object* v_i_1774_, lean_object* v_bs_1775_){
_start:
{
size_t v_sz_boxed_1776_; size_t v_i_boxed_1777_; lean_object* v_res_1778_; 
v_sz_boxed_1776_ = lean_unbox_usize(v_sz_1773_);
lean_dec(v_sz_1773_);
v_i_boxed_1777_ = lean_unbox_usize(v_i_1774_);
lean_dec(v_i_1774_);
v_res_1778_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(v_sz_boxed_1776_, v_i_boxed_1777_, v_bs_1775_);
return v_res_1778_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__4(void){
_start:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1786_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__3));
v___x_1787_ = l_Lean_stringToMessageData(v___x_1786_);
return v___x_1787_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__6(void){
_start:
{
lean_object* v___x_1789_; lean_object* v___x_1790_; 
v___x_1789_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__5));
v___x_1790_ = l_Lean_stringToMessageData(v___x_1789_);
return v___x_1790_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__8(void){
_start:
{
lean_object* v___x_1792_; lean_object* v___x_1793_; 
v___x_1792_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__7));
v___x_1793_ = l_Lean_stringToMessageData(v___x_1792_);
return v___x_1793_;
}
}
static lean_object* _init_l_Lean_Elab_wfRecursion___closed__10(void){
_start:
{
lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1795_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__9));
v___x_1796_ = l_Lean_stringToMessageData(v___x_1795_);
return v___x_1796_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion(lean_object* v_docCtx_1799_, lean_object* v_preDefs_1800_, lean_object* v_termMeasure_x3fs_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_){
_start:
{
size_t v_sz_1809_; size_t v___x_1810_; lean_object* v_termMeasures_x3f_1811_; size_t v_sz_1812_; lean_object* v___x_1813_; 
v_sz_1809_ = lean_array_size(v_termMeasure_x3fs_1801_);
v___x_1810_ = ((size_t)0ULL);
v_termMeasures_x3f_1811_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__1(v_sz_1809_, v___x_1810_, v_termMeasure_x3fs_1801_);
v_sz_1812_ = lean_array_size(v_preDefs_1800_);
v___x_1813_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(v_sz_1812_, v___x_1810_, v_preDefs_1800_, v_a_1806_, v_a_1807_);
if (lean_obj_tag(v___x_1813_) == 0)
{
lean_object* v_a_1814_; lean_object* v___x_1815_; lean_object* v___y_1817_; lean_object* v___y_1818_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v___y_1821_; lean_object* v___y_1822_; lean_object* v___y_1823_; lean_object* v___y_1824_; size_t v_sz_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; lean_object* v___f_1832_; lean_object* v___x_1833_; lean_object* v_env_1834_; lean_object* v___x_1835_; lean_object* v___x_1836_; 
v_a_1814_ = lean_ctor_get(v___x_1813_, 0);
lean_inc_n(v_a_1814_, 2);
lean_dec_ref_known(v___x_1813_, 1);
v___x_1815_ = lean_box(0);
v_sz_1829_ = lean_array_size(v_a_1814_);
v___x_1830_ = lean_box_usize(v_sz_1829_);
v___x_1831_ = ((lean_object*)(l_Lean_Elab_wfRecursion___boxed__const__1));
v___f_1832_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__0___boxed), 11, 4);
lean_closure_set(v___f_1832_, 0, v_a_1814_);
lean_closure_set(v___f_1832_, 1, v___x_1830_);
lean_closure_set(v___f_1832_, 2, v___x_1831_);
lean_closure_set(v___f_1832_, 3, v___x_1815_);
v___x_1833_ = lean_st_ref_get(v_a_1807_);
v_env_1834_ = lean_ctor_get(v___x_1833_, 0);
lean_inc_ref(v_env_1834_);
lean_dec(v___x_1833_);
v___x_1835_ = l_Lean_Environment_unlockAsync(v_env_1834_);
v___x_1836_ = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v___x_1835_, v___f_1832_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_);
if (lean_obj_tag(v___x_1836_) == 0)
{
lean_object* v_a_1837_; lean_object* v_snd_1838_; lean_object* v_fst_1839_; lean_object* v___x_1841_; uint8_t v_isShared_1842_; uint8_t v_isSharedCheck_2024_; 
v_a_1837_ = lean_ctor_get(v___x_1836_, 0);
lean_inc(v_a_1837_);
lean_dec_ref_known(v___x_1836_, 1);
v_snd_1838_ = lean_ctor_get(v_a_1837_, 1);
v_fst_1839_ = lean_ctor_get(v_a_1837_, 0);
v_isSharedCheck_2024_ = !lean_is_exclusive(v_a_1837_);
if (v_isSharedCheck_2024_ == 0)
{
v___x_1841_ = v_a_1837_;
v_isShared_1842_ = v_isSharedCheck_2024_;
goto v_resetjp_1840_;
}
else
{
lean_inc(v_snd_1838_);
lean_inc(v_fst_1839_);
lean_dec(v_a_1837_);
v___x_1841_ = lean_box(0);
v_isShared_1842_ = v_isSharedCheck_2024_;
goto v_resetjp_1840_;
}
v_resetjp_1840_:
{
lean_object* v_fst_1843_; lean_object* v_snd_1844_; lean_object* v___x_1846_; uint8_t v_isShared_1847_; uint8_t v_isSharedCheck_2023_; 
v_fst_1843_ = lean_ctor_get(v_snd_1838_, 0);
v_snd_1844_ = lean_ctor_get(v_snd_1838_, 1);
v_isSharedCheck_2023_ = !lean_is_exclusive(v_snd_1838_);
if (v_isSharedCheck_2023_ == 0)
{
v___x_1846_ = v_snd_1838_;
v_isShared_1847_ = v_isSharedCheck_2023_;
goto v_resetjp_1845_;
}
else
{
lean_inc(v_snd_1844_);
lean_inc(v_fst_1843_);
lean_dec(v_snd_1838_);
v___x_1846_ = lean_box(0);
v_isShared_1847_ = v_isSharedCheck_2023_;
goto v_resetjp_1845_;
}
v_resetjp_1845_:
{
lean_object* v___y_1849_; lean_object* v___y_1850_; uint8_t v___y_1851_; lean_object* v___y_1852_; lean_object* v___y_1853_; lean_object* v___y_1854_; lean_object* v___y_1855_; lean_object* v___y_1856_; lean_object* v___y_1857_; lean_object* v___f_1907_; lean_object* v___x_1908_; lean_object* v___y_1910_; lean_object* v___y_1911_; lean_object* v_wf_1912_; lean_object* v___y_1913_; lean_object* v___y_1914_; lean_object* v___y_1915_; lean_object* v___y_1916_; lean_object* v___y_1917_; lean_object* v___y_1918_; lean_object* v___y_1955_; lean_object* v___y_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1960_; lean_object* v___y_1961_; lean_object* v___y_1962_; lean_object* v___y_1963_; lean_object* v___y_1977_; lean_object* v___y_1978_; lean_object* v___y_1979_; lean_object* v___y_1980_; lean_object* v___y_1981_; lean_object* v___y_1982_; lean_object* v___x_2014_; lean_object* v_a_2015_; uint8_t v___x_2016_; 
lean_inc(v_snd_1844_);
v___f_1907_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__1___boxed), 8, 1);
lean_closure_set(v___f_1907_, 0, v_snd_1844_);
v___x_1908_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__2));
v___x_2014_ = l_Lean_Elab_wfRecursion___lam__2(v___x_1908_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_);
v_a_2015_ = lean_ctor_get(v___x_2014_, 0);
lean_inc(v_a_2015_);
lean_dec_ref(v___x_2014_);
v___x_2016_ = lean_unbox(v_a_2015_);
lean_dec(v_a_2015_);
if (v___x_2016_ == 0)
{
v___y_1977_ = v_a_1802_;
v___y_1978_ = v_a_1803_;
v___y_1979_ = v_a_1804_;
v___y_1980_ = v_a_1805_;
v___y_1981_ = v_a_1806_;
v___y_1982_ = v_a_1807_;
goto v___jp_1976_;
}
else
{
lean_object* v_value_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; 
v_value_2017_ = lean_ctor_get(v_snd_1844_, 7);
v___x_2018_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__10, &l_Lean_Elab_wfRecursion___closed__10_once, _init_l_Lean_Elab_wfRecursion___closed__10);
lean_inc_ref(v_value_2017_);
v___x_2019_ = l_Lean_MessageData_ofExpr(v_value_2017_);
v___x_2020_ = l_Lean_indentD(v___x_2019_);
v___x_2021_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2021_, 0, v___x_2018_);
lean_ctor_set(v___x_2021_, 1, v___x_2020_);
v___x_2022_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg(v___x_1908_, v___x_2021_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_);
if (lean_obj_tag(v___x_2022_) == 0)
{
lean_dec_ref_known(v___x_2022_, 1);
v___y_1977_ = v_a_1802_;
v___y_1978_ = v_a_1803_;
v___y_1979_ = v_a_1804_;
v___y_1980_ = v_a_1805_;
v___y_1981_ = v_a_1806_;
v___y_1982_ = v_a_1807_;
goto v___jp_1976_;
}
else
{
lean_dec_ref(v___f_1907_);
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_del_object(v___x_1841_);
lean_dec(v_fst_1839_);
lean_dec(v_a_1814_);
lean_dec(v_termMeasures_x3f_1811_);
lean_dec_ref(v_docCtx_1799_);
return v___x_2022_;
}
}
v___jp_1848_:
{
lean_object* v___x_1858_; 
lean_inc_ref(v___y_1850_);
lean_inc(v_a_1814_);
lean_inc(v_fst_1843_);
lean_inc(v_fst_1839_);
v___x_1858_ = l_Lean_Elab_WF_preDefsFromUnaryNonRec(v_fst_1839_, v_fst_1843_, v_a_1814_, v___y_1850_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
if (lean_obj_tag(v___x_1858_) == 0)
{
lean_object* v_a_1859_; lean_object* v___x_1860_; 
v_a_1859_ = lean_ctor_get(v___x_1858_, 0);
lean_inc(v_a_1859_);
lean_dec_ref_known(v___x_1858_, 1);
lean_inc_ref(v___y_1850_);
lean_inc(v_a_1814_);
lean_inc_ref(v_docCtx_1799_);
v___x_1860_ = l_Lean_Elab_Mutual_addPreDefsFromUnary(v_docCtx_1799_, v_a_1814_, v_a_1859_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
lean_dec(v_a_1859_);
if (lean_obj_tag(v___x_1860_) == 0)
{
lean_object* v___x_1861_; 
lean_dec_ref_known(v___x_1860_, 1);
lean_inc(v_a_1814_);
v___x_1861_ = l_Lean_Elab_addAndCompilePartialRec(v_docCtx_1799_, v_a_1814_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
if (lean_obj_tag(v___x_1861_) == 0)
{
lean_object* v___x_1862_; 
lean_dec_ref_known(v___x_1861_, 1);
v___x_1862_ = l_Lean_Elab_Mutual_cleanPreDef(v_snd_1844_, v___y_1851_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
if (lean_obj_tag(v___x_1862_) == 0)
{
lean_object* v_a_1863_; lean_object* v___x_1864_; 
v_a_1863_ = lean_ctor_get(v___x_1862_, 0);
lean_inc(v_a_1863_);
lean_dec_ref_known(v___x_1862_, 1);
v___x_1864_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18___redArg(v_sz_1829_, v___x_1810_, v_a_1814_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
if (lean_obj_tag(v___x_1864_) == 0)
{
lean_object* v_a_1865_; lean_object* v_declName_1866_; lean_object* v___x_1867_; 
v_a_1865_ = lean_ctor_get(v___x_1864_, 0);
lean_inc_n(v_a_1865_, 2);
lean_dec_ref_known(v___x_1864_, 1);
v_declName_1866_ = lean_ctor_get(v___y_1850_, 3);
lean_inc_n(v_declName_1866_, 2);
lean_dec_ref(v___y_1850_);
v___x_1867_ = l_Lean_Elab_WF_registerEqnsInfo(v_a_1865_, v_declName_1866_, v_fst_1839_, v_fst_1843_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
if (lean_obj_tag(v___x_1867_) == 0)
{
lean_object* v_declName_1868_; lean_object* v_type_1869_; lean_object* v___x_1870_; 
lean_dec_ref_known(v___x_1867_, 1);
v_declName_1868_ = lean_ctor_get(v_a_1863_, 3);
v_type_1869_ = lean_ctor_get(v_a_1863_, 6);
lean_inc(v_declName_1868_);
v___x_1870_ = l_Lean_Meta_markAsRecursive___redArg(v_declName_1868_, v___y_1857_);
if (lean_obj_tag(v___x_1870_) == 0)
{
lean_object* v___x_1871_; 
lean_dec_ref_known(v___x_1870_, 1);
lean_inc_ref(v_type_1869_);
v___x_1871_ = l_Lean_Meta_isProp(v_type_1869_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
if (lean_obj_tag(v___x_1871_) == 0)
{
lean_object* v_a_1872_; uint8_t v___x_1873_; 
v_a_1872_ = lean_ctor_get(v___x_1871_, 0);
lean_inc(v_a_1872_);
lean_dec_ref_known(v___x_1871_, 1);
v___x_1873_ = lean_unbox(v_a_1872_);
lean_dec(v_a_1872_);
if (v___x_1873_ == 0)
{
lean_object* v___x_1874_; 
lean_inc(v_declName_1866_);
v___x_1874_ = l_Lean_Elab_WF_mkUnfoldEq(v_a_1863_, v_declName_1866_, v___y_1849_, v___y_1854_, v___y_1855_, v___y_1856_, v___y_1857_);
if (lean_obj_tag(v___x_1874_) == 0)
{
lean_dec_ref_known(v___x_1874_, 1);
v___y_1817_ = v_a_1865_;
v___y_1818_ = v_declName_1866_;
v___y_1819_ = v___y_1852_;
v___y_1820_ = v___y_1853_;
v___y_1821_ = v___y_1854_;
v___y_1822_ = v___y_1855_;
v___y_1823_ = v___y_1856_;
v___y_1824_ = v___y_1857_;
goto v___jp_1816_;
}
else
{
lean_dec(v_declName_1866_);
lean_dec(v_a_1865_);
return v___x_1874_;
}
}
else
{
lean_dec(v_a_1863_);
lean_dec_ref(v___y_1849_);
v___y_1817_ = v_a_1865_;
v___y_1818_ = v_declName_1866_;
v___y_1819_ = v___y_1852_;
v___y_1820_ = v___y_1853_;
v___y_1821_ = v___y_1854_;
v___y_1822_ = v___y_1855_;
v___y_1823_ = v___y_1856_;
v___y_1824_ = v___y_1857_;
goto v___jp_1816_;
}
}
else
{
lean_object* v_a_1875_; lean_object* v___x_1877_; uint8_t v_isShared_1878_; uint8_t v_isSharedCheck_1882_; 
lean_dec(v_declName_1866_);
lean_dec(v_a_1865_);
lean_dec(v_a_1863_);
lean_dec_ref(v___y_1849_);
v_a_1875_ = lean_ctor_get(v___x_1871_, 0);
v_isSharedCheck_1882_ = !lean_is_exclusive(v___x_1871_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1877_ = v___x_1871_;
v_isShared_1878_ = v_isSharedCheck_1882_;
goto v_resetjp_1876_;
}
else
{
lean_inc(v_a_1875_);
lean_dec(v___x_1871_);
v___x_1877_ = lean_box(0);
v_isShared_1878_ = v_isSharedCheck_1882_;
goto v_resetjp_1876_;
}
v_resetjp_1876_:
{
lean_object* v___x_1880_; 
if (v_isShared_1878_ == 0)
{
v___x_1880_ = v___x_1877_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v_a_1875_);
v___x_1880_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
return v___x_1880_;
}
}
}
}
else
{
lean_dec(v_declName_1866_);
lean_dec(v_a_1865_);
lean_dec(v_a_1863_);
lean_dec_ref(v___y_1849_);
return v___x_1870_;
}
}
else
{
lean_dec(v_declName_1866_);
lean_dec(v_a_1865_);
lean_dec(v_a_1863_);
lean_dec_ref(v___y_1849_);
return v___x_1867_;
}
}
else
{
lean_object* v_a_1883_; lean_object* v___x_1885_; uint8_t v_isShared_1886_; uint8_t v_isSharedCheck_1890_; 
lean_dec(v_a_1863_);
lean_dec_ref(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v_fst_1843_);
lean_dec(v_fst_1839_);
v_a_1883_ = lean_ctor_get(v___x_1864_, 0);
v_isSharedCheck_1890_ = !lean_is_exclusive(v___x_1864_);
if (v_isSharedCheck_1890_ == 0)
{
v___x_1885_ = v___x_1864_;
v_isShared_1886_ = v_isSharedCheck_1890_;
goto v_resetjp_1884_;
}
else
{
lean_inc(v_a_1883_);
lean_dec(v___x_1864_);
v___x_1885_ = lean_box(0);
v_isShared_1886_ = v_isSharedCheck_1890_;
goto v_resetjp_1884_;
}
v_resetjp_1884_:
{
lean_object* v___x_1888_; 
if (v_isShared_1886_ == 0)
{
v___x_1888_ = v___x_1885_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1889_; 
v_reuseFailAlloc_1889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1889_, 0, v_a_1883_);
v___x_1888_ = v_reuseFailAlloc_1889_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
return v___x_1888_;
}
}
}
}
else
{
lean_object* v_a_1891_; lean_object* v___x_1893_; uint8_t v_isShared_1894_; uint8_t v_isSharedCheck_1898_; 
lean_dec_ref(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v_fst_1843_);
lean_dec(v_fst_1839_);
lean_dec(v_a_1814_);
v_a_1891_ = lean_ctor_get(v___x_1862_, 0);
v_isSharedCheck_1898_ = !lean_is_exclusive(v___x_1862_);
if (v_isSharedCheck_1898_ == 0)
{
v___x_1893_ = v___x_1862_;
v_isShared_1894_ = v_isSharedCheck_1898_;
goto v_resetjp_1892_;
}
else
{
lean_inc(v_a_1891_);
lean_dec(v___x_1862_);
v___x_1893_ = lean_box(0);
v_isShared_1894_ = v_isSharedCheck_1898_;
goto v_resetjp_1892_;
}
v_resetjp_1892_:
{
lean_object* v___x_1896_; 
if (v_isShared_1894_ == 0)
{
v___x_1896_ = v___x_1893_;
goto v_reusejp_1895_;
}
else
{
lean_object* v_reuseFailAlloc_1897_; 
v_reuseFailAlloc_1897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1897_, 0, v_a_1891_);
v___x_1896_ = v_reuseFailAlloc_1897_;
goto v_reusejp_1895_;
}
v_reusejp_1895_:
{
return v___x_1896_;
}
}
}
}
else
{
lean_dec_ref(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_fst_1839_);
lean_dec(v_a_1814_);
return v___x_1861_;
}
}
else
{
lean_dec_ref(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_fst_1839_);
lean_dec(v_a_1814_);
lean_dec_ref(v_docCtx_1799_);
return v___x_1860_;
}
}
else
{
lean_object* v_a_1899_; lean_object* v___x_1901_; uint8_t v_isShared_1902_; uint8_t v_isSharedCheck_1906_; 
lean_dec_ref(v___y_1850_);
lean_dec_ref(v___y_1849_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_fst_1839_);
lean_dec(v_a_1814_);
lean_dec_ref(v_docCtx_1799_);
v_a_1899_ = lean_ctor_get(v___x_1858_, 0);
v_isSharedCheck_1906_ = !lean_is_exclusive(v___x_1858_);
if (v_isSharedCheck_1906_ == 0)
{
v___x_1901_ = v___x_1858_;
v_isShared_1902_ = v_isSharedCheck_1906_;
goto v_resetjp_1900_;
}
else
{
lean_inc(v_a_1899_);
lean_dec(v___x_1858_);
v___x_1901_ = lean_box(0);
v_isShared_1902_ = v_isSharedCheck_1906_;
goto v_resetjp_1900_;
}
v_resetjp_1900_:
{
lean_object* v___x_1904_; 
if (v_isShared_1902_ == 0)
{
v___x_1904_ = v___x_1901_;
goto v_reusejp_1903_;
}
else
{
lean_object* v_reuseFailAlloc_1905_; 
v_reuseFailAlloc_1905_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1905_, 0, v_a_1899_);
v___x_1904_ = v_reuseFailAlloc_1905_;
goto v_reusejp_1903_;
}
v_reusejp_1903_:
{
return v___x_1904_;
}
}
}
}
v___jp_1909_:
{
lean_object* v_declName_1919_; lean_object* v_type_1920_; lean_object* v_numFixed_1921_; lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___f_1924_; lean_object* v___x_1925_; uint8_t v___x_1926_; lean_object* v___x_1927_; 
v_declName_1919_ = lean_ctor_get(v_snd_1844_, 3);
v_type_1920_ = lean_ctor_get(v_snd_1844_, 6);
v_numFixed_1921_ = lean_ctor_get(v_fst_1839_, 0);
v___x_1922_ = lean_box_usize(v_sz_1829_);
v___x_1923_ = ((lean_object*)(l_Lean_Elab_wfRecursion___boxed__const__1));
lean_inc(v_fst_1839_);
lean_inc(v_declName_1919_);
lean_inc(v_fst_1843_);
lean_inc(v_snd_1844_);
lean_inc(v_a_1814_);
v___f_1924_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__4___boxed), 20, 11);
lean_closure_set(v___f_1924_, 0, v___x_1922_);
lean_closure_set(v___f_1924_, 1, v___x_1923_);
lean_closure_set(v___f_1924_, 2, v_a_1814_);
lean_closure_set(v___f_1924_, 3, v_snd_1844_);
lean_closure_set(v___f_1924_, 4, v___y_1910_);
lean_closure_set(v___f_1924_, 5, v_fst_1843_);
lean_closure_set(v___f_1924_, 6, v___x_1815_);
lean_closure_set(v___f_1924_, 7, v___x_1908_);
lean_closure_set(v___f_1924_, 8, v_declName_1919_);
lean_closure_set(v___f_1924_, 9, v_fst_1839_);
lean_closure_set(v___f_1924_, 10, v_wf_1912_);
lean_inc(v_numFixed_1921_);
v___x_1925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1925_, 0, v_numFixed_1921_);
v___x_1926_ = 0;
lean_inc_ref(v_type_1920_);
v___x_1927_ = l_Lean_Meta_forallBoundedTelescope___at___00Lean_Elab_wfRecursion_spec__17___redArg(v_type_1920_, v___x_1925_, v___f_1924_, v___x_1926_, v___x_1926_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_);
if (lean_obj_tag(v___x_1927_) == 0)
{
lean_object* v_a_1928_; lean_object* v___x_1929_; lean_object* v_a_1930_; uint8_t v___x_1931_; 
v_a_1928_ = lean_ctor_get(v___x_1927_, 0);
lean_inc(v_a_1928_);
lean_dec_ref_known(v___x_1927_, 1);
v___x_1929_ = l_Lean_Elab_wfRecursion___lam__2(v___x_1908_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_);
v_a_1930_ = lean_ctor_get(v___x_1929_, 0);
lean_inc(v_a_1930_);
lean_dec_ref(v___x_1929_);
v___x_1931_ = lean_unbox(v_a_1930_);
lean_dec(v_a_1930_);
if (v___x_1931_ == 0)
{
lean_del_object(v___x_1846_);
lean_del_object(v___x_1841_);
v___y_1849_ = v___y_1911_;
v___y_1850_ = v_a_1928_;
v___y_1851_ = v___x_1926_;
v___y_1852_ = v___y_1913_;
v___y_1853_ = v___y_1914_;
v___y_1854_ = v___y_1915_;
v___y_1855_ = v___y_1916_;
v___y_1856_ = v___y_1917_;
v___y_1857_ = v___y_1918_;
goto v___jp_1848_;
}
else
{
lean_object* v_declName_1932_; lean_object* v_value_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1937_; 
v_declName_1932_ = lean_ctor_get(v_a_1928_, 3);
v_value_1933_ = lean_ctor_get(v_a_1928_, 7);
v___x_1934_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__4, &l_Lean_Elab_wfRecursion___closed__4_once, _init_l_Lean_Elab_wfRecursion___closed__4);
lean_inc(v_declName_1932_);
v___x_1935_ = l_Lean_MessageData_ofName(v_declName_1932_);
if (v_isShared_1847_ == 0)
{
lean_ctor_set_tag(v___x_1846_, 7);
lean_ctor_set(v___x_1846_, 1, v___x_1935_);
lean_ctor_set(v___x_1846_, 0, v___x_1934_);
v___x_1937_ = v___x_1846_;
goto v_reusejp_1936_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v___x_1934_);
lean_ctor_set(v_reuseFailAlloc_1945_, 1, v___x_1935_);
v___x_1937_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1936_;
}
v_reusejp_1936_:
{
lean_object* v___x_1938_; lean_object* v___x_1940_; 
v___x_1938_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__6, &l_Lean_Elab_wfRecursion___closed__6_once, _init_l_Lean_Elab_wfRecursion___closed__6);
if (v_isShared_1842_ == 0)
{
lean_ctor_set_tag(v___x_1841_, 7);
lean_ctor_set(v___x_1841_, 1, v___x_1938_);
lean_ctor_set(v___x_1841_, 0, v___x_1937_);
v___x_1940_ = v___x_1841_;
goto v_reusejp_1939_;
}
else
{
lean_object* v_reuseFailAlloc_1944_; 
v_reuseFailAlloc_1944_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1944_, 0, v___x_1937_);
lean_ctor_set(v_reuseFailAlloc_1944_, 1, v___x_1938_);
v___x_1940_ = v_reuseFailAlloc_1944_;
goto v_reusejp_1939_;
}
v_reusejp_1939_:
{
lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; 
lean_inc_ref(v_value_1933_);
v___x_1941_ = l_Lean_MessageData_ofExpr(v_value_1933_);
v___x_1942_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1942_, 0, v___x_1940_);
lean_ctor_set(v___x_1942_, 1, v___x_1941_);
v___x_1943_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg(v___x_1908_, v___x_1942_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_);
if (lean_obj_tag(v___x_1943_) == 0)
{
lean_dec_ref_known(v___x_1943_, 1);
v___y_1849_ = v___y_1911_;
v___y_1850_ = v_a_1928_;
v___y_1851_ = v___x_1926_;
v___y_1852_ = v___y_1913_;
v___y_1853_ = v___y_1914_;
v___y_1854_ = v___y_1915_;
v___y_1855_ = v___y_1916_;
v___y_1856_ = v___y_1917_;
v___y_1857_ = v___y_1918_;
goto v___jp_1848_;
}
else
{
lean_dec(v_a_1928_);
lean_dec_ref(v___y_1911_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_dec(v_fst_1839_);
lean_dec(v_a_1814_);
lean_dec_ref(v_docCtx_1799_);
return v___x_1943_;
}
}
}
}
}
else
{
lean_object* v_a_1946_; lean_object* v___x_1948_; uint8_t v_isShared_1949_; uint8_t v_isSharedCheck_1953_; 
lean_dec_ref(v___y_1911_);
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_del_object(v___x_1841_);
lean_dec(v_fst_1839_);
lean_dec(v_a_1814_);
lean_dec_ref(v_docCtx_1799_);
v_a_1946_ = lean_ctor_get(v___x_1927_, 0);
v_isSharedCheck_1953_ = !lean_is_exclusive(v___x_1927_);
if (v_isSharedCheck_1953_ == 0)
{
v___x_1948_ = v___x_1927_;
v_isShared_1949_ = v_isSharedCheck_1953_;
goto v_resetjp_1947_;
}
else
{
lean_inc(v_a_1946_);
lean_dec(v___x_1927_);
v___x_1948_ = lean_box(0);
v_isShared_1949_ = v_isSharedCheck_1953_;
goto v_resetjp_1947_;
}
v_resetjp_1947_:
{
lean_object* v___x_1951_; 
if (v_isShared_1949_ == 0)
{
v___x_1951_ = v___x_1948_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v_a_1946_);
v___x_1951_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
return v___x_1951_;
}
}
}
}
v___jp_1954_:
{
if (lean_obj_tag(v_termMeasures_x3f_1811_) == 1)
{
lean_object* v_val_1964_; 
lean_dec_ref(v___y_1957_);
v_val_1964_ = lean_ctor_get(v_termMeasures_x3f_1811_, 0);
lean_inc(v_val_1964_);
lean_dec_ref_known(v_termMeasures_x3f_1811_, 1);
v___y_1910_ = v___y_1955_;
v___y_1911_ = v___y_1956_;
v_wf_1912_ = v_val_1964_;
v___y_1913_ = v___y_1958_;
v___y_1914_ = v___y_1959_;
v___y_1915_ = v___y_1960_;
v___y_1916_ = v___y_1961_;
v___y_1917_ = v___y_1962_;
v___y_1918_ = v___y_1963_;
goto v___jp_1909_;
}
else
{
uint8_t v___x_1965_; lean_object* v___x_1966_; 
lean_dec(v_termMeasures_x3f_1811_);
v___x_1965_ = 1;
v___x_1966_ = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20___redArg(v___y_1957_, v___x_1965_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
if (lean_obj_tag(v___x_1966_) == 0)
{
lean_object* v_a_1967_; 
v_a_1967_ = lean_ctor_get(v___x_1966_, 0);
lean_inc(v_a_1967_);
lean_dec_ref_known(v___x_1966_, 1);
v___y_1910_ = v___y_1955_;
v___y_1911_ = v___y_1956_;
v_wf_1912_ = v_a_1967_;
v___y_1913_ = v___y_1958_;
v___y_1914_ = v___y_1959_;
v___y_1915_ = v___y_1960_;
v___y_1916_ = v___y_1961_;
v___y_1917_ = v___y_1962_;
v___y_1918_ = v___y_1963_;
goto v___jp_1909_;
}
else
{
lean_object* v_a_1968_; lean_object* v___x_1970_; uint8_t v_isShared_1971_; uint8_t v_isSharedCheck_1975_; 
lean_dec_ref(v___y_1956_);
lean_dec_ref(v___y_1955_);
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_del_object(v___x_1841_);
lean_dec(v_fst_1839_);
lean_dec(v_a_1814_);
lean_dec_ref(v_docCtx_1799_);
v_a_1968_ = lean_ctor_get(v___x_1966_, 0);
v_isSharedCheck_1975_ = !lean_is_exclusive(v___x_1966_);
if (v_isSharedCheck_1975_ == 0)
{
v___x_1970_ = v___x_1966_;
v_isShared_1971_ = v_isSharedCheck_1975_;
goto v_resetjp_1969_;
}
else
{
lean_inc(v_a_1968_);
lean_dec(v___x_1966_);
v___x_1970_ = lean_box(0);
v_isShared_1971_ = v_isSharedCheck_1975_;
goto v_resetjp_1969_;
}
v_resetjp_1969_:
{
lean_object* v___x_1973_; 
if (v_isShared_1971_ == 0)
{
v___x_1973_ = v___x_1970_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1974_; 
v_reuseFailAlloc_1974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1974_, 0, v_a_1968_);
v___x_1973_ = v_reuseFailAlloc_1974_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
return v___x_1973_;
}
}
}
}
}
v___jp_1976_:
{
lean_object* v___x_1983_; lean_object* v_env_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
v___x_1983_ = lean_st_ref_get(v___y_1982_);
v_env_1984_ = lean_ctor_get(v___x_1983_, 0);
lean_inc_ref(v_env_1984_);
lean_dec(v___x_1983_);
v___x_1985_ = l_Lean_Environment_unlockAsync(v_env_1984_);
v___x_1986_ = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v___x_1985_, v___f_1907_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_);
if (lean_obj_tag(v___x_1986_) == 0)
{
lean_object* v_a_1987_; lean_object* v_fst_1988_; lean_object* v_snd_1989_; lean_object* v___x_1991_; uint8_t v_isShared_1992_; uint8_t v_isSharedCheck_2005_; 
v_a_1987_ = lean_ctor_get(v___x_1986_, 0);
lean_inc(v_a_1987_);
lean_dec_ref_known(v___x_1986_, 1);
v_fst_1988_ = lean_ctor_get(v_a_1987_, 0);
v_snd_1989_ = lean_ctor_get(v_a_1987_, 1);
v_isSharedCheck_2005_ = !lean_is_exclusive(v_a_1987_);
if (v_isSharedCheck_2005_ == 0)
{
v___x_1991_ = v_a_1987_;
v_isShared_1992_ = v_isSharedCheck_2005_;
goto v_resetjp_1990_;
}
else
{
lean_inc(v_snd_1989_);
lean_inc(v_fst_1988_);
lean_dec(v_a_1987_);
v___x_1991_ = lean_box(0);
v_isShared_1992_ = v_isSharedCheck_2005_;
goto v_resetjp_1990_;
}
v_resetjp_1990_:
{
lean_object* v___f_1993_; lean_object* v___x_1994_; lean_object* v_a_1995_; uint8_t v___x_1996_; 
lean_inc(v_fst_1843_);
lean_inc(v_fst_1839_);
lean_inc(v_fst_1988_);
lean_inc(v_a_1814_);
v___f_1993_ = lean_alloc_closure((void*)(l_Lean_Elab_wfRecursion___lam__5___boxed), 11, 4);
lean_closure_set(v___f_1993_, 0, v_a_1814_);
lean_closure_set(v___f_1993_, 1, v_fst_1988_);
lean_closure_set(v___f_1993_, 2, v_fst_1839_);
lean_closure_set(v___f_1993_, 3, v_fst_1843_);
v___x_1994_ = l_Lean_Elab_wfRecursion___lam__2(v___x_1908_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_);
v_a_1995_ = lean_ctor_get(v___x_1994_, 0);
lean_inc(v_a_1995_);
lean_dec_ref(v___x_1994_);
v___x_1996_ = lean_unbox(v_a_1995_);
lean_dec(v_a_1995_);
if (v___x_1996_ == 0)
{
lean_del_object(v___x_1991_);
v___y_1955_ = v_fst_1988_;
v___y_1956_ = v_snd_1989_;
v___y_1957_ = v___f_1993_;
v___y_1958_ = v___y_1977_;
v___y_1959_ = v___y_1978_;
v___y_1960_ = v___y_1979_;
v___y_1961_ = v___y_1980_;
v___y_1962_ = v___y_1981_;
v___y_1963_ = v___y_1982_;
goto v___jp_1954_;
}
else
{
lean_object* v_value_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2002_; 
v_value_1997_ = lean_ctor_get(v_snd_1844_, 7);
v___x_1998_ = lean_obj_once(&l_Lean_Elab_wfRecursion___closed__8, &l_Lean_Elab_wfRecursion___closed__8_once, _init_l_Lean_Elab_wfRecursion___closed__8);
lean_inc_ref(v_value_1997_);
v___x_1999_ = l_Lean_MessageData_ofExpr(v_value_1997_);
v___x_2000_ = l_Lean_indentD(v___x_1999_);
if (v_isShared_1992_ == 0)
{
lean_ctor_set_tag(v___x_1991_, 7);
lean_ctor_set(v___x_1991_, 1, v___x_2000_);
lean_ctor_set(v___x_1991_, 0, v___x_1998_);
v___x_2002_ = v___x_1991_;
goto v_reusejp_2001_;
}
else
{
lean_object* v_reuseFailAlloc_2004_; 
v_reuseFailAlloc_2004_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2004_, 0, v___x_1998_);
lean_ctor_set(v_reuseFailAlloc_2004_, 1, v___x_2000_);
v___x_2002_ = v_reuseFailAlloc_2004_;
goto v_reusejp_2001_;
}
v_reusejp_2001_:
{
lean_object* v___x_2003_; 
v___x_2003_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg(v___x_1908_, v___x_2002_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_);
if (lean_obj_tag(v___x_2003_) == 0)
{
lean_dec_ref_known(v___x_2003_, 1);
v___y_1955_ = v_fst_1988_;
v___y_1956_ = v_snd_1989_;
v___y_1957_ = v___f_1993_;
v___y_1958_ = v___y_1977_;
v___y_1959_ = v___y_1978_;
v___y_1960_ = v___y_1979_;
v___y_1961_ = v___y_1980_;
v___y_1962_ = v___y_1981_;
v___y_1963_ = v___y_1982_;
goto v___jp_1954_;
}
else
{
lean_dec_ref(v___f_1993_);
lean_dec(v_snd_1989_);
lean_dec(v_fst_1988_);
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_del_object(v___x_1841_);
lean_dec(v_fst_1839_);
lean_dec(v_a_1814_);
lean_dec(v_termMeasures_x3f_1811_);
lean_dec_ref(v_docCtx_1799_);
return v___x_2003_;
}
}
}
}
}
else
{
lean_object* v_a_2006_; lean_object* v___x_2008_; uint8_t v_isShared_2009_; uint8_t v_isSharedCheck_2013_; 
lean_del_object(v___x_1846_);
lean_dec(v_snd_1844_);
lean_dec(v_fst_1843_);
lean_del_object(v___x_1841_);
lean_dec(v_fst_1839_);
lean_dec(v_a_1814_);
lean_dec(v_termMeasures_x3f_1811_);
lean_dec_ref(v_docCtx_1799_);
v_a_2006_ = lean_ctor_get(v___x_1986_, 0);
v_isSharedCheck_2013_ = !lean_is_exclusive(v___x_1986_);
if (v_isSharedCheck_2013_ == 0)
{
v___x_2008_ = v___x_1986_;
v_isShared_2009_ = v_isSharedCheck_2013_;
goto v_resetjp_2007_;
}
else
{
lean_inc(v_a_2006_);
lean_dec(v___x_1986_);
v___x_2008_ = lean_box(0);
v_isShared_2009_ = v_isSharedCheck_2013_;
goto v_resetjp_2007_;
}
v_resetjp_2007_:
{
lean_object* v___x_2011_; 
if (v_isShared_2009_ == 0)
{
v___x_2011_ = v___x_2008_;
goto v_reusejp_2010_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v_a_2006_);
v___x_2011_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2010_;
}
v_reusejp_2010_:
{
return v___x_2011_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2025_; lean_object* v___x_2027_; uint8_t v_isShared_2028_; uint8_t v_isSharedCheck_2032_; 
lean_dec(v_a_1814_);
lean_dec(v_termMeasures_x3f_1811_);
lean_dec_ref(v_docCtx_1799_);
v_a_2025_ = lean_ctor_get(v___x_1836_, 0);
v_isSharedCheck_2032_ = !lean_is_exclusive(v___x_1836_);
if (v_isSharedCheck_2032_ == 0)
{
v___x_2027_ = v___x_1836_;
v_isShared_2028_ = v_isSharedCheck_2032_;
goto v_resetjp_2026_;
}
else
{
lean_inc(v_a_2025_);
lean_dec(v___x_1836_);
v___x_2027_ = lean_box(0);
v_isShared_2028_ = v_isSharedCheck_2032_;
goto v_resetjp_2026_;
}
v_resetjp_2026_:
{
lean_object* v___x_2030_; 
if (v_isShared_2028_ == 0)
{
v___x_2030_ = v___x_2027_;
goto v_reusejp_2029_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v_a_2025_);
v___x_2030_ = v_reuseFailAlloc_2031_;
goto v_reusejp_2029_;
}
v_reusejp_2029_:
{
return v___x_2030_;
}
}
}
v___jp_1816_:
{
size_t v_sz_1825_; lean_object* v___x_1826_; 
v_sz_1825_ = lean_array_size(v___y_1817_);
lean_inc(v___y_1818_);
v___x_1826_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19___redArg(v___y_1818_, v___y_1817_, v_sz_1825_, v___x_1810_, v___x_1815_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
if (lean_obj_tag(v___x_1826_) == 0)
{
lean_object* v___x_1827_; 
lean_dec_ref_known(v___x_1826_, 1);
v___x_1827_ = l_Lean_enableRealizationsForConst(v___y_1818_, v___y_1823_, v___y_1824_);
if (lean_obj_tag(v___x_1827_) == 0)
{
lean_object* v___x_1828_; 
lean_dec_ref_known(v___x_1827_, 1);
v___x_1828_ = l_Lean_Elab_Mutual_addPreDefAttributes(v___y_1817_, v___y_1819_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
return v___x_1828_;
}
else
{
lean_dec_ref(v___y_1817_);
return v___x_1827_;
}
}
else
{
lean_dec(v___y_1818_);
lean_dec_ref(v___y_1817_);
return v___x_1826_;
}
}
}
else
{
lean_object* v_a_2033_; lean_object* v___x_2035_; uint8_t v_isShared_2036_; uint8_t v_isSharedCheck_2040_; 
lean_dec(v_termMeasures_x3f_1811_);
lean_dec_ref(v_docCtx_1799_);
v_a_2033_ = lean_ctor_get(v___x_1813_, 0);
v_isSharedCheck_2040_ = !lean_is_exclusive(v___x_1813_);
if (v_isSharedCheck_2040_ == 0)
{
v___x_2035_ = v___x_1813_;
v_isShared_2036_ = v_isSharedCheck_2040_;
goto v_resetjp_2034_;
}
else
{
lean_inc(v_a_2033_);
lean_dec(v___x_1813_);
v___x_2035_ = lean_box(0);
v_isShared_2036_ = v_isSharedCheck_2040_;
goto v_resetjp_2034_;
}
v_resetjp_2034_:
{
lean_object* v___x_2038_; 
if (v_isShared_2036_ == 0)
{
v___x_2038_ = v___x_2035_;
goto v_reusejp_2037_;
}
else
{
lean_object* v_reuseFailAlloc_2039_; 
v_reuseFailAlloc_2039_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2039_, 0, v_a_2033_);
v___x_2038_ = v_reuseFailAlloc_2039_;
goto v_reusejp_2037_;
}
v_reusejp_2037_:
{
return v___x_2038_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_wfRecursion___boxed(lean_object* v_docCtx_2041_, lean_object* v_preDefs_2042_, lean_object* v_termMeasure_x3fs_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_){
_start:
{
lean_object* v_res_2051_; 
v_res_2051_ = l_Lean_Elab_wfRecursion(v_docCtx_2041_, v_preDefs_2042_, v_termMeasure_x3fs_2043_, v_a_2044_, v_a_2045_, v_a_2046_, v_a_2047_, v_a_2048_, v_a_2049_);
lean_dec(v_a_2049_);
lean_dec_ref(v_a_2048_);
lean_dec(v_a_2047_);
lean_dec_ref(v_a_2046_);
lean_dec(v_a_2045_);
lean_dec_ref(v_a_2044_);
return v_res_2051_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0(lean_object* v_00_u03b1_2052_, lean_object* v_msg_2053_, lean_object* v___y_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, lean_object* v___y_2058_, lean_object* v___y_2059_){
_start:
{
lean_object* v___x_2061_; 
v___x_2061_ = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___redArg(v_msg_2053_, v___y_2054_, v___y_2055_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
return v___x_2061_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0___boxed(lean_object* v_00_u03b1_2062_, lean_object* v_msg_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, lean_object* v___y_2068_, lean_object* v___y_2069_, lean_object* v___y_2070_){
_start:
{
lean_object* v_res_2071_; 
v_res_2071_ = l_Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0(v_00_u03b1_2062_, v_msg_2063_, v___y_2064_, v___y_2065_, v___y_2066_, v___y_2067_, v___y_2068_, v___y_2069_);
lean_dec(v___y_2069_);
lean_dec_ref(v___y_2068_);
lean_dec(v___y_2067_);
lean_dec_ref(v___y_2066_);
lean_dec(v___y_2065_);
lean_dec_ref(v___y_2064_);
return v_res_2071_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2(size_t v_sz_2072_, size_t v_i_2073_, lean_object* v_bs_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_){
_start:
{
lean_object* v___x_2082_; 
v___x_2082_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___redArg(v_sz_2072_, v_i_2073_, v_bs_2074_, v___y_2079_, v___y_2080_);
return v___x_2082_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2___boxed(lean_object* v_sz_2083_, lean_object* v_i_2084_, lean_object* v_bs_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_, lean_object* v___y_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_){
_start:
{
size_t v_sz_boxed_2093_; size_t v_i_boxed_2094_; lean_object* v_res_2095_; 
v_sz_boxed_2093_ = lean_unbox_usize(v_sz_2083_);
lean_dec(v_sz_2083_);
v_i_boxed_2094_ = lean_unbox_usize(v_i_2084_);
lean_dec(v_i_2084_);
v_res_2095_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__2(v_sz_boxed_2093_, v_i_boxed_2094_, v_bs_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_, v___y_2090_, v___y_2091_);
lean_dec(v___y_2091_);
lean_dec_ref(v___y_2090_);
lean_dec(v___y_2089_);
lean_dec_ref(v___y_2088_);
lean_dec(v___y_2087_);
lean_dec_ref(v___y_2086_);
return v_res_2095_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3(lean_object* v_as_2096_, size_t v_sz_2097_, size_t v_i_2098_, lean_object* v_b_2099_, lean_object* v___y_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_){
_start:
{
lean_object* v___x_2107_; 
v___x_2107_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___redArg(v_as_2096_, v_sz_2097_, v_i_2098_, v_b_2099_, v___y_2104_, v___y_2105_);
return v___x_2107_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3___boxed(lean_object* v_as_2108_, lean_object* v_sz_2109_, lean_object* v_i_2110_, lean_object* v_b_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_){
_start:
{
size_t v_sz_boxed_2119_; size_t v_i_boxed_2120_; lean_object* v_res_2121_; 
v_sz_boxed_2119_ = lean_unbox_usize(v_sz_2109_);
lean_dec(v_sz_2109_);
v_i_boxed_2120_ = lean_unbox_usize(v_i_2110_);
lean_dec(v_i_2110_);
v_res_2121_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__3(v_as_2108_, v_sz_boxed_2119_, v_i_boxed_2120_, v_b_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec_ref(v_as_2108_);
return v_res_2121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4(lean_object* v_a_2122_, lean_object* v_as_2123_, size_t v_sz_2124_, size_t v_i_2125_, lean_object* v_bs_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_){
_start:
{
lean_object* v___x_2134_; 
v___x_2134_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___redArg(v_a_2122_, v_sz_2124_, v_i_2125_, v_bs_2126_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_);
return v___x_2134_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4___boxed(lean_object* v_a_2135_, lean_object* v_as_2136_, lean_object* v_sz_2137_, lean_object* v_i_2138_, lean_object* v_bs_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_){
_start:
{
size_t v_sz_boxed_2147_; size_t v_i_boxed_2148_; lean_object* v_res_2149_; 
v_sz_boxed_2147_ = lean_unbox_usize(v_sz_2137_);
lean_dec(v_sz_2137_);
v_i_boxed_2148_ = lean_unbox_usize(v_i_2138_);
lean_dec(v_i_2138_);
v_res_2149_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__4(v_a_2135_, v_as_2136_, v_sz_boxed_2147_, v_i_boxed_2148_, v_bs_2139_, v___y_2140_, v___y_2141_, v___y_2142_, v___y_2143_, v___y_2144_, v___y_2145_);
lean_dec(v___y_2145_);
lean_dec_ref(v___y_2144_);
lean_dec(v___y_2143_);
lean_dec_ref(v___y_2142_);
lean_dec(v___y_2141_);
lean_dec_ref(v___y_2140_);
lean_dec_ref(v_as_2136_);
return v_res_2149_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7(lean_object* v___x_2150_, size_t v_sz_2151_, size_t v_i_2152_, lean_object* v_bs_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_){
_start:
{
lean_object* v___x_2161_; 
v___x_2161_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___redArg(v___x_2150_, v_sz_2151_, v_i_2152_, v_bs_2153_, v___y_2158_, v___y_2159_);
return v___x_2161_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7___boxed(lean_object* v___x_2162_, lean_object* v_sz_2163_, lean_object* v_i_2164_, lean_object* v_bs_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_){
_start:
{
size_t v_sz_boxed_2173_; size_t v_i_boxed_2174_; lean_object* v_res_2175_; 
v_sz_boxed_2173_ = lean_unbox_usize(v_sz_2163_);
lean_dec(v_sz_2163_);
v_i_boxed_2174_ = lean_unbox_usize(v_i_2164_);
lean_dec(v_i_2164_);
v_res_2175_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__7(v___x_2162_, v_sz_boxed_2173_, v_i_boxed_2174_, v_bs_2165_, v___y_2166_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_);
lean_dec(v___y_2171_);
lean_dec_ref(v___y_2170_);
lean_dec(v___y_2169_);
lean_dec_ref(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2166_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8(lean_object* v_00_u03b1_2176_, lean_object* v_env_2177_, lean_object* v_x_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_){
_start:
{
lean_object* v___x_2186_; 
v___x_2186_ = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___redArg(v_env_2177_, v_x_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_, v___y_2183_, v___y_2184_);
return v___x_2186_;
}
}
LEAN_EXPORT lean_object* l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8___boxed(lean_object* v_00_u03b1_2187_, lean_object* v_env_2188_, lean_object* v_x_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_){
_start:
{
lean_object* v_res_2197_; 
v_res_2197_ = l_Lean_withEnv___at___00Lean_Elab_wfRecursion_spec__8(v_00_u03b1_2187_, v_env_2188_, v_x_2189_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_);
lean_dec(v___y_2195_);
lean_dec_ref(v___y_2194_);
lean_dec(v___y_2193_);
lean_dec_ref(v___y_2192_);
lean_dec(v___y_2191_);
lean_dec_ref(v___y_2190_);
return v_res_2197_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10(lean_object* v_env_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_){
_start:
{
lean_object* v___x_2206_; 
v___x_2206_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg(v_env_2198_, v___y_2202_, v___y_2204_);
return v___x_2206_;
}
}
LEAN_EXPORT lean_object* l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___boxed(lean_object* v_env_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
lean_object* v_res_2215_; 
v_res_2215_ = l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10(v_env_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2213_);
lean_dec(v___y_2213_);
lean_dec_ref(v___y_2212_);
lean_dec(v___y_2211_);
lean_dec_ref(v___y_2210_);
lean_dec(v___y_2209_);
lean_dec_ref(v___y_2208_);
return v_res_2215_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12_spec__14(lean_object* v_00_u03b2_2216_){
_start:
{
lean_object* v___x_2217_; 
v___x_2217_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
return v___x_2217_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg(){
_start:
{
lean_object* v___x_2219_; 
v___x_2219_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
return v___x_2219_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg___boxed(lean_object* v___dummy_2220_){
_start:
{
lean_object* v_res_2221_; 
v_res_2221_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12___redArg();
return v_res_2221_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_Elab_wfRecursion_spec__12(lean_object* v_00_u03b2_2222_){
_start:
{
lean_object* v___x_2223_; 
v___x_2223_ = lean_obj_once(&l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2, &l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2_once, _init_l_Lean_setEnv___at___00Lean_Elab_wfRecursion_spec__10___redArg___closed__2);
return v___x_2223_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16(lean_object* v_cls_2224_, lean_object* v_msg_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_){
_start:
{
lean_object* v___x_2233_; 
v___x_2233_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___redArg(v_cls_2224_, v_msg_2225_, v___y_2228_, v___y_2229_, v___y_2230_, v___y_2231_);
return v___x_2233_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16___boxed(lean_object* v_cls_2234_, lean_object* v_msg_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_){
_start:
{
lean_object* v_res_2243_; 
v_res_2243_ = l_Lean_addTrace___at___00Lean_Elab_wfRecursion_spec__16(v_cls_2234_, v_msg_2235_, v___y_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_, v___y_2241_);
lean_dec(v___y_2241_);
lean_dec_ref(v___y_2240_);
lean_dec(v___y_2239_);
lean_dec_ref(v___y_2238_);
lean_dec(v___y_2237_);
lean_dec_ref(v___y_2236_);
return v_res_2243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18(size_t v_sz_2244_, size_t v_i_2245_, lean_object* v_bs_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_){
_start:
{
lean_object* v___x_2254_; 
v___x_2254_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18___redArg(v_sz_2244_, v_i_2245_, v_bs_2246_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_);
return v___x_2254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18___boxed(lean_object* v_sz_2255_, lean_object* v_i_2256_, lean_object* v_bs_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_, lean_object* v___y_2264_){
_start:
{
size_t v_sz_boxed_2265_; size_t v_i_boxed_2266_; lean_object* v_res_2267_; 
v_sz_boxed_2265_ = lean_unbox_usize(v_sz_2255_);
lean_dec(v_sz_2255_);
v_i_boxed_2266_ = lean_unbox_usize(v_i_2256_);
lean_dec(v_i_2256_);
v_res_2267_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_wfRecursion_spec__18(v_sz_boxed_2265_, v_i_boxed_2266_, v_bs_2257_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_);
lean_dec(v___y_2263_);
lean_dec_ref(v___y_2262_);
lean_dec(v___y_2261_);
lean_dec_ref(v___y_2260_);
lean_dec(v___y_2259_);
lean_dec_ref(v___y_2258_);
return v_res_2267_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19(lean_object* v___x_2268_, lean_object* v_as_2269_, size_t v_sz_2270_, size_t v_i_2271_, lean_object* v_b_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_){
_start:
{
lean_object* v___x_2280_; 
v___x_2280_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19___redArg(v___x_2268_, v_as_2269_, v_sz_2270_, v_i_2271_, v_b_2272_, v___y_2275_, v___y_2276_, v___y_2277_, v___y_2278_);
return v___x_2280_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19___boxed(lean_object* v___x_2281_, lean_object* v_as_2282_, lean_object* v_sz_2283_, lean_object* v_i_2284_, lean_object* v_b_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_){
_start:
{
size_t v_sz_boxed_2293_; size_t v_i_boxed_2294_; lean_object* v_res_2295_; 
v_sz_boxed_2293_ = lean_unbox_usize(v_sz_2283_);
lean_dec(v_sz_2283_);
v_i_boxed_2294_ = lean_unbox_usize(v_i_2284_);
lean_dec(v_i_2284_);
v_res_2295_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_wfRecursion_spec__19(v___x_2281_, v_as_2282_, v_sz_boxed_2293_, v_i_boxed_2294_, v_b_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_, v___y_2291_);
lean_dec(v___y_2291_);
lean_dec_ref(v___y_2290_);
lean_dec(v___y_2289_);
lean_dec_ref(v___y_2288_);
lean_dec(v___y_2287_);
lean_dec_ref(v___y_2286_);
lean_dec_ref(v_as_2282_);
return v_res_2295_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20(lean_object* v_00_u03b1_2296_, lean_object* v_x_2297_, uint8_t v_when_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_){
_start:
{
lean_object* v___x_2306_; 
v___x_2306_ = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20___redArg(v_x_2297_, v_when_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_);
return v___x_2306_;
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20___boxed(lean_object* v_00_u03b1_2307_, lean_object* v_x_2308_, lean_object* v_when_2309_, lean_object* v___y_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_){
_start:
{
uint8_t v_when_boxed_2317_; lean_object* v_res_2318_; 
v_when_boxed_2317_ = lean_unbox(v_when_2309_);
v_res_2318_ = l_Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20(v_00_u03b1_2307_, v_x_2308_, v_when_boxed_2317_, v___y_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_);
lean_dec(v___y_2315_);
lean_dec_ref(v___y_2314_);
lean_dec(v___y_2313_);
lean_dec_ref(v___y_2312_);
lean_dec(v___y_2311_);
lean_dec_ref(v___y_2310_);
return v_res_2318_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1(lean_object* v_msgData_2319_, lean_object* v_macroStack_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_){
_start:
{
lean_object* v___x_2328_; 
v___x_2328_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___redArg(v_msgData_2319_, v_macroStack_2320_, v___y_2325_);
return v___x_2328_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1___boxed(lean_object* v_msgData_2329_, lean_object* v_macroStack_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_){
_start:
{
lean_object* v_res_2338_; 
v_res_2338_ = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_Elab_wfRecursion_spec__0_spec__1(v_msgData_2329_, v_macroStack_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_);
lean_dec(v___y_2336_);
lean_dec_ref(v___y_2335_);
lean_dec(v___y_2334_);
lean_dec_ref(v___y_2333_);
lean_dec(v___y_2332_);
lean_dec_ref(v___y_2331_);
return v_res_2338_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16(lean_object* v_ref_2339_, lean_object* v_msgData_2340_, uint8_t v_severity_2341_, uint8_t v_isSilent_2342_, lean_object* v___y_2343_, lean_object* v___y_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_){
_start:
{
lean_object* v___x_2350_; 
v___x_2350_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___redArg(v_ref_2339_, v_msgData_2340_, v_severity_2341_, v_isSilent_2342_, v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_);
return v___x_2350_;
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16___boxed(lean_object* v_ref_2351_, lean_object* v_msgData_2352_, lean_object* v_severity_2353_, lean_object* v_isSilent_2354_, lean_object* v___y_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_){
_start:
{
uint8_t v_severity_boxed_2362_; uint8_t v_isSilent_boxed_2363_; lean_object* v_res_2364_; 
v_severity_boxed_2362_ = lean_unbox(v_severity_2353_);
v_isSilent_boxed_2363_ = lean_unbox(v_isSilent_2354_);
v_res_2364_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Elab_wfRecursion_spec__13_spec__16(v_ref_2351_, v_msgData_2352_, v_severity_boxed_2362_, v_isSilent_boxed_2363_, v___y_2355_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_, v___y_2360_);
lean_dec(v___y_2360_);
lean_dec_ref(v___y_2359_);
lean_dec(v___y_2358_);
lean_dec_ref(v___y_2357_);
lean_dec(v___y_2356_);
lean_dec_ref(v___y_2355_);
lean_dec(v_ref_2351_);
return v_res_2364_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24(lean_object* v_00_u03b1_2365_, lean_object* v_x_2366_, uint8_t v_isExporting_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_){
_start:
{
lean_object* v___x_2375_; 
v___x_2375_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___redArg(v_x_2366_, v_isExporting_2367_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_);
return v___x_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24___boxed(lean_object* v_00_u03b1_2376_, lean_object* v_x_2377_, lean_object* v_isExporting_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_){
_start:
{
uint8_t v_isExporting_boxed_2386_; lean_object* v_res_2387_; 
v_isExporting_boxed_2386_ = lean_unbox(v_isExporting_2378_);
v_res_2387_ = l_Lean_withExporting___at___00Lean_withoutExporting___at___00Lean_Elab_wfRecursion_spec__20_spec__24(v_00_u03b1_2376_, v_x_2377_, v_isExporting_boxed_2386_, v___y_2379_, v___y_2380_, v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_);
lean_dec(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec(v___y_2382_);
lean_dec_ref(v___y_2381_);
lean_dec(v___y_2380_);
lean_dec_ref(v___y_2379_);
return v_res_2387_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2458_; uint8_t v___x_2459_; lean_object* v___x_2460_; lean_object* v___x_2461_; 
v___x_2458_ = ((lean_object*)(l_Lean_Elab_wfRecursion___closed__2));
v___x_2459_ = 0;
v___x_2460_ = ((lean_object*)(l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn___closed__28_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_));
v___x_2461_ = l_Lean_registerTraceClass(v___x_2458_, v___x_2459_, v___x_2460_);
return v___x_2461_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2____boxed(lean_object* v_a_2462_){
_start:
{
lean_object* v_res_2463_; 
v_res_2463_ = l___private_Lean_Elab_PreDefinition_WF_Main_0__Lean_Elab_initFn_00___x40_Lean_Elab_PreDefinition_WF_Main_1197449596____hygCtx___hyg_2_();
return v_res_2463_;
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
