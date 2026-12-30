// Lean compiler output
// Module: Lean.Elab.Do.InferControlInfo
// Imports: public import Lean.Elab.Term public import Lean.Elab.Do.ForwardSyntax import Lean.Util.PtrSet meta import Lean.Parser.Do import Lean.Elab.Do.PatternVar import Lean.Elab.Do.NestedActions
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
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
size_t lean_usize_add(size_t, size_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
lean_object* l_Std_HashMap_instInhabited___redArg();
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_NameSet_append(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
size_t lean_ptr_addr(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_Lean_Parser_Term_getDoElems(lean_object*);
lean_object* l_Lean_Elab_expandMacroImpl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_mkPrivateName(lean_object*, lean_object*);
lean_object* l_Lean_privateToUserName_x3f(lean_object*);
lean_object* l_Lean_Elab_expandMacroImpl_x3f(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_ResolveName_resolveGlobalName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ResolveName_resolveNamespace(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Do_expandNestedActions___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
struct lean_results_1 l_Lean_Elab_mkElabAttribute___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_KeyedDeclsAttribute_getEntries___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
uint8_t l_Lean_instBEqInternalExceptionId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getOptional_x3f(lean_object*);
lean_object* l_Lean_Syntax_formatStx(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_getPatternVarsEx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_Elab_Do_getLetPatDeclVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Do_getLetIdDeclVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_Do_Forward_matchApp_x3f(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instHashablePtr___redArg___lam__0___boxed(lean_object*);
lean_object* l_Lean_instBEqPtr___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkPtrMap___redArg(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldrM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_instInhabitedControlInfo_default;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_instInhabitedControlInfo;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfo_pure;
static lean_once_cell_t l_Lean_Elab_Do_ControlInfo_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_ControlInfo_empty___closed__0;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfo_empty;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfo_sequence(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfo_alternative(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = ", reassigns: "};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__0 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__1;
static const lean_closure_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__2 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__2_value;
static const lean_closure_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__3 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__3_value;
static const lean_closure_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__4 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__4_value;
static const lean_closure_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__5 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__5_value;
static const lean_closure_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__6 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__6_value;
static const lean_closure_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__7 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__7_value;
static const lean_closure_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__8 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__8_value;
static const lean_ctor_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__2_value),((lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__3_value)}};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__9 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__9_value),((lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__4_value),((lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__5_value),((lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__6_value),((lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__7_value)}};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__10 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__10_value),((lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__8_value)}};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__11 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__11_value;
static const lean_closure_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MessageData_ofName, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__12 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__12_value;
static const lean_string_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = ", numRegularExits: "};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__13 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__13_value;
static lean_once_cell_t l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__14;
static const lean_string_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = ",\n    noFallthrough: "};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__15 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__15_value;
static lean_once_cell_t l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__16;
static const lean_string_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__17 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__17_value;
static const lean_string_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__18 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__18_value;
static const lean_string_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = ",\n    returnsEarly: "};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__19 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__19_value;
static lean_once_cell_t l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__20;
static const lean_string_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "breaks: "};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__21 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__21_value;
static lean_once_cell_t l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__22;
static const lean_string_object l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = ", continues: "};
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__23 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__23_value;
static lean_once_cell_t l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__24;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Elab_Do_instToMessageDataControlInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Do_instToMessageDataControlInfo___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___closed__0 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___closed__0_value;
static const lean_closure_object l_Lean_Elab_Do_instToMessageDataControlInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___closed__0_value)} };
static const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___closed__1 = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___closed__1_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo = (const lean_object*)&l_Lean_Elab_Do_instToMessageDataControlInfo___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMapPointed;
static lean_once_cell_t l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1;
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoMap_empty;
static const lean_closure_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instBEqPtr___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___closed__0_value;
static const lean_closure_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instHashablePtr___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoMap_find_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoMap_find_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_insert_unsafe__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoMap_insert(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoCache_new();
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoCache_new___boxed(lean_object*);
static const lean_string_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "builtin_doElem_control_info"};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__0 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(29, 75, 74, 17, 172, 74, 138, 206)}};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__1 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "doElem_control_info"};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__2 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 182, 102, 169, 76, 87, 55, 254)}};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__3 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__3_value;
static const lean_string_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value;
static const lean_string_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value;
static const lean_string_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value;
static const lean_string_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doElem"};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__7 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__8_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__8_value_aux_2),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__7_value),LEAN_SCALAR_PTR_LITERAL(208, 65, 144, 138, 55, 55, 217, 220)}};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__8 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__8_value;
static const lean_string_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__9 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__9_value;
static const lean_string_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Do"};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__10 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__10_value;
static const lean_string_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "ControlInfoHandler"};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__11 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__11_value;
static const lean_ctor_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__12_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__9_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__12_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__10_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__12_value_aux_2),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__11_value),LEAN_SCALAR_PTR_LITERAL(18, 126, 127, 228, 104, 205, 61, 148)}};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__12 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__12_value;
static const lean_string_object l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "control info inference"};
static const lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__13 = (const lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__13_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__0_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "controlInfoElemAttribute"};
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__0_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__0_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__9_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__10_value),LEAN_SCALAR_PTR_LITERAL(84, 203, 110, 70, 49, 253, 106, 1)}};
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__0_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(13, 110, 218, 82, 47, 2, 10, 58)}};
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_controlInfoElemAttribute;
static const lean_string_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_docString__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 252, .m_capacity = 252, .m_length = 249, .m_data = "Registers a `ControlInfo` inference handler for the given `doElem` syntax node kind.\n\nA handler should have type `ControlInfoHandler` (i.e. `DoElem → InferControlInfo.InferM ControlInfo`).\nFor pure handlers, use `fun stx => return ControlInfo.pure`."};
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_docString__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_docString__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_docString__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_docString__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(146) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(154) << 1) | 1)),((lean_object*)(((size_t)(39) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__1_value),((lean_object*)(((size_t)(39) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(153) << 1) | 1)),((lean_object*)(((size_t)(19) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(153) << 1) | 1)),((lean_object*)(((size_t)(43) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__3_value),((lean_object*)(((size_t)(19) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__4_value),((lean_object*)(((size_t)(43) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__22(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__22___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__23(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5_spec__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___closed__0 = (const lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___closed__0_value;
static const lean_ctor_object l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___closed__1 = (const lean_object*)&l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30___redArg___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__3;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__4;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__6;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__7;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__8;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__9;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__10;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__11;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__12 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__12_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__12_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__13 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__13_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__14 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__14_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__15;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__16_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__17;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__18;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__19;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__20 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__20_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__21;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__22 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__22_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__23;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__24 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__24_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__25 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__25_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__26 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__26_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__27 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__27_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__9(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 158, .m_capacity = 158, .m_length = 157, .m_data = "maximum recursion depth has been reached\nuse `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information"};
static const lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doForDecl"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__0_value),LEAN_SCALAR_PTR_LITERAL(149, 147, 251, 147, 43, 72, 7, 132)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__11(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "matchExprAlt"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(156, 165, 255, 22, 123, 199, 70, 61)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "matchExprPat"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__3_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__2_value),LEAN_SCALAR_PTR_LITERAL(34, 152, 68, 102, 242, 224, 57, 35)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__8(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__8___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__50(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__50___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__18(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__19(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__6 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "letConfig"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__0 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__0_value),LEAN_SCALAR_PTR_LITERAL(5, 186, 227, 151, 19, 40, 136, 241)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "No `ControlInfo` inference handler found for `"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__2 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "` in syntax "};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__4 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "\nRegister a handler with `@[doElem_control_info "};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__6 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "]`."};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__8 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "letDecl"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__10 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__10_value),LEAN_SCALAR_PTR_LITERAL(61, 47, 121, 206, 37, 68, 134, 111)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doBreak"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__12 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__12_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__13_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__13_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__13_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__12_value),LEAN_SCALAR_PTR_LITERAL(100, 48, 134, 252, 224, 171, 60, 39)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__13 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__13_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doContinue"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__14 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__14_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__15_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__15_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__15_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__15_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__15_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__15_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__14_value),LEAN_SCALAR_PTR_LITERAL(99, 212, 187, 103, 216, 35, 231, 189)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__15 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__15_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doReturn"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__16 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__16_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__17_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__17_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__17_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__16_value),LEAN_SCALAR_PTR_LITERAL(210, 201, 30, 244, 146, 7, 54, 39)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__17 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__17_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doExpr"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__18 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__18_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__19_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__19_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__19_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__18_value),LEAN_SCALAR_PTR_LITERAL(130, 168, 60, 255, 153, 218, 88, 77)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__19 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__19_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doNested"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__20 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__20_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__21_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__21_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__21_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__21_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__20_value),LEAN_SCALAR_PTR_LITERAL(220, 154, 41, 109, 103, 76, 110, 63)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__21 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__21_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "doLet"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__22 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__22_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__23_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__23_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__23_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__23_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__23_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__22_value),LEAN_SCALAR_PTR_LITERAL(60, 171, 222, 145, 87, 124, 9, 205)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__23 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__23_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doHave"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__24 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__24_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__25_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__25_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__25_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__25_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__25_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__24_value),LEAN_SCALAR_PTR_LITERAL(103, 74, 100, 51, 242, 214, 142, 115)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__25 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__25_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doLetRec"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__26 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__26_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__27_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__27_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__27_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__27_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__27_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__26_value),LEAN_SCALAR_PTR_LITERAL(82, 47, 84, 182, 64, 225, 123, 219)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__27 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__27_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doLetElse"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__28 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__28_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__29_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__29_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__29_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__29_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__29_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__28_value),LEAN_SCALAR_PTR_LITERAL(175, 153, 29, 134, 242, 228, 141, 99)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__29 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__29_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doIdDecl"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__0 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__0_value),LEAN_SCALAR_PTR_LITERAL(41, 95, 84, 160, 28, 70, 78, 179)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doPatDecl"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__2 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__2_value),LEAN_SCALAR_PTR_LITERAL(205, 158, 71, 138, 110, 159, 158, 208)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Not a let or reassignment declaration: "};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__4 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "typeSpec"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__7 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__7_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__7_value),LEAN_SCALAR_PTR_LITERAL(77, 126, 241, 117, 174, 189, 108, 62)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__9 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__9_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__10 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__10_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doLetArrow"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__30 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__30_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__31_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__31_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__31_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__31_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__31_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__30_value),LEAN_SCALAR_PTR_LITERAL(155, 105, 77, 168, 26, 188, 17, 34)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__31 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__31_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "choice"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__32 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__32_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__32_value),LEAN_SCALAR_PTR_LITERAL(59, 66, 148, 42, 181, 100, 85, 166)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__33 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__33_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doReassign"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__34 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__34_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__35_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__35_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__35_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__35_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__35_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__35_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__34_value),LEAN_SCALAR_PTR_LITERAL(31, 163, 103, 78, 29, 183, 93, 39)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__35 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__35_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "doReassignArrow"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__36 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__36_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__37_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__37_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__37_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__37_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__37_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__37_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__36_value),LEAN_SCALAR_PTR_LITERAL(24, 63, 28, 32, 90, 193, 231, 114)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__37 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__37_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchAlts"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__6_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__6_value),LEAN_SCALAR_PTR_LITERAL(193, 186, 26, 109, 82, 172, 197, 183)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "matchAlt"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__0_value),LEAN_SCALAR_PTR_LITERAL(178, 0, 203, 112, 215, 49, 100, 229)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1_value;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__16(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doMatch"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__38 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__38_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__39_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__39_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__39_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__39_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__39_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__39_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__38_value),LEAN_SCALAR_PTR_LITERAL(29, 50, 175, 23, 122, 111, 148, 60)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__39 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__39_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "doIf"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__40 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__40_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__41_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__41_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__41_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__41_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__41_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__41_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__40_value),LEAN_SCALAR_PTR_LITERAL(133, 56, 102, 181, 14, 156, 21, 0)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__41 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__41_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doUnless"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__42 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__42_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__43_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__43_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__43_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__43_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__43_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__43_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__42_value),LEAN_SCALAR_PTR_LITERAL(231, 120, 137, 73, 40, 67, 249, 239)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__43 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__43_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "doFor"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__44 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__44_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__45_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__45_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__45_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__45_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__45_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__45_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__44_value),LEAN_SCALAR_PTR_LITERAL(164, 12, 178, 2, 144, 97, 71, 235)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__45 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__45_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doRepeat"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__46 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__46_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__47_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__47_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__47_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__47_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__47_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__47_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__46_value),LEAN_SCALAR_PTR_LITERAL(27, 14, 140, 183, 155, 194, 124, 178)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__47 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__47_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "doTry"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__48 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__48_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__49_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__49_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__49_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__49_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__49_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__49_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__48_value),LEAN_SCALAR_PTR_LITERAL(183, 105, 89, 167, 131, 32, 5, 203)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__49 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__49_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "doSkip"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__51 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__51_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "InternalSyntax"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__50 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__50_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__50_value),LEAN_SCALAR_PTR_LITERAL(117, 4, 119, 3, 13, 160, 149, 47)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52_value_aux_3),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__51_value),LEAN_SCALAR_PTR_LITERAL(125, 157, 182, 149, 109, 63, 124, 178)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "doDbgTrace"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__53 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__53_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__54_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__54_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__54_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__54_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__54_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__54_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__53_value),LEAN_SCALAR_PTR_LITERAL(34, 125, 157, 23, 122, 81, 121, 195)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__54 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__54_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doAssert"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__55 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__55_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__56_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__56_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__56_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__56_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__56_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__56_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__55_value),LEAN_SCALAR_PTR_LITERAL(171, 15, 212, 125, 46, 208, 251, 33)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__56 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__56_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "doDebugAssert"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__57 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__57_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__58_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__58_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__58_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__58_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__58_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__58_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__57_value),LEAN_SCALAR_PTR_LITERAL(219, 254, 62, 12, 192, 208, 196, 20)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__58 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__58_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doAssertion"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__59 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__59_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__60_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__60_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__60_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__60_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__60_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__60_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__59_value),LEAN_SCALAR_PTR_LITERAL(144, 179, 243, 245, 156, 230, 227, 142)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__60 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__60_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "doMatchExpr"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__61 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__61_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__62_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__62_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__62_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__62_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__62_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__62_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__61_value),LEAN_SCALAR_PTR_LITERAL(72, 0, 49, 218, 206, 236, 229, 165)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__62 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__62_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doLetExpr"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__63 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__63_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__64_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__64_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__64_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__64_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__64_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__64_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__63_value),LEAN_SCALAR_PTR_LITERAL(68, 239, 85, 151, 235, 111, 29, 229)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__64 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__64_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "doLetMetaExpr"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__65 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__65_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__66_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__66_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__66_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__66_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__66_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__66_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__65_value),LEAN_SCALAR_PTR_LITERAL(231, 210, 172, 145, 91, 221, 30, 22)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__66 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__66_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "matchExprAlts"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__67 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__67_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__68_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__68_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__68_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__68_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__68_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__68_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__67_value),LEAN_SCALAR_PTR_LITERAL(88, 158, 245, 158, 91, 207, 89, 187)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__68 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__68_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "matchExprElseAlt"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__69 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__69_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__70_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__70_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__70_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__70_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__70_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__70_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__69_value),LEAN_SCALAR_PTR_LITERAL(249, 132, 98, 23, 98, 205, 167, 22)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__70 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__70_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__71_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__71 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__71_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__72_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__72_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__72_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__72_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__72_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__72_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__71_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__72 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__72_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "doCatch"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__1_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__0_value),LEAN_SCALAR_PTR_LITERAL(24, 196, 191, 146, 79, 230, 20, 8)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "doCatchMatch"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__3_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__3_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 106, 10, 98, 177, 11, 181, 30)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Not a catch or catch match: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "doFinally"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__73 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__73_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__74_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__74_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__74_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__74_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__74_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__74_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__73_value),LEAN_SCALAR_PTR_LITERAL(94, 201, 209, 4, 148, 58, 33, 223)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__74 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__74_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "doLoopDecreasing"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__75 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__75_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__75_value),LEAN_SCALAR_PTR_LITERAL(0, 112, 64, 8, 91, 183, 41, 148)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__77_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "doLoopInvariant"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__77 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__77_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__77_value),LEAN_SCALAR_PTR_LITERAL(207, 155, 107, 150, 202, 64, 185, 181)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "generalizingParam"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__79 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__79_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__80_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__80_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__80_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__80_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__80_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__80_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__79_value),LEAN_SCALAR_PTR_LITERAL(147, 206, 52, 232, 193, 222, 34, 109)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__80 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__80_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "dependentParam"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__81 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__81_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__82_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__82_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__82_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__82_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__82_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__82_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__82_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__81_value),LEAN_SCALAR_PTR_LITERAL(78, 215, 202, 78, 135, 250, 138, 86)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__82 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__82_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__83_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "letIdDeclNoBinders"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__83 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__83_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__84_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__84_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__84_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__84_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__84_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__84_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__84_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__83_value),LEAN_SCALAR_PTR_LITERAL(205, 0, 127, 82, 201, 96, 42, 5)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__84 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__84_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__85_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "letPatDecl"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__85 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__85_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__86_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__86_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__86_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__86_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__86_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__86_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__86_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__85_value),LEAN_SCALAR_PTR_LITERAL(9, 25, 156, 50, 29, 105, 147, 239)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__86 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__86_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__87_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "doErasedArrow"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__87 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__87_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__88_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__88_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__88_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__88_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__88_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__88_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__88_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__87_value),LEAN_SCALAR_PTR_LITERAL(176, 216, 203, 158, 108, 103, 134, 112)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__88 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__88_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__89_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "doErased"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__89 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__89_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__90_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__90_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__90_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__90_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__90_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__90_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__90_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__89_value),LEAN_SCALAR_PTR_LITERAL(69, 69, 120, 16, 133, 86, 56, 26)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__90 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__90_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__91_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "letRecDecls"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__91 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__91_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__92_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__92_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__92_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__92_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__92_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__92_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__92_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__91_value),LEAN_SCALAR_PTR_LITERAL(103, 117, 148, 85, 88, 242, 214, 126)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__92 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__92_value;
static const lean_string_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__93_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "letRecDecl"};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__93 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__93_value;
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__94_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__4_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__94_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__94_value_aux_0),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__5_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__94_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__94_value_aux_1),((lean_object*)&l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__6_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Do_InferControlInfo_ofElem___closed__94_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__94_value_aux_2),((lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__93_value),LEAN_SCALAR_PTR_LITERAL(202, 48, 93, 231, 206, 172, 150, 190)}};
static const lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___closed__94 = (const lean_object*)&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__94_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_InferControlInfo_ofElem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofSeq_spec__19(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_InferControlInfo_ofSeq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_InferControlInfo_ofOptionSeq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_InferControlInfo_ofOptionSeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofSeq_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_InferControlInfo_ofSeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__16___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_inferControlInfoSeq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_inferControlInfoSeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_inferControlInfoElem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Do_inferControlInfoElem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; uint8_t v___x_3_; lean_object* v___x_4_; 
v___x_1_ = l_Lean_NameSet_empty;
v___x_2_ = lean_unsigned_to_nat(1u);
v___x_3_ = 0;
v___x_4_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_4_, 0, v___x_2_);
lean_ctor_set(v___x_4_, 1, v___x_1_);
lean_ctor_set_uint8(v___x_4_, sizeof(void*)*2, v___x_3_);
lean_ctor_set_uint8(v___x_4_, sizeof(void*)*2 + 1, v___x_3_);
lean_ctor_set_uint8(v___x_4_, sizeof(void*)*2 + 2, v___x_3_);
lean_ctor_set_uint8(v___x_4_, sizeof(void*)*2 + 3, v___x_3_);
return v___x_4_;
}
}
static lean_object* _init_l_Lean_Elab_Do_instInhabitedControlInfo_default(void){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = lean_obj_once(&l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0, &l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0_once, _init_l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0);
return v___x_5_;
}
}
static lean_object* _init_l_Lean_Elab_Do_instInhabitedControlInfo(void){
_start:
{
lean_object* v___x_6_; 
v___x_6_ = l_Lean_Elab_Do_instInhabitedControlInfo_default;
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlInfo_pure(void){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_obj_once(&l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0, &l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0_once, _init_l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0);
return v___x_7_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlInfo_empty___closed__0(void){
_start:
{
lean_object* v___x_8_; uint8_t v___x_9_; lean_object* v___x_10_; uint8_t v___x_11_; lean_object* v___x_12_; 
v___x_8_ = l_Lean_NameSet_empty;
v___x_9_ = 1;
v___x_10_ = lean_unsigned_to_nat(0u);
v___x_11_ = 0;
v___x_12_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_12_, 0, v___x_10_);
lean_ctor_set(v___x_12_, 1, v___x_8_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*2, v___x_11_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*2 + 1, v___x_11_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*2 + 2, v___x_11_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*2 + 3, v___x_9_);
return v___x_12_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlInfo_empty(void){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = lean_obj_once(&l_Lean_Elab_Do_ControlInfo_empty___closed__0, &l_Lean_Elab_Do_ControlInfo_empty___closed__0_once, _init_l_Lean_Elab_Do_ControlInfo_empty___closed__0);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfo_sequence(lean_object* v_a_14_, lean_object* v_b_15_){
_start:
{
uint8_t v_breaks_16_; uint8_t v_continues_17_; uint8_t v_returnsEarly_18_; uint8_t v_noFallthrough_19_; lean_object* v_reassigns_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_52_; 
v_breaks_16_ = lean_ctor_get_uint8(v_a_14_, sizeof(void*)*2);
v_continues_17_ = lean_ctor_get_uint8(v_a_14_, sizeof(void*)*2 + 1);
v_returnsEarly_18_ = lean_ctor_get_uint8(v_a_14_, sizeof(void*)*2 + 2);
v_noFallthrough_19_ = lean_ctor_get_uint8(v_a_14_, sizeof(void*)*2 + 3);
v_reassigns_20_ = lean_ctor_get(v_a_14_, 1);
v_isSharedCheck_52_ = !lean_is_exclusive(v_a_14_);
if (v_isSharedCheck_52_ == 0)
{
lean_object* v_unused_53_; 
v_unused_53_ = lean_ctor_get(v_a_14_, 0);
lean_dec(v_unused_53_);
v___x_22_ = v_a_14_;
v_isShared_23_ = v_isSharedCheck_52_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_reassigns_20_);
lean_dec(v_a_14_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_52_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
lean_object* v___y_25_; uint8_t v___y_26_; uint8_t v___y_27_; uint8_t v___y_28_; lean_object* v___y_29_; uint8_t v___y_30_; uint8_t v___y_36_; uint8_t v___y_37_; uint8_t v___y_38_; uint8_t v___y_45_; uint8_t v___y_46_; uint8_t v___y_49_; 
if (v_breaks_16_ == 0)
{
uint8_t v_breaks_51_; 
v_breaks_51_ = lean_ctor_get_uint8(v_b_15_, sizeof(void*)*2);
v___y_49_ = v_breaks_51_;
goto v___jp_48_;
}
else
{
v___y_49_ = v_breaks_16_;
goto v___jp_48_;
}
v___jp_24_:
{
lean_object* v___x_31_; lean_object* v___x_33_; 
v___x_31_ = l_Lean_NameSet_append(v_reassigns_20_, v___y_25_);
if (v_isShared_23_ == 0)
{
lean_ctor_set(v___x_22_, 1, v___x_31_);
lean_ctor_set(v___x_22_, 0, v___y_29_);
v___x_33_ = v___x_22_;
goto v_reusejp_32_;
}
else
{
lean_object* v_reuseFailAlloc_34_; 
v_reuseFailAlloc_34_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v_reuseFailAlloc_34_, 0, v___y_29_);
lean_ctor_set(v_reuseFailAlloc_34_, 1, v___x_31_);
v___x_33_ = v_reuseFailAlloc_34_;
goto v_reusejp_32_;
}
v_reusejp_32_:
{
lean_ctor_set_uint8(v___x_33_, sizeof(void*)*2, v___y_28_);
lean_ctor_set_uint8(v___x_33_, sizeof(void*)*2 + 1, v___y_27_);
lean_ctor_set_uint8(v___x_33_, sizeof(void*)*2 + 2, v___y_26_);
lean_ctor_set_uint8(v___x_33_, sizeof(void*)*2 + 3, v___y_30_);
return v___x_33_;
}
}
v___jp_35_:
{
if (v_noFallthrough_19_ == 0)
{
lean_object* v_numRegularExits_39_; uint8_t v_noFallthrough_40_; lean_object* v_reassigns_41_; 
v_numRegularExits_39_ = lean_ctor_get(v_b_15_, 0);
lean_inc(v_numRegularExits_39_);
v_noFallthrough_40_ = lean_ctor_get_uint8(v_b_15_, sizeof(void*)*2 + 3);
v_reassigns_41_ = lean_ctor_get(v_b_15_, 1);
lean_inc(v_reassigns_41_);
lean_dec_ref(v_b_15_);
v___y_25_ = v_reassigns_41_;
v___y_26_ = v___y_38_;
v___y_27_ = v___y_36_;
v___y_28_ = v___y_37_;
v___y_29_ = v_numRegularExits_39_;
v___y_30_ = v_noFallthrough_40_;
goto v___jp_24_;
}
else
{
lean_object* v_numRegularExits_42_; lean_object* v_reassigns_43_; 
v_numRegularExits_42_ = lean_ctor_get(v_b_15_, 0);
lean_inc(v_numRegularExits_42_);
v_reassigns_43_ = lean_ctor_get(v_b_15_, 1);
lean_inc(v_reassigns_43_);
lean_dec_ref(v_b_15_);
v___y_25_ = v_reassigns_43_;
v___y_26_ = v___y_38_;
v___y_27_ = v___y_36_;
v___y_28_ = v___y_37_;
v___y_29_ = v_numRegularExits_42_;
v___y_30_ = v_noFallthrough_19_;
goto v___jp_24_;
}
}
v___jp_44_:
{
if (v_returnsEarly_18_ == 0)
{
uint8_t v_returnsEarly_47_; 
v_returnsEarly_47_ = lean_ctor_get_uint8(v_b_15_, sizeof(void*)*2 + 2);
v___y_36_ = v___y_46_;
v___y_37_ = v___y_45_;
v___y_38_ = v_returnsEarly_47_;
goto v___jp_35_;
}
else
{
v___y_36_ = v___y_46_;
v___y_37_ = v___y_45_;
v___y_38_ = v_returnsEarly_18_;
goto v___jp_35_;
}
}
v___jp_48_:
{
if (v_continues_17_ == 0)
{
uint8_t v_continues_50_; 
v_continues_50_ = lean_ctor_get_uint8(v_b_15_, sizeof(void*)*2 + 1);
v___y_45_ = v___y_49_;
v___y_46_ = v_continues_50_;
goto v___jp_44_;
}
else
{
v___y_45_ = v___y_49_;
v___y_46_ = v_continues_17_;
goto v___jp_44_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfo_alternative(lean_object* v_a_54_, lean_object* v_b_55_){
_start:
{
lean_object* v___y_57_; uint8_t v___y_58_; lean_object* v___y_59_; uint8_t v___y_60_; uint8_t v___y_61_; lean_object* v___y_62_; uint8_t v___y_63_; uint8_t v_breaks_66_; uint8_t v_continues_67_; uint8_t v_returnsEarly_68_; lean_object* v_numRegularExits_69_; uint8_t v_noFallthrough_70_; lean_object* v_reassigns_71_; uint8_t v___y_73_; uint8_t v___y_74_; uint8_t v___y_75_; uint8_t v___y_81_; uint8_t v___y_82_; uint8_t v___y_85_; 
v_breaks_66_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*2);
v_continues_67_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*2 + 1);
v_returnsEarly_68_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*2 + 2);
v_numRegularExits_69_ = lean_ctor_get(v_a_54_, 0);
lean_inc(v_numRegularExits_69_);
v_noFallthrough_70_ = lean_ctor_get_uint8(v_a_54_, sizeof(void*)*2 + 3);
v_reassigns_71_ = lean_ctor_get(v_a_54_, 1);
lean_inc(v_reassigns_71_);
lean_dec_ref(v_a_54_);
if (v_breaks_66_ == 0)
{
uint8_t v_breaks_87_; 
v_breaks_87_ = lean_ctor_get_uint8(v_b_55_, sizeof(void*)*2);
v___y_85_ = v_breaks_87_;
goto v___jp_84_;
}
else
{
v___y_85_ = v_breaks_66_;
goto v___jp_84_;
}
v___jp_56_:
{
lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_64_ = l_Lean_NameSet_append(v___y_59_, v___y_62_);
v___x_65_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_65_, 0, v___y_57_);
lean_ctor_set(v___x_65_, 1, v___x_64_);
lean_ctor_set_uint8(v___x_65_, sizeof(void*)*2, v___y_60_);
lean_ctor_set_uint8(v___x_65_, sizeof(void*)*2 + 1, v___y_61_);
lean_ctor_set_uint8(v___x_65_, sizeof(void*)*2 + 2, v___y_58_);
lean_ctor_set_uint8(v___x_65_, sizeof(void*)*2 + 3, v___y_63_);
return v___x_65_;
}
v___jp_72_:
{
lean_object* v_numRegularExits_76_; uint8_t v_noFallthrough_77_; lean_object* v_reassigns_78_; lean_object* v___x_79_; 
v_numRegularExits_76_ = lean_ctor_get(v_b_55_, 0);
lean_inc(v_numRegularExits_76_);
v_noFallthrough_77_ = lean_ctor_get_uint8(v_b_55_, sizeof(void*)*2 + 3);
v_reassigns_78_ = lean_ctor_get(v_b_55_, 1);
lean_inc(v_reassigns_78_);
lean_dec_ref(v_b_55_);
v___x_79_ = lean_nat_add(v_numRegularExits_69_, v_numRegularExits_76_);
lean_dec(v_numRegularExits_76_);
lean_dec(v_numRegularExits_69_);
if (v_noFallthrough_70_ == 0)
{
v___y_57_ = v___x_79_;
v___y_58_ = v___y_75_;
v___y_59_ = v_reassigns_71_;
v___y_60_ = v___y_73_;
v___y_61_ = v___y_74_;
v___y_62_ = v_reassigns_78_;
v___y_63_ = v_noFallthrough_70_;
goto v___jp_56_;
}
else
{
v___y_57_ = v___x_79_;
v___y_58_ = v___y_75_;
v___y_59_ = v_reassigns_71_;
v___y_60_ = v___y_73_;
v___y_61_ = v___y_74_;
v___y_62_ = v_reassigns_78_;
v___y_63_ = v_noFallthrough_77_;
goto v___jp_56_;
}
}
v___jp_80_:
{
if (v_returnsEarly_68_ == 0)
{
uint8_t v_returnsEarly_83_; 
v_returnsEarly_83_ = lean_ctor_get_uint8(v_b_55_, sizeof(void*)*2 + 2);
v___y_73_ = v___y_81_;
v___y_74_ = v___y_82_;
v___y_75_ = v_returnsEarly_83_;
goto v___jp_72_;
}
else
{
v___y_73_ = v___y_81_;
v___y_74_ = v___y_82_;
v___y_75_ = v_returnsEarly_68_;
goto v___jp_72_;
}
}
v___jp_84_:
{
if (v_continues_67_ == 0)
{
uint8_t v_continues_86_; 
v_continues_86_ = lean_ctor_get_uint8(v_b_55_, sizeof(void*)*2 + 1);
v___y_81_ = v___y_85_;
v___y_82_ = v_continues_86_;
goto v___jp_80_;
}
else
{
v___y_81_ = v___y_85_;
v___y_82_ = v_continues_67_;
goto v___jp_80_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__0(lean_object* v_x1_88_, lean_object* v_x2_89_, lean_object* v_x3_90_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_91_, 0, v_x1_88_);
lean_ctor_set(v___x_91_, 1, v_x3_90_);
return v___x_91_;
}
}
static lean_object* _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__1(void){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; 
v___x_93_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__0));
v___x_94_ = l_Lean_stringToMessageData(v___x_93_);
return v___x_94_;
}
}
static lean_object* _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__14(void){
_start:
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__13));
v___x_117_ = l_Lean_stringToMessageData(v___x_116_);
return v___x_117_;
}
}
static lean_object* _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__16(void){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_119_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__15));
v___x_120_ = l_Lean_stringToMessageData(v___x_119_);
return v___x_120_;
}
}
static lean_object* _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__20(void){
_start:
{
lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_124_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__19));
v___x_125_ = l_Lean_stringToMessageData(v___x_124_);
return v___x_125_;
}
}
static lean_object* _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__22(void){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_127_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__21));
v___x_128_ = l_Lean_stringToMessageData(v___x_127_);
return v___x_128_;
}
}
static lean_object* _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__24(void){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__23));
v___x_131_ = l_Lean_stringToMessageData(v___x_130_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1(lean_object* v___f_132_, lean_object* v_info_133_){
_start:
{
lean_object* v___y_135_; lean_object* v___y_136_; lean_object* v___y_137_; uint8_t v_breaks_150_; uint8_t v_continues_151_; uint8_t v_returnsEarly_152_; lean_object* v_numRegularExits_153_; uint8_t v_noFallthrough_154_; lean_object* v_reassigns_155_; lean_object* v___y_157_; lean_object* v___y_158_; lean_object* v___y_173_; lean_object* v___y_174_; lean_object* v___x_182_; lean_object* v___y_184_; 
v_breaks_150_ = lean_ctor_get_uint8(v_info_133_, sizeof(void*)*2);
v_continues_151_ = lean_ctor_get_uint8(v_info_133_, sizeof(void*)*2 + 1);
v_returnsEarly_152_ = lean_ctor_get_uint8(v_info_133_, sizeof(void*)*2 + 2);
v_numRegularExits_153_ = lean_ctor_get(v_info_133_, 0);
lean_inc(v_numRegularExits_153_);
v_noFallthrough_154_ = lean_ctor_get_uint8(v_info_133_, sizeof(void*)*2 + 3);
v_reassigns_155_ = lean_ctor_get(v_info_133_, 1);
lean_inc(v_reassigns_155_);
lean_dec_ref(v_info_133_);
v___x_182_ = lean_obj_once(&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__22, &l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__22_once, _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__22);
if (v_breaks_150_ == 0)
{
lean_object* v___x_192_; 
v___x_192_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__17));
v___y_184_ = v___x_192_;
goto v___jp_183_;
}
else
{
lean_object* v___x_193_; 
v___x_193_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__18));
v___y_184_ = v___x_193_;
goto v___jp_183_;
}
v___jp_134_:
{
lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
lean_inc_ref(v___y_137_);
v___x_138_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_138_, 0, v___y_137_);
v___x_139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_139_, 0, v___x_138_);
v___x_140_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_140_, 0, v___y_136_);
lean_ctor_set(v___x_140_, 1, v___x_139_);
v___x_141_ = lean_obj_once(&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__1, &l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__1_once, _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__1);
v___x_142_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_140_);
lean_ctor_set(v___x_142_, 1, v___x_141_);
v___x_143_ = lean_box(0);
v___x_144_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__11));
v___x_145_ = l_Std_DTreeMap_Internal_Impl_foldrM___redArg(v___x_144_, v___f_132_, v___x_143_, v___y_135_);
v___x_146_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__12));
v___x_147_ = l_List_mapTR_loop___redArg(v___x_146_, v___x_145_, v___x_143_);
v___x_148_ = l_Lean_MessageData_ofList(v___x_147_);
v___x_149_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_149_, 0, v___x_142_);
lean_ctor_set(v___x_149_, 1, v___x_148_);
return v___x_149_;
}
v___jp_156_:
{
lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
lean_inc_ref(v___y_158_);
v___x_159_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_159_, 0, v___y_158_);
v___x_160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
v___x_161_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_161_, 0, v___y_157_);
lean_ctor_set(v___x_161_, 1, v___x_160_);
v___x_162_ = lean_obj_once(&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__14, &l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__14_once, _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__14);
v___x_163_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_163_, 0, v___x_161_);
lean_ctor_set(v___x_163_, 1, v___x_162_);
v___x_164_ = l_Nat_reprFast(v_numRegularExits_153_);
lean_dec(v_numRegularExits_153_);
v___x_165_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_165_, 0, v___x_164_);
v___x_166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_166_, 0, v___x_165_);
v___x_167_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_167_, 0, v___x_163_);
lean_ctor_set(v___x_167_, 1, v___x_166_);
v___x_168_ = lean_obj_once(&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__16, &l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__16_once, _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__16);
v___x_169_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_169_, 0, v___x_167_);
lean_ctor_set(v___x_169_, 1, v___x_168_);
if (v_noFallthrough_154_ == 0)
{
lean_object* v___x_170_; 
v___x_170_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__17));
v___y_135_ = v_reassigns_155_;
v___y_136_ = v___x_169_;
v___y_137_ = v___x_170_;
goto v___jp_134_;
}
else
{
lean_object* v___x_171_; 
v___x_171_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__18));
v___y_135_ = v_reassigns_155_;
v___y_136_ = v___x_169_;
v___y_137_ = v___x_171_;
goto v___jp_134_;
}
}
v___jp_172_:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
lean_inc_ref(v___y_174_);
v___x_175_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_175_, 0, v___y_174_);
v___x_176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
v___x_177_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_177_, 0, v___y_173_);
lean_ctor_set(v___x_177_, 1, v___x_176_);
v___x_178_ = lean_obj_once(&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__20, &l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__20_once, _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__20);
v___x_179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_179_, 0, v___x_177_);
lean_ctor_set(v___x_179_, 1, v___x_178_);
if (v_returnsEarly_152_ == 0)
{
lean_object* v___x_180_; 
v___x_180_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__17));
v___y_157_ = v___x_179_;
v___y_158_ = v___x_180_;
goto v___jp_156_;
}
else
{
lean_object* v___x_181_; 
v___x_181_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__18));
v___y_157_ = v___x_179_;
v___y_158_ = v___x_181_;
goto v___jp_156_;
}
}
v___jp_183_:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
lean_inc_ref(v___y_184_);
v___x_185_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_185_, 0, v___y_184_);
v___x_186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_186_, 0, v___x_185_);
v___x_187_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_187_, 0, v___x_182_);
lean_ctor_set(v___x_187_, 1, v___x_186_);
v___x_188_ = lean_obj_once(&l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__24, &l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__24_once, _init_l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__24);
v___x_189_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_189_, 0, v___x_187_);
lean_ctor_set(v___x_189_, 1, v___x_188_);
if (v_continues_151_ == 0)
{
lean_object* v___x_190_; 
v___x_190_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__17));
v___y_173_ = v___x_189_;
v___y_174_ = v___x_190_;
goto v___jp_172_;
}
else
{
lean_object* v___x_191_; 
v___x_191_ = ((lean_object*)(l_Lean_Elab_Do_instToMessageDataControlInfo___lam__1___closed__18));
v___y_173_ = v___x_189_;
v___y_174_ = v___x_191_;
goto v___jp_172_;
}
}
}
}
static lean_object* _init_l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMapPointed(void){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = lean_box(0);
return v___x_198_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1___closed__0(void){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = lean_unsigned_to_nat(64u);
v___x_200_ = l_Lean_mkPtrMap___redArg(v___x_199_);
return v___x_200_;
}
}
static lean_object* _init_l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1(void){
_start:
{
lean_object* v___x_201_; 
v___x_201_ = lean_obj_once(&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1___closed__0, &l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1___closed__0_once, _init_l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1___closed__0);
return v___x_201_;
}
}
static lean_object* _init_l_Lean_Elab_Do_ControlInfoMap_empty(void){
_start:
{
lean_object* v___x_202_; 
v___x_202_ = lean_obj_once(&l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1___closed__0, &l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1___closed__0_once, _init_l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1___closed__0);
return v___x_202_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1(lean_object* v_m_205_, lean_object* v_stx_206_){
_start:
{
lean_object* v___f_207_; lean_object* v___f_208_; lean_object* v___x_209_; 
v___f_207_ = ((lean_object*)(l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___closed__0));
v___f_208_ = ((lean_object*)(l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___closed__1));
v___x_209_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___redArg(v___f_207_, v___f_208_, v_m_205_, v_stx_206_);
return v___x_209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___boxed(lean_object* v_m_210_, lean_object* v_stx_211_){
_start:
{
lean_object* v_res_212_; 
v_res_212_ = l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1(v_m_210_, v_stx_211_);
lean_dec(v_m_210_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0___redArg(lean_object* v_a_213_, lean_object* v_x_214_){
_start:
{
if (!lean_is_scalar(v_x_214_))
{
lean_object* v_key_216_; lean_object* v_value_217_; lean_object* v_tail_218_; size_t v___x_219_; size_t v___x_220_; uint8_t v___x_221_; 
v_key_216_ = lean_ctor_get(v_x_214_, 0);
v_value_217_ = lean_ctor_get(v_x_214_, 1);
v_tail_218_ = lean_ctor_get(v_x_214_, 2);
v___x_219_ = lean_ptr_addr(v_key_216_);
v___x_220_ = lean_ptr_addr(v_a_213_);
v___x_221_ = lean_usize_dec_eq(v___x_219_, v___x_220_);
if (v___x_221_ == 0)
{
v_x_214_ = v_tail_218_;
goto _start;
}
else
{
lean_object* v___x_223_; 
lean_inc(v_value_217_);
v___x_223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_223_, 0, v_value_217_);
return v___x_223_;
}
}
else
{
lean_object* v___x_215_; 
v___x_215_ = lean_box(0);
return v___x_215_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_a_224_, lean_object* v_x_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0___redArg(v_a_224_, v_x_225_);
lean_dec(v_x_225_);
lean_dec(v_a_224_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0___redArg(lean_object* v_m_227_, lean_object* v_a_228_){
_start:
{
lean_object* v_buckets_229_; lean_object* v___x_230_; size_t v___x_231_; uint64_t v___x_232_; uint64_t v___x_233_; uint64_t v___x_234_; uint64_t v___x_235_; uint64_t v___x_236_; uint64_t v_fold_237_; uint64_t v___x_238_; uint64_t v___x_239_; uint64_t v___x_240_; size_t v___x_241_; size_t v___x_242_; size_t v___x_243_; size_t v___x_244_; size_t v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; 
v_buckets_229_ = lean_ctor_get(v_m_227_, 1);
v___x_230_ = lean_array_get_size(v_buckets_229_);
v___x_231_ = lean_ptr_addr(v_a_228_);
v___x_232_ = lean_usize_to_uint64(v___x_231_);
v___x_233_ = 11ULL;
v___x_234_ = lean_uint64_mix_hash(v___x_232_, v___x_233_);
v___x_235_ = 32ULL;
v___x_236_ = lean_uint64_shift_right(v___x_234_, v___x_235_);
v_fold_237_ = lean_uint64_xor(v___x_234_, v___x_236_);
v___x_238_ = 16ULL;
v___x_239_ = lean_uint64_shift_right(v_fold_237_, v___x_238_);
v___x_240_ = lean_uint64_xor(v_fold_237_, v___x_239_);
v___x_241_ = lean_uint64_to_usize(v___x_240_);
v___x_242_ = lean_usize_of_nat(v___x_230_);
v___x_243_ = ((size_t)1ULL);
v___x_244_ = lean_usize_sub(v___x_242_, v___x_243_);
v___x_245_ = lean_usize_land(v___x_241_, v___x_244_);
v___x_246_ = lean_array_uget_borrowed(v_buckets_229_, v___x_245_);
v___x_247_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0___redArg(v_a_228_, v___x_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0___redArg___boxed(lean_object* v_m_248_, lean_object* v_a_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0___redArg(v_m_248_, v_a_249_);
lean_dec(v_a_249_);
lean_dec_ref(v_m_248_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoMap_find_x3f(lean_object* v_m_251_, lean_object* v_stx_252_){
_start:
{
lean_object* v___x_253_; 
v___x_253_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0___redArg(v_m_251_, v_stx_252_);
return v___x_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoMap_find_x3f___boxed(lean_object* v_m_254_, lean_object* v_stx_255_){
_start:
{
lean_object* v_res_256_; 
v_res_256_ = l_Lean_Elab_Do_ControlInfoMap_find_x3f(v_m_254_, v_stx_255_);
lean_dec(v_stx_255_);
lean_dec(v_m_254_);
return v_res_256_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0(lean_object* v_00_u03b2_257_, lean_object* v_m_258_, lean_object* v_a_259_){
_start:
{
lean_object* v___x_260_; 
v___x_260_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0___redArg(v_m_258_, v_a_259_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0___boxed(lean_object* v_00_u03b2_261_, lean_object* v_m_262_, lean_object* v_a_263_){
_start:
{
lean_object* v_res_264_; 
v_res_264_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0(v_00_u03b2_261_, v_m_262_, v_a_263_);
lean_dec(v_a_263_);
lean_dec_ref(v_m_262_);
return v_res_264_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0(lean_object* v_00_u03b2_265_, lean_object* v_a_266_, lean_object* v_x_267_){
_start:
{
lean_object* v___x_268_; 
v___x_268_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0___redArg(v_a_266_, v_x_267_);
return v___x_268_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_269_, lean_object* v_a_270_, lean_object* v_x_271_){
_start:
{
lean_object* v_res_272_; 
v_res_272_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0_spec__0(v_00_u03b2_269_, v_a_270_, v_x_271_);
lean_dec(v_x_271_);
lean_dec(v_a_270_);
return v_res_272_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_insert_unsafe__1(lean_object* v_m_273_, lean_object* v_stx_274_, lean_object* v_info_275_){
_start:
{
lean_object* v___f_276_; lean_object* v___f_277_; lean_object* v___x_278_; 
v___f_276_ = ((lean_object*)(l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___closed__0));
v___f_277_ = ((lean_object*)(l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_find_x3f_unsafe__1___closed__1));
v___x_278_ = l_Std_DHashMap_Internal_Raw_u2080_insert___redArg(v___f_276_, v___f_277_, v_m_273_, v_stx_274_, v_info_275_);
return v___x_278_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0___redArg(lean_object* v_a_279_, lean_object* v_x_280_){
_start:
{
if (!lean_is_scalar(v_x_280_))
{
lean_object* v_key_282_; lean_object* v_tail_283_; size_t v___x_284_; size_t v___x_285_; uint8_t v___x_286_; 
v_key_282_ = lean_ctor_get(v_x_280_, 0);
v_tail_283_ = lean_ctor_get(v_x_280_, 2);
v___x_284_ = lean_ptr_addr(v_key_282_);
v___x_285_ = lean_ptr_addr(v_a_279_);
v___x_286_ = lean_usize_dec_eq(v___x_284_, v___x_285_);
if (v___x_286_ == 0)
{
v_x_280_ = v_tail_283_;
goto _start;
}
else
{
return v___x_286_;
}
}
else
{
uint8_t v___x_281_; 
v___x_281_ = 0;
return v___x_281_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0___redArg___boxed(lean_object* v_a_288_, lean_object* v_x_289_){
_start:
{
uint8_t v_res_290_; lean_object* v_r_291_; 
v_res_290_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0___redArg(v_a_288_, v_x_289_);
lean_dec(v_x_289_);
lean_dec(v_a_288_);
v_r_291_ = lean_box(v_res_290_);
return v_r_291_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_292_, lean_object* v_x_293_){
_start:
{
if (!lean_is_scalar(v_x_293_))
{
lean_object* v_key_294_; lean_object* v_value_295_; lean_object* v_tail_296_; lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_322_; 
v_key_294_ = lean_ctor_get(v_x_293_, 0);
v_value_295_ = lean_ctor_get(v_x_293_, 1);
v_tail_296_ = lean_ctor_get(v_x_293_, 2);
v_isSharedCheck_322_ = !lean_is_exclusive(v_x_293_);
if (v_isSharedCheck_322_ == 0)
{
v___x_298_ = v_x_293_;
v_isShared_299_ = v_isSharedCheck_322_;
goto v_resetjp_297_;
}
else
{
lean_inc(v_tail_296_);
lean_inc(v_value_295_);
lean_inc(v_key_294_);
lean_dec(v_x_293_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_322_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
lean_object* v___x_300_; size_t v___x_301_; uint64_t v___x_302_; uint64_t v___x_303_; uint64_t v___x_304_; uint64_t v___x_305_; uint64_t v___x_306_; uint64_t v_fold_307_; uint64_t v___x_308_; uint64_t v___x_309_; uint64_t v___x_310_; size_t v___x_311_; size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; size_t v___x_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
v___x_300_ = lean_array_get_size(v_x_292_);
v___x_301_ = lean_ptr_addr(v_key_294_);
v___x_302_ = lean_usize_to_uint64(v___x_301_);
v___x_303_ = 11ULL;
v___x_304_ = lean_uint64_mix_hash(v___x_302_, v___x_303_);
v___x_305_ = 32ULL;
v___x_306_ = lean_uint64_shift_right(v___x_304_, v___x_305_);
v_fold_307_ = lean_uint64_xor(v___x_304_, v___x_306_);
v___x_308_ = 16ULL;
v___x_309_ = lean_uint64_shift_right(v_fold_307_, v___x_308_);
v___x_310_ = lean_uint64_xor(v_fold_307_, v___x_309_);
v___x_311_ = lean_uint64_to_usize(v___x_310_);
v___x_312_ = lean_usize_of_nat(v___x_300_);
v___x_313_ = ((size_t)1ULL);
v___x_314_ = lean_usize_sub(v___x_312_, v___x_313_);
v___x_315_ = lean_usize_land(v___x_311_, v___x_314_);
v___x_316_ = lean_array_uget_borrowed(v_x_292_, v___x_315_);
lean_inc(v___x_316_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 2, v___x_316_);
v___x_318_ = v___x_298_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_key_294_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_value_295_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v___x_316_);
v___x_318_ = v_reuseFailAlloc_321_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
lean_object* v___x_319_; 
v___x_319_ = lean_array_uset(v_x_292_, v___x_315_, v___x_318_);
v_x_292_ = v___x_319_;
v_x_293_ = v_tail_296_;
goto _start;
}
}
}
else
{
return v_x_292_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2___redArg(lean_object* v_i_323_, lean_object* v_source_324_, lean_object* v_target_325_){
_start:
{
lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_326_ = lean_array_get_size(v_source_324_);
v___x_327_ = lean_nat_dec_lt(v_i_323_, v___x_326_);
if (v___x_327_ == 0)
{
lean_dec_ref(v_source_324_);
lean_dec(v_i_323_);
return v_target_325_;
}
else
{
lean_object* v_xs_328_; lean_object* v_es_329_; lean_object* v___x_330_; lean_object* v_source_331_; lean_object* v_target_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v_xs_328_ = lean_ensure_exclusive_array(v_source_324_);
v_es_329_ = lean_array_fget_borrowed(v_xs_328_, v_i_323_);
v___x_330_ = lean_box(0);
v_source_331_ = lean_array_fset_exclusive_no_dec(v_xs_328_, v_i_323_, v___x_330_);
v_target_332_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2_spec__3___redArg(v_target_325_, v_es_329_);
v___x_333_ = lean_unsigned_to_nat(1u);
v___x_334_ = lean_nat_add(v_i_323_, v___x_333_);
lean_dec(v_i_323_);
v_i_323_ = v___x_334_;
v_source_324_ = v_source_331_;
v_target_325_ = v_target_332_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1___redArg(lean_object* v_data_336_){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v_nbuckets_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_337_ = lean_array_get_size(v_data_336_);
v___x_338_ = lean_unsigned_to_nat(2u);
v_nbuckets_339_ = lean_nat_mul(v___x_337_, v___x_338_);
v___x_340_ = lean_unsigned_to_nat(0u);
v___x_341_ = lean_box(0);
v___x_342_ = lean_mk_array(v_nbuckets_339_, v___x_341_);
v___x_343_ = lean_array_propagate_mark(v_data_336_, v___x_342_);
v___x_344_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2___redArg(v___x_340_, v_data_336_, v___x_343_);
return v___x_344_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__2___redArg(lean_object* v_a_345_, lean_object* v_b_346_, lean_object* v_x_347_){
_start:
{
if (!lean_is_scalar(v_x_347_))
{
lean_object* v_key_348_; lean_object* v_value_349_; lean_object* v_tail_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_364_; 
v_key_348_ = lean_ctor_get(v_x_347_, 0);
v_value_349_ = lean_ctor_get(v_x_347_, 1);
v_tail_350_ = lean_ctor_get(v_x_347_, 2);
v_isSharedCheck_364_ = !lean_is_exclusive(v_x_347_);
if (v_isSharedCheck_364_ == 0)
{
v___x_352_ = v_x_347_;
v_isShared_353_ = v_isSharedCheck_364_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_tail_350_);
lean_inc(v_value_349_);
lean_inc(v_key_348_);
lean_dec(v_x_347_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_364_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
size_t v___x_354_; size_t v___x_355_; uint8_t v___x_356_; 
v___x_354_ = lean_ptr_addr(v_key_348_);
v___x_355_ = lean_ptr_addr(v_a_345_);
v___x_356_ = lean_usize_dec_eq(v___x_354_, v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; lean_object* v___x_359_; 
v___x_357_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__2___redArg(v_a_345_, v_b_346_, v_tail_350_);
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 2, v___x_357_);
v___x_359_ = v___x_352_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v_key_348_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v_value_349_);
lean_ctor_set(v_reuseFailAlloc_360_, 2, v___x_357_);
v___x_359_ = v_reuseFailAlloc_360_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
return v___x_359_;
}
}
else
{
lean_object* v___x_362_; 
lean_dec(v_value_349_);
lean_dec(v_key_348_);
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 1, v_b_346_);
lean_ctor_set(v___x_352_, 0, v_a_345_);
v___x_362_ = v___x_352_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v_a_345_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_b_346_);
lean_ctor_set(v_reuseFailAlloc_363_, 2, v_tail_350_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
}
}
else
{
lean_dec(v_b_346_);
lean_dec(v_a_345_);
return v_x_347_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0___redArg(lean_object* v_m_365_, lean_object* v_a_366_, lean_object* v_b_367_){
_start:
{
lean_object* v_size_368_; lean_object* v_buckets_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_415_; 
v_size_368_ = lean_ctor_get(v_m_365_, 0);
v_buckets_369_ = lean_ctor_get(v_m_365_, 1);
v_isSharedCheck_415_ = !lean_is_exclusive(v_m_365_);
if (v_isSharedCheck_415_ == 0)
{
v___x_371_ = v_m_365_;
v_isShared_372_ = v_isSharedCheck_415_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_buckets_369_);
lean_inc(v_size_368_);
lean_dec(v_m_365_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_415_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_373_; size_t v___x_374_; uint64_t v___x_375_; uint64_t v___x_376_; uint64_t v___x_377_; uint64_t v___x_378_; uint64_t v___x_379_; uint64_t v_fold_380_; uint64_t v___x_381_; uint64_t v___x_382_; uint64_t v___x_383_; size_t v___x_384_; size_t v___x_385_; size_t v___x_386_; size_t v___x_387_; size_t v___x_388_; lean_object* v_bkt_389_; uint8_t v___x_390_; 
v___x_373_ = lean_array_get_size(v_buckets_369_);
v___x_374_ = lean_ptr_addr(v_a_366_);
v___x_375_ = lean_usize_to_uint64(v___x_374_);
v___x_376_ = 11ULL;
v___x_377_ = lean_uint64_mix_hash(v___x_375_, v___x_376_);
v___x_378_ = 32ULL;
v___x_379_ = lean_uint64_shift_right(v___x_377_, v___x_378_);
v_fold_380_ = lean_uint64_xor(v___x_377_, v___x_379_);
v___x_381_ = 16ULL;
v___x_382_ = lean_uint64_shift_right(v_fold_380_, v___x_381_);
v___x_383_ = lean_uint64_xor(v_fold_380_, v___x_382_);
v___x_384_ = lean_uint64_to_usize(v___x_383_);
v___x_385_ = lean_usize_of_nat(v___x_373_);
v___x_386_ = ((size_t)1ULL);
v___x_387_ = lean_usize_sub(v___x_385_, v___x_386_);
v___x_388_ = lean_usize_land(v___x_384_, v___x_387_);
v_bkt_389_ = lean_array_uget_borrowed(v_buckets_369_, v___x_388_);
v___x_390_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0___redArg(v_a_366_, v_bkt_389_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; lean_object* v_size_x27_392_; lean_object* v___x_393_; lean_object* v_buckets_x27_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; uint8_t v___x_400_; 
v___x_391_ = lean_unsigned_to_nat(1u);
v_size_x27_392_ = lean_nat_add(v_size_368_, v___x_391_);
lean_dec(v_size_368_);
lean_inc(v_bkt_389_);
v___x_393_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_393_, 0, v_a_366_);
lean_ctor_set(v___x_393_, 1, v_b_367_);
lean_ctor_set(v___x_393_, 2, v_bkt_389_);
v_buckets_x27_394_ = lean_array_uset(v_buckets_369_, v___x_388_, v___x_393_);
v___x_395_ = lean_unsigned_to_nat(4u);
v___x_396_ = lean_nat_mul(v_size_x27_392_, v___x_395_);
v___x_397_ = lean_unsigned_to_nat(3u);
v___x_398_ = lean_nat_div(v___x_396_, v___x_397_);
lean_dec(v___x_396_);
v___x_399_ = lean_array_get_size(v_buckets_x27_394_);
v___x_400_ = lean_nat_dec_le(v___x_398_, v___x_399_);
lean_dec(v___x_398_);
if (v___x_400_ == 0)
{
lean_object* v_val_401_; lean_object* v___x_403_; 
v_val_401_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1___redArg(v_buckets_x27_394_);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 1, v_val_401_);
lean_ctor_set(v___x_371_, 0, v_size_x27_392_);
v___x_403_ = v___x_371_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_404_; 
v_reuseFailAlloc_404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_404_, 0, v_size_x27_392_);
lean_ctor_set(v_reuseFailAlloc_404_, 1, v_val_401_);
v___x_403_ = v_reuseFailAlloc_404_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
return v___x_403_;
}
}
else
{
lean_object* v___x_406_; 
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 1, v_buckets_x27_394_);
lean_ctor_set(v___x_371_, 0, v_size_x27_392_);
v___x_406_ = v___x_371_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_size_x27_392_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v_buckets_x27_394_);
v___x_406_ = v_reuseFailAlloc_407_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
return v___x_406_;
}
}
}
else
{
lean_object* v___x_408_; lean_object* v_buckets_x27_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_413_; 
lean_inc(v_bkt_389_);
v___x_408_ = lean_box(0);
v_buckets_x27_409_ = lean_array_uset(v_buckets_369_, v___x_388_, v___x_408_);
v___x_410_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__2___redArg(v_a_366_, v_b_367_, v_bkt_389_);
v___x_411_ = lean_array_uset(v_buckets_x27_409_, v___x_388_, v___x_410_);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 1, v___x_411_);
v___x_413_ = v___x_371_;
goto v_reusejp_412_;
}
else
{
lean_object* v_reuseFailAlloc_414_; 
v_reuseFailAlloc_414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_414_, 0, v_size_368_);
lean_ctor_set(v_reuseFailAlloc_414_, 1, v___x_411_);
v___x_413_ = v_reuseFailAlloc_414_;
goto v_reusejp_412_;
}
v_reusejp_412_:
{
return v___x_413_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoMap_insert(lean_object* v_m_416_, lean_object* v_stx_417_, lean_object* v_info_418_){
_start:
{
lean_object* v___x_419_; 
v___x_419_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0___redArg(v_m_416_, v_stx_417_, v_info_418_);
return v___x_419_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0(lean_object* v_00_u03b2_420_, lean_object* v_m_421_, lean_object* v_a_422_, lean_object* v_b_423_){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0___redArg(v_m_421_, v_a_422_, v_b_423_);
return v___x_424_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0(lean_object* v_00_u03b2_425_, lean_object* v_a_426_, lean_object* v_x_427_){
_start:
{
uint8_t v___x_428_; 
v___x_428_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0___redArg(v_a_426_, v_x_427_);
return v___x_428_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0___boxed(lean_object* v_00_u03b2_429_, lean_object* v_a_430_, lean_object* v_x_431_){
_start:
{
uint8_t v_res_432_; lean_object* v_r_433_; 
v_res_432_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__0(v_00_u03b2_429_, v_a_430_, v_x_431_);
lean_dec(v_x_431_);
lean_dec(v_a_430_);
v_r_433_ = lean_box(v_res_432_);
return v_r_433_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1(lean_object* v_00_u03b2_434_, lean_object* v_data_435_){
_start:
{
lean_object* v___x_436_; 
v___x_436_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1___redArg(v_data_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__2(lean_object* v_00_u03b2_437_, lean_object* v_a_438_, lean_object* v_b_439_, lean_object* v_x_440_){
_start:
{
lean_object* v___x_441_; 
v___x_441_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__2___redArg(v_a_438_, v_b_439_, v_x_440_);
return v___x_441_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_442_, lean_object* v_i_443_, lean_object* v_source_444_, lean_object* v_target_445_){
_start:
{
lean_object* v___x_446_; 
v___x_446_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2___redArg(v_i_443_, v_source_444_, v_target_445_);
return v___x_446_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_447_, lean_object* v_x_448_, lean_object* v_x_449_){
_start:
{
lean_object* v___x_450_; 
v___x_450_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0_spec__1_spec__2_spec__3___redArg(v_x_448_, v_x_449_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoCache_new(){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_452_ = l_Lean_Elab_Do_ControlInfoMap_empty;
v___x_453_ = lean_st_mk_ref(v___x_452_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_ControlInfoCache_new___boxed(lean_object* v_a_454_){
_start:
{
lean_object* v_res_455_; 
v_res_455_ = l_Lean_Elab_Do_ControlInfoCache_new();
return v_res_455_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe(lean_object* v_ref_480_){
_start:
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; 
v___x_482_ = ((lean_object*)(l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__1));
v___x_483_ = ((lean_object*)(l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__3));
v___x_484_ = ((lean_object*)(l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__8));
v___x_485_ = ((lean_object*)(l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__12));
v___x_486_ = ((lean_object*)(l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___closed__13));
return l_Lean_Elab_mkElabAttribute___redArg(v___x_482_, v___x_483_, v___x_484_, v___x_485_, v___x_486_, v_ref_480_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe___boxed(lean_object* v_ref_489_, lean_object* v_a_490_){
_start:
{
lean_object* v_res_491_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe(v_ref_489_);
v_res_491_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_491_, 0, _res.v0);
}
return v_res_491_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = ((lean_object*)(l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2_));
return l_Lean_Elab_Do_mkControlInfoElemAttributeUnsafe(v___x_499_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2____boxed(lean_object* v_a_502_){
_start:
{
lean_object* v_res_503_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2_();
v_res_503_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_503_, 0, _res.v0);
}
return v_res_503_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_docString__1(){
_start:
{
lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_506_ = ((lean_object*)(l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2_));
v___x_507_ = ((lean_object*)(l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_docString__1___closed__0));
return l_Lean_addBuiltinDocString(v___x_506_, v___x_507_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_docString__1___boxed(lean_object* v_a_510_){
_start:
{
lean_object* v_res_511_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_docString__1();
v_res_511_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_511_, 0, _res.v0);
}
return v_res_511_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3(){
_start:
{
lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_538_ = ((lean_object*)(l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn___closed__1_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2_));
v___x_539_ = ((lean_object*)(l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_538_, v___x_539_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___boxed(lean_object* v_a_542_){
_start:
{
lean_object* v_res_543_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3();
v_res_543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_543_, 0, _res.v0);
}
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__22(size_t v_sz_544_, size_t v_i_545_, lean_object* v_bs_546_){
_start:
{
uint8_t v___x_547_; 
v___x_547_ = lean_usize_dec_lt(v_i_545_, v_sz_544_);
if (v___x_547_ == 0)
{
return v_bs_546_;
}
else
{
lean_object* v_v_548_; lean_object* v___x_549_; lean_object* v_bs_x27_550_; lean_object* v___x_551_; size_t v___x_552_; size_t v___x_553_; lean_object* v___x_554_; 
v_v_548_ = lean_array_uget(v_bs_546_, v_i_545_);
v___x_549_ = lean_unsigned_to_nat(0u);
v_bs_x27_550_ = lean_array_uset(v_bs_546_, v_i_545_, v___x_549_);
v___x_551_ = l_Lean_TSyntax_getId(v_v_548_);
lean_dec(v_v_548_);
v___x_552_ = ((size_t)1ULL);
v___x_553_ = lean_usize_add(v_i_545_, v___x_552_);
v___x_554_ = lean_array_uset(v_bs_x27_550_, v_i_545_, v___x_551_);
v_i_545_ = v___x_553_;
v_bs_546_ = v___x_554_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__22___boxed(lean_object* v_sz_556_, lean_object* v_i_557_, lean_object* v_bs_558_){
_start:
{
size_t v_sz_boxed_559_; size_t v_i_boxed_560_; lean_object* v_res_561_; 
v_sz_boxed_559_ = lean_unbox_usize(v_sz_556_);
lean_dec(v_sz_556_);
v_i_boxed_560_ = lean_unbox_usize(v_i_557_);
lean_dec(v_i_557_);
v_res_561_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__22(v_sz_boxed_559_, v_i_boxed_560_, v_bs_558_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__23(lean_object* v_as_562_, size_t v_i_563_, size_t v_stop_564_, lean_object* v_b_565_){
_start:
{
uint8_t v___x_566_; 
v___x_566_ = lean_usize_dec_eq(v_i_563_, v_stop_564_);
if (v___x_566_ == 0)
{
lean_object* v___x_567_; lean_object* v___x_568_; size_t v___x_569_; size_t v___x_570_; 
v___x_567_ = lean_array_uget_borrowed(v_as_562_, v_i_563_);
lean_inc(v___x_567_);
v___x_568_ = l_Lean_NameSet_insert(v_b_565_, v___x_567_);
v___x_569_ = ((size_t)1ULL);
v___x_570_ = lean_usize_add(v_i_563_, v___x_569_);
v_i_563_ = v___x_570_;
v_b_565_ = v___x_568_;
goto _start;
}
else
{
return v_b_565_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__23___boxed(lean_object* v_as_572_, lean_object* v_i_573_, lean_object* v_stop_574_, lean_object* v_b_575_){
_start:
{
size_t v_i_boxed_576_; size_t v_stop_boxed_577_; lean_object* v_res_578_; 
v_i_boxed_576_ = lean_unbox_usize(v_i_573_);
lean_dec(v_i_573_);
v_stop_boxed_577_ = lean_unbox_usize(v_stop_574_);
lean_dec(v_stop_574_);
v_res_578_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__23(v_as_572_, v_i_boxed_576_, v_stop_boxed_577_, v_b_575_);
lean_dec_ref(v_as_572_);
return v_res_578_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5_spec__19(lean_object* v_msgData_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_){
_start:
{
lean_object* v___x_585_; lean_object* v_env_586_; uint8_t v___x_587_; lean_object* v_env_588_; lean_object* v___x_589_; lean_object* v_toCold_590_; lean_object* v_mctx_591_; lean_object* v_lctx_592_; lean_object* v_options_593_; lean_object* v___x_594_; lean_object* v___x_595_; uint8_t v_tag_596_; 
v___x_585_ = lean_st_ref_get(v___y_583_);
v_env_586_ = lean_ctor_get(v___x_585_, 0);
lean_inc_ref(v_env_586_);
lean_dec(v___x_585_);
v___x_587_ = 0;
v_env_588_ = l_Lean_Environment_setRecordingDeps(v_env_586_, v___x_587_);
v___x_589_ = lean_st_ref_get(v___y_581_);
v_toCold_590_ = lean_ctor_get(v___y_582_, 0);
v_mctx_591_ = lean_ctor_get(v___x_589_, 0);
lean_inc_ref(v_mctx_591_);
lean_dec(v___x_589_);
v_lctx_592_ = lean_ctor_get(v___y_580_, 2);
v_options_593_ = lean_ctor_get(v_toCold_590_, 2);
lean_inc_ref(v_options_593_);
lean_inc_ref(v_lctx_592_);
v___x_594_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_594_, 0, v_env_588_);
lean_ctor_set(v___x_594_, 1, v_mctx_591_);
lean_ctor_set(v___x_594_, 2, v_lctx_592_);
lean_ctor_set(v___x_594_, 3, v_options_593_);
v___x_595_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_595_, 0, v___x_594_);
lean_ctor_set(v___x_595_, 1, v_msgData_579_);
v_tag_596_ = 0;
struct lean_results_1 _res = {v___x_595_, v_tag_596_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5_spec__19___boxed(lean_object* v_msgData_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v_res_603_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5_spec__19(v_msgData_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
v_res_603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_603_, 0, _res.v0);
}
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
return v_res_603_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(lean_object* v_msg_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
lean_object* v_ref_610_; lean_object* v___y_611_; uint8_t v___y_612_; lean_object* v___x_613_; uint8_t v_tag_614_; 
v_ref_610_ = lean_ctor_get(v___y_607_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5_spec__19(v_msg_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_);
v___y_611_ = _res.v0;
v___y_612_ = _res.v1;
}
lean_inc(v_ref_610_);
v___x_613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_613_, 0, v_ref_610_);
lean_ctor_set(v___x_613_, 1, v___y_611_);
v_tag_614_ = 1;
struct lean_results_1 _res = {v___x_613_, v_tag_614_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg___boxed(lean_object* v_msg_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_){
_start:
{
lean_object* v_res_621_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v_msg_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_);
v_res_621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_621_, 0, _res.v0);
}
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
lean_dec(v___y_617_);
lean_dec_ref(v___y_616_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__5(lean_object* v_env_622_, lean_object* v_currNamespace_623_, lean_object* v_openDecls_624_, lean_object* v_n_625_, lean_object* v___y_626_, lean_object* v___y_627_){
_start:
{
lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_628_ = l_Lean_ResolveName_resolveNamespace(v_env_622_, v_currNamespace_623_, v_openDecls_624_, v_n_625_);
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
lean_ctor_set(v___x_629_, 1, v___y_627_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__5___boxed(lean_object* v_env_630_, lean_object* v_currNamespace_631_, lean_object* v_openDecls_632_, lean_object* v_n_633_, lean_object* v___y_634_, lean_object* v___y_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__5(v_env_630_, v_currNamespace_631_, v_openDecls_632_, v_n_633_, v___y_634_, v___y_635_);
lean_dec_ref(v___y_634_);
lean_dec_ref(v_env_630_);
return v_res_636_;
}
}
LEAN_EXPORT uint8_t l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__0(lean_object* v_env_637_, lean_object* v_nm_638_){
_start:
{
uint8_t v___x_639_; uint8_t v___x_640_; 
v___x_639_ = 1;
v___x_640_ = l_Lean_Environment_contains(v_env_637_, v_nm_638_, v___x_639_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__0___boxed(lean_object* v_env_641_, lean_object* v_nm_642_){
_start:
{
uint8_t v_res_643_; lean_object* v_r_644_; 
v_res_643_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__0(v_env_641_, v_nm_642_);
lean_dec(v_nm_642_);
lean_dec_ref(v_env_641_);
v_r_644_ = lean_box(v_res_643_);
return v_r_644_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__1(lean_object* v_env_645_, lean_object* v_declName_646_, lean_object* v___y_647_, lean_object* v___y_648_){
_start:
{
uint8_t v___x_649_; lean_object* v_env_650_; uint8_t v___x_651_; 
v___x_649_ = 0;
v_env_650_ = l_Lean_Environment_setExporting(v_env_645_, v___x_649_);
v___x_651_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__0(v_env_650_, v_declName_646_);
if (v___x_651_ == 0)
{
lean_object* v___x_652_; uint8_t v___x_653_; 
lean_inc(v_declName_646_);
v___x_652_ = l_Lean_mkPrivateName(v_env_650_, v_declName_646_);
v___x_653_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__0(v_env_650_, v___x_652_);
lean_dec(v___x_652_);
if (v___x_653_ == 0)
{
lean_object* v___x_654_; 
v___x_654_ = l_Lean_privateToUserName_x3f(v_declName_646_);
if (!lean_is_scalar(v___x_654_))
{
lean_object* v_val_657_; uint8_t v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v_val_657_ = lean_ctor_get(v___x_654_, 0);
lean_inc(v_val_657_);
lean_dec_ref_known(v___x_654_, 1);
v___x_658_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__0(v_env_650_, v_val_657_);
lean_dec(v_val_657_);
lean_dec_ref(v_env_650_);
v___x_659_ = lean_box(v___x_658_);
v___x_660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_660_, 0, v___x_659_);
lean_ctor_set(v___x_660_, 1, v___y_648_);
return v___x_660_;
}
else
{
lean_object* v___x_655_; lean_object* v___x_656_; 
lean_dec_ref(v_env_650_);
v___x_655_ = lean_box(v___x_653_);
v___x_656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_656_, 0, v___x_655_);
lean_ctor_set(v___x_656_, 1, v___y_648_);
return v___x_656_;
}
}
else
{
lean_object* v___x_661_; lean_object* v___x_662_; 
lean_dec_ref(v_env_650_);
lean_dec(v_declName_646_);
v___x_661_ = lean_box(v___x_653_);
v___x_662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_662_, 0, v___x_661_);
lean_ctor_set(v___x_662_, 1, v___y_648_);
return v___x_662_;
}
}
else
{
lean_object* v___x_663_; lean_object* v___x_664_; 
lean_dec_ref(v_env_650_);
lean_dec(v_declName_646_);
v___x_663_ = lean_box(v___x_651_);
v___x_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_664_, 0, v___x_663_);
lean_ctor_set(v___x_664_, 1, v___y_648_);
return v___x_664_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__1___boxed(lean_object* v_env_665_, lean_object* v_declName_666_, lean_object* v___y_667_, lean_object* v___y_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__1(v_env_665_, v_declName_666_, v___y_667_, v___y_668_);
lean_dec_ref(v___y_667_);
return v_res_669_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_675_ = l_Lean_maxRecDepthErrorMessage;
v___x_676_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_676_, 0, v___x_675_);
return v___x_676_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__4(void){
_start:
{
lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__3);
v___x_678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_678_, 0, v___x_677_);
return v___x_678_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_679_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__4);
v___x_680_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__2));
v___x_681_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_681_, 0, v___x_680_);
lean_ctor_set(v___x_681_, 1, v___x_679_);
return v___x_681_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg(lean_object* v_ref_682_){
_start:
{
lean_object* v___x_684_; lean_object* v___x_685_; uint8_t v_tag_686_; 
v___x_684_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__5);
v___x_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_685_, 0, v_ref_682_);
lean_ctor_set(v___x_685_, 1, v___x_684_);
v_tag_686_ = 1;
struct lean_results_1 _res = {v___x_685_, v_tag_686_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___boxed(lean_object* v_ref_687_, lean_object* v___y_688_){
_start:
{
lean_object* v_res_689_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg(v_ref_687_);
v_res_689_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_689_, 0, _res.v0);
}
return v_res_689_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5___redArg(lean_object* v_ref_690_, lean_object* v_msg_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_){
_start:
{
lean_object* v_toCold_700_; lean_object* v_currRecDepth_701_; lean_object* v_ref_702_; uint16_t v_optionFlags_703_; uint8_t v_suppressElabErrors_704_; uint8_t v_checkDeprecated_705_; uint8_t v_isRecordingDeps_706_; lean_object* v_ref_707_; lean_object* v___x_708_; lean_object* v___y_709_; uint8_t v___y_710_; 
v_toCold_700_ = lean_ctor_get(v___y_697_, 0);
v_currRecDepth_701_ = lean_ctor_get(v___y_697_, 1);
v_ref_702_ = lean_ctor_get(v___y_697_, 2);
v_optionFlags_703_ = lean_ctor_get_uint16(v___y_697_, sizeof(void*)*3);
v_suppressElabErrors_704_ = lean_ctor_get_uint8(v___y_697_, sizeof(void*)*3 + 2);
v_checkDeprecated_705_ = lean_ctor_get_uint8(v___y_697_, sizeof(void*)*3 + 3);
v_isRecordingDeps_706_ = lean_ctor_get_uint8(v___y_697_, sizeof(void*)*3 + 4);
v_ref_707_ = l_Lean_replaceRef(v_ref_690_, v_ref_702_);
lean_inc(v_currRecDepth_701_);
lean_inc_ref(v_toCold_700_);
v___x_708_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_708_, 0, v_toCold_700_);
lean_ctor_set(v___x_708_, 1, v_currRecDepth_701_);
lean_ctor_set(v___x_708_, 2, v_ref_707_);
lean_ctor_set_uint16(v___x_708_, sizeof(void*)*3, v_optionFlags_703_);
lean_ctor_set_uint8(v___x_708_, sizeof(void*)*3 + 2, v_suppressElabErrors_704_);
lean_ctor_set_uint8(v___x_708_, sizeof(void*)*3 + 3, v_checkDeprecated_705_);
lean_ctor_set_uint8(v___x_708_, sizeof(void*)*3 + 4, v_isRecordingDeps_706_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v_msg_691_, v___y_695_, v___y_696_, v___x_708_, v___y_698_);
v___y_709_ = _res.v0;
v___y_710_ = _res.v1;
}
lean_dec_ref_known(v___x_708_, 3);
struct lean_results_1 _res = {v___y_709_, v___y_710_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5___redArg___boxed(lean_object* v_ref_711_, lean_object* v_msg_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_){
_start:
{
lean_object* v_res_721_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5___redArg(v_ref_711_, v_msg_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_, v___y_717_, v___y_718_, v___y_719_);
v_res_721_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_721_, 0, _res.v0);
}
lean_dec(v___y_719_);
lean_dec_ref(v___y_718_);
lean_dec(v___y_717_);
lean_dec_ref(v___y_716_);
lean_dec(v___y_715_);
lean_dec_ref(v___y_714_);
lean_dec(v___y_713_);
lean_dec(v_ref_711_);
return v_res_721_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg(lean_object* v_cls_725_, lean_object* v_msg_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_){
_start:
{
lean_object* v_ref_732_; lean_object* v___y_733_; uint8_t v___y_734_; lean_object* v___x_735_; lean_object* v_traceState_736_; lean_object* v_env_737_; lean_object* v_nextMacroScope_738_; lean_object* v_ngen_739_; lean_object* v_auxDeclNGen_740_; lean_object* v_cache_741_; lean_object* v_recordedDeps_742_; lean_object* v_messages_743_; lean_object* v_infoState_744_; lean_object* v_snapshotTasks_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_773_; 
v_ref_732_ = lean_ctor_get(v___y_729_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5_spec__19(v_msg_726_, v___y_727_, v___y_728_, v___y_729_, v___y_730_);
v___y_733_ = _res.v0;
v___y_734_ = _res.v1;
}
v___x_735_ = lean_st_ref_take(v___y_730_);
v_traceState_736_ = lean_ctor_get(v___x_735_, 4);
v_env_737_ = lean_ctor_get(v___x_735_, 0);
v_nextMacroScope_738_ = lean_ctor_get(v___x_735_, 1);
v_ngen_739_ = lean_ctor_get(v___x_735_, 2);
v_auxDeclNGen_740_ = lean_ctor_get(v___x_735_, 3);
v_cache_741_ = lean_ctor_get(v___x_735_, 5);
v_recordedDeps_742_ = lean_ctor_get(v___x_735_, 6);
v_messages_743_ = lean_ctor_get(v___x_735_, 7);
v_infoState_744_ = lean_ctor_get(v___x_735_, 8);
v_snapshotTasks_745_ = lean_ctor_get(v___x_735_, 9);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_735_);
if (v_isSharedCheck_773_ == 0)
{
v___x_747_ = v___x_735_;
v_isShared_748_ = v_isSharedCheck_773_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_snapshotTasks_745_);
lean_inc(v_infoState_744_);
lean_inc(v_messages_743_);
lean_inc(v_recordedDeps_742_);
lean_inc(v_cache_741_);
lean_inc(v_traceState_736_);
lean_inc(v_auxDeclNGen_740_);
lean_inc(v_ngen_739_);
lean_inc(v_nextMacroScope_738_);
lean_inc(v_env_737_);
lean_dec(v___x_735_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_773_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
uint64_t v_tid_749_; lean_object* v_traces_750_; lean_object* v___x_752_; uint8_t v_isShared_753_; uint8_t v_isSharedCheck_772_; 
v_tid_749_ = lean_ctor_get_uint64(v_traceState_736_, sizeof(void*)*1);
v_traces_750_ = lean_ctor_get(v_traceState_736_, 0);
v_isSharedCheck_772_ = !lean_is_exclusive(v_traceState_736_);
if (v_isSharedCheck_772_ == 0)
{
v___x_752_ = v_traceState_736_;
v_isShared_753_ = v_isSharedCheck_772_;
goto v_resetjp_751_;
}
else
{
lean_inc(v_traces_750_);
lean_dec(v_traceState_736_);
v___x_752_ = lean_box(0);
v_isShared_753_ = v_isSharedCheck_772_;
goto v_resetjp_751_;
}
v_resetjp_751_:
{
lean_object* v___x_754_; lean_object* v___x_755_; double v___x_756_; uint8_t v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_765_; 
v___x_754_ = lean_box(0);
v___x_755_ = lean_box(0);
v___x_756_ = lean_float_of_bits(0ULL);
v___x_757_ = 0;
v___x_758_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__0));
v___x_759_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_759_, 0, v_cls_725_);
lean_ctor_set(v___x_759_, 1, v___x_755_);
lean_ctor_set(v___x_759_, 2, v___x_758_);
lean_ctor_set_float(v___x_759_, sizeof(void*)*3, v___x_756_);
lean_ctor_set_float(v___x_759_, sizeof(void*)*3 + 8, v___x_756_);
lean_ctor_set_uint8(v___x_759_, sizeof(void*)*3 + 16, v___x_757_);
v___x_760_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__1));
v___x_761_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_761_, 0, v___x_759_);
lean_ctor_set(v___x_761_, 1, v___y_733_);
lean_ctor_set(v___x_761_, 2, v___x_760_);
lean_inc(v_ref_732_);
v___x_762_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_762_, 0, v_ref_732_);
lean_ctor_set(v___x_762_, 1, v___x_761_);
v___x_763_ = l_Lean_PersistentArray_push___redArg(v_traces_750_, v___x_762_);
if (v_isShared_753_ == 0)
{
lean_ctor_set(v___x_752_, 0, v___x_763_);
v___x_765_ = v___x_752_;
goto v_reusejp_764_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v___x_763_);
lean_ctor_set_uint64(v_reuseFailAlloc_771_, sizeof(void*)*1, v_tid_749_);
v___x_765_ = v_reuseFailAlloc_771_;
goto v_reusejp_764_;
}
v_reusejp_764_:
{
lean_object* v___x_767_; 
if (v_isShared_748_ == 0)
{
lean_ctor_set(v___x_747_, 4, v___x_765_);
v___x_767_ = v___x_747_;
goto v_reusejp_766_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v_env_737_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v_nextMacroScope_738_);
lean_ctor_set(v_reuseFailAlloc_770_, 2, v_ngen_739_);
lean_ctor_set(v_reuseFailAlloc_770_, 3, v_auxDeclNGen_740_);
lean_ctor_set(v_reuseFailAlloc_770_, 4, v___x_765_);
lean_ctor_set(v_reuseFailAlloc_770_, 5, v_cache_741_);
lean_ctor_set(v_reuseFailAlloc_770_, 6, v_recordedDeps_742_);
lean_ctor_set(v_reuseFailAlloc_770_, 7, v_messages_743_);
lean_ctor_set(v_reuseFailAlloc_770_, 8, v_infoState_744_);
lean_ctor_set(v_reuseFailAlloc_770_, 9, v_snapshotTasks_745_);
v___x_767_ = v_reuseFailAlloc_770_;
goto v_reusejp_766_;
}
v_reusejp_766_:
{
lean_object* v___x_768_; uint8_t v_tag_769_; 
v___x_768_ = lean_st_ref_put(v___y_730_, v___x_767_);
v_tag_769_ = 0;
struct lean_results_1 _res = {v___x_754_, v_tag_769_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___boxed(lean_object* v_cls_774_, lean_object* v_msg_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
lean_object* v_res_781_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg(v_cls_774_, v_msg_775_, v___y_776_, v___y_777_, v___y_778_, v___y_779_);
v_res_781_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_781_, 0, _res.v0);
}
lean_dec(v___y_779_);
lean_dec_ref(v___y_778_);
lean_dec(v___y_777_);
lean_dec_ref(v___y_776_);
return v_res_781_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4(lean_object* v_as_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_){
_start:
{
if (!lean_is_scalar(v_as_785_))
{
lean_object* v_toCold_796_; lean_object* v_options_797_; uint8_t v_hasTrace_798_; 
v_toCold_796_ = lean_ctor_get(v___y_791_, 0);
v_options_797_ = lean_ctor_get(v_toCold_796_, 2);
v_hasTrace_798_ = lean_ctor_get_uint8(v_options_797_, sizeof(void*)*1);
if (v_hasTrace_798_ == 0)
{
lean_object* v_tail_799_; 
v_tail_799_ = lean_ctor_get(v_as_785_, 1);
lean_inc(v_tail_799_);
lean_dec_ref_known(v_as_785_, 2);
v_as_785_ = v_tail_799_;
goto _start;
}
else
{
lean_object* v_head_802_; lean_object* v_tail_803_; lean_object* v_fst_804_; lean_object* v_snd_805_; lean_object* v_inheritedTraceOptions_806_; lean_object* v___x_807_; lean_object* v___x_808_; uint8_t v___x_809_; 
v_head_802_ = lean_ctor_get(v_as_785_, 0);
lean_inc(v_head_802_);
v_tail_803_ = lean_ctor_get(v_as_785_, 1);
lean_inc(v_tail_803_);
lean_dec_ref_known(v_as_785_, 2);
v_fst_804_ = lean_ctor_get(v_head_802_, 0);
lean_inc_n(v_fst_804_, 2);
v_snd_805_ = lean_ctor_get(v_head_802_, 1);
lean_inc(v_snd_805_);
lean_dec(v_head_802_);
v_inheritedTraceOptions_806_ = lean_ctor_get(v_toCold_796_, 11);
v___x_807_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___closed__1));
v___x_808_ = l_Lean_Name_append(v___x_807_, v_fst_804_);
v___x_809_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_806_, v_options_797_, v___x_808_);
lean_dec(v___x_808_);
if (v___x_809_ == 0)
{
lean_dec(v_snd_805_);
lean_dec(v_fst_804_);
v_as_785_ = v_tail_803_;
goto _start;
}
else
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___y_814_; uint8_t v___y_815_; 
v___x_812_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_812_, 0, v_snd_805_);
v___x_813_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_813_, 0, v___x_812_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg(v_fst_804_, v___x_813_, v___y_789_, v___y_790_, v___y_791_, v___y_792_);
v___y_814_ = _res.v0;
v___y_815_ = _res.v1;
}
if (v___y_815_ == 0)
{
lean_dec(v___y_814_);
v_as_785_ = v_tail_803_;
goto _start;
}
else
{
lean_dec(v_tail_803_);
struct lean_results_1 _res = {v___y_814_, v___y_815_};
return _res;
}
}
}
}
else
{
lean_object* v___x_794_; uint8_t v_tag_795_; 
v___x_794_ = lean_box(0);
v_tag_795_ = 0;
struct lean_results_1 _res = {v___x_794_, v_tag_795_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___boxed(lean_object* v_as_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_){
_start:
{
lean_object* v_res_827_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4(v_as_818_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_);
v_res_827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_827_, 0, _res.v0);
}
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec_ref(v___y_820_);
lean_dec(v___y_819_);
return v_res_827_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_828_ = lean_box(0);
v___x_829_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_830_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_830_, 0, v___x_829_);
lean_ctor_set(v___x_830_, 1, v___x_828_);
return v___x_830_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg(){
_start:
{
lean_object* v___x_832_; uint8_t v_tag_833_; 
v___x_832_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___closed__0);
v_tag_833_ = 1;
struct lean_results_1 _res = {v___x_832_, v_tag_833_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___boxed(lean_object* v___y_834_){
_start:
{
lean_object* v_res_835_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg();
v_res_835_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_835_, 0, _res.v0);
}
return v_res_835_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35___redArg(lean_object* v_a_836_, lean_object* v_x_837_){
_start:
{
if (!lean_is_scalar(v_x_837_))
{
lean_object* v_key_839_; lean_object* v_value_840_; lean_object* v_tail_841_; uint8_t v___x_842_; 
v_key_839_ = lean_ctor_get(v_x_837_, 0);
v_value_840_ = lean_ctor_get(v_x_837_, 1);
v_tail_841_ = lean_ctor_get(v_x_837_, 2);
v___x_842_ = lean_name_eq(v_key_839_, v_a_836_);
if (v___x_842_ == 0)
{
v_x_837_ = v_tail_841_;
goto _start;
}
else
{
lean_object* v___x_844_; 
lean_inc(v_value_840_);
v___x_844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_844_, 0, v_value_840_);
return v___x_844_;
}
}
else
{
lean_object* v___x_838_; 
v___x_838_ = lean_box(0);
return v___x_838_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35___redArg___boxed(lean_object* v_a_845_, lean_object* v_x_846_){
_start:
{
lean_object* v_res_847_; 
v_res_847_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35___redArg(v_a_845_, v_x_846_);
lean_dec(v_x_846_);
lean_dec(v_a_845_);
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10___redArg(lean_object* v_m_848_, lean_object* v_a_849_){
_start:
{
lean_object* v_buckets_850_; lean_object* v___x_851_; uint64_t v___y_853_; 
v_buckets_850_ = lean_ctor_get(v_m_848_, 1);
v___x_851_ = lean_array_get_size(v_buckets_850_);
if (lean_obj_tag(v_a_849_) == 0)
{
uint64_t v___x_867_; 
v___x_867_ = 1723ULL;
v___y_853_ = v___x_867_;
goto v___jp_852_;
}
else
{
uint64_t v_hash_868_; 
v_hash_868_ = lean_ctor_get_uint64(v_a_849_, sizeof(void*)*2);
v___y_853_ = v_hash_868_;
goto v___jp_852_;
}
v___jp_852_:
{
uint64_t v___x_854_; uint64_t v___x_855_; uint64_t v_fold_856_; uint64_t v___x_857_; uint64_t v___x_858_; uint64_t v___x_859_; size_t v___x_860_; size_t v___x_861_; size_t v___x_862_; size_t v___x_863_; size_t v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v___x_854_ = 32ULL;
v___x_855_ = lean_uint64_shift_right(v___y_853_, v___x_854_);
v_fold_856_ = lean_uint64_xor(v___y_853_, v___x_855_);
v___x_857_ = 16ULL;
v___x_858_ = lean_uint64_shift_right(v_fold_856_, v___x_857_);
v___x_859_ = lean_uint64_xor(v_fold_856_, v___x_858_);
v___x_860_ = lean_uint64_to_usize(v___x_859_);
v___x_861_ = lean_usize_of_nat(v___x_851_);
v___x_862_ = ((size_t)1ULL);
v___x_863_ = lean_usize_sub(v___x_861_, v___x_862_);
v___x_864_ = lean_usize_land(v___x_860_, v___x_863_);
v___x_865_ = lean_array_uget_borrowed(v_buckets_850_, v___x_864_);
v___x_866_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35___redArg(v_a_849_, v___x_865_);
return v___x_866_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10___redArg___boxed(lean_object* v_m_869_, lean_object* v_a_870_){
_start:
{
lean_object* v_res_871_; 
v_res_871_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10___redArg(v_m_869_, v_a_870_);
lean_dec(v_a_870_);
lean_dec_ref(v_m_869_);
return v_res_871_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0(void){
_start:
{
lean_object* v___x_872_; 
v___x_872_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_872_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__1(void){
_start:
{
lean_object* v___x_873_; lean_object* v___x_874_; 
v___x_873_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0);
v___x_874_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_874_, 0, v___x_873_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg(){
_start:
{
lean_object* v___x_876_; 
v___x_876_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__1);
return v___x_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___boxed(lean_object* v___dummy_877_){
_start:
{
lean_object* v_res_878_; 
v_res_878_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg();
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___lam__0(lean_object* v_addEntryFn_879_, lean_object* v_entry_880_, lean_object* v_s_881_){
_start:
{
lean_object* v_importedEntries_882_; lean_object* v_state_883_; lean_object* v___x_885_; uint8_t v_isShared_886_; uint8_t v_isSharedCheck_891_; 
v_importedEntries_882_ = lean_ctor_get(v_s_881_, 0);
v_state_883_ = lean_ctor_get(v_s_881_, 1);
v_isSharedCheck_891_ = !lean_is_exclusive(v_s_881_);
if (v_isSharedCheck_891_ == 0)
{
v___x_885_ = v_s_881_;
v_isShared_886_ = v_isSharedCheck_891_;
goto v_resetjp_884_;
}
else
{
lean_inc(v_state_883_);
lean_inc(v_importedEntries_882_);
lean_dec(v_s_881_);
v___x_885_ = lean_box(0);
v_isShared_886_ = v_isSharedCheck_891_;
goto v_resetjp_884_;
}
v_resetjp_884_:
{
lean_object* v_state_887_; lean_object* v___x_889_; 
v_state_887_ = lean_apply_2(v_addEntryFn_879_, v_state_883_, v_entry_880_);
if (v_isShared_886_ == 0)
{
lean_ctor_set(v___x_885_, 1, v_state_887_);
v___x_889_ = v___x_885_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v_importedEntries_882_);
lean_ctor_set(v_reuseFailAlloc_890_, 1, v_state_887_);
v___x_889_ = v_reuseFailAlloc_890_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
return v___x_889_;
}
}
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg___closed__0(void){
_start:
{
lean_object* v___x_892_; lean_object* v___x_893_; 
v___x_892_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0);
v___x_893_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_893_, 0, v___x_892_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg(){
_start:
{
lean_object* v___x_895_; 
v___x_895_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg___closed__0);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg___boxed(lean_object* v___dummy_896_){
_start:
{
lean_object* v_res_897_; 
v_res_897_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg();
return v_res_897_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46___redArg(lean_object* v_keys_898_, lean_object* v_k_899_, uint8_t v_miss_900_, size_t v_i_901_){
_start:
{
size_t v___x_902_; uint8_t v___x_903_; 
v___x_902_ = lean_array_size(v_keys_898_);
v___x_903_ = lean_usize_dec_lt(v_i_901_, v___x_902_);
if (v___x_903_ == 0)
{
return v_miss_900_;
}
else
{
lean_object* v_key_904_; uint8_t v___x_905_; 
v_key_904_ = lean_array_uget_borrowed(v_keys_898_, v_i_901_);
v___x_905_ = l_Lean_instBEqExtraModUse_beq(v_k_899_, v_key_904_);
if (v___x_905_ == 0)
{
size_t v___x_906_; size_t v___x_907_; 
v___x_906_ = ((size_t)1ULL);
v___x_907_ = lean_usize_add(v_i_901_, v___x_906_);
v_i_901_ = v___x_907_;
goto _start;
}
else
{
return v___x_905_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46___redArg___boxed(lean_object* v_keys_909_, lean_object* v_k_910_, lean_object* v_miss_911_, lean_object* v_i_912_){
_start:
{
uint8_t v_miss_boxed_913_; size_t v_i_boxed_914_; uint8_t v_res_915_; lean_object* v_r_916_; 
v_miss_boxed_913_ = lean_unbox(v_miss_911_);
v_i_boxed_914_ = lean_unbox_usize(v_i_912_);
lean_dec(v_i_912_);
v_res_915_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46___redArg(v_keys_909_, v_k_910_, v_miss_boxed_913_, v_i_boxed_914_);
lean_dec_ref(v_k_910_);
lean_dec_ref(v_keys_909_);
v_r_916_ = lean_box(v_res_915_);
return v_r_916_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39___redArg(lean_object* v_x_917_, size_t v_x_918_, lean_object* v_x_919_){
_start:
{
if (lean_ptr_tag(v_x_917_) == 0)
{
lean_object* v_es_920_; lean_object* v___x_921_; size_t v___x_922_; size_t v___x_923_; lean_object* v_j_924_; lean_object* v___x_925_; 
v_es_920_ = lean_ctor_get(v_x_917_, 0);
v___x_921_ = lean_box(2);
v___x_922_ = ((size_t)31ULL);
v___x_923_ = lean_usize_land(v_x_918_, v___x_922_);
v_j_924_ = lean_usize_to_nat(v___x_923_);
v___x_925_ = lean_array_get_borrowed(v___x_921_, v_es_920_, v_j_924_);
lean_dec(v_j_924_);
switch(lean_obj_tag(v___x_925_))
{
case 0:
{
lean_object* v_key_926_; uint8_t v___x_927_; 
v_key_926_ = lean_ctor_get(v___x_925_, 0);
v___x_927_ = l_Lean_instBEqExtraModUse_beq(v_x_919_, v_key_926_);
return v___x_927_;
}
case 1:
{
lean_object* v_node_928_; size_t v___x_929_; size_t v___x_930_; 
v_node_928_ = lean_ctor_get(v___x_925_, 0);
v___x_929_ = ((size_t)5ULL);
v___x_930_ = lean_usize_shift_right(v_x_918_, v___x_929_);
v_x_917_ = v_node_928_;
v_x_918_ = v___x_930_;
goto _start;
}
case 2:
{
uint8_t v___x_932_; 
v___x_932_ = 0;
return v___x_932_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_933_; uint8_t v___x_934_; size_t v_i_935_; uint8_t v___x_936_; 
v_ks_933_ = lean_ctor_get(v_x_917_, 0);
v___x_934_ = 0;
v_i_935_ = ((size_t)0ULL);
v___x_936_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46___redArg(v_ks_933_, v_x_919_, v___x_934_, v_i_935_);
return v___x_936_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39___redArg___boxed(lean_object* v_x_937_, lean_object* v_x_938_, lean_object* v_x_939_){
_start:
{
size_t v_x_270197__boxed_940_; uint8_t v_res_941_; lean_object* v_r_942_; 
v_x_270197__boxed_940_ = lean_unbox_usize(v_x_938_);
lean_dec(v_x_938_);
v_res_941_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39___redArg(v_x_937_, v_x_270197__boxed_940_, v_x_939_);
lean_dec_ref(v_x_939_);
lean_dec_ref(v_x_937_);
v_r_942_ = lean_box(v_res_941_);
return v_r_942_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30___redArg(lean_object* v_x_943_, lean_object* v_x_944_){
_start:
{
uint64_t v___x_945_; size_t v___x_946_; uint8_t v___x_947_; 
v___x_945_ = l_Lean_instHashableExtraModUse_hash(v_x_944_);
v___x_946_ = lean_uint64_to_usize(v___x_945_);
v___x_947_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39___redArg(v_x_943_, v___x_946_, v_x_944_);
return v___x_947_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30___redArg___boxed(lean_object* v_x_948_, lean_object* v_x_949_){
_start:
{
uint8_t v_res_950_; lean_object* v_r_951_; 
v_res_950_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30___redArg(v_x_948_, v_x_949_);
lean_dec_ref(v_x_949_);
lean_dec_ref(v_x_948_);
v_r_951_ = lean_box(v_res_950_);
return v_r_951_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0(void){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_952_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg___closed__0);
v___x_953_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_953_, 0, v___x_952_);
return v___x_953_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__1(void){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0);
v___x_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_955_, 0, v___x_954_);
lean_ctor_set(v___x_955_, 1, v___x_954_);
return v___x_955_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2(void){
_start:
{
lean_object* v___x_956_; 
v___x_956_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41___redArg();
return v___x_956_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__3(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0);
v___x_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_958_, 0, v___x_957_);
lean_ctor_set(v___x_958_, 1, v___x_957_);
return v___x_958_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__4(void){
_start:
{
lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_959_ = lean_unsigned_to_nat(0u);
v___x_960_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0);
v___x_961_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_961_, 0, v___x_960_);
lean_ctor_set(v___x_961_, 1, v___x_960_);
lean_ctor_set(v___x_961_, 2, v___x_959_);
return v___x_961_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5(void){
_start:
{
lean_object* v___x_962_; 
v___x_962_ = l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32___redArg();
return v___x_962_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__6(void){
_start:
{
lean_object* v___x_963_; lean_object* v___x_964_; 
v___x_963_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5);
v___x_964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_964_, 0, v___x_963_);
lean_ctor_set(v___x_964_, 1, v___x_963_);
return v___x_964_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__7(void){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; 
v___x_965_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5);
v___x_966_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__6, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__6_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__6);
v___x_967_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__4, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__4_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__4);
v___x_968_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__3);
v___x_969_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__0);
v___x_970_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2);
v___x_971_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_971_, 0, v___x_970_);
lean_ctor_set(v___x_971_, 1, v___x_969_);
lean_ctor_set(v___x_971_, 2, v___x_968_);
lean_ctor_set(v___x_971_, 3, v___x_969_);
lean_ctor_set(v___x_971_, 4, v___x_969_);
lean_ctor_set(v___x_971_, 5, v___x_969_);
lean_ctor_set(v___x_971_, 6, v___x_967_);
lean_ctor_set(v___x_971_, 7, v___x_966_);
lean_ctor_set(v___x_971_, 8, v___x_965_);
return v___x_971_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__8(void){
_start:
{
lean_object* v___x_972_; 
v___x_972_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_972_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__9(void){
_start:
{
lean_object* v___x_973_; lean_object* v___x_974_; 
v___x_973_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__8, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__8_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__8);
v___x_974_ = lean_thunk_pure(v___x_973_);
return v___x_974_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__10(void){
_start:
{
lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; 
v___x_975_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__9);
v___x_976_ = lean_box(0);
v___x_977_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_977_, 0, v___x_976_);
lean_ctor_set(v___x_977_, 1, v___x_975_);
return v___x_977_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__11(void){
_start:
{
lean_object* v___x_978_; lean_object* v___x_979_; 
v___x_978_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__10);
v___x_979_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_978_);
return v___x_979_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__15(void){
_start:
{
lean_object* v___x_984_; lean_object* v___x_985_; 
v___x_984_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__14));
v___x_985_ = l_Lean_stringToMessageData(v___x_984_);
return v___x_985_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__17(void){
_start:
{
lean_object* v___x_987_; lean_object* v___x_988_; 
v___x_987_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__16));
v___x_988_ = l_Lean_stringToMessageData(v___x_987_);
return v___x_988_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__18(void){
_start:
{
lean_object* v___x_989_; lean_object* v___x_990_; 
v___x_989_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__0));
v___x_990_ = l_Lean_stringToMessageData(v___x_989_);
return v___x_990_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__19(void){
_start:
{
lean_object* v_cls_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v_cls_991_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__13));
v___x_992_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___closed__1));
v___x_993_ = l_Lean_Name_append(v___x_992_, v_cls_991_);
return v___x_993_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__21(void){
_start:
{
lean_object* v___x_995_; lean_object* v___x_996_; 
v___x_995_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__20));
v___x_996_ = l_Lean_stringToMessageData(v___x_995_);
return v___x_996_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__23(void){
_start:
{
lean_object* v___x_998_; lean_object* v___x_999_; 
v___x_998_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__22));
v___x_999_ = l_Lean_stringToMessageData(v___x_998_);
return v___x_999_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8(lean_object* v_mod_1004_, uint8_t v_isMeta_1005_, lean_object* v_hint_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_){
_start:
{
lean_object* v___y_1016_; lean_object* v___y_1017_; lean_object* v___y_1018_; lean_object* v___y_1019_; lean_object* v___y_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___x_1047_; lean_object* v_env_1048_; uint8_t v_isExporting_1049_; lean_object* v_entry_1050_; lean_object* v___x_1051_; lean_object* v_env_1052_; lean_object* v___x_1053_; lean_object* v_toEnvExtension_1054_; lean_object* v_addEntryFn_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; uint8_t v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v_state_1061_; lean_object* v___x_1063_; uint8_t v_isShared_1064_; uint8_t v_isSharedCheck_1147_; 
v___x_1047_ = lean_st_ref_get(v___y_1013_);
v_env_1048_ = lean_ctor_get(v___x_1047_, 0);
lean_inc_ref(v_env_1048_);
lean_dec(v___x_1047_);
v_isExporting_1049_ = lean_ctor_get_uint8(v_env_1048_, sizeof(void*)*13);
lean_dec_ref(v_env_1048_);
lean_inc(v_mod_1004_);
v_entry_1050_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_1050_, 0, v_mod_1004_);
lean_ctor_set_uint8(v_entry_1050_, sizeof(void*)*1, v_isExporting_1049_);
lean_ctor_set_uint8(v_entry_1050_, sizeof(void*)*1 + 1, v_isMeta_1005_);
v___x_1051_ = lean_st_ref_get(v___y_1013_);
v_env_1052_ = lean_ctor_get(v___x_1051_, 0);
lean_inc_ref(v_env_1052_);
lean_dec(v___x_1051_);
v___x_1053_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_1054_ = lean_ctor_get(v___x_1053_, 0);
v_addEntryFn_1055_ = lean_ctor_get(v___x_1053_, 3);
v___x_1056_ = lean_box(1);
v___x_1057_ = lean_box(0);
v___x_1058_ = 0;
v___x_1059_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__11);
v___x_1060_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1059_, v_toEnvExtension_1054_, v_env_1052_, v___x_1056_, v___x_1057_, v___x_1058_);
lean_dec_ref(v_env_1052_);
v_state_1061_ = lean_ctor_get(v___x_1060_, 1);
v_isSharedCheck_1147_ = !lean_is_exclusive(v___x_1060_);
if (v_isSharedCheck_1147_ == 0)
{
lean_object* v_unused_1148_; 
v_unused_1148_ = lean_ctor_get(v___x_1060_, 0);
lean_dec(v_unused_1148_);
v___x_1063_ = v___x_1060_;
v_isShared_1064_ = v_isSharedCheck_1147_;
goto v_resetjp_1062_;
}
else
{
lean_inc(v_state_1061_);
lean_dec(v___x_1060_);
v___x_1063_ = lean_box(0);
v_isShared_1064_ = v_isSharedCheck_1147_;
goto v_resetjp_1062_;
}
v___jp_1015_:
{
lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v_mctx_1031_; lean_object* v_zetaDeltaFVarIds_1032_; lean_object* v_postponed_1033_; lean_object* v_diag_1034_; lean_object* v___x_1036_; uint8_t v_isShared_1037_; uint8_t v_isSharedCheck_1045_; 
v___x_1027_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__1);
v___x_1028_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_1028_, 0, v___y_1026_);
lean_ctor_set(v___x_1028_, 1, v___y_1025_);
lean_ctor_set(v___x_1028_, 2, v___y_1022_);
lean_ctor_set(v___x_1028_, 3, v___y_1024_);
lean_ctor_set(v___x_1028_, 4, v___y_1019_);
lean_ctor_set(v___x_1028_, 5, v___x_1027_);
lean_ctor_set(v___x_1028_, 6, v___y_1017_);
lean_ctor_set(v___x_1028_, 7, v___y_1023_);
lean_ctor_set(v___x_1028_, 8, v___y_1021_);
lean_ctor_set(v___x_1028_, 9, v___y_1016_);
v___x_1029_ = lean_st_ref_put(v___y_1020_, v___x_1028_);
v___x_1030_ = lean_st_ref_take(v___y_1018_);
v_mctx_1031_ = lean_ctor_get(v___x_1030_, 0);
v_zetaDeltaFVarIds_1032_ = lean_ctor_get(v___x_1030_, 2);
v_postponed_1033_ = lean_ctor_get(v___x_1030_, 3);
v_diag_1034_ = lean_ctor_get(v___x_1030_, 4);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_1030_);
if (v_isSharedCheck_1045_ == 0)
{
lean_object* v_unused_1046_; 
v_unused_1046_ = lean_ctor_get(v___x_1030_, 1);
lean_dec(v_unused_1046_);
v___x_1036_ = v___x_1030_;
v_isShared_1037_ = v_isSharedCheck_1045_;
goto v_resetjp_1035_;
}
else
{
lean_inc(v_diag_1034_);
lean_inc(v_postponed_1033_);
lean_inc(v_zetaDeltaFVarIds_1032_);
lean_inc(v_mctx_1031_);
lean_dec(v___x_1030_);
v___x_1036_ = lean_box(0);
v_isShared_1037_ = v_isSharedCheck_1045_;
goto v_resetjp_1035_;
}
v_resetjp_1035_:
{
lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1041_; 
v___x_1038_ = lean_box(0);
v___x_1039_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__7);
if (v_isShared_1037_ == 0)
{
lean_ctor_set(v___x_1036_, 1, v___x_1039_);
v___x_1041_ = v___x_1036_;
goto v_reusejp_1040_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v_mctx_1031_);
lean_ctor_set(v_reuseFailAlloc_1044_, 1, v___x_1039_);
lean_ctor_set(v_reuseFailAlloc_1044_, 2, v_zetaDeltaFVarIds_1032_);
lean_ctor_set(v_reuseFailAlloc_1044_, 3, v_postponed_1033_);
lean_ctor_set(v_reuseFailAlloc_1044_, 4, v_diag_1034_);
v___x_1041_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1040_;
}
v_reusejp_1040_:
{
lean_object* v___x_1042_; uint8_t v_tag_1043_; 
v___x_1042_ = lean_st_ref_put(v___y_1018_, v___x_1041_);
v_tag_1043_ = 0;
struct lean_results_1 _res = {v___x_1038_, v_tag_1043_};
return _res;
}
}
}
v_resetjp_1062_:
{
lean_object* v_snd_1065_; lean_object* v___x_1067_; uint8_t v_isShared_1068_; uint8_t v_isSharedCheck_1145_; 
v_snd_1065_ = lean_ctor_get(v_state_1061_, 1);
v_isSharedCheck_1145_ = !lean_is_exclusive(v_state_1061_);
if (v_isSharedCheck_1145_ == 0)
{
lean_object* v_unused_1146_; 
v_unused_1146_ = lean_ctor_get(v_state_1061_, 0);
lean_dec(v_unused_1146_);
v___x_1067_ = v_state_1061_;
v_isShared_1068_ = v_isSharedCheck_1145_;
goto v_resetjp_1066_;
}
else
{
lean_inc(v_snd_1065_);
lean_dec(v_state_1061_);
v___x_1067_ = lean_box(0);
v_isShared_1068_ = v_isSharedCheck_1145_;
goto v_resetjp_1066_;
}
v_resetjp_1066_:
{
lean_object* v___x_1069_; uint8_t v___x_1070_; 
v___x_1069_ = lean_thunk_get_own(v_snd_1065_);
lean_dec(v_snd_1065_);
v___x_1070_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30___redArg(v___x_1069_, v_entry_1050_);
lean_dec(v___x_1069_);
if (v___x_1070_ == 0)
{
lean_object* v_toCold_1071_; lean_object* v_options_1072_; lean_object* v_inheritedTraceOptions_1073_; uint8_t v_hasTrace_1074_; lean_object* v___f_1075_; uint8_t v___x_1076_; lean_object* v___y_1078_; lean_object* v___y_1079_; 
v_toCold_1071_ = lean_ctor_get(v___y_1012_, 0);
v_options_1072_ = lean_ctor_get(v_toCold_1071_, 2);
v_inheritedTraceOptions_1073_ = lean_ctor_get(v_toCold_1071_, 11);
v_hasTrace_1074_ = lean_ctor_get_uint8(v_options_1072_, sizeof(void*)*1);
lean_inc(v_addEntryFn_1055_);
v___f_1075_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___lam__0), 3, 2);
lean_closure_set(v___f_1075_, 0, v_addEntryFn_1055_);
lean_closure_set(v___f_1075_, 1, v_entry_1050_);
v___x_1076_ = 1;
if (v_hasTrace_1074_ == 0)
{
lean_del_object(v___x_1067_);
lean_del_object(v___x_1063_);
lean_dec(v_hint_1006_);
lean_dec(v_mod_1004_);
v___y_1078_ = v___y_1011_;
v___y_1079_ = v___y_1013_;
goto v___jp_1077_;
}
else
{
lean_object* v_cls_1105_; lean_object* v___y_1107_; lean_object* v___y_1108_; lean_object* v___y_1115_; lean_object* v___y_1116_; lean_object* v___x_1130_; uint8_t v___x_1131_; 
v_cls_1105_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__13));
v___x_1130_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__19, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__19_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__19);
v___x_1131_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1073_, v_options_1072_, v___x_1130_);
if (v___x_1131_ == 0)
{
lean_del_object(v___x_1067_);
lean_del_object(v___x_1063_);
lean_dec(v_hint_1006_);
lean_dec(v_mod_1004_);
v___y_1078_ = v___y_1011_;
v___y_1079_ = v___y_1013_;
goto v___jp_1077_;
}
else
{
lean_object* v___x_1132_; lean_object* v___y_1134_; 
v___x_1132_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__21, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__21_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__21);
if (v_isExporting_1049_ == 0)
{
lean_object* v___x_1141_; 
v___x_1141_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__26));
v___y_1134_ = v___x_1141_;
goto v___jp_1133_;
}
else
{
lean_object* v___x_1142_; 
v___x_1142_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__27));
v___y_1134_ = v___x_1142_;
goto v___jp_1133_;
}
v___jp_1133_:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; 
lean_inc_ref(v___y_1134_);
v___x_1135_ = l_Lean_stringToMessageData(v___y_1134_);
v___x_1136_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1136_, 0, v___x_1132_);
lean_ctor_set(v___x_1136_, 1, v___x_1135_);
v___x_1137_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__23, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__23_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__23);
v___x_1138_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1136_);
lean_ctor_set(v___x_1138_, 1, v___x_1137_);
if (v_isMeta_1005_ == 0)
{
lean_object* v___x_1139_; 
v___x_1139_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__24));
v___y_1115_ = v___x_1138_;
v___y_1116_ = v___x_1139_;
goto v___jp_1114_;
}
else
{
lean_object* v___x_1140_; 
v___x_1140_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__25));
v___y_1115_ = v___x_1138_;
v___y_1116_ = v___x_1140_;
goto v___jp_1114_;
}
}
}
v___jp_1106_:
{
lean_object* v___x_1110_; 
if (v_isShared_1068_ == 0)
{
lean_ctor_set_tag(v___x_1067_, 8);
lean_ctor_set(v___x_1067_, 1, v___y_1108_);
lean_ctor_set(v___x_1067_, 0, v___y_1107_);
v___x_1110_ = v___x_1067_;
goto v_reusejp_1109_;
}
else
{
lean_object* v_reuseFailAlloc_1113_; 
v_reuseFailAlloc_1113_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1113_, 0, v___y_1107_);
lean_ctor_set(v_reuseFailAlloc_1113_, 1, v___y_1108_);
v___x_1110_ = v_reuseFailAlloc_1113_;
goto v_reusejp_1109_;
}
v_reusejp_1109_:
{
lean_object* v___y_1111_; uint8_t v___y_1112_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg(v_cls_1105_, v___x_1110_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_);
v___y_1111_ = _res.v0;
v___y_1112_ = _res.v1;
}
if (v___y_1112_ == 0)
{
lean_dec(v___y_1111_);
v___y_1078_ = v___y_1011_;
v___y_1079_ = v___y_1013_;
goto v___jp_1077_;
}
else
{
lean_dec_ref(v___f_1075_);
struct lean_results_1 _res = {v___y_1111_, v___y_1112_};
return _res;
}
}
}
v___jp_1114_:
{
lean_object* v___x_1117_; lean_object* v___x_1119_; 
lean_inc_ref(v___y_1116_);
v___x_1117_ = l_Lean_stringToMessageData(v___y_1116_);
if (v_isShared_1064_ == 0)
{
lean_ctor_set_tag(v___x_1063_, 8);
lean_ctor_set(v___x_1063_, 1, v___x_1117_);
lean_ctor_set(v___x_1063_, 0, v___y_1115_);
v___x_1119_ = v___x_1063_;
goto v_reusejp_1118_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v___y_1115_);
lean_ctor_set(v_reuseFailAlloc_1129_, 1, v___x_1117_);
v___x_1119_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1118_;
}
v_reusejp_1118_:
{
lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; uint8_t v___x_1124_; 
v___x_1120_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__15);
v___x_1121_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1121_, 0, v___x_1119_);
lean_ctor_set(v___x_1121_, 1, v___x_1120_);
v___x_1122_ = l_Lean_MessageData_ofName(v_mod_1004_);
v___x_1123_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1123_, 0, v___x_1121_);
lean_ctor_set(v___x_1123_, 1, v___x_1122_);
v___x_1124_ = l_Lean_Name_isAnonymous(v_hint_1006_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; 
v___x_1125_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__17);
v___x_1126_ = l_Lean_MessageData_ofName(v_hint_1006_);
v___x_1127_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1127_, 0, v___x_1125_);
lean_ctor_set(v___x_1127_, 1, v___x_1126_);
v___y_1107_ = v___x_1123_;
v___y_1108_ = v___x_1127_;
goto v___jp_1106_;
}
else
{
lean_object* v___x_1128_; 
lean_dec(v_hint_1006_);
v___x_1128_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__18, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__18_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__18);
v___y_1107_ = v___x_1123_;
v___y_1108_ = v___x_1128_;
goto v___jp_1106_;
}
}
}
}
v___jp_1077_:
{
lean_object* v___x_1080_; uint8_t v_logWrites_1081_; 
v___x_1080_ = lean_st_ref_take(v___y_1079_);
v_logWrites_1081_ = lean_ctor_get_uint8(v_toEnvExtension_1054_, sizeof(void*)*6);
if (v_logWrites_1081_ == 0)
{
lean_object* v_env_1082_; lean_object* v_nextMacroScope_1083_; lean_object* v_ngen_1084_; lean_object* v_auxDeclNGen_1085_; lean_object* v_traceState_1086_; lean_object* v_recordedDeps_1087_; lean_object* v_messages_1088_; lean_object* v_infoState_1089_; lean_object* v_snapshotTasks_1090_; lean_object* v_asyncMode_1091_; lean_object* v___x_1092_; 
v_env_1082_ = lean_ctor_get(v___x_1080_, 0);
lean_inc_ref(v_env_1082_);
v_nextMacroScope_1083_ = lean_ctor_get(v___x_1080_, 1);
lean_inc(v_nextMacroScope_1083_);
v_ngen_1084_ = lean_ctor_get(v___x_1080_, 2);
lean_inc_ref(v_ngen_1084_);
v_auxDeclNGen_1085_ = lean_ctor_get(v___x_1080_, 3);
lean_inc_ref(v_auxDeclNGen_1085_);
v_traceState_1086_ = lean_ctor_get(v___x_1080_, 4);
lean_inc_ref(v_traceState_1086_);
v_recordedDeps_1087_ = lean_ctor_get(v___x_1080_, 6);
lean_inc_ref(v_recordedDeps_1087_);
v_messages_1088_ = lean_ctor_get(v___x_1080_, 7);
lean_inc_ref(v_messages_1088_);
v_infoState_1089_ = lean_ctor_get(v___x_1080_, 8);
lean_inc_ref(v_infoState_1089_);
v_snapshotTasks_1090_ = lean_ctor_get(v___x_1080_, 9);
lean_inc_ref(v_snapshotTasks_1090_);
lean_dec(v___x_1080_);
v_asyncMode_1091_ = lean_ctor_get(v_toEnvExtension_1054_, 2);
lean_inc_ref(v_toEnvExtension_1054_);
v___x_1092_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1054_, v_env_1082_, v___f_1075_, v_asyncMode_1091_, v___x_1057_, v___x_1076_);
v___y_1016_ = v_snapshotTasks_1090_;
v___y_1017_ = v_recordedDeps_1087_;
v___y_1018_ = v___y_1078_;
v___y_1019_ = v_traceState_1086_;
v___y_1020_ = v___y_1079_;
v___y_1021_ = v_infoState_1089_;
v___y_1022_ = v_ngen_1084_;
v___y_1023_ = v_messages_1088_;
v___y_1024_ = v_auxDeclNGen_1085_;
v___y_1025_ = v_nextMacroScope_1083_;
v___y_1026_ = v___x_1092_;
goto v___jp_1015_;
}
else
{
lean_object* v_env_1093_; lean_object* v_nextMacroScope_1094_; lean_object* v_ngen_1095_; lean_object* v_auxDeclNGen_1096_; lean_object* v_traceState_1097_; lean_object* v_recordedDeps_1098_; lean_object* v_messages_1099_; lean_object* v_infoState_1100_; lean_object* v_snapshotTasks_1101_; lean_object* v_asyncMode_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; 
v_env_1093_ = lean_ctor_get(v___x_1080_, 0);
lean_inc_ref(v_env_1093_);
v_nextMacroScope_1094_ = lean_ctor_get(v___x_1080_, 1);
lean_inc(v_nextMacroScope_1094_);
v_ngen_1095_ = lean_ctor_get(v___x_1080_, 2);
lean_inc_ref(v_ngen_1095_);
v_auxDeclNGen_1096_ = lean_ctor_get(v___x_1080_, 3);
lean_inc_ref(v_auxDeclNGen_1096_);
v_traceState_1097_ = lean_ctor_get(v___x_1080_, 4);
lean_inc_ref(v_traceState_1097_);
v_recordedDeps_1098_ = lean_ctor_get(v___x_1080_, 6);
lean_inc_ref(v_recordedDeps_1098_);
v_messages_1099_ = lean_ctor_get(v___x_1080_, 7);
lean_inc_ref(v_messages_1099_);
v_infoState_1100_ = lean_ctor_get(v___x_1080_, 8);
lean_inc_ref(v_infoState_1100_);
v_snapshotTasks_1101_ = lean_ctor_get(v___x_1080_, 9);
lean_inc_ref(v_snapshotTasks_1101_);
lean_dec(v___x_1080_);
v_asyncMode_1102_ = lean_ctor_get(v_toEnvExtension_1054_, 2);
lean_inc_ref_n(v_toEnvExtension_1054_, 2);
v___x_1103_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_1054_, v_env_1093_);
lean_dec_ref(v_env_1093_);
v___x_1104_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_1054_, v___x_1103_, v___f_1075_, v_asyncMode_1102_, v___x_1057_, v___x_1076_);
v___y_1016_ = v_snapshotTasks_1101_;
v___y_1017_ = v_recordedDeps_1098_;
v___y_1018_ = v___y_1078_;
v___y_1019_ = v_traceState_1097_;
v___y_1020_ = v___y_1079_;
v___y_1021_ = v_infoState_1100_;
v___y_1022_ = v_ngen_1095_;
v___y_1023_ = v_messages_1099_;
v___y_1024_ = v_auxDeclNGen_1096_;
v___y_1025_ = v_nextMacroScope_1094_;
v___y_1026_ = v___x_1104_;
goto v___jp_1015_;
}
}
}
else
{
lean_object* v___x_1143_; uint8_t v_tag_1144_; 
lean_del_object(v___x_1067_);
lean_del_object(v___x_1063_);
lean_dec_ref_known(v_entry_1050_, 1);
lean_dec(v_hint_1006_);
lean_dec(v_mod_1004_);
v___x_1143_ = lean_box(0);
v_tag_1144_ = 0;
struct lean_results_1 _res = {v___x_1143_, v_tag_1144_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___boxed(lean_object* v_mod_1149_, lean_object* v_isMeta_1150_, lean_object* v_hint_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
uint8_t v_isMeta_boxed_1160_; lean_object* v_res_1161_; 
v_isMeta_boxed_1160_ = lean_unbox(v_isMeta_1150_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8(v_mod_1149_, v_isMeta_boxed_1160_, v_hint_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
v_res_1161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1161_, 0, _res.v0);
}
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
lean_dec(v___y_1152_);
return v_res_1161_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__9(lean_object* v___x_1162_, lean_object* v_declName_1163_, lean_object* v_as_1164_, size_t v_sz_1165_, size_t v_i_1166_, lean_object* v_b_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_){
_start:
{
uint8_t v___x_1176_; 
v___x_1176_ = lean_usize_dec_lt(v_i_1166_, v_sz_1165_);
if (v___x_1176_ == 0)
{
uint8_t v_tag_1177_; 
lean_dec(v_declName_1163_);
v_tag_1177_ = 0;
struct lean_results_1 _res = {v_b_1167_, v_tag_1177_};
return _res;
}
else
{
lean_object* v___x_1178_; lean_object* v_modules_1179_; lean_object* v___x_1180_; lean_object* v_a_1181_; lean_object* v___x_1182_; lean_object* v_toImport_1183_; lean_object* v_module_1184_; lean_object* v___x_1185_; uint8_t v___x_1186_; lean_object* v___y_1187_; uint8_t v___y_1188_; 
v___x_1178_ = l_Lean_Environment_header(v___x_1162_);
v_modules_1179_ = lean_ctor_get(v___x_1178_, 3);
lean_inc_ref(v_modules_1179_);
lean_dec_ref(v___x_1178_);
v___x_1180_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_1181_ = lean_array_uget_borrowed(v_as_1164_, v_i_1166_);
v___x_1182_ = lean_array_get(v___x_1180_, v_modules_1179_, v_a_1181_);
lean_dec_ref(v_modules_1179_);
v_toImport_1183_ = lean_ctor_get(v___x_1182_, 0);
lean_inc_ref(v_toImport_1183_);
lean_dec(v___x_1182_);
v_module_1184_ = lean_ctor_get(v_toImport_1183_, 0);
lean_inc(v_module_1184_);
lean_dec_ref(v_toImport_1183_);
v___x_1185_ = lean_box(0);
v___x_1186_ = 0;
lean_inc(v_declName_1163_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8(v_module_1184_, v___x_1186_, v_declName_1163_, v___y_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_, v___y_1174_);
v___y_1187_ = _res.v0;
v___y_1188_ = _res.v1;
}
if (v___y_1188_ == 0)
{
size_t v___x_1189_; size_t v___x_1190_; 
lean_dec(v___y_1187_);
v___x_1189_ = ((size_t)1ULL);
v___x_1190_ = lean_usize_add(v_i_1166_, v___x_1189_);
v_i_1166_ = v___x_1190_;
v_b_1167_ = v___x_1185_;
goto _start;
}
else
{
lean_dec(v_declName_1163_);
struct lean_results_1 _res = {v___y_1187_, v___y_1188_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__9___boxed(lean_object* v___x_1193_, lean_object* v_declName_1194_, lean_object* v_as_1195_, lean_object* v_sz_1196_, lean_object* v_i_1197_, lean_object* v_b_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_){
_start:
{
size_t v_sz_boxed_1207_; size_t v_i_boxed_1208_; lean_object* v_res_1209_; 
v_sz_boxed_1207_ = lean_unbox_usize(v_sz_1196_);
lean_dec(v_sz_1196_);
v_i_boxed_1208_ = lean_unbox_usize(v_i_1197_);
lean_dec(v_i_1197_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__9(v___x_1193_, v_declName_1194_, v_as_1195_, v_sz_boxed_1207_, v_i_boxed_1208_, v_b_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
v_res_1209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1209_, 0, _res.v0);
}
lean_dec(v___y_1205_);
lean_dec_ref(v___y_1204_);
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
lean_dec(v___y_1199_);
lean_dec_ref(v_as_1195_);
lean_dec_ref(v___x_1193_);
return v_res_1209_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__0(void){
_start:
{
lean_object* v___x_1210_; 
v___x_1210_ = l_Std_HashMap_instInhabited___redArg();
return v___x_1210_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__0);
v___x_1212_ = lean_thunk_pure(v___x_1211_);
return v___x_1212_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__2(void){
_start:
{
lean_object* v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
v___x_1213_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__1);
v___x_1214_ = lean_box(0);
v___x_1215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1214_);
lean_ctor_set(v___x_1215_, 1, v___x_1213_);
return v___x_1215_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__3(void){
_start:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; 
v___x_1216_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__2);
v___x_1217_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2(lean_object* v_declName_1220_, uint8_t v_isMeta_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_){
_start:
{
lean_object* v___x_1230_; lean_object* v_env_1234_; lean_object* v___y_1236_; lean_object* v___x_1243_; 
v___x_1230_ = lean_st_ref_get(v___y_1228_);
v_env_1234_ = lean_ctor_get(v___x_1230_, 0);
lean_inc_ref(v_env_1234_);
lean_dec(v___x_1230_);
v___x_1243_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1234_, v_declName_1220_);
if (!lean_is_scalar(v___x_1243_))
{
lean_object* v_val_1244_; lean_object* v___x_1245_; lean_object* v_modules_1246_; lean_object* v___x_1247_; uint8_t v___x_1248_; 
v_val_1244_ = lean_ctor_get(v___x_1243_, 0);
lean_inc(v_val_1244_);
lean_dec_ref_known(v___x_1243_, 1);
v___x_1245_ = l_Lean_Environment_header(v_env_1234_);
v_modules_1246_ = lean_ctor_get(v___x_1245_, 3);
lean_inc_ref(v_modules_1246_);
lean_dec_ref(v___x_1245_);
v___x_1247_ = lean_array_get_size(v_modules_1246_);
v___x_1248_ = lean_nat_dec_lt(v_val_1244_, v___x_1247_);
if (v___x_1248_ == 0)
{
lean_dec_ref(v_modules_1246_);
lean_dec(v_val_1244_);
lean_dec_ref(v_env_1234_);
lean_dec(v_declName_1220_);
goto v___jp_1231_;
}
else
{
lean_object* v___x_1249_; lean_object* v___x_1250_; uint8_t v___y_1252_; 
v___x_1249_ = lean_array_fget(v_modules_1246_, v_val_1244_);
lean_dec(v_val_1244_);
lean_dec_ref(v_modules_1246_);
v___x_1250_ = lean_st_ref_get(v___y_1228_);
if (v_isMeta_1221_ == 0)
{
lean_dec(v___x_1250_);
v___y_1252_ = v_isMeta_1221_;
goto v___jp_1251_;
}
else
{
lean_object* v_env_1270_; lean_object* v___x_1271_; uint8_t v___x_1272_; 
v_env_1270_ = lean_ctor_get(v___x_1250_, 0);
lean_inc_ref(v_env_1270_);
lean_dec(v___x_1250_);
v___x_1271_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1270_, v_declName_1220_);
lean_inc(v_declName_1220_);
v___x_1272_ = l_Lean_isMarkedMeta(v_env_1270_, v_declName_1220_, v___x_1271_);
lean_dec(v___x_1271_);
lean_dec_ref(v_env_1270_);
if (v___x_1272_ == 0)
{
v___y_1252_ = v_isMeta_1221_;
goto v___jp_1251_;
}
else
{
uint8_t v___x_1273_; 
v___x_1273_ = 0;
v___y_1252_ = v___x_1273_;
goto v___jp_1251_;
}
}
v___jp_1251_:
{
lean_object* v_toImport_1253_; lean_object* v_module_1254_; lean_object* v___y_1255_; uint8_t v___y_1256_; 
v_toImport_1253_ = lean_ctor_get(v___x_1249_, 0);
lean_inc_ref(v_toImport_1253_);
lean_dec(v___x_1249_);
v_module_1254_ = lean_ctor_get(v_toImport_1253_, 0);
lean_inc(v_module_1254_);
lean_dec_ref(v_toImport_1253_);
lean_inc(v_declName_1220_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8(v_module_1254_, v___y_1252_, v_declName_1220_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
v___y_1255_ = _res.v0;
v___y_1256_ = _res.v1;
}
if (v___y_1256_ == 0)
{
lean_object* v___x_1257_; lean_object* v_toEnvExtension_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; uint8_t v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v_state_1264_; lean_object* v_snd_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
lean_dec(v___y_1255_);
v___x_1257_ = l_Lean_indirectModUseExt;
v_toEnvExtension_1258_ = lean_ctor_get(v___x_1257_, 0);
v___x_1259_ = lean_box(1);
v___x_1260_ = lean_box(0);
v___x_1261_ = 0;
v___x_1262_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__3);
v___x_1263_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1262_, v_toEnvExtension_1258_, v_env_1234_, v___x_1259_, v___x_1260_, v___x_1261_);
v_state_1264_ = lean_ctor_get(v___x_1263_, 1);
lean_inc(v_state_1264_);
lean_dec(v___x_1263_);
v_snd_1265_ = lean_ctor_get(v_state_1264_, 1);
lean_inc(v_snd_1265_);
lean_dec(v_state_1264_);
v___x_1266_ = lean_thunk_get_own(v_snd_1265_);
lean_dec(v_snd_1265_);
v___x_1267_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10___redArg(v___x_1266_, v_declName_1220_);
lean_dec(v___x_1266_);
if (!lean_is_scalar(v___x_1267_))
{
lean_object* v_val_1269_; 
v_val_1269_ = lean_ctor_get(v___x_1267_, 0);
lean_inc(v_val_1269_);
lean_dec_ref_known(v___x_1267_, 1);
v___y_1236_ = v_val_1269_;
goto v___jp_1235_;
}
else
{
lean_object* v___x_1268_; 
v___x_1268_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__4));
v___y_1236_ = v___x_1268_;
goto v___jp_1235_;
}
}
else
{
lean_dec_ref(v_env_1234_);
lean_dec(v_declName_1220_);
struct lean_results_1 _res = {v___y_1255_, v___y_1256_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_1234_);
lean_dec(v_declName_1220_);
goto v___jp_1231_;
}
v___jp_1231_:
{
lean_object* v___x_1232_; uint8_t v_tag_1233_; 
v___x_1232_ = lean_box(0);
v_tag_1233_ = 0;
struct lean_results_1 _res = {v___x_1232_, v_tag_1233_};
return _res;
}
v___jp_1235_:
{
lean_object* v___x_1237_; size_t v_sz_1238_; size_t v___x_1239_; lean_object* v___y_1240_; uint8_t v___y_1241_; 
v___x_1237_ = lean_box(0);
v_sz_1238_ = lean_array_size(v___y_1236_);
v___x_1239_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__9(v_env_1234_, v_declName_1220_, v___y_1236_, v_sz_1238_, v___x_1239_, v___x_1237_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
v___y_1240_ = _res.v0;
v___y_1241_ = _res.v1;
}
lean_dec_ref(v___y_1236_);
lean_dec_ref(v_env_1234_);
if (v___y_1241_ == 0)
{
uint8_t v_tag_1242_; 
lean_dec(v___y_1240_);
v_tag_1242_ = 0;
struct lean_results_1 _res = {v___x_1237_, v_tag_1242_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1240_, v___y_1241_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___boxed(lean_object* v_declName_1274_, lean_object* v_isMeta_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_){
_start:
{
uint8_t v_isMeta_boxed_1284_; lean_object* v_res_1285_; 
v_isMeta_boxed_1284_ = lean_unbox(v_isMeta_1275_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2(v_declName_1274_, v_isMeta_boxed_1284_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_);
v_res_1285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1285_, 0, _res.v0);
}
lean_dec(v___y_1282_);
lean_dec_ref(v___y_1281_);
lean_dec(v___y_1280_);
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec(v___y_1276_);
return v_res_1285_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3___redArg(lean_object* v_as_x27_1286_, lean_object* v_b_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_){
_start:
{
if (!lean_is_scalar(v_as_x27_1286_))
{
lean_object* v_head_1297_; lean_object* v_tail_1298_; lean_object* v___x_1299_; uint8_t v___x_1300_; lean_object* v___y_1301_; uint8_t v___y_1302_; 
v_head_1297_ = lean_ctor_get(v_as_x27_1286_, 0);
v_tail_1298_ = lean_ctor_get(v_as_x27_1286_, 1);
v___x_1299_ = lean_box(0);
v___x_1300_ = 1;
lean_inc(v_head_1297_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2(v_head_1297_, v___x_1300_, v___y_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, v___y_1294_);
v___y_1301_ = _res.v0;
v___y_1302_ = _res.v1;
}
if (v___y_1302_ == 0)
{
lean_dec(v___y_1301_);
v_as_x27_1286_ = v_tail_1298_;
v_b_1287_ = v___x_1299_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1301_, v___y_1302_};
return _res;
}
}
else
{
uint8_t v_tag_1296_; 
v_tag_1296_ = 0;
struct lean_results_1 _res = {v_b_1287_, v_tag_1296_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3___redArg___boxed(lean_object* v_as_x27_1305_, lean_object* v_b_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
lean_object* v_res_1315_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3___redArg(v_as_x27_1305_, v_b_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_);
v_res_1315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1315_, 0, _res.v0);
}
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
lean_dec(v___y_1309_);
lean_dec_ref(v___y_1308_);
lean_dec(v___y_1307_);
lean_dec(v_as_x27_1305_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___redArg(lean_object* v_x_1316_, lean_object* v___y_1317_){
_start:
{
if (lean_ptr_tag(v_x_1316_) == 0)
{
lean_object* v_a_1318_; lean_object* v___x_1319_; 
v_a_1318_ = lean_ctor_get(v_x_1316_, 0);
lean_inc(v_a_1318_);
v___x_1319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1319_, 0, v_a_1318_);
lean_ctor_set(v___x_1319_, 1, v___y_1317_);
return v___x_1319_;
}
else
{
lean_object* v_a_1320_; lean_object* v___x_1321_; 
v_a_1320_ = lean_ctor_get(v_x_1316_, 0);
lean_inc(v_a_1320_);
v___x_1321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1321_, 0, v_a_1320_);
lean_ctor_set(v___x_1321_, 1, v___y_1317_);
return v___x_1321_;
}
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___redArg___boxed(lean_object* v_x_1322_, lean_object* v___y_1323_){
_start:
{
lean_object* v_res_1324_; 
v_res_1324_ = l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___redArg(v_x_1322_, v___y_1323_);
lean_dec_ref(v_x_1322_);
return v_res_1324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__2(lean_object* v_env_1325_, lean_object* v_stx_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_){
_start:
{
lean_object* v___x_1329_; 
v___x_1329_ = l_Lean_Elab_expandMacroImpl_x3f(v_env_1325_, v_stx_1326_, v___y_1327_, v___y_1328_);
if (lean_ptr_tag(v___x_1329_) == 0)
{
lean_object* v_a_1330_; 
v_a_1330_ = lean_ctor_get(v___x_1329_, 0);
lean_inc(v_a_1330_);
if (!lean_is_scalar(v_a_1330_))
{
lean_object* v_val_1341_; lean_object* v___x_1343_; uint8_t v_isShared_1344_; uint8_t v_isSharedCheck_1369_; 
v_val_1341_ = lean_ctor_get(v_a_1330_, 0);
v_isSharedCheck_1369_ = !lean_is_exclusive(v_a_1330_);
if (v_isSharedCheck_1369_ == 0)
{
v___x_1343_ = v_a_1330_;
v_isShared_1344_ = v_isSharedCheck_1369_;
goto v_resetjp_1342_;
}
else
{
lean_inc(v_val_1341_);
lean_dec(v_a_1330_);
v___x_1343_ = lean_box(0);
v_isShared_1344_ = v_isSharedCheck_1369_;
goto v_resetjp_1342_;
}
v_resetjp_1342_:
{
lean_object* v_snd_1345_; 
v_snd_1345_ = lean_ctor_get(v_val_1341_, 1);
lean_inc(v_snd_1345_);
lean_dec(v_val_1341_);
if (lean_obj_tag(v_snd_1345_) == 0)
{
lean_object* v_a_1346_; lean_object* v_a_1347_; lean_object* v___x_1349_; uint8_t v_isShared_1350_; uint8_t v_isSharedCheck_1355_; 
lean_del_object(v___x_1343_);
v_a_1346_ = lean_ctor_get(v___x_1329_, 1);
lean_inc(v_a_1346_);
lean_dec_ref_known(v___x_1329_, 2);
v_a_1347_ = lean_ctor_get(v_snd_1345_, 0);
v_isSharedCheck_1355_ = !lean_is_exclusive(v_snd_1345_);
if (v_isSharedCheck_1355_ == 0)
{
v___x_1349_ = v_snd_1345_;
v_isShared_1350_ = v_isSharedCheck_1355_;
goto v_resetjp_1348_;
}
else
{
lean_inc(v_a_1347_);
lean_dec(v_snd_1345_);
v___x_1349_ = lean_box(0);
v_isShared_1350_ = v_isSharedCheck_1355_;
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
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_a_1347_);
v___x_1352_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1351_;
}
v_reusejp_1351_:
{
lean_object* v___x_1353_; 
v___x_1353_ = l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___redArg(v___x_1352_, v_a_1346_);
lean_dec_ref(v___x_1352_);
return v___x_1353_;
}
}
}
else
{
lean_object* v_a_1356_; lean_object* v_a_1357_; lean_object* v___x_1359_; uint8_t v_isShared_1360_; uint8_t v_isSharedCheck_1368_; 
v_a_1356_ = lean_ctor_get(v___x_1329_, 1);
lean_inc(v_a_1356_);
lean_dec_ref_known(v___x_1329_, 2);
v_a_1357_ = lean_ctor_get(v_snd_1345_, 0);
v_isSharedCheck_1368_ = !lean_is_exclusive(v_snd_1345_);
if (v_isSharedCheck_1368_ == 0)
{
v___x_1359_ = v_snd_1345_;
v_isShared_1360_ = v_isSharedCheck_1368_;
goto v_resetjp_1358_;
}
else
{
lean_inc(v_a_1357_);
lean_dec(v_snd_1345_);
v___x_1359_ = lean_box(0);
v_isShared_1360_ = v_isSharedCheck_1368_;
goto v_resetjp_1358_;
}
v_resetjp_1358_:
{
lean_object* v___x_1362_; 
if (v_isShared_1344_ == 0)
{
lean_ctor_set(v___x_1343_, 0, v_a_1357_);
v___x_1362_ = v___x_1343_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1367_; 
v_reuseFailAlloc_1367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1367_, 0, v_a_1357_);
v___x_1362_ = v_reuseFailAlloc_1367_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
lean_object* v___x_1364_; 
if (v_isShared_1360_ == 0)
{
lean_ctor_set(v___x_1359_, 0, v___x_1362_);
v___x_1364_ = v___x_1359_;
goto v_reusejp_1363_;
}
else
{
lean_object* v_reuseFailAlloc_1366_; 
v_reuseFailAlloc_1366_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1366_, 0, v___x_1362_);
v___x_1364_ = v_reuseFailAlloc_1366_;
goto v_reusejp_1363_;
}
v_reusejp_1363_:
{
lean_object* v___x_1365_; 
v___x_1365_ = l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___redArg(v___x_1364_, v_a_1356_);
lean_dec_ref(v___x_1364_);
return v___x_1365_;
}
}
}
}
}
}
else
{
lean_object* v_a_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1339_; 
v_a_1331_ = lean_ctor_get(v___x_1329_, 1);
v_isSharedCheck_1339_ = !lean_is_exclusive(v___x_1329_);
if (v_isSharedCheck_1339_ == 0)
{
lean_object* v_unused_1340_; 
v_unused_1340_ = lean_ctor_get(v___x_1329_, 0);
lean_dec(v_unused_1340_);
v___x_1333_ = v___x_1329_;
v_isShared_1334_ = v_isSharedCheck_1339_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_a_1331_);
lean_dec(v___x_1329_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1339_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1335_; lean_object* v___x_1337_; 
v___x_1335_ = lean_box(0);
if (v_isShared_1334_ == 0)
{
lean_ctor_set(v___x_1333_, 0, v___x_1335_);
v___x_1337_ = v___x_1333_;
goto v_reusejp_1336_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v___x_1335_);
lean_ctor_set(v_reuseFailAlloc_1338_, 1, v_a_1331_);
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
else
{
lean_object* v_a_1370_; lean_object* v_a_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1378_; 
v_a_1370_ = lean_ctor_get(v___x_1329_, 0);
v_a_1371_ = lean_ctor_get(v___x_1329_, 1);
v_isSharedCheck_1378_ = !lean_is_exclusive(v___x_1329_);
if (v_isSharedCheck_1378_ == 0)
{
v___x_1373_ = v___x_1329_;
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_a_1371_);
lean_inc(v_a_1370_);
lean_dec(v___x_1329_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1378_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1376_; 
if (v_isShared_1374_ == 0)
{
v___x_1376_ = v___x_1373_;
goto v_reusejp_1375_;
}
else
{
lean_object* v_reuseFailAlloc_1377_; 
v_reuseFailAlloc_1377_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1377_, 0, v_a_1370_);
lean_ctor_set(v_reuseFailAlloc_1377_, 1, v_a_1371_);
v___x_1376_ = v_reuseFailAlloc_1377_;
goto v_reusejp_1375_;
}
v_reusejp_1375_:
{
return v___x_1376_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__2___boxed(lean_object* v_env_1379_, lean_object* v_stx_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
lean_object* v_res_1383_; 
v_res_1383_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__2(v_env_1379_, v_stx_1380_, v___y_1381_, v___y_1382_);
lean_dec_ref(v___y_1381_);
lean_dec_ref(v_env_1379_);
return v_res_1383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__3(lean_object* v_currNamespace_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_){
_start:
{
lean_object* v___x_1387_; 
v___x_1387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1387_, 0, v_currNamespace_1384_);
lean_ctor_set(v___x_1387_, 1, v___y_1386_);
return v___x_1387_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__3___boxed(lean_object* v_currNamespace_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__3(v_currNamespace_1388_, v___y_1389_, v___y_1390_);
lean_dec_ref(v___y_1389_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__4(lean_object* v_env_1392_, lean_object* v___x_1393_, lean_object* v_currNamespace_1394_, lean_object* v_openDecls_1395_, lean_object* v_n_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
lean_object* v___x_1399_; lean_object* v___x_1400_; 
v___x_1399_ = l_Lean_ResolveName_resolveGlobalName(v_env_1392_, v___x_1393_, v_currNamespace_1394_, v_openDecls_1395_, v_n_1396_);
v___x_1400_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1400_, 0, v___x_1399_);
lean_ctor_set(v___x_1400_, 1, v___y_1398_);
return v___x_1400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__4___boxed(lean_object* v_env_1401_, lean_object* v___x_1402_, lean_object* v_currNamespace_1403_, lean_object* v_openDecls_1404_, lean_object* v_n_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_){
_start:
{
lean_object* v_res_1408_; 
v_res_1408_ = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__4(v_env_1401_, v___x_1402_, v_currNamespace_1403_, v_openDecls_1404_, v_n_1405_, v___y_1406_, v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec_ref(v___x_1402_);
lean_dec_ref(v_env_1401_);
return v_res_1408_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg(lean_object* v_x_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
lean_object* v___x_1419_; lean_object* v_toCold_1420_; lean_object* v_env_1421_; lean_object* v_currRecDepth_1422_; lean_object* v_ref_1423_; lean_object* v_maxRecDepth_1424_; lean_object* v_currNamespace_1425_; lean_object* v_openDecls_1426_; lean_object* v_quotContext_1427_; lean_object* v_currMacroScope_1428_; lean_object* v___f_1429_; lean_object* v___f_1430_; lean_object* v___x_1431_; lean_object* v___f_1432_; lean_object* v___f_1433_; lean_object* v___f_1434_; lean_object* v_methods_1435_; lean_object* v___x_1436_; lean_object* v_nextMacroScope_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___x_1419_ = lean_st_ref_get(v___y_1417_);
v_toCold_1420_ = lean_ctor_get(v___y_1416_, 0);
v_env_1421_ = lean_ctor_get(v___x_1419_, 0);
lean_inc_ref_n(v_env_1421_, 4);
lean_dec(v___x_1419_);
v_currRecDepth_1422_ = lean_ctor_get(v___y_1416_, 1);
v_ref_1423_ = lean_ctor_get(v___y_1416_, 2);
v_maxRecDepth_1424_ = lean_ctor_get(v_toCold_1420_, 3);
v_currNamespace_1425_ = lean_ctor_get(v_toCold_1420_, 4);
v_openDecls_1426_ = lean_ctor_get(v_toCold_1420_, 5);
v_quotContext_1427_ = lean_ctor_get(v_toCold_1420_, 8);
v_currMacroScope_1428_ = lean_ctor_get(v_toCold_1420_, 9);
v___f_1429_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_1429_, 0, v_env_1421_);
v___f_1430_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_1430_, 0, v_env_1421_);
v___x_1431_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1416_);
lean_inc_n(v_currNamespace_1425_, 3);
v___f_1432_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_1432_, 0, v_currNamespace_1425_);
lean_inc_n(v_openDecls_1426_, 2);
v___f_1433_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__4___boxed), 7, 4);
lean_closure_set(v___f_1433_, 0, v_env_1421_);
lean_closure_set(v___f_1433_, 1, v___x_1431_);
lean_closure_set(v___f_1433_, 2, v_currNamespace_1425_);
lean_closure_set(v___f_1433_, 3, v_openDecls_1426_);
v___f_1434_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__5___boxed), 6, 3);
lean_closure_set(v___f_1434_, 0, v_env_1421_);
lean_closure_set(v___f_1434_, 1, v_currNamespace_1425_);
lean_closure_set(v___f_1434_, 2, v_openDecls_1426_);
v_methods_1435_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_methods_1435_, 0, v___f_1430_);
lean_ctor_set(v_methods_1435_, 1, v___f_1432_);
lean_ctor_set(v_methods_1435_, 2, v___f_1429_);
lean_ctor_set(v_methods_1435_, 3, v___f_1434_);
lean_ctor_set(v_methods_1435_, 4, v___f_1433_);
v___x_1436_ = lean_st_ref_get(v___y_1417_);
v_nextMacroScope_1437_ = lean_ctor_get(v___x_1436_, 1);
lean_inc(v_nextMacroScope_1437_);
lean_dec(v___x_1436_);
lean_inc(v_ref_1423_);
lean_inc(v_maxRecDepth_1424_);
lean_inc(v_currRecDepth_1422_);
lean_inc(v_currMacroScope_1428_);
lean_inc(v_quotContext_1427_);
v___x_1438_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_1438_, 0, v_methods_1435_);
lean_ctor_set(v___x_1438_, 1, v_quotContext_1427_);
lean_ctor_set(v___x_1438_, 2, v_currMacroScope_1428_);
lean_ctor_set(v___x_1438_, 3, v_currRecDepth_1422_);
lean_ctor_set(v___x_1438_, 4, v_maxRecDepth_1424_);
lean_ctor_set(v___x_1438_, 5, v_ref_1423_);
v___x_1439_ = lean_box(0);
v___x_1440_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1440_, 0, v_nextMacroScope_1437_);
lean_ctor_set(v___x_1440_, 1, v___x_1439_);
lean_ctor_set(v___x_1440_, 2, v___x_1439_);
v___x_1441_ = lean_apply_2(v_x_1410_, v___x_1438_, v___x_1440_);
if (lean_ptr_tag(v___x_1441_) == 0)
{
lean_object* v_a_1442_; lean_object* v_a_1443_; lean_object* v_macroScope_1444_; lean_object* v_traceMsgs_1445_; lean_object* v_expandedMacroDecls_1446_; lean_object* v___x_1447_; lean_object* v___y_1448_; uint8_t v___y_1449_; 
v_a_1442_ = lean_ctor_get(v___x_1441_, 1);
lean_inc(v_a_1442_);
v_a_1443_ = lean_ctor_get(v___x_1441_, 0);
lean_inc(v_a_1443_);
lean_dec_ref_known(v___x_1441_, 2);
v_macroScope_1444_ = lean_ctor_get(v_a_1442_, 0);
lean_inc(v_macroScope_1444_);
v_traceMsgs_1445_ = lean_ctor_get(v_a_1442_, 1);
lean_inc(v_traceMsgs_1445_);
v_expandedMacroDecls_1446_ = lean_ctor_get(v_a_1442_, 2);
lean_inc(v_expandedMacroDecls_1446_);
lean_dec(v_a_1442_);
v___x_1447_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3___redArg(v_expandedMacroDecls_1446_, v___x_1447_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
v___y_1448_ = _res.v0;
v___y_1449_ = _res.v1;
}
lean_dec(v_expandedMacroDecls_1446_);
if (v___y_1449_ == 0)
{
lean_object* v___x_1450_; lean_object* v_env_1451_; lean_object* v_ngen_1452_; lean_object* v_auxDeclNGen_1453_; lean_object* v_traceState_1454_; lean_object* v_cache_1455_; lean_object* v_recordedDeps_1456_; lean_object* v_messages_1457_; lean_object* v_infoState_1458_; lean_object* v_snapshotTasks_1459_; lean_object* v___x_1461_; uint8_t v_isShared_1462_; uint8_t v_isSharedCheck_1472_; 
lean_dec(v___y_1448_);
v___x_1450_ = lean_st_ref_take(v___y_1417_);
v_env_1451_ = lean_ctor_get(v___x_1450_, 0);
v_ngen_1452_ = lean_ctor_get(v___x_1450_, 2);
v_auxDeclNGen_1453_ = lean_ctor_get(v___x_1450_, 3);
v_traceState_1454_ = lean_ctor_get(v___x_1450_, 4);
v_cache_1455_ = lean_ctor_get(v___x_1450_, 5);
v_recordedDeps_1456_ = lean_ctor_get(v___x_1450_, 6);
v_messages_1457_ = lean_ctor_get(v___x_1450_, 7);
v_infoState_1458_ = lean_ctor_get(v___x_1450_, 8);
v_snapshotTasks_1459_ = lean_ctor_get(v___x_1450_, 9);
v_isSharedCheck_1472_ = !lean_is_exclusive(v___x_1450_);
if (v_isSharedCheck_1472_ == 0)
{
lean_object* v_unused_1473_; 
v_unused_1473_ = lean_ctor_get(v___x_1450_, 1);
lean_dec(v_unused_1473_);
v___x_1461_ = v___x_1450_;
v_isShared_1462_ = v_isSharedCheck_1472_;
goto v_resetjp_1460_;
}
else
{
lean_inc(v_snapshotTasks_1459_);
lean_inc(v_infoState_1458_);
lean_inc(v_messages_1457_);
lean_inc(v_recordedDeps_1456_);
lean_inc(v_cache_1455_);
lean_inc(v_traceState_1454_);
lean_inc(v_auxDeclNGen_1453_);
lean_inc(v_ngen_1452_);
lean_inc(v_env_1451_);
lean_dec(v___x_1450_);
v___x_1461_ = lean_box(0);
v_isShared_1462_ = v_isSharedCheck_1472_;
goto v_resetjp_1460_;
}
v_resetjp_1460_:
{
lean_object* v___x_1464_; 
if (v_isShared_1462_ == 0)
{
lean_ctor_set(v___x_1461_, 1, v_macroScope_1444_);
v___x_1464_ = v___x_1461_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v_env_1451_);
lean_ctor_set(v_reuseFailAlloc_1471_, 1, v_macroScope_1444_);
lean_ctor_set(v_reuseFailAlloc_1471_, 2, v_ngen_1452_);
lean_ctor_set(v_reuseFailAlloc_1471_, 3, v_auxDeclNGen_1453_);
lean_ctor_set(v_reuseFailAlloc_1471_, 4, v_traceState_1454_);
lean_ctor_set(v_reuseFailAlloc_1471_, 5, v_cache_1455_);
lean_ctor_set(v_reuseFailAlloc_1471_, 6, v_recordedDeps_1456_);
lean_ctor_set(v_reuseFailAlloc_1471_, 7, v_messages_1457_);
lean_ctor_set(v_reuseFailAlloc_1471_, 8, v_infoState_1458_);
lean_ctor_set(v_reuseFailAlloc_1471_, 9, v_snapshotTasks_1459_);
v___x_1464_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___y_1467_; uint8_t v___y_1468_; 
v___x_1465_ = lean_st_ref_put(v___y_1417_, v___x_1464_);
v___x_1466_ = l_List_reverse___redArg(v_traceMsgs_1445_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4(v___x_1466_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
v___y_1467_ = _res.v0;
v___y_1468_ = _res.v1;
}
if (v___y_1468_ == 0)
{
uint8_t v_tag_1469_; 
lean_dec(v___y_1467_);
v_tag_1469_ = 0;
struct lean_results_1 _res = {v_a_1443_, v_tag_1469_};
return _res;
}
else
{
uint8_t v_tag_1470_; 
lean_dec(v_a_1443_);
v_tag_1470_ = 1;
struct lean_results_1 _res = {v___y_1467_, v_tag_1470_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1474_; 
lean_dec(v_traceMsgs_1445_);
lean_dec(v_macroScope_1444_);
lean_dec(v_a_1443_);
v_tag_1474_ = 1;
struct lean_results_1 _res = {v___y_1448_, v_tag_1474_};
return _res;
}
}
else
{
lean_object* v_a_1475_; 
v_a_1475_ = lean_ctor_get(v___x_1441_, 0);
lean_inc(v_a_1475_);
lean_dec_ref_known(v___x_1441_, 2);
if (!lean_is_scalar(v_a_1475_))
{
lean_object* v_a_1476_; lean_object* v_a_1477_; lean_object* v___x_1478_; uint8_t v___x_1479_; 
v_a_1476_ = lean_ctor_get(v_a_1475_, 0);
lean_inc(v_a_1476_);
v_a_1477_ = lean_ctor_get(v_a_1475_, 1);
lean_inc_ref(v_a_1477_);
lean_dec_ref_known(v_a_1475_, 2);
v___x_1478_ = ((lean_object*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___closed__0));
v___x_1479_ = lean_string_dec_eq(v_a_1477_, v___x_1478_);
if (v___x_1479_ == 0)
{
lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___y_1482_; uint8_t v___y_1483_; 
v___x_1480_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1480_, 0, v_a_1477_);
v___x_1481_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1481_, 0, v___x_1480_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5___redArg(v_a_1476_, v___x_1481_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
v___y_1482_ = _res.v0;
v___y_1483_ = _res.v1;
}
lean_dec(v_a_1476_);
struct lean_results_1 _res = {v___y_1482_, v___y_1483_};
return _res;
}
else
{
lean_dec_ref(v_a_1477_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg(v_a_1476_);
}
}
else
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___boxed(lean_object* v_x_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_){
_start:
{
lean_object* v_res_1497_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg(v_x_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_);
v_res_1497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1497_, 0, _res.v0);
}
lean_dec(v___y_1495_);
lean_dec_ref(v___y_1494_);
lean_dec(v___y_1493_);
lean_dec_ref(v___y_1492_);
lean_dec(v___y_1491_);
lean_dec_ref(v___y_1490_);
lean_dec(v___y_1489_);
return v_res_1497_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14(size_t v_sz_1504_, size_t v_i_1505_, lean_object* v_bs_1506_){
_start:
{
uint8_t v___x_1507_; 
v___x_1507_ = lean_usize_dec_lt(v_i_1505_, v_sz_1504_);
if (v___x_1507_ == 0)
{
lean_object* v___x_1508_; 
v___x_1508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1508_, 0, v_bs_1506_);
return v___x_1508_;
}
else
{
lean_object* v_v_1509_; lean_object* v___x_1510_; uint8_t v___x_1511_; 
v_v_1509_ = lean_array_uget(v_bs_1506_, v_i_1505_);
v___x_1510_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___closed__1));
lean_inc(v_v_1509_);
v___x_1511_ = l_Lean_Syntax_isOfKind(v_v_1509_, v___x_1510_);
if (v___x_1511_ == 0)
{
lean_object* v___x_1512_; 
lean_dec(v_v_1509_);
lean_dec_ref(v_bs_1506_);
v___x_1512_ = lean_box(0);
return v___x_1512_;
}
else
{
lean_object* v___x_1513_; lean_object* v_bs_x27_1514_; lean_object* v___x_1521_; uint8_t v___x_1522_; 
v___x_1513_ = lean_unsigned_to_nat(0u);
v_bs_x27_1514_ = lean_array_uset(v_bs_1506_, v_i_1505_, v___x_1513_);
v___x_1521_ = l_Lean_Syntax_getArg(v_v_1509_, v___x_1513_);
lean_dec(v_v_1509_);
v___x_1522_ = l_Lean_Syntax_isNone(v___x_1521_);
if (v___x_1522_ == 0)
{
lean_object* v___x_1523_; uint8_t v___x_1524_; 
v___x_1523_ = lean_unsigned_to_nat(2u);
v___x_1524_ = l_Lean_Syntax_matchesNull(v___x_1521_, v___x_1523_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; 
lean_dec_ref(v_bs_x27_1514_);
v___x_1525_ = lean_box(0);
return v___x_1525_;
}
else
{
goto v___jp_1515_;
}
}
else
{
lean_dec(v___x_1521_);
goto v___jp_1515_;
}
v___jp_1515_:
{
lean_object* v___x_1516_; size_t v___x_1517_; size_t v___x_1518_; lean_object* v___x_1519_; 
v___x_1516_ = lean_box(0);
v___x_1517_ = ((size_t)1ULL);
v___x_1518_ = lean_usize_add(v_i_1505_, v___x_1517_);
v___x_1519_ = lean_array_uset(v_bs_x27_1514_, v_i_1505_, v___x_1516_);
v_i_1505_ = v___x_1518_;
v_bs_1506_ = v___x_1519_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14___boxed(lean_object* v_sz_1526_, lean_object* v_i_1527_, lean_object* v_bs_1528_){
_start:
{
size_t v_sz_boxed_1529_; size_t v_i_boxed_1530_; lean_object* v_res_1531_; 
v_sz_boxed_1529_ = lean_unbox_usize(v_sz_1526_);
lean_dec(v_sz_1526_);
v_i_boxed_1530_ = lean_unbox_usize(v_i_1527_);
lean_dec(v_i_1527_);
v_res_1531_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14(v_sz_boxed_1529_, v_i_boxed_1530_, v_bs_1528_);
return v_res_1531_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__9(size_t v_sz_1532_, size_t v_i_1533_, lean_object* v_bs_1534_){
_start:
{
uint8_t v___x_1535_; 
v___x_1535_ = lean_usize_dec_lt(v_i_1533_, v_sz_1532_);
if (v___x_1535_ == 0)
{
lean_object* v___x_1536_; 
v___x_1536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1536_, 0, v_bs_1534_);
return v___x_1536_;
}
else
{
lean_object* v___x_1537_; lean_object* v_bs_x27_1538_; lean_object* v___x_1539_; size_t v___x_1540_; size_t v___x_1541_; lean_object* v___x_1542_; 
v___x_1537_ = lean_unsigned_to_nat(0u);
v_bs_x27_1538_ = lean_array_uset(v_bs_1534_, v_i_1533_, v___x_1537_);
v___x_1539_ = lean_box(0);
v___x_1540_ = ((size_t)1ULL);
v___x_1541_ = lean_usize_add(v_i_1533_, v___x_1540_);
v___x_1542_ = lean_array_uset(v_bs_x27_1538_, v_i_1533_, v___x_1539_);
v_i_1533_ = v___x_1541_;
v_bs_1534_ = v___x_1542_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__9___boxed(lean_object* v_sz_1544_, lean_object* v_i_1545_, lean_object* v_bs_1546_){
_start:
{
size_t v_sz_boxed_1547_; size_t v_i_boxed_1548_; lean_object* v_res_1549_; 
v_sz_boxed_1547_ = lean_unbox_usize(v_sz_1544_);
lean_dec(v_sz_1544_);
v_i_boxed_1548_ = lean_unbox_usize(v_i_1545_);
lean_dec(v_i_1545_);
v_res_1549_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__9(v_sz_boxed_1547_, v_i_boxed_1548_, v_bs_1546_);
return v_res_1549_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__11(uint8_t v___x_1550_, uint8_t v___x_1551_, lean_object* v_as_1552_, size_t v_i_1553_, size_t v_stop_1554_, lean_object* v_b_1555_){
_start:
{
lean_object* v___y_1557_; uint8_t v___x_1561_; 
v___x_1561_ = lean_usize_dec_eq(v_i_1553_, v_stop_1554_);
if (v___x_1561_ == 0)
{
lean_object* v_fst_1562_; uint8_t v___x_1563_; 
v_fst_1562_ = lean_ctor_get(v_b_1555_, 0);
v___x_1563_ = lean_unbox(v_fst_1562_);
if (v___x_1563_ == 0)
{
lean_object* v_snd_1564_; lean_object* v___x_1566_; uint8_t v_isShared_1567_; uint8_t v_isSharedCheck_1572_; 
v_snd_1564_ = lean_ctor_get(v_b_1555_, 1);
v_isSharedCheck_1572_ = !lean_is_exclusive(v_b_1555_);
if (v_isSharedCheck_1572_ == 0)
{
lean_object* v_unused_1573_; 
v_unused_1573_ = lean_ctor_get(v_b_1555_, 0);
lean_dec(v_unused_1573_);
v___x_1566_ = v_b_1555_;
v_isShared_1567_ = v_isSharedCheck_1572_;
goto v_resetjp_1565_;
}
else
{
lean_inc(v_snd_1564_);
lean_dec(v_b_1555_);
v___x_1566_ = lean_box(0);
v_isShared_1567_ = v_isSharedCheck_1572_;
goto v_resetjp_1565_;
}
v_resetjp_1565_:
{
lean_object* v___x_1568_; lean_object* v___x_1570_; 
v___x_1568_ = lean_box(v___x_1550_);
if (v_isShared_1567_ == 0)
{
lean_ctor_set(v___x_1566_, 0, v___x_1568_);
v___x_1570_ = v___x_1566_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1571_; 
v_reuseFailAlloc_1571_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1571_, 0, v___x_1568_);
lean_ctor_set(v_reuseFailAlloc_1571_, 1, v_snd_1564_);
v___x_1570_ = v_reuseFailAlloc_1571_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
v___y_1557_ = v___x_1570_;
goto v___jp_1556_;
}
}
}
else
{
lean_object* v_snd_1574_; lean_object* v___x_1576_; uint8_t v_isShared_1577_; uint8_t v_isSharedCheck_1584_; 
v_snd_1574_ = lean_ctor_get(v_b_1555_, 1);
v_isSharedCheck_1584_ = !lean_is_exclusive(v_b_1555_);
if (v_isSharedCheck_1584_ == 0)
{
lean_object* v_unused_1585_; 
v_unused_1585_ = lean_ctor_get(v_b_1555_, 0);
lean_dec(v_unused_1585_);
v___x_1576_ = v_b_1555_;
v_isShared_1577_ = v_isSharedCheck_1584_;
goto v_resetjp_1575_;
}
else
{
lean_inc(v_snd_1574_);
lean_dec(v_b_1555_);
v___x_1576_ = lean_box(0);
v_isShared_1577_ = v_isSharedCheck_1584_;
goto v_resetjp_1575_;
}
v_resetjp_1575_:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1582_; 
v___x_1578_ = lean_array_uget_borrowed(v_as_1552_, v_i_1553_);
lean_inc(v___x_1578_);
v___x_1579_ = lean_array_push(v_snd_1574_, v___x_1578_);
v___x_1580_ = lean_box(v___x_1551_);
if (v_isShared_1577_ == 0)
{
lean_ctor_set(v___x_1576_, 1, v___x_1579_);
lean_ctor_set(v___x_1576_, 0, v___x_1580_);
v___x_1582_ = v___x_1576_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v___x_1580_);
lean_ctor_set(v_reuseFailAlloc_1583_, 1, v___x_1579_);
v___x_1582_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
v___y_1557_ = v___x_1582_;
goto v___jp_1556_;
}
}
}
}
else
{
return v_b_1555_;
}
v___jp_1556_:
{
size_t v___x_1558_; size_t v___x_1559_; 
v___x_1558_ = ((size_t)1ULL);
v___x_1559_ = lean_usize_add(v_i_1553_, v___x_1558_);
v_i_1553_ = v___x_1559_;
v_b_1555_ = v___y_1557_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__11___boxed(lean_object* v___x_1586_, lean_object* v___x_1587_, lean_object* v_as_1588_, lean_object* v_i_1589_, lean_object* v_stop_1590_, lean_object* v_b_1591_){
_start:
{
uint8_t v___x_271225__boxed_1592_; uint8_t v___x_271226__boxed_1593_; size_t v_i_boxed_1594_; size_t v_stop_boxed_1595_; lean_object* v_res_1596_; 
v___x_271225__boxed_1592_ = lean_unbox(v___x_1586_);
v___x_271226__boxed_1593_ = lean_unbox(v___x_1587_);
v_i_boxed_1594_ = lean_unbox_usize(v_i_1589_);
lean_dec(v_i_1589_);
v_stop_boxed_1595_ = lean_unbox_usize(v_stop_1590_);
lean_dec(v_stop_1590_);
v_res_1596_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__11(v___x_271225__boxed_1592_, v___x_271226__boxed_1593_, v_as_1588_, v_i_boxed_1594_, v_stop_boxed_1595_, v_b_1591_);
lean_dec_ref(v_as_1588_);
return v_res_1596_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6(size_t v_sz_1609_, size_t v_i_1610_, lean_object* v_bs_1611_){
_start:
{
uint8_t v___x_1612_; 
v___x_1612_ = lean_usize_dec_lt(v_i_1610_, v_sz_1609_);
if (v___x_1612_ == 0)
{
lean_object* v___x_1613_; 
v___x_1613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1613_, 0, v_bs_1611_);
return v___x_1613_;
}
else
{
lean_object* v_v_1614_; lean_object* v___x_1615_; uint8_t v___x_1616_; 
v_v_1614_ = lean_array_uget(v_bs_1611_, v_i_1610_);
v___x_1615_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__1));
lean_inc(v_v_1614_);
v___x_1616_ = l_Lean_Syntax_isOfKind(v_v_1614_, v___x_1615_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1617_; 
lean_dec(v_v_1614_);
lean_dec_ref(v_bs_1611_);
v___x_1617_ = lean_box(0);
return v___x_1617_;
}
else
{
lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; uint8_t v___x_1621_; 
v___x_1618_ = lean_unsigned_to_nat(1u);
v___x_1619_ = l_Lean_Syntax_getArg(v_v_1614_, v___x_1618_);
v___x_1620_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___closed__3));
v___x_1621_ = l_Lean_Syntax_isOfKind(v___x_1619_, v___x_1620_);
if (v___x_1621_ == 0)
{
lean_object* v___x_1622_; 
lean_dec(v_v_1614_);
lean_dec_ref(v_bs_1611_);
v___x_1622_ = lean_box(0);
return v___x_1622_;
}
else
{
lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v_bs_x27_1625_; lean_object* v___x_1626_; size_t v___x_1627_; size_t v___x_1628_; lean_object* v___x_1629_; 
v___x_1623_ = lean_unsigned_to_nat(3u);
v___x_1624_ = lean_unsigned_to_nat(0u);
v_bs_x27_1625_ = lean_array_uset(v_bs_1611_, v_i_1610_, v___x_1624_);
v___x_1626_ = l_Lean_Syntax_getArg(v_v_1614_, v___x_1623_);
lean_dec(v_v_1614_);
v___x_1627_ = ((size_t)1ULL);
v___x_1628_ = lean_usize_add(v_i_1610_, v___x_1627_);
v___x_1629_ = lean_array_uset(v_bs_x27_1625_, v_i_1610_, v___x_1626_);
v_i_1610_ = v___x_1628_;
v_bs_1611_ = v___x_1629_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6___boxed(lean_object* v_sz_1631_, lean_object* v_i_1632_, lean_object* v_bs_1633_){
_start:
{
size_t v_sz_boxed_1634_; size_t v_i_boxed_1635_; lean_object* v_res_1636_; 
v_sz_boxed_1634_ = lean_unbox_usize(v_sz_1631_);
lean_dec(v_sz_1631_);
v_i_boxed_1635_ = lean_unbox_usize(v_i_1632_);
lean_dec(v_i_1632_);
v_res_1636_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6(v_sz_boxed_1634_, v_i_boxed_1635_, v_bs_1633_);
return v_res_1636_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__8(size_t v_sz_1637_, size_t v_i_1638_, lean_object* v_bs_1639_){
_start:
{
uint8_t v___x_1640_; 
v___x_1640_ = lean_usize_dec_lt(v_i_1638_, v_sz_1637_);
if (v___x_1640_ == 0)
{
lean_object* v___x_1641_; 
v___x_1641_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1641_, 0, v_bs_1639_);
return v___x_1641_;
}
else
{
lean_object* v_v_1642_; lean_object* v___x_1643_; lean_object* v_bs_x27_1644_; size_t v___x_1645_; size_t v___x_1646_; lean_object* v___x_1647_; 
v_v_1642_ = lean_array_uget(v_bs_1639_, v_i_1638_);
v___x_1643_ = lean_unsigned_to_nat(0u);
v_bs_x27_1644_ = lean_array_uset(v_bs_1639_, v_i_1638_, v___x_1643_);
v___x_1645_ = ((size_t)1ULL);
v___x_1646_ = lean_usize_add(v_i_1638_, v___x_1645_);
v___x_1647_ = lean_array_uset(v_bs_x27_1644_, v_i_1638_, v_v_1642_);
v_i_1638_ = v___x_1646_;
v_bs_1639_ = v___x_1647_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__8___boxed(lean_object* v_sz_1649_, lean_object* v_i_1650_, lean_object* v_bs_1651_){
_start:
{
size_t v_sz_boxed_1652_; size_t v_i_boxed_1653_; lean_object* v_res_1654_; 
v_sz_boxed_1652_ = lean_unbox_usize(v_sz_1649_);
lean_dec(v_sz_1649_);
v_i_boxed_1653_ = lean_unbox_usize(v_i_1650_);
lean_dec(v_i_1650_);
v_res_1654_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__8(v_sz_boxed_1652_, v_i_boxed_1653_, v_bs_1651_);
return v_res_1654_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15(size_t v_sz_1658_, size_t v_i_1659_, lean_object* v_bs_1660_){
_start:
{
uint8_t v___x_1661_; 
v___x_1661_ = lean_usize_dec_lt(v_i_1659_, v_sz_1658_);
if (v___x_1661_ == 0)
{
lean_object* v___x_1662_; 
v___x_1662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1662_, 0, v_bs_1660_);
return v___x_1662_;
}
else
{
lean_object* v_v_1663_; lean_object* v___x_1664_; uint8_t v___x_1665_; 
v_v_1663_ = lean_array_uget(v_bs_1660_, v_i_1659_);
v___x_1664_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___closed__1));
lean_inc(v_v_1663_);
v___x_1665_ = l_Lean_Syntax_isOfKind(v_v_1663_, v___x_1664_);
if (v___x_1665_ == 0)
{
lean_object* v___x_1666_; 
lean_dec(v_v_1663_);
lean_dec_ref(v_bs_1660_);
v___x_1666_ = lean_box(0);
return v___x_1666_;
}
else
{
lean_object* v___x_1667_; lean_object* v___x_1668_; uint8_t v___x_1669_; 
v___x_1667_ = lean_unsigned_to_nat(0u);
v___x_1668_ = l_Lean_Syntax_getArg(v_v_1663_, v___x_1667_);
v___x_1669_ = l_Lean_Syntax_isOfKind(v___x_1668_, v___x_1664_);
if (v___x_1669_ == 0)
{
lean_object* v___x_1670_; 
lean_dec(v_v_1663_);
lean_dec_ref(v_bs_1660_);
v___x_1670_ = lean_box(0);
return v___x_1670_;
}
else
{
lean_object* v___x_1671_; lean_object* v_bs_x27_1672_; lean_object* v___x_1673_; size_t v___x_1674_; size_t v___x_1675_; lean_object* v___x_1676_; 
v___x_1671_ = lean_unsigned_to_nat(3u);
v_bs_x27_1672_ = lean_array_uset(v_bs_1660_, v_i_1659_, v___x_1667_);
v___x_1673_ = l_Lean_Syntax_getArg(v_v_1663_, v___x_1671_);
lean_dec(v_v_1663_);
v___x_1674_ = ((size_t)1ULL);
v___x_1675_ = lean_usize_add(v_i_1659_, v___x_1674_);
v___x_1676_ = lean_array_uset(v_bs_x27_1672_, v_i_1659_, v___x_1673_);
v_i_1659_ = v___x_1675_;
v_bs_1660_ = v___x_1676_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___boxed(lean_object* v_sz_1678_, lean_object* v_i_1679_, lean_object* v_bs_1680_){
_start:
{
size_t v_sz_boxed_1681_; size_t v_i_boxed_1682_; lean_object* v_res_1683_; 
v_sz_boxed_1681_ = lean_unbox_usize(v_sz_1678_);
lean_dec(v_sz_1678_);
v_i_boxed_1682_ = lean_unbox_usize(v_i_1679_);
lean_dec(v_i_1679_);
v_res_1683_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15(v_sz_boxed_1681_, v_i_boxed_1682_, v_bs_1680_);
return v_res_1683_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(lean_object* v_stx_1687_, lean_object* v_as_x27_1688_, lean_object* v_b_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
if (!lean_is_scalar(v_as_x27_1688_))
{
lean_object* v_head_1699_; lean_object* v_tail_1700_; lean_object* v_value_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
lean_dec_ref(v_b_1689_);
v_head_1699_ = lean_ctor_get(v_as_x27_1688_, 0);
v_tail_1700_ = lean_ctor_get(v_as_x27_1688_, 1);
v_value_1701_ = lean_ctor_get(v_head_1699_, 1);
v___x_1702_ = lean_box(0);
v___x_1703_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
v___x_1704_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_inc(v_value_1701_);
lean_inc(v___y_1696_);
lean_inc_ref(v___y_1695_);
lean_inc(v___y_1694_);
lean_inc_ref(v___y_1693_);
lean_inc(v___y_1692_);
lean_inc_ref(v___y_1691_);
lean_inc(v___y_1690_);
lean_inc(v_stx_1687_);
v___x_1705_ = lean_apply_9(v_value_1701_, v_stx_1687_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, lean_box(0));
if (lean_ptr_tag(v___x_1705_) == 0)
{
lean_object* v_a_1706_; lean_object* v___x_1708_; uint8_t v_isShared_1709_; uint8_t v_isSharedCheck_1715_; 
lean_dec(v_stx_1687_);
v_a_1706_ = lean_ctor_get(v___x_1705_, 0);
v_isSharedCheck_1715_ = !lean_is_exclusive(v___x_1705_);
if (v_isSharedCheck_1715_ == 0)
{
v___x_1708_ = v___x_1705_;
v_isShared_1709_ = v_isSharedCheck_1715_;
goto v_resetjp_1707_;
}
else
{
lean_inc(v_a_1706_);
lean_dec(v___x_1705_);
v___x_1708_ = lean_box(0);
v_isShared_1709_ = v_isSharedCheck_1715_;
goto v_resetjp_1707_;
}
v_resetjp_1707_:
{
lean_object* v___x_1711_; 
if (v_isShared_1709_ == 0)
{
lean_ctor_set_tag(v___x_1708_, 1);
v___x_1711_ = v___x_1708_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1714_; 
v_reuseFailAlloc_1714_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1714_, 0, v_a_1706_);
v___x_1711_ = v_reuseFailAlloc_1714_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
lean_object* v___x_1712_; uint8_t v_tag_1713_; 
v___x_1712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1712_, 0, v___x_1711_);
lean_ctor_set(v___x_1712_, 1, v___x_1702_);
v_tag_1713_ = 0;
struct lean_results_1 _res = {v___x_1712_, v_tag_1713_};
return _res;
}
}
}
else
{
lean_object* v_a_1716_; uint8_t v___x_1717_; 
v_a_1716_ = lean_ctor_get(v___x_1705_, 0);
lean_inc(v_a_1716_);
lean_dec_ref_known(v___x_1705_, 1);
v___x_1717_ = l_Lean_Exception_isInterrupt(v_a_1716_);
if (v___x_1717_ == 0)
{
uint8_t v___x_1718_; 
lean_inc(v_a_1716_);
v___x_1718_ = l_Lean_Exception_isRuntime(v_a_1716_);
if (v___x_1718_ == 0)
{
if (lean_obj_tag(v_a_1716_) == 0)
{
uint8_t v_tag_1719_; 
lean_dec(v_stx_1687_);
v_tag_1719_ = 1;
struct lean_results_1 _res = {v_a_1716_, v_tag_1719_};
return _res;
}
else
{
lean_object* v_id_1720_; uint8_t v___x_1721_; 
v_id_1720_ = lean_ctor_get(v_a_1716_, 0);
v___x_1721_ = l_Lean_instBEqInternalExceptionId_beq(v___x_1704_, v_id_1720_);
if (v___x_1721_ == 0)
{
uint8_t v_tag_1722_; 
lean_dec(v_stx_1687_);
v_tag_1722_ = 1;
struct lean_results_1 _res = {v_a_1716_, v_tag_1722_};
return _res;
}
else
{
lean_dec_ref_known(v_a_1716_, 2);
v_as_x27_1688_ = v_tail_1700_;
v_b_1689_ = v___x_1703_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1725_; 
lean_dec(v_stx_1687_);
v_tag_1725_ = 1;
struct lean_results_1 _res = {v_a_1716_, v_tag_1725_};
return _res;
}
}
else
{
uint8_t v_tag_1726_; 
lean_dec(v_stx_1687_);
v_tag_1726_ = 1;
struct lean_results_1 _res = {v_a_1716_, v_tag_1726_};
return _res;
}
}
}
else
{
uint8_t v_tag_1698_; 
lean_dec(v_stx_1687_);
v_tag_1698_ = 0;
struct lean_results_1 _res = {v_b_1689_, v_tag_1698_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___boxed(lean_object* v_stx_1727_, lean_object* v_as_x27_1728_, lean_object* v_b_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_){
_start:
{
lean_object* v_res_1738_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_1727_, v_as_x27_1728_, v_b_1729_, v___y_1730_, v___y_1731_, v___y_1732_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_);
v_res_1738_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1738_, 0, _res.v0);
}
lean_dec(v___y_1736_);
lean_dec_ref(v___y_1735_);
lean_dec(v___y_1734_);
lean_dec_ref(v___y_1733_);
lean_dec(v___y_1732_);
lean_dec_ref(v___y_1731_);
lean_dec(v___y_1730_);
lean_dec(v_as_x27_1728_);
return v_res_1738_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14___redArg(lean_object* v_ref_1739_){
_start:
{
lean_object* v___x_1741_; lean_object* v___x_1742_; uint8_t v_tag_1743_; 
v___x_1741_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg___closed__5);
v___x_1742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1742_, 0, v_ref_1739_);
lean_ctor_set(v___x_1742_, 1, v___x_1741_);
v_tag_1743_ = 1;
struct lean_results_1 _res = {v___x_1742_, v_tag_1743_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14___redArg___boxed(lean_object* v_ref_1744_, lean_object* v___y_1745_){
_start:
{
lean_object* v_res_1746_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14___redArg(v_ref_1744_);
v_res_1746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1746_, 0, _res.v0);
}
return v_res_1746_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15___redArg(){
_start:
{
lean_object* v___x_1748_; uint8_t v_tag_1749_; 
v___x_1748_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg___closed__0);
v_tag_1749_ = 1;
struct lean_results_1 _res = {v___x_1748_, v_tag_1749_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15___redArg___boxed(lean_object* v___y_1750_){
_start:
{
lean_object* v_res_1751_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15___redArg();
v_res_1751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1751_, 0, _res.v0);
}
return v_res_1751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9___redArg(lean_object* v_cls_1752_, lean_object* v_msg_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_){
_start:
{
lean_object* v_ref_1759_; lean_object* v___y_1760_; uint8_t v___y_1761_; lean_object* v___x_1762_; lean_object* v_traceState_1763_; lean_object* v_env_1764_; lean_object* v_nextMacroScope_1765_; lean_object* v_ngen_1766_; lean_object* v_auxDeclNGen_1767_; lean_object* v_cache_1768_; lean_object* v_recordedDeps_1769_; lean_object* v_messages_1770_; lean_object* v_infoState_1771_; lean_object* v_snapshotTasks_1772_; lean_object* v___x_1774_; uint8_t v_isShared_1775_; uint8_t v_isSharedCheck_1800_; 
v_ref_1759_ = lean_ctor_get(v___y_1756_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5_spec__19(v_msg_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
v___y_1760_ = _res.v0;
v___y_1761_ = _res.v1;
}
v___x_1762_ = lean_st_ref_take(v___y_1757_);
v_traceState_1763_ = lean_ctor_get(v___x_1762_, 4);
v_env_1764_ = lean_ctor_get(v___x_1762_, 0);
v_nextMacroScope_1765_ = lean_ctor_get(v___x_1762_, 1);
v_ngen_1766_ = lean_ctor_get(v___x_1762_, 2);
v_auxDeclNGen_1767_ = lean_ctor_get(v___x_1762_, 3);
v_cache_1768_ = lean_ctor_get(v___x_1762_, 5);
v_recordedDeps_1769_ = lean_ctor_get(v___x_1762_, 6);
v_messages_1770_ = lean_ctor_get(v___x_1762_, 7);
v_infoState_1771_ = lean_ctor_get(v___x_1762_, 8);
v_snapshotTasks_1772_ = lean_ctor_get(v___x_1762_, 9);
v_isSharedCheck_1800_ = !lean_is_exclusive(v___x_1762_);
if (v_isSharedCheck_1800_ == 0)
{
v___x_1774_ = v___x_1762_;
v_isShared_1775_ = v_isSharedCheck_1800_;
goto v_resetjp_1773_;
}
else
{
lean_inc(v_snapshotTasks_1772_);
lean_inc(v_infoState_1771_);
lean_inc(v_messages_1770_);
lean_inc(v_recordedDeps_1769_);
lean_inc(v_cache_1768_);
lean_inc(v_traceState_1763_);
lean_inc(v_auxDeclNGen_1767_);
lean_inc(v_ngen_1766_);
lean_inc(v_nextMacroScope_1765_);
lean_inc(v_env_1764_);
lean_dec(v___x_1762_);
v___x_1774_ = lean_box(0);
v_isShared_1775_ = v_isSharedCheck_1800_;
goto v_resetjp_1773_;
}
v_resetjp_1773_:
{
uint64_t v_tid_1776_; lean_object* v_traces_1777_; lean_object* v___x_1779_; uint8_t v_isShared_1780_; uint8_t v_isSharedCheck_1799_; 
v_tid_1776_ = lean_ctor_get_uint64(v_traceState_1763_, sizeof(void*)*1);
v_traces_1777_ = lean_ctor_get(v_traceState_1763_, 0);
v_isSharedCheck_1799_ = !lean_is_exclusive(v_traceState_1763_);
if (v_isSharedCheck_1799_ == 0)
{
v___x_1779_ = v_traceState_1763_;
v_isShared_1780_ = v_isSharedCheck_1799_;
goto v_resetjp_1778_;
}
else
{
lean_inc(v_traces_1777_);
lean_dec(v_traceState_1763_);
v___x_1779_ = lean_box(0);
v_isShared_1780_ = v_isSharedCheck_1799_;
goto v_resetjp_1778_;
}
v_resetjp_1778_:
{
lean_object* v___x_1781_; lean_object* v___x_1782_; double v___x_1783_; uint8_t v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1792_; 
v___x_1781_ = lean_box(0);
v___x_1782_ = lean_box(0);
v___x_1783_ = lean_float_of_bits(0ULL);
v___x_1784_ = 0;
v___x_1785_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__0));
v___x_1786_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1786_, 0, v_cls_1752_);
lean_ctor_set(v___x_1786_, 1, v___x_1782_);
lean_ctor_set(v___x_1786_, 2, v___x_1785_);
lean_ctor_set_float(v___x_1786_, sizeof(void*)*3, v___x_1783_);
lean_ctor_set_float(v___x_1786_, sizeof(void*)*3 + 8, v___x_1783_);
lean_ctor_set_uint8(v___x_1786_, sizeof(void*)*3 + 16, v___x_1784_);
v___x_1787_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg___closed__1));
v___x_1788_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1786_);
lean_ctor_set(v___x_1788_, 1, v___y_1760_);
lean_ctor_set(v___x_1788_, 2, v___x_1787_);
lean_inc(v_ref_1759_);
v___x_1789_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1789_, 0, v_ref_1759_);
lean_ctor_set(v___x_1789_, 1, v___x_1788_);
v___x_1790_ = l_Lean_PersistentArray_push___redArg(v_traces_1777_, v___x_1789_);
if (v_isShared_1780_ == 0)
{
lean_ctor_set(v___x_1779_, 0, v___x_1790_);
v___x_1792_ = v___x_1779_;
goto v_reusejp_1791_;
}
else
{
lean_object* v_reuseFailAlloc_1798_; 
v_reuseFailAlloc_1798_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1798_, 0, v___x_1790_);
lean_ctor_set_uint64(v_reuseFailAlloc_1798_, sizeof(void*)*1, v_tid_1776_);
v___x_1792_ = v_reuseFailAlloc_1798_;
goto v_reusejp_1791_;
}
v_reusejp_1791_:
{
lean_object* v___x_1794_; 
if (v_isShared_1775_ == 0)
{
lean_ctor_set(v___x_1774_, 4, v___x_1792_);
v___x_1794_ = v___x_1774_;
goto v_reusejp_1793_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v_env_1764_);
lean_ctor_set(v_reuseFailAlloc_1797_, 1, v_nextMacroScope_1765_);
lean_ctor_set(v_reuseFailAlloc_1797_, 2, v_ngen_1766_);
lean_ctor_set(v_reuseFailAlloc_1797_, 3, v_auxDeclNGen_1767_);
lean_ctor_set(v_reuseFailAlloc_1797_, 4, v___x_1792_);
lean_ctor_set(v_reuseFailAlloc_1797_, 5, v_cache_1768_);
lean_ctor_set(v_reuseFailAlloc_1797_, 6, v_recordedDeps_1769_);
lean_ctor_set(v_reuseFailAlloc_1797_, 7, v_messages_1770_);
lean_ctor_set(v_reuseFailAlloc_1797_, 8, v_infoState_1771_);
lean_ctor_set(v_reuseFailAlloc_1797_, 9, v_snapshotTasks_1772_);
v___x_1794_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1793_;
}
v_reusejp_1793_:
{
lean_object* v___x_1795_; uint8_t v_tag_1796_; 
v___x_1795_ = lean_st_ref_put(v___y_1757_, v___x_1794_);
v_tag_1796_ = 0;
struct lean_results_1 _res = {v___x_1781_, v_tag_1796_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9___redArg___boxed(lean_object* v_cls_1801_, lean_object* v_msg_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_, lean_object* v___y_1807_){
_start:
{
lean_object* v_res_1808_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9___redArg(v_cls_1801_, v_msg_1802_, v___y_1803_, v___y_1804_, v___y_1805_, v___y_1806_);
v_res_1808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1808_, 0, _res.v0);
}
lean_dec(v___y_1806_);
lean_dec_ref(v___y_1805_);
lean_dec(v___y_1804_);
lean_dec_ref(v___y_1803_);
return v_res_1808_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__12(lean_object* v_as_1809_, lean_object* v___y_1810_, lean_object* v___y_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_){
_start:
{
if (!lean_is_scalar(v_as_1809_))
{
lean_object* v_toCold_1819_; lean_object* v_options_1820_; uint8_t v_hasTrace_1821_; 
v_toCold_1819_ = lean_ctor_get(v___y_1814_, 0);
v_options_1820_ = lean_ctor_get(v_toCold_1819_, 2);
v_hasTrace_1821_ = lean_ctor_get_uint8(v_options_1820_, sizeof(void*)*1);
if (v_hasTrace_1821_ == 0)
{
lean_object* v_tail_1822_; 
v_tail_1822_ = lean_ctor_get(v_as_1809_, 1);
lean_inc(v_tail_1822_);
lean_dec_ref_known(v_as_1809_, 2);
v_as_1809_ = v_tail_1822_;
goto _start;
}
else
{
lean_object* v_head_1825_; lean_object* v_tail_1826_; lean_object* v_fst_1827_; lean_object* v_snd_1828_; lean_object* v_inheritedTraceOptions_1829_; lean_object* v___x_1830_; lean_object* v___x_1831_; uint8_t v___x_1832_; 
v_head_1825_ = lean_ctor_get(v_as_1809_, 0);
lean_inc(v_head_1825_);
v_tail_1826_ = lean_ctor_get(v_as_1809_, 1);
lean_inc(v_tail_1826_);
lean_dec_ref_known(v_as_1809_, 2);
v_fst_1827_ = lean_ctor_get(v_head_1825_, 0);
lean_inc_n(v_fst_1827_, 2);
v_snd_1828_ = lean_ctor_get(v_head_1825_, 1);
lean_inc(v_snd_1828_);
lean_dec(v_head_1825_);
v_inheritedTraceOptions_1829_ = lean_ctor_get(v_toCold_1819_, 11);
v___x_1830_ = ((lean_object*)(l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__4___closed__1));
v___x_1831_ = l_Lean_Name_append(v___x_1830_, v_fst_1827_);
v___x_1832_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1829_, v_options_1820_, v___x_1831_);
lean_dec(v___x_1831_);
if (v___x_1832_ == 0)
{
lean_dec(v_snd_1828_);
lean_dec(v_fst_1827_);
v_as_1809_ = v_tail_1826_;
goto _start;
}
else
{
lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___y_1837_; uint8_t v___y_1838_; 
v___x_1835_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1835_, 0, v_snd_1828_);
v___x_1836_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1836_, 0, v___x_1835_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9___redArg(v_fst_1827_, v___x_1836_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1837_ = _res.v0;
v___y_1838_ = _res.v1;
}
if (v___y_1838_ == 0)
{
lean_dec(v___y_1837_);
v_as_1809_ = v_tail_1826_;
goto _start;
}
else
{
lean_dec(v_tail_1826_);
struct lean_results_1 _res = {v___y_1837_, v___y_1838_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1817_; uint8_t v_tag_1818_; 
v___x_1817_ = lean_box(0);
v_tag_1818_ = 0;
struct lean_results_1 _res = {v___x_1817_, v_tag_1818_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__12___boxed(lean_object* v_as_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_){
_start:
{
lean_object* v_res_1849_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__12(v_as_1841_, v___y_1842_, v___y_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_);
v_res_1849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1849_, 0, _res.v0);
}
lean_dec(v___y_1847_);
lean_dec_ref(v___y_1846_);
lean_dec(v___y_1845_);
lean_dec_ref(v___y_1844_);
lean_dec(v___y_1843_);
lean_dec_ref(v___y_1842_);
return v_res_1849_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51(lean_object* v_x_1857_, lean_object* v_x_1858_){
_start:
{
if (!lean_is_scalar(v_x_1858_))
{
lean_object* v_head_1859_; lean_object* v_tail_1860_; lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1882_; 
v_head_1859_ = lean_ctor_get(v_x_1858_, 0);
v_tail_1860_ = lean_ctor_get(v_x_1858_, 1);
v_isSharedCheck_1882_ = !lean_is_exclusive(v_x_1858_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1862_ = v_x_1858_;
v_isShared_1863_ = v_isSharedCheck_1882_;
goto v_resetjp_1861_;
}
else
{
lean_inc(v_tail_1860_);
lean_inc(v_head_1859_);
lean_dec(v_x_1858_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1882_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
lean_object* v_before_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1880_; 
v_before_1864_ = lean_ctor_get(v_head_1859_, 0);
v_isSharedCheck_1880_ = !lean_is_exclusive(v_head_1859_);
if (v_isSharedCheck_1880_ == 0)
{
lean_object* v_unused_1881_; 
v_unused_1881_ = lean_ctor_get(v_head_1859_, 1);
lean_dec(v_unused_1881_);
v___x_1866_ = v_head_1859_;
v_isShared_1867_ = v_isSharedCheck_1880_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_before_1864_);
lean_dec(v_head_1859_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1880_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v___x_1868_; lean_object* v___x_1870_; 
v___x_1868_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__0));
if (v_isShared_1867_ == 0)
{
lean_ctor_set_tag(v___x_1866_, 8);
lean_ctor_set(v___x_1866_, 1, v___x_1868_);
lean_ctor_set(v___x_1866_, 0, v_x_1857_);
v___x_1870_ = v___x_1866_;
goto v_reusejp_1869_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v_x_1857_);
lean_ctor_set(v_reuseFailAlloc_1879_, 1, v___x_1868_);
v___x_1870_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1869_;
}
v_reusejp_1869_:
{
lean_object* v___x_1871_; lean_object* v___x_1873_; 
v___x_1871_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__3));
if (v_isShared_1863_ == 0)
{
lean_ctor_set_tag(v___x_1862_, 8);
lean_ctor_set(v___x_1862_, 1, v___x_1871_);
lean_ctor_set(v___x_1862_, 0, v___x_1870_);
v___x_1873_ = v___x_1862_;
goto v_reusejp_1872_;
}
else
{
lean_object* v_reuseFailAlloc_1878_; 
v_reuseFailAlloc_1878_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1878_, 0, v___x_1870_);
lean_ctor_set(v_reuseFailAlloc_1878_, 1, v___x_1871_);
v___x_1873_ = v_reuseFailAlloc_1878_;
goto v_reusejp_1872_;
}
v_reusejp_1872_:
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1874_ = l_Lean_MessageData_ofSyntax(v_before_1864_);
v___x_1875_ = l_Lean_indentD(v___x_1874_);
v___x_1876_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___x_1873_);
lean_ctor_set(v___x_1876_, 1, v___x_1875_);
v_x_1857_ = v___x_1876_;
v_x_1858_ = v_tail_1860_;
goto _start;
}
}
}
}
}
else
{
return v_x_1857_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__50(lean_object* v_opts_1883_, lean_object* v_opt_1884_){
_start:
{
lean_object* v_name_1885_; lean_object* v_defValue_1886_; lean_object* v_map_1887_; lean_object* v___x_1888_; 
v_name_1885_ = lean_ctor_get(v_opt_1884_, 0);
v_defValue_1886_ = lean_ctor_get(v_opt_1884_, 1);
v_map_1887_ = lean_ctor_get(v_opts_1883_, 0);
v___x_1888_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1887_, v_name_1885_);
if (!lean_is_scalar(v___x_1888_))
{
lean_object* v_val_1890_; 
v_val_1890_ = lean_ctor_get(v___x_1888_, 0);
lean_inc(v_val_1890_);
lean_dec_ref_known(v___x_1888_, 1);
if (lean_obj_tag(v_val_1890_) == 1)
{
uint8_t v_v_1891_; 
v_v_1891_ = lean_ctor_get_uint8(v_val_1890_, 0);
lean_dec_ref_known(v_val_1890_, 0);
return v_v_1891_;
}
else
{
uint8_t v___x_1892_; 
lean_dec(v_val_1890_);
v___x_1892_ = lean_unbox(v_defValue_1886_);
return v___x_1892_;
}
}
else
{
uint8_t v___x_1889_; 
v___x_1889_ = lean_unbox(v_defValue_1886_);
return v___x_1889_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__50___boxed(lean_object* v_opts_1893_, lean_object* v_opt_1894_){
_start:
{
uint8_t v_res_1895_; lean_object* v_r_1896_; 
v_res_1895_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__50(v_opts_1893_, v_opt_1894_);
lean_dec_ref(v_opt_1894_);
lean_dec_ref(v_opts_1893_);
v_r_1896_ = lean_box(v_res_1895_);
return v_r_1896_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg(lean_object* v_msgData_1902_, lean_object* v_macroStack_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; uint8_t v___x_1908_; 
v___x_1906_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1904_);
v___x_1907_ = l_Lean_Elab_pp_macroStack;
v___x_1908_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__50(v___x_1906_, v___x_1907_);
lean_dec_ref(v___x_1906_);
if (v___x_1908_ == 0)
{
uint8_t v_tag_1909_; 
lean_dec(v_macroStack_1903_);
v_tag_1909_ = 0;
struct lean_results_1 _res = {v_msgData_1902_, v_tag_1909_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_1903_))
{
lean_object* v_head_1911_; lean_object* v_after_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1927_; 
v_head_1911_ = lean_ctor_get(v_macroStack_1903_, 0);
lean_inc(v_head_1911_);
v_after_1912_ = lean_ctor_get(v_head_1911_, 1);
v_isSharedCheck_1927_ = !lean_is_exclusive(v_head_1911_);
if (v_isSharedCheck_1927_ == 0)
{
lean_object* v_unused_1928_; 
v_unused_1928_ = lean_ctor_get(v_head_1911_, 0);
lean_dec(v_unused_1928_);
v___x_1914_ = v_head_1911_;
v_isShared_1915_ = v_isSharedCheck_1927_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_after_1912_);
lean_dec(v_head_1911_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1927_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; lean_object* v___x_1918_; 
v___x_1916_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51___closed__0));
if (v_isShared_1915_ == 0)
{
lean_ctor_set_tag(v___x_1914_, 8);
lean_ctor_set(v___x_1914_, 1, v___x_1916_);
lean_ctor_set(v___x_1914_, 0, v_msgData_1902_);
v___x_1918_ = v___x_1914_;
goto v_reusejp_1917_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v_msgData_1902_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v___x_1916_);
v___x_1918_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1917_;
}
v_reusejp_1917_:
{
lean_object* v___x_1919_; lean_object* v___x_1920_; lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v_msgData_1923_; lean_object* v___x_1924_; uint8_t v_tag_1925_; 
v___x_1919_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___closed__2));
v___x_1920_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1918_);
lean_ctor_set(v___x_1920_, 1, v___x_1919_);
v___x_1921_ = l_Lean_MessageData_ofSyntax(v_after_1912_);
v___x_1922_ = l_Lean_indentD(v___x_1921_);
v_msgData_1923_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1923_, 0, v___x_1920_);
lean_ctor_set(v_msgData_1923_, 1, v___x_1922_);
v___x_1924_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47_spec__51(v_msgData_1923_, v_macroStack_1903_);
v_tag_1925_ = 0;
struct lean_results_1 _res = {v___x_1924_, v_tag_1925_};
return _res;
}
}
}
else
{
uint8_t v_tag_1910_; 
v_tag_1910_ = 0;
struct lean_results_1 _res = {v_msgData_1902_, v_tag_1910_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg___boxed(lean_object* v_msgData_1929_, lean_object* v_macroStack_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_){
_start:
{
lean_object* v_res_1933_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg(v_msgData_1929_, v_macroStack_1930_, v___y_1931_);
v_res_1933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1933_, 0, _res.v0);
}
lean_dec_ref(v___y_1931_);
return v_res_1933_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23___redArg(lean_object* v_msg_1934_, lean_object* v___y_1935_, lean_object* v___y_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_){
_start:
{
lean_object* v_ref_1942_; lean_object* v_macroStack_1943_; lean_object* v___x_1944_; lean_object* v___y_1945_; uint8_t v___y_1946_; lean_object* v___y_1947_; uint8_t v___y_1948_; lean_object* v___x_1949_; uint8_t v_tag_1950_; 
v_ref_1942_ = lean_ctor_get(v___y_1939_, 2);
v_macroStack_1943_ = lean_ctor_get(v___y_1935_, 1);
v___x_1944_ = l_Lean_Elab_getBetterRef(v_ref_1942_, v_macroStack_1943_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5_spec__19(v_msg_1934_, v___y_1937_, v___y_1938_, v___y_1939_, v___y_1940_);
v___y_1945_ = _res.v0;
v___y_1946_ = _res.v1;
}
lean_inc(v_macroStack_1943_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg(v___y_1945_, v_macroStack_1943_, v___y_1939_);
v___y_1947_ = _res.v0;
v___y_1948_ = _res.v1;
}
v___x_1949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1949_, 0, v___x_1944_);
lean_ctor_set(v___x_1949_, 1, v___y_1947_);
v_tag_1950_ = 1;
struct lean_results_1 _res = {v___x_1949_, v_tag_1950_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23___redArg___boxed(lean_object* v_msg_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_){
_start:
{
lean_object* v_res_1959_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23___redArg(v_msg_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_);
v_res_1959_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1959_, 0, _res.v0);
}
lean_dec(v___y_1957_);
lean_dec_ref(v___y_1956_);
lean_dec(v___y_1955_);
lean_dec_ref(v___y_1954_);
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
return v_res_1959_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13___redArg(lean_object* v_ref_1960_, lean_object* v_msg_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_, lean_object* v___y_1965_, lean_object* v___y_1966_, lean_object* v___y_1967_){
_start:
{
lean_object* v_toCold_1969_; lean_object* v_currRecDepth_1970_; lean_object* v_ref_1971_; uint16_t v_optionFlags_1972_; uint8_t v_suppressElabErrors_1973_; uint8_t v_checkDeprecated_1974_; uint8_t v_isRecordingDeps_1975_; lean_object* v_ref_1976_; lean_object* v___x_1977_; lean_object* v___y_1978_; uint8_t v___y_1979_; 
v_toCold_1969_ = lean_ctor_get(v___y_1966_, 0);
v_currRecDepth_1970_ = lean_ctor_get(v___y_1966_, 1);
v_ref_1971_ = lean_ctor_get(v___y_1966_, 2);
v_optionFlags_1972_ = lean_ctor_get_uint16(v___y_1966_, sizeof(void*)*3);
v_suppressElabErrors_1973_ = lean_ctor_get_uint8(v___y_1966_, sizeof(void*)*3 + 2);
v_checkDeprecated_1974_ = lean_ctor_get_uint8(v___y_1966_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1975_ = lean_ctor_get_uint8(v___y_1966_, sizeof(void*)*3 + 4);
v_ref_1976_ = l_Lean_replaceRef(v_ref_1960_, v_ref_1971_);
lean_inc(v_currRecDepth_1970_);
lean_inc_ref(v_toCold_1969_);
v___x_1977_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1977_, 0, v_toCold_1969_);
lean_ctor_set(v___x_1977_, 1, v_currRecDepth_1970_);
lean_ctor_set(v___x_1977_, 2, v_ref_1976_);
lean_ctor_set_uint16(v___x_1977_, sizeof(void*)*3, v_optionFlags_1972_);
lean_ctor_set_uint8(v___x_1977_, sizeof(void*)*3 + 2, v_suppressElabErrors_1973_);
lean_ctor_set_uint8(v___x_1977_, sizeof(void*)*3 + 3, v_checkDeprecated_1974_);
lean_ctor_set_uint8(v___x_1977_, sizeof(void*)*3 + 4, v_isRecordingDeps_1975_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23___redArg(v_msg_1961_, v___y_1962_, v___y_1963_, v___y_1964_, v___y_1965_, v___x_1977_, v___y_1967_);
v___y_1978_ = _res.v0;
v___y_1979_ = _res.v1;
}
lean_dec_ref_known(v___x_1977_, 3);
struct lean_results_1 _res = {v___y_1978_, v___y_1979_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13___redArg___boxed(lean_object* v_ref_1980_, lean_object* v_msg_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_){
_start:
{
lean_object* v_res_1989_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13___redArg(v_ref_1980_, v_msg_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_);
v_res_1989_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1989_, 0, _res.v0);
}
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec(v___y_1983_);
lean_dec_ref(v___y_1982_);
lean_dec(v_ref_1980_);
return v_res_1989_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__18(lean_object* v_mod_1990_, uint8_t v_isMeta_1991_, lean_object* v_hint_1992_, lean_object* v___y_1993_, lean_object* v___y_1994_, lean_object* v___y_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_){
_start:
{
lean_object* v___y_2001_; lean_object* v___y_2002_; lean_object* v___y_2003_; lean_object* v___y_2004_; lean_object* v___y_2005_; lean_object* v___y_2006_; lean_object* v___y_2007_; lean_object* v___y_2008_; lean_object* v___y_2009_; lean_object* v___y_2010_; lean_object* v___y_2011_; lean_object* v___x_2032_; lean_object* v_env_2033_; uint8_t v_isExporting_2034_; lean_object* v_entry_2035_; lean_object* v___x_2036_; lean_object* v_env_2037_; lean_object* v___x_2038_; lean_object* v_toEnvExtension_2039_; lean_object* v_addEntryFn_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; uint8_t v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v_state_2046_; lean_object* v___x_2048_; uint8_t v_isShared_2049_; uint8_t v_isSharedCheck_2132_; 
v___x_2032_ = lean_st_ref_get(v___y_1998_);
v_env_2033_ = lean_ctor_get(v___x_2032_, 0);
lean_inc_ref(v_env_2033_);
lean_dec(v___x_2032_);
v_isExporting_2034_ = lean_ctor_get_uint8(v_env_2033_, sizeof(void*)*13);
lean_dec_ref(v_env_2033_);
lean_inc(v_mod_1990_);
v_entry_2035_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_2035_, 0, v_mod_1990_);
lean_ctor_set_uint8(v_entry_2035_, sizeof(void*)*1, v_isExporting_2034_);
lean_ctor_set_uint8(v_entry_2035_, sizeof(void*)*1 + 1, v_isMeta_1991_);
v___x_2036_ = lean_st_ref_get(v___y_1998_);
v_env_2037_ = lean_ctor_get(v___x_2036_, 0);
lean_inc_ref(v_env_2037_);
lean_dec(v___x_2036_);
v___x_2038_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_2039_ = lean_ctor_get(v___x_2038_, 0);
v_addEntryFn_2040_ = lean_ctor_get(v___x_2038_, 3);
v___x_2041_ = lean_box(1);
v___x_2042_ = lean_box(0);
v___x_2043_ = 0;
v___x_2044_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__11);
v___x_2045_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2044_, v_toEnvExtension_2039_, v_env_2037_, v___x_2041_, v___x_2042_, v___x_2043_);
lean_dec_ref(v_env_2037_);
v_state_2046_ = lean_ctor_get(v___x_2045_, 1);
v_isSharedCheck_2132_ = !lean_is_exclusive(v___x_2045_);
if (v_isSharedCheck_2132_ == 0)
{
lean_object* v_unused_2133_; 
v_unused_2133_ = lean_ctor_get(v___x_2045_, 0);
lean_dec(v_unused_2133_);
v___x_2048_ = v___x_2045_;
v_isShared_2049_ = v_isSharedCheck_2132_;
goto v_resetjp_2047_;
}
else
{
lean_inc(v_state_2046_);
lean_dec(v___x_2045_);
v___x_2048_ = lean_box(0);
v_isShared_2049_ = v_isSharedCheck_2132_;
goto v_resetjp_2047_;
}
v___jp_2000_:
{
lean_object* v___x_2012_; lean_object* v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v_mctx_2016_; lean_object* v_zetaDeltaFVarIds_2017_; lean_object* v_postponed_2018_; lean_object* v_diag_2019_; lean_object* v___x_2021_; uint8_t v_isShared_2022_; uint8_t v_isSharedCheck_2030_; 
v___x_2012_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__1);
v___x_2013_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_2013_, 0, v___y_2011_);
lean_ctor_set(v___x_2013_, 1, v___y_2009_);
lean_ctor_set(v___x_2013_, 2, v___y_2007_);
lean_ctor_set(v___x_2013_, 3, v___y_2004_);
lean_ctor_set(v___x_2013_, 4, v___y_2003_);
lean_ctor_set(v___x_2013_, 5, v___x_2012_);
lean_ctor_set(v___x_2013_, 6, v___y_2006_);
lean_ctor_set(v___x_2013_, 7, v___y_2001_);
lean_ctor_set(v___x_2013_, 8, v___y_2010_);
lean_ctor_set(v___x_2013_, 9, v___y_2002_);
v___x_2014_ = lean_st_ref_put(v___y_2008_, v___x_2013_);
v___x_2015_ = lean_st_ref_take(v___y_2005_);
v_mctx_2016_ = lean_ctor_get(v___x_2015_, 0);
v_zetaDeltaFVarIds_2017_ = lean_ctor_get(v___x_2015_, 2);
v_postponed_2018_ = lean_ctor_get(v___x_2015_, 3);
v_diag_2019_ = lean_ctor_get(v___x_2015_, 4);
v_isSharedCheck_2030_ = !lean_is_exclusive(v___x_2015_);
if (v_isSharedCheck_2030_ == 0)
{
lean_object* v_unused_2031_; 
v_unused_2031_ = lean_ctor_get(v___x_2015_, 1);
lean_dec(v_unused_2031_);
v___x_2021_ = v___x_2015_;
v_isShared_2022_ = v_isSharedCheck_2030_;
goto v_resetjp_2020_;
}
else
{
lean_inc(v_diag_2019_);
lean_inc(v_postponed_2018_);
lean_inc(v_zetaDeltaFVarIds_2017_);
lean_inc(v_mctx_2016_);
lean_dec(v___x_2015_);
v___x_2021_ = lean_box(0);
v_isShared_2022_ = v_isSharedCheck_2030_;
goto v_resetjp_2020_;
}
v_resetjp_2020_:
{
lean_object* v___x_2023_; lean_object* v___x_2024_; lean_object* v___x_2026_; 
v___x_2023_ = lean_box(0);
v___x_2024_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__7);
if (v_isShared_2022_ == 0)
{
lean_ctor_set(v___x_2021_, 1, v___x_2024_);
v___x_2026_ = v___x_2021_;
goto v_reusejp_2025_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v_mctx_2016_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v___x_2024_);
lean_ctor_set(v_reuseFailAlloc_2029_, 2, v_zetaDeltaFVarIds_2017_);
lean_ctor_set(v_reuseFailAlloc_2029_, 3, v_postponed_2018_);
lean_ctor_set(v_reuseFailAlloc_2029_, 4, v_diag_2019_);
v___x_2026_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2025_;
}
v_reusejp_2025_:
{
lean_object* v___x_2027_; uint8_t v_tag_2028_; 
v___x_2027_ = lean_st_ref_put(v___y_2005_, v___x_2026_);
v_tag_2028_ = 0;
struct lean_results_1 _res = {v___x_2023_, v_tag_2028_};
return _res;
}
}
}
v_resetjp_2047_:
{
lean_object* v_snd_2050_; lean_object* v___x_2052_; uint8_t v_isShared_2053_; uint8_t v_isSharedCheck_2130_; 
v_snd_2050_ = lean_ctor_get(v_state_2046_, 1);
v_isSharedCheck_2130_ = !lean_is_exclusive(v_state_2046_);
if (v_isSharedCheck_2130_ == 0)
{
lean_object* v_unused_2131_; 
v_unused_2131_ = lean_ctor_get(v_state_2046_, 0);
lean_dec(v_unused_2131_);
v___x_2052_ = v_state_2046_;
v_isShared_2053_ = v_isSharedCheck_2130_;
goto v_resetjp_2051_;
}
else
{
lean_inc(v_snd_2050_);
lean_dec(v_state_2046_);
v___x_2052_ = lean_box(0);
v_isShared_2053_ = v_isSharedCheck_2130_;
goto v_resetjp_2051_;
}
v_resetjp_2051_:
{
lean_object* v___x_2054_; uint8_t v___x_2055_; 
v___x_2054_ = lean_thunk_get_own(v_snd_2050_);
lean_dec(v_snd_2050_);
v___x_2055_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30___redArg(v___x_2054_, v_entry_2035_);
lean_dec(v___x_2054_);
if (v___x_2055_ == 0)
{
lean_object* v_toCold_2056_; lean_object* v_options_2057_; lean_object* v_inheritedTraceOptions_2058_; uint8_t v_hasTrace_2059_; lean_object* v___f_2060_; uint8_t v___x_2061_; lean_object* v___y_2063_; lean_object* v___y_2064_; 
v_toCold_2056_ = lean_ctor_get(v___y_1997_, 0);
v_options_2057_ = lean_ctor_get(v_toCold_2056_, 2);
v_inheritedTraceOptions_2058_ = lean_ctor_get(v_toCold_2056_, 11);
v_hasTrace_2059_ = lean_ctor_get_uint8(v_options_2057_, sizeof(void*)*1);
lean_inc(v_addEntryFn_2040_);
v___f_2060_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___lam__0), 3, 2);
lean_closure_set(v___f_2060_, 0, v_addEntryFn_2040_);
lean_closure_set(v___f_2060_, 1, v_entry_2035_);
v___x_2061_ = 1;
if (v_hasTrace_2059_ == 0)
{
lean_del_object(v___x_2052_);
lean_del_object(v___x_2048_);
lean_dec(v_hint_1992_);
lean_dec(v_mod_1990_);
v___y_2063_ = v___y_1996_;
v___y_2064_ = v___y_1998_;
goto v___jp_2062_;
}
else
{
lean_object* v_cls_2090_; lean_object* v___y_2092_; lean_object* v___y_2093_; lean_object* v___y_2100_; lean_object* v___y_2101_; lean_object* v___x_2115_; uint8_t v___x_2116_; 
v_cls_2090_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__13));
v___x_2115_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__19, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__19_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__19);
v___x_2116_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2058_, v_options_2057_, v___x_2115_);
if (v___x_2116_ == 0)
{
lean_del_object(v___x_2052_);
lean_del_object(v___x_2048_);
lean_dec(v_hint_1992_);
lean_dec(v_mod_1990_);
v___y_2063_ = v___y_1996_;
v___y_2064_ = v___y_1998_;
goto v___jp_2062_;
}
else
{
lean_object* v___x_2117_; lean_object* v___y_2119_; 
v___x_2117_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__21, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__21_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__21);
if (v_isExporting_2034_ == 0)
{
lean_object* v___x_2126_; 
v___x_2126_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__26));
v___y_2119_ = v___x_2126_;
goto v___jp_2118_;
}
else
{
lean_object* v___x_2127_; 
v___x_2127_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__27));
v___y_2119_ = v___x_2127_;
goto v___jp_2118_;
}
v___jp_2118_:
{
lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; 
lean_inc_ref(v___y_2119_);
v___x_2120_ = l_Lean_stringToMessageData(v___y_2119_);
v___x_2121_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2117_);
lean_ctor_set(v___x_2121_, 1, v___x_2120_);
v___x_2122_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__23, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__23_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__23);
v___x_2123_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2121_);
lean_ctor_set(v___x_2123_, 1, v___x_2122_);
if (v_isMeta_1991_ == 0)
{
lean_object* v___x_2124_; 
v___x_2124_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__24));
v___y_2100_ = v___x_2123_;
v___y_2101_ = v___x_2124_;
goto v___jp_2099_;
}
else
{
lean_object* v___x_2125_; 
v___x_2125_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__25));
v___y_2100_ = v___x_2123_;
v___y_2101_ = v___x_2125_;
goto v___jp_2099_;
}
}
}
v___jp_2091_:
{
lean_object* v___x_2095_; 
if (v_isShared_2053_ == 0)
{
lean_ctor_set_tag(v___x_2052_, 8);
lean_ctor_set(v___x_2052_, 1, v___y_2093_);
lean_ctor_set(v___x_2052_, 0, v___y_2092_);
v___x_2095_ = v___x_2052_;
goto v_reusejp_2094_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v___y_2092_);
lean_ctor_set(v_reuseFailAlloc_2098_, 1, v___y_2093_);
v___x_2095_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2094_;
}
v_reusejp_2094_:
{
lean_object* v___y_2096_; uint8_t v___y_2097_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9___redArg(v_cls_2090_, v___x_2095_, v___y_1995_, v___y_1996_, v___y_1997_, v___y_1998_);
v___y_2096_ = _res.v0;
v___y_2097_ = _res.v1;
}
if (v___y_2097_ == 0)
{
lean_dec(v___y_2096_);
v___y_2063_ = v___y_1996_;
v___y_2064_ = v___y_1998_;
goto v___jp_2062_;
}
else
{
lean_dec_ref(v___f_2060_);
struct lean_results_1 _res = {v___y_2096_, v___y_2097_};
return _res;
}
}
}
v___jp_2099_:
{
lean_object* v___x_2102_; lean_object* v___x_2104_; 
lean_inc_ref(v___y_2101_);
v___x_2102_ = l_Lean_stringToMessageData(v___y_2101_);
if (v_isShared_2049_ == 0)
{
lean_ctor_set_tag(v___x_2048_, 8);
lean_ctor_set(v___x_2048_, 1, v___x_2102_);
lean_ctor_set(v___x_2048_, 0, v___y_2100_);
v___x_2104_ = v___x_2048_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v___y_2100_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v___x_2102_);
v___x_2104_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; uint8_t v___x_2109_; 
v___x_2105_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__15);
v___x_2106_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2104_);
lean_ctor_set(v___x_2106_, 1, v___x_2105_);
v___x_2107_ = l_Lean_MessageData_ofName(v_mod_1990_);
v___x_2108_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2106_);
lean_ctor_set(v___x_2108_, 1, v___x_2107_);
v___x_2109_ = l_Lean_Name_isAnonymous(v_hint_1992_);
if (v___x_2109_ == 0)
{
lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2112_; 
v___x_2110_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__17, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__17_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__17);
v___x_2111_ = l_Lean_MessageData_ofName(v_hint_1992_);
v___x_2112_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2112_, 0, v___x_2110_);
lean_ctor_set(v___x_2112_, 1, v___x_2111_);
v___y_2092_ = v___x_2108_;
v___y_2093_ = v___x_2112_;
goto v___jp_2091_;
}
else
{
lean_object* v___x_2113_; 
lean_dec(v_hint_1992_);
v___x_2113_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__18, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__18_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__18);
v___y_2092_ = v___x_2108_;
v___y_2093_ = v___x_2113_;
goto v___jp_2091_;
}
}
}
}
v___jp_2062_:
{
lean_object* v___x_2065_; uint8_t v_logWrites_2066_; 
v___x_2065_ = lean_st_ref_take(v___y_2064_);
v_logWrites_2066_ = lean_ctor_get_uint8(v_toEnvExtension_2039_, sizeof(void*)*6);
if (v_logWrites_2066_ == 0)
{
lean_object* v_env_2067_; lean_object* v_nextMacroScope_2068_; lean_object* v_ngen_2069_; lean_object* v_auxDeclNGen_2070_; lean_object* v_traceState_2071_; lean_object* v_recordedDeps_2072_; lean_object* v_messages_2073_; lean_object* v_infoState_2074_; lean_object* v_snapshotTasks_2075_; lean_object* v_asyncMode_2076_; lean_object* v___x_2077_; 
v_env_2067_ = lean_ctor_get(v___x_2065_, 0);
lean_inc_ref(v_env_2067_);
v_nextMacroScope_2068_ = lean_ctor_get(v___x_2065_, 1);
lean_inc(v_nextMacroScope_2068_);
v_ngen_2069_ = lean_ctor_get(v___x_2065_, 2);
lean_inc_ref(v_ngen_2069_);
v_auxDeclNGen_2070_ = lean_ctor_get(v___x_2065_, 3);
lean_inc_ref(v_auxDeclNGen_2070_);
v_traceState_2071_ = lean_ctor_get(v___x_2065_, 4);
lean_inc_ref(v_traceState_2071_);
v_recordedDeps_2072_ = lean_ctor_get(v___x_2065_, 6);
lean_inc_ref(v_recordedDeps_2072_);
v_messages_2073_ = lean_ctor_get(v___x_2065_, 7);
lean_inc_ref(v_messages_2073_);
v_infoState_2074_ = lean_ctor_get(v___x_2065_, 8);
lean_inc_ref(v_infoState_2074_);
v_snapshotTasks_2075_ = lean_ctor_get(v___x_2065_, 9);
lean_inc_ref(v_snapshotTasks_2075_);
lean_dec(v___x_2065_);
v_asyncMode_2076_ = lean_ctor_get(v_toEnvExtension_2039_, 2);
lean_inc_ref(v_toEnvExtension_2039_);
v___x_2077_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2039_, v_env_2067_, v___f_2060_, v_asyncMode_2076_, v___x_2042_, v___x_2061_);
v___y_2001_ = v_messages_2073_;
v___y_2002_ = v_snapshotTasks_2075_;
v___y_2003_ = v_traceState_2071_;
v___y_2004_ = v_auxDeclNGen_2070_;
v___y_2005_ = v___y_2063_;
v___y_2006_ = v_recordedDeps_2072_;
v___y_2007_ = v_ngen_2069_;
v___y_2008_ = v___y_2064_;
v___y_2009_ = v_nextMacroScope_2068_;
v___y_2010_ = v_infoState_2074_;
v___y_2011_ = v___x_2077_;
goto v___jp_2000_;
}
else
{
lean_object* v_env_2078_; lean_object* v_nextMacroScope_2079_; lean_object* v_ngen_2080_; lean_object* v_auxDeclNGen_2081_; lean_object* v_traceState_2082_; lean_object* v_recordedDeps_2083_; lean_object* v_messages_2084_; lean_object* v_infoState_2085_; lean_object* v_snapshotTasks_2086_; lean_object* v_asyncMode_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; 
v_env_2078_ = lean_ctor_get(v___x_2065_, 0);
lean_inc_ref(v_env_2078_);
v_nextMacroScope_2079_ = lean_ctor_get(v___x_2065_, 1);
lean_inc(v_nextMacroScope_2079_);
v_ngen_2080_ = lean_ctor_get(v___x_2065_, 2);
lean_inc_ref(v_ngen_2080_);
v_auxDeclNGen_2081_ = lean_ctor_get(v___x_2065_, 3);
lean_inc_ref(v_auxDeclNGen_2081_);
v_traceState_2082_ = lean_ctor_get(v___x_2065_, 4);
lean_inc_ref(v_traceState_2082_);
v_recordedDeps_2083_ = lean_ctor_get(v___x_2065_, 6);
lean_inc_ref(v_recordedDeps_2083_);
v_messages_2084_ = lean_ctor_get(v___x_2065_, 7);
lean_inc_ref(v_messages_2084_);
v_infoState_2085_ = lean_ctor_get(v___x_2065_, 8);
lean_inc_ref(v_infoState_2085_);
v_snapshotTasks_2086_ = lean_ctor_get(v___x_2065_, 9);
lean_inc_ref(v_snapshotTasks_2086_);
lean_dec(v___x_2065_);
v_asyncMode_2087_ = lean_ctor_get(v_toEnvExtension_2039_, 2);
lean_inc_ref_n(v_toEnvExtension_2039_, 2);
v___x_2088_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_2039_, v_env_2078_);
lean_dec_ref(v_env_2078_);
v___x_2089_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_2039_, v___x_2088_, v___f_2060_, v_asyncMode_2087_, v___x_2042_, v___x_2061_);
v___y_2001_ = v_messages_2084_;
v___y_2002_ = v_snapshotTasks_2086_;
v___y_2003_ = v_traceState_2082_;
v___y_2004_ = v_auxDeclNGen_2081_;
v___y_2005_ = v___y_2063_;
v___y_2006_ = v_recordedDeps_2083_;
v___y_2007_ = v_ngen_2080_;
v___y_2008_ = v___y_2064_;
v___y_2009_ = v_nextMacroScope_2079_;
v___y_2010_ = v_infoState_2085_;
v___y_2011_ = v___x_2089_;
goto v___jp_2000_;
}
}
}
else
{
lean_object* v___x_2128_; uint8_t v_tag_2129_; 
lean_del_object(v___x_2052_);
lean_del_object(v___x_2048_);
lean_dec_ref_known(v_entry_2035_, 1);
lean_dec(v_hint_1992_);
lean_dec(v_mod_1990_);
v___x_2128_ = lean_box(0);
v_tag_2129_ = 0;
struct lean_results_1 _res = {v___x_2128_, v_tag_2129_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__18___boxed(lean_object* v_mod_2134_, lean_object* v_isMeta_2135_, lean_object* v_hint_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_){
_start:
{
uint8_t v_isMeta_boxed_2144_; lean_object* v_res_2145_; 
v_isMeta_boxed_2144_ = lean_unbox(v_isMeta_2135_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__18(v_mod_2134_, v_isMeta_boxed_2144_, v_hint_2136_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_, v___y_2141_, v___y_2142_);
v_res_2145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2145_, 0, _res.v0);
}
lean_dec(v___y_2142_);
lean_dec_ref(v___y_2141_);
lean_dec(v___y_2140_);
lean_dec_ref(v___y_2139_);
lean_dec(v___y_2138_);
lean_dec_ref(v___y_2137_);
return v_res_2145_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__19(lean_object* v___x_2146_, lean_object* v_declName_2147_, lean_object* v_as_2148_, size_t v_sz_2149_, size_t v_i_2150_, lean_object* v_b_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
uint8_t v___x_2159_; 
v___x_2159_ = lean_usize_dec_lt(v_i_2150_, v_sz_2149_);
if (v___x_2159_ == 0)
{
uint8_t v_tag_2160_; 
lean_dec(v_declName_2147_);
v_tag_2160_ = 0;
struct lean_results_1 _res = {v_b_2151_, v_tag_2160_};
return _res;
}
else
{
lean_object* v___x_2161_; lean_object* v_modules_2162_; lean_object* v___x_2163_; lean_object* v_a_2164_; lean_object* v___x_2165_; lean_object* v_toImport_2166_; lean_object* v_module_2167_; lean_object* v___x_2168_; uint8_t v___x_2169_; lean_object* v___y_2170_; uint8_t v___y_2171_; 
v___x_2161_ = l_Lean_Environment_header(v___x_2146_);
v_modules_2162_ = lean_ctor_get(v___x_2161_, 3);
lean_inc_ref(v_modules_2162_);
lean_dec_ref(v___x_2161_);
v___x_2163_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_2164_ = lean_array_uget_borrowed(v_as_2148_, v_i_2150_);
v___x_2165_ = lean_array_get(v___x_2163_, v_modules_2162_, v_a_2164_);
lean_dec_ref(v_modules_2162_);
v_toImport_2166_ = lean_ctor_get(v___x_2165_, 0);
lean_inc_ref(v_toImport_2166_);
lean_dec(v___x_2165_);
v_module_2167_ = lean_ctor_get(v_toImport_2166_, 0);
lean_inc(v_module_2167_);
lean_dec_ref(v_toImport_2166_);
v___x_2168_ = lean_box(0);
v___x_2169_ = 0;
lean_inc(v_declName_2147_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__18(v_module_2167_, v___x_2169_, v_declName_2147_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_);
v___y_2170_ = _res.v0;
v___y_2171_ = _res.v1;
}
if (v___y_2171_ == 0)
{
size_t v___x_2172_; size_t v___x_2173_; 
lean_dec(v___y_2170_);
v___x_2172_ = ((size_t)1ULL);
v___x_2173_ = lean_usize_add(v_i_2150_, v___x_2172_);
v_i_2150_ = v___x_2173_;
v_b_2151_ = v___x_2168_;
goto _start;
}
else
{
lean_dec(v_declName_2147_);
struct lean_results_1 _res = {v___y_2170_, v___y_2171_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__19___boxed(lean_object* v___x_2176_, lean_object* v_declName_2177_, lean_object* v_as_2178_, lean_object* v_sz_2179_, lean_object* v_i_2180_, lean_object* v_b_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_){
_start:
{
size_t v_sz_boxed_2189_; size_t v_i_boxed_2190_; lean_object* v_res_2191_; 
v_sz_boxed_2189_ = lean_unbox_usize(v_sz_2179_);
lean_dec(v_sz_2179_);
v_i_boxed_2190_ = lean_unbox_usize(v_i_2180_);
lean_dec(v_i_2180_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__19(v___x_2176_, v_declName_2177_, v_as_2178_, v_sz_boxed_2189_, v_i_boxed_2190_, v_b_2181_, v___y_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_);
v_res_2191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2191_, 0, _res.v0);
}
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec(v___y_2185_);
lean_dec_ref(v___y_2184_);
lean_dec(v___y_2183_);
lean_dec_ref(v___y_2182_);
lean_dec_ref(v_as_2178_);
lean_dec_ref(v___x_2176_);
return v_res_2191_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10(lean_object* v_declName_2192_, uint8_t v_isMeta_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_){
_start:
{
lean_object* v___x_2201_; lean_object* v_env_2205_; lean_object* v___y_2207_; lean_object* v___x_2214_; 
v___x_2201_ = lean_st_ref_get(v___y_2199_);
v_env_2205_ = lean_ctor_get(v___x_2201_, 0);
lean_inc_ref(v_env_2205_);
lean_dec(v___x_2201_);
v___x_2214_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2205_, v_declName_2192_);
if (!lean_is_scalar(v___x_2214_))
{
lean_object* v_val_2215_; lean_object* v___x_2216_; lean_object* v_modules_2217_; lean_object* v___x_2218_; uint8_t v___x_2219_; 
v_val_2215_ = lean_ctor_get(v___x_2214_, 0);
lean_inc(v_val_2215_);
lean_dec_ref_known(v___x_2214_, 1);
v___x_2216_ = l_Lean_Environment_header(v_env_2205_);
v_modules_2217_ = lean_ctor_get(v___x_2216_, 3);
lean_inc_ref(v_modules_2217_);
lean_dec_ref(v___x_2216_);
v___x_2218_ = lean_array_get_size(v_modules_2217_);
v___x_2219_ = lean_nat_dec_lt(v_val_2215_, v___x_2218_);
if (v___x_2219_ == 0)
{
lean_dec_ref(v_modules_2217_);
lean_dec(v_val_2215_);
lean_dec_ref(v_env_2205_);
lean_dec(v_declName_2192_);
goto v___jp_2202_;
}
else
{
lean_object* v___x_2220_; lean_object* v___x_2221_; uint8_t v___y_2223_; 
v___x_2220_ = lean_array_fget(v_modules_2217_, v_val_2215_);
lean_dec(v_val_2215_);
lean_dec_ref(v_modules_2217_);
v___x_2221_ = lean_st_ref_get(v___y_2199_);
if (v_isMeta_2193_ == 0)
{
lean_dec(v___x_2221_);
v___y_2223_ = v_isMeta_2193_;
goto v___jp_2222_;
}
else
{
lean_object* v_env_2241_; lean_object* v___x_2242_; uint8_t v___x_2243_; 
v_env_2241_ = lean_ctor_get(v___x_2221_, 0);
lean_inc_ref(v_env_2241_);
lean_dec(v___x_2221_);
v___x_2242_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_2241_, v_declName_2192_);
lean_inc(v_declName_2192_);
v___x_2243_ = l_Lean_isMarkedMeta(v_env_2241_, v_declName_2192_, v___x_2242_);
lean_dec(v___x_2242_);
lean_dec_ref(v_env_2241_);
if (v___x_2243_ == 0)
{
v___y_2223_ = v_isMeta_2193_;
goto v___jp_2222_;
}
else
{
uint8_t v___x_2244_; 
v___x_2244_ = 0;
v___y_2223_ = v___x_2244_;
goto v___jp_2222_;
}
}
v___jp_2222_:
{
lean_object* v_toImport_2224_; lean_object* v_module_2225_; lean_object* v___y_2226_; uint8_t v___y_2227_; 
v_toImport_2224_ = lean_ctor_get(v___x_2220_, 0);
lean_inc_ref(v_toImport_2224_);
lean_dec(v___x_2220_);
v_module_2225_ = lean_ctor_get(v_toImport_2224_, 0);
lean_inc(v_module_2225_);
lean_dec_ref(v_toImport_2224_);
lean_inc(v_declName_2192_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__18(v_module_2225_, v___y_2223_, v_declName_2192_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_);
v___y_2226_ = _res.v0;
v___y_2227_ = _res.v1;
}
if (v___y_2227_ == 0)
{
lean_object* v___x_2228_; lean_object* v_toEnvExtension_2229_; lean_object* v___x_2230_; lean_object* v___x_2231_; uint8_t v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v_state_2235_; lean_object* v_snd_2236_; lean_object* v___x_2237_; lean_object* v___x_2238_; 
lean_dec(v___y_2226_);
v___x_2228_ = l_Lean_indirectModUseExt;
v_toEnvExtension_2229_ = lean_ctor_get(v___x_2228_, 0);
v___x_2230_ = lean_box(1);
v___x_2231_ = lean_box(0);
v___x_2232_ = 0;
v___x_2233_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__3);
v___x_2234_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_2233_, v_toEnvExtension_2229_, v_env_2205_, v___x_2230_, v___x_2231_, v___x_2232_);
v_state_2235_ = lean_ctor_get(v___x_2234_, 1);
lean_inc(v_state_2235_);
lean_dec(v___x_2234_);
v_snd_2236_ = lean_ctor_get(v_state_2235_, 1);
lean_inc(v_snd_2236_);
lean_dec(v_state_2235_);
v___x_2237_ = lean_thunk_get_own(v_snd_2236_);
lean_dec(v_snd_2236_);
v___x_2238_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10___redArg(v___x_2237_, v_declName_2192_);
lean_dec(v___x_2237_);
if (!lean_is_scalar(v___x_2238_))
{
lean_object* v_val_2240_; 
v_val_2240_ = lean_ctor_get(v___x_2238_, 0);
lean_inc(v_val_2240_);
lean_dec_ref_known(v___x_2238_, 1);
v___y_2207_ = v_val_2240_;
goto v___jp_2206_;
}
else
{
lean_object* v___x_2239_; 
v___x_2239_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2___closed__4));
v___y_2207_ = v___x_2239_;
goto v___jp_2206_;
}
}
else
{
lean_dec_ref(v_env_2205_);
lean_dec(v_declName_2192_);
struct lean_results_1 _res = {v___y_2226_, v___y_2227_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_2205_);
lean_dec(v_declName_2192_);
goto v___jp_2202_;
}
v___jp_2202_:
{
lean_object* v___x_2203_; uint8_t v_tag_2204_; 
v___x_2203_ = lean_box(0);
v_tag_2204_ = 0;
struct lean_results_1 _res = {v___x_2203_, v_tag_2204_};
return _res;
}
v___jp_2206_:
{
lean_object* v___x_2208_; size_t v_sz_2209_; size_t v___x_2210_; lean_object* v___y_2211_; uint8_t v___y_2212_; 
v___x_2208_ = lean_box(0);
v_sz_2209_ = lean_array_size(v___y_2207_);
v___x_2210_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10_spec__19(v_env_2205_, v_declName_2192_, v___y_2207_, v_sz_2209_, v___x_2210_, v___x_2208_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_);
v___y_2211_ = _res.v0;
v___y_2212_ = _res.v1;
}
lean_dec_ref(v___y_2207_);
lean_dec_ref(v_env_2205_);
if (v___y_2212_ == 0)
{
uint8_t v_tag_2213_; 
lean_dec(v___y_2211_);
v_tag_2213_ = 0;
struct lean_results_1 _res = {v___x_2208_, v_tag_2213_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2211_, v___y_2212_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10___boxed(lean_object* v_declName_2245_, lean_object* v_isMeta_2246_, lean_object* v___y_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_){
_start:
{
uint8_t v_isMeta_boxed_2254_; lean_object* v_res_2255_; 
v_isMeta_boxed_2254_ = lean_unbox(v_isMeta_2246_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10(v_declName_2245_, v_isMeta_boxed_2254_, v___y_2247_, v___y_2248_, v___y_2249_, v___y_2250_, v___y_2251_, v___y_2252_);
v_res_2255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2255_, 0, _res.v0);
}
lean_dec(v___y_2252_);
lean_dec_ref(v___y_2251_);
lean_dec(v___y_2250_);
lean_dec_ref(v___y_2249_);
lean_dec(v___y_2248_);
lean_dec_ref(v___y_2247_);
return v_res_2255_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11___redArg(lean_object* v_as_x27_2256_, lean_object* v_b_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_, lean_object* v___y_2262_, lean_object* v___y_2263_){
_start:
{
if (!lean_is_scalar(v_as_x27_2256_))
{
lean_object* v_head_2266_; lean_object* v_tail_2267_; lean_object* v___x_2268_; uint8_t v___x_2269_; lean_object* v___y_2270_; uint8_t v___y_2271_; 
v_head_2266_ = lean_ctor_get(v_as_x27_2256_, 0);
v_tail_2267_ = lean_ctor_get(v_as_x27_2256_, 1);
v___x_2268_ = lean_box(0);
v___x_2269_ = 1;
lean_inc(v_head_2266_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__10(v_head_2266_, v___x_2269_, v___y_2258_, v___y_2259_, v___y_2260_, v___y_2261_, v___y_2262_, v___y_2263_);
v___y_2270_ = _res.v0;
v___y_2271_ = _res.v1;
}
if (v___y_2271_ == 0)
{
lean_dec(v___y_2270_);
v_as_x27_2256_ = v_tail_2267_;
v_b_2257_ = v___x_2268_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2270_, v___y_2271_};
return _res;
}
}
else
{
uint8_t v_tag_2265_; 
v_tag_2265_ = 0;
struct lean_results_1 _res = {v_b_2257_, v_tag_2265_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11___redArg___boxed(lean_object* v_as_x27_2274_, lean_object* v_b_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_, lean_object* v___y_2279_, lean_object* v___y_2280_, lean_object* v___y_2281_, lean_object* v___y_2282_){
_start:
{
lean_object* v_res_2283_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11___redArg(v_as_x27_2274_, v_b_2275_, v___y_2276_, v___y_2277_, v___y_2278_, v___y_2279_, v___y_2280_, v___y_2281_);
v_res_2283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2283_, 0, _res.v0);
}
lean_dec(v___y_2281_);
lean_dec_ref(v___y_2280_);
lean_dec(v___y_2279_);
lean_dec_ref(v___y_2278_);
lean_dec(v___y_2277_);
lean_dec_ref(v___y_2276_);
lean_dec(v_as_x27_2274_);
return v_res_2283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2___redArg(lean_object* v_x_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_){
_start:
{
lean_object* v___x_2292_; lean_object* v_toCold_2293_; lean_object* v_env_2294_; lean_object* v_currRecDepth_2295_; lean_object* v_ref_2296_; lean_object* v_maxRecDepth_2297_; lean_object* v_currNamespace_2298_; lean_object* v_openDecls_2299_; lean_object* v_quotContext_2300_; lean_object* v_currMacroScope_2301_; lean_object* v___f_2302_; lean_object* v___f_2303_; lean_object* v___x_2304_; lean_object* v___f_2305_; lean_object* v___f_2306_; lean_object* v___f_2307_; lean_object* v_methods_2308_; lean_object* v___x_2309_; lean_object* v_nextMacroScope_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; lean_object* v___x_2313_; lean_object* v___x_2314_; 
v___x_2292_ = lean_st_ref_get(v___y_2290_);
v_toCold_2293_ = lean_ctor_get(v___y_2289_, 0);
v_env_2294_ = lean_ctor_get(v___x_2292_, 0);
lean_inc_ref_n(v_env_2294_, 4);
lean_dec(v___x_2292_);
v_currRecDepth_2295_ = lean_ctor_get(v___y_2289_, 1);
v_ref_2296_ = lean_ctor_get(v___y_2289_, 2);
v_maxRecDepth_2297_ = lean_ctor_get(v_toCold_2293_, 3);
v_currNamespace_2298_ = lean_ctor_get(v_toCold_2293_, 4);
v_openDecls_2299_ = lean_ctor_get(v_toCold_2293_, 5);
v_quotContext_2300_ = lean_ctor_get(v_toCold_2293_, 8);
v_currMacroScope_2301_ = lean_ctor_get(v_toCold_2293_, 9);
v___f_2302_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__1___boxed), 4, 1);
lean_closure_set(v___f_2302_, 0, v_env_2294_);
v___f_2303_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__2___boxed), 4, 1);
lean_closure_set(v___f_2303_, 0, v_env_2294_);
v___x_2304_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_2289_);
lean_inc_n(v_currNamespace_2298_, 3);
v___f_2305_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__3___boxed), 3, 1);
lean_closure_set(v___f_2305_, 0, v_currNamespace_2298_);
lean_inc_n(v_openDecls_2299_, 2);
v___f_2306_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__4___boxed), 7, 4);
lean_closure_set(v___f_2306_, 0, v_env_2294_);
lean_closure_set(v___f_2306_, 1, v___x_2304_);
lean_closure_set(v___f_2306_, 2, v_currNamespace_2298_);
lean_closure_set(v___f_2306_, 3, v_openDecls_2299_);
v___f_2307_ = lean_alloc_closure((void*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___lam__5___boxed), 6, 3);
lean_closure_set(v___f_2307_, 0, v_env_2294_);
lean_closure_set(v___f_2307_, 1, v_currNamespace_2298_);
lean_closure_set(v___f_2307_, 2, v_openDecls_2299_);
v_methods_2308_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_methods_2308_, 0, v___f_2303_);
lean_ctor_set(v_methods_2308_, 1, v___f_2305_);
lean_ctor_set(v_methods_2308_, 2, v___f_2302_);
lean_ctor_set(v_methods_2308_, 3, v___f_2307_);
lean_ctor_set(v_methods_2308_, 4, v___f_2306_);
v___x_2309_ = lean_st_ref_get(v___y_2290_);
v_nextMacroScope_2310_ = lean_ctor_get(v___x_2309_, 1);
lean_inc(v_nextMacroScope_2310_);
lean_dec(v___x_2309_);
lean_inc(v_ref_2296_);
lean_inc(v_maxRecDepth_2297_);
lean_inc(v_currRecDepth_2295_);
lean_inc(v_currMacroScope_2301_);
lean_inc(v_quotContext_2300_);
v___x_2311_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_2311_, 0, v_methods_2308_);
lean_ctor_set(v___x_2311_, 1, v_quotContext_2300_);
lean_ctor_set(v___x_2311_, 2, v_currMacroScope_2301_);
lean_ctor_set(v___x_2311_, 3, v_currRecDepth_2295_);
lean_ctor_set(v___x_2311_, 4, v_maxRecDepth_2297_);
lean_ctor_set(v___x_2311_, 5, v_ref_2296_);
v___x_2312_ = lean_box(0);
v___x_2313_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2313_, 0, v_nextMacroScope_2310_);
lean_ctor_set(v___x_2313_, 1, v___x_2312_);
lean_ctor_set(v___x_2313_, 2, v___x_2312_);
v___x_2314_ = lean_apply_2(v_x_2284_, v___x_2311_, v___x_2313_);
if (lean_ptr_tag(v___x_2314_) == 0)
{
lean_object* v_a_2315_; lean_object* v_a_2316_; lean_object* v_macroScope_2317_; lean_object* v_traceMsgs_2318_; lean_object* v_expandedMacroDecls_2319_; lean_object* v___x_2320_; lean_object* v___y_2321_; uint8_t v___y_2322_; 
v_a_2315_ = lean_ctor_get(v___x_2314_, 1);
lean_inc(v_a_2315_);
v_a_2316_ = lean_ctor_get(v___x_2314_, 0);
lean_inc(v_a_2316_);
lean_dec_ref_known(v___x_2314_, 2);
v_macroScope_2317_ = lean_ctor_get(v_a_2315_, 0);
lean_inc(v_macroScope_2317_);
v_traceMsgs_2318_ = lean_ctor_get(v_a_2315_, 1);
lean_inc(v_traceMsgs_2318_);
v_expandedMacroDecls_2319_ = lean_ctor_get(v_a_2315_, 2);
lean_inc(v_expandedMacroDecls_2319_);
lean_dec(v_a_2315_);
v___x_2320_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11___redArg(v_expandedMacroDecls_2319_, v___x_2320_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
lean_dec(v_expandedMacroDecls_2319_);
if (v___y_2322_ == 0)
{
lean_object* v___x_2323_; lean_object* v_env_2324_; lean_object* v_ngen_2325_; lean_object* v_auxDeclNGen_2326_; lean_object* v_traceState_2327_; lean_object* v_cache_2328_; lean_object* v_recordedDeps_2329_; lean_object* v_messages_2330_; lean_object* v_infoState_2331_; lean_object* v_snapshotTasks_2332_; lean_object* v___x_2334_; uint8_t v_isShared_2335_; uint8_t v_isSharedCheck_2345_; 
lean_dec(v___y_2321_);
v___x_2323_ = lean_st_ref_take(v___y_2290_);
v_env_2324_ = lean_ctor_get(v___x_2323_, 0);
v_ngen_2325_ = lean_ctor_get(v___x_2323_, 2);
v_auxDeclNGen_2326_ = lean_ctor_get(v___x_2323_, 3);
v_traceState_2327_ = lean_ctor_get(v___x_2323_, 4);
v_cache_2328_ = lean_ctor_get(v___x_2323_, 5);
v_recordedDeps_2329_ = lean_ctor_get(v___x_2323_, 6);
v_messages_2330_ = lean_ctor_get(v___x_2323_, 7);
v_infoState_2331_ = lean_ctor_get(v___x_2323_, 8);
v_snapshotTasks_2332_ = lean_ctor_get(v___x_2323_, 9);
v_isSharedCheck_2345_ = !lean_is_exclusive(v___x_2323_);
if (v_isSharedCheck_2345_ == 0)
{
lean_object* v_unused_2346_; 
v_unused_2346_ = lean_ctor_get(v___x_2323_, 1);
lean_dec(v_unused_2346_);
v___x_2334_ = v___x_2323_;
v_isShared_2335_ = v_isSharedCheck_2345_;
goto v_resetjp_2333_;
}
else
{
lean_inc(v_snapshotTasks_2332_);
lean_inc(v_infoState_2331_);
lean_inc(v_messages_2330_);
lean_inc(v_recordedDeps_2329_);
lean_inc(v_cache_2328_);
lean_inc(v_traceState_2327_);
lean_inc(v_auxDeclNGen_2326_);
lean_inc(v_ngen_2325_);
lean_inc(v_env_2324_);
lean_dec(v___x_2323_);
v___x_2334_ = lean_box(0);
v_isShared_2335_ = v_isSharedCheck_2345_;
goto v_resetjp_2333_;
}
v_resetjp_2333_:
{
lean_object* v___x_2337_; 
if (v_isShared_2335_ == 0)
{
lean_ctor_set(v___x_2334_, 1, v_macroScope_2317_);
v___x_2337_ = v___x_2334_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v_env_2324_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v_macroScope_2317_);
lean_ctor_set(v_reuseFailAlloc_2344_, 2, v_ngen_2325_);
lean_ctor_set(v_reuseFailAlloc_2344_, 3, v_auxDeclNGen_2326_);
lean_ctor_set(v_reuseFailAlloc_2344_, 4, v_traceState_2327_);
lean_ctor_set(v_reuseFailAlloc_2344_, 5, v_cache_2328_);
lean_ctor_set(v_reuseFailAlloc_2344_, 6, v_recordedDeps_2329_);
lean_ctor_set(v_reuseFailAlloc_2344_, 7, v_messages_2330_);
lean_ctor_set(v_reuseFailAlloc_2344_, 8, v_infoState_2331_);
lean_ctor_set(v_reuseFailAlloc_2344_, 9, v_snapshotTasks_2332_);
v___x_2337_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___y_2340_; uint8_t v___y_2341_; 
v___x_2338_ = lean_st_ref_put(v___y_2290_, v___x_2337_);
v___x_2339_ = l_List_reverse___redArg(v_traceMsgs_2318_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__12(v___x_2339_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_);
v___y_2340_ = _res.v0;
v___y_2341_ = _res.v1;
}
if (v___y_2341_ == 0)
{
uint8_t v_tag_2342_; 
lean_dec(v___y_2340_);
v_tag_2342_ = 0;
struct lean_results_1 _res = {v_a_2316_, v_tag_2342_};
return _res;
}
else
{
uint8_t v_tag_2343_; 
lean_dec(v_a_2316_);
v_tag_2343_ = 1;
struct lean_results_1 _res = {v___y_2340_, v_tag_2343_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2347_; 
lean_dec(v_traceMsgs_2318_);
lean_dec(v_macroScope_2317_);
lean_dec(v_a_2316_);
v_tag_2347_ = 1;
struct lean_results_1 _res = {v___y_2321_, v_tag_2347_};
return _res;
}
}
else
{
lean_object* v_a_2348_; 
v_a_2348_ = lean_ctor_get(v___x_2314_, 0);
lean_inc(v_a_2348_);
lean_dec_ref_known(v___x_2314_, 2);
if (!lean_is_scalar(v_a_2348_))
{
lean_object* v_a_2349_; lean_object* v_a_2350_; lean_object* v___x_2351_; uint8_t v___x_2352_; 
v_a_2349_ = lean_ctor_get(v_a_2348_, 0);
lean_inc(v_a_2349_);
v_a_2350_ = lean_ctor_get(v_a_2348_, 1);
lean_inc_ref(v_a_2350_);
lean_dec_ref_known(v_a_2348_, 2);
v___x_2351_ = ((lean_object*)(l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg___closed__0));
v___x_2352_ = lean_string_dec_eq(v_a_2350_, v___x_2351_);
if (v___x_2352_ == 0)
{
lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___y_2355_; uint8_t v___y_2356_; 
v___x_2353_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2353_, 0, v_a_2350_);
v___x_2354_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2354_, 0, v___x_2353_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13___redArg(v_a_2349_, v___x_2354_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_);
v___y_2355_ = _res.v0;
v___y_2356_ = _res.v1;
}
lean_dec(v_a_2349_);
struct lean_results_1 _res = {v___y_2355_, v___y_2356_};
return _res;
}
else
{
lean_dec_ref(v_a_2350_);
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14___redArg(v_a_2349_);
}
}
else
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15___redArg();
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2___redArg___boxed(lean_object* v_x_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_){
_start:
{
lean_object* v_res_2369_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2___redArg(v_x_2361_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_);
v_res_2369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2369_, 0, _res.v0);
}
lean_dec(v___y_2367_);
lean_dec_ref(v___y_2366_);
lean_dec(v___y_2365_);
lean_dec_ref(v___y_2364_);
lean_dec(v___y_2363_);
lean_dec_ref(v___y_2362_);
return v_res_2369_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1(lean_object* v_00_u03b1_2370_, lean_object* v_x_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_){
_start:
{
lean_object* v___x_2374_; 
v___x_2374_ = l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___redArg(v_x_2371_, v___y_2373_);
return v___x_2374_;
}
}
LEAN_EXPORT lean_object* l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___boxed(lean_object* v_00_u03b1_2375_, lean_object* v_x_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_){
_start:
{
lean_object* v_res_2379_; 
v_res_2379_ = l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1(v_00_u03b1_2375_, v_x_2376_, v___y_2377_, v___y_2378_);
lean_dec_ref(v___y_2377_);
lean_dec_ref(v_x_2376_);
return v_res_2379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign(lean_object* v_reassigned_2382_, lean_object* v_rhs_x3f_2383_, lean_object* v_otherwise_x3f_2384_, lean_object* v_body_x3f_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_, lean_object* v_a_2388_, lean_object* v_a_2389_, lean_object* v_a_2390_, lean_object* v_a_2391_, lean_object* v_a_2392_){
_start:
{
lean_object* v___y_2395_; uint8_t v___y_2396_; uint8_t v___y_2397_; uint8_t v___y_2398_; uint8_t v___y_2399_; lean_object* v___y_2400_; lean_object* v___y_2404_; lean_object* v___y_2405_; lean_object* v_body_2406_; lean_object* v___y_2424_; lean_object* v_otherwise_2425_; lean_object* v___y_2426_; lean_object* v___y_2427_; lean_object* v___y_2428_; lean_object* v___y_2429_; lean_object* v___y_2430_; lean_object* v___y_2431_; lean_object* v___y_2432_; lean_object* v_rhs_2438_; lean_object* v___y_2439_; lean_object* v___y_2440_; lean_object* v___y_2441_; lean_object* v___y_2442_; lean_object* v___y_2443_; lean_object* v___y_2444_; lean_object* v___y_2445_; 
if (!lean_is_scalar(v_rhs_x3f_2383_))
{
lean_object* v_val_2451_; lean_object* v___y_2452_; uint8_t v___y_2453_; 
v_val_2451_ = lean_ctor_get(v_rhs_x3f_2383_, 0);
lean_inc(v_val_2451_);
lean_dec_ref_known(v_rhs_x3f_2383_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofElem(v_val_2451_, v_a_2386_, v_a_2387_, v_a_2388_, v_a_2389_, v_a_2390_, v_a_2391_, v_a_2392_);
v___y_2452_ = _res.v0;
v___y_2453_ = _res.v1;
}
if (v___y_2453_ == 0)
{
v_rhs_2438_ = v___y_2452_;
v___y_2439_ = v_a_2386_;
v___y_2440_ = v_a_2387_;
v___y_2441_ = v_a_2388_;
v___y_2442_ = v_a_2389_;
v___y_2443_ = v_a_2390_;
v___y_2444_ = v_a_2391_;
v___y_2445_ = v_a_2392_;
goto v___jp_2437_;
}
else
{
lean_dec(v_body_x3f_2385_);
lean_dec(v_otherwise_x3f_2384_);
lean_dec_ref(v_reassigned_2382_);
struct lean_results_1 _res = {v___y_2452_, v___y_2453_};
return _res;
}
}
else
{
lean_object* v___x_2450_; 
v___x_2450_ = lean_obj_once(&l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0, &l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0_once, _init_l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0);
v_rhs_2438_ = v___x_2450_;
v___y_2439_ = v_a_2386_;
v___y_2440_ = v_a_2387_;
v___y_2441_ = v_a_2388_;
v___y_2442_ = v_a_2389_;
v___y_2443_ = v_a_2390_;
v___y_2444_ = v_a_2391_;
v___y_2445_ = v_a_2392_;
goto v___jp_2437_;
}
v___jp_2394_:
{
lean_object* v___x_2401_; uint8_t v_tag_2402_; 
v___x_2401_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_2401_, 0, v___y_2395_);
lean_ctor_set(v___x_2401_, 1, v___y_2400_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*2, v___y_2397_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*2 + 1, v___y_2399_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*2 + 2, v___y_2396_);
lean_ctor_set_uint8(v___x_2401_, sizeof(void*)*2 + 3, v___y_2398_);
v_tag_2402_ = 0;
struct lean_results_1 _res = {v___x_2401_, v_tag_2402_};
return _res;
}
v___jp_2403_:
{
lean_object* v___x_2407_; lean_object* v_info_2408_; uint8_t v_breaks_2409_; uint8_t v_continues_2410_; uint8_t v_returnsEarly_2411_; lean_object* v_numRegularExits_2412_; uint8_t v_noFallthrough_2413_; lean_object* v_reassigns_2414_; size_t v_sz_2415_; size_t v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2419_; uint8_t v___x_2420_; 
v___x_2407_ = l_Lean_Elab_Do_ControlInfo_alternative(v_body_2406_, v___y_2404_);
v_info_2408_ = l_Lean_Elab_Do_ControlInfo_sequence(v___y_2405_, v___x_2407_);
v_breaks_2409_ = lean_ctor_get_uint8(v_info_2408_, sizeof(void*)*2);
v_continues_2410_ = lean_ctor_get_uint8(v_info_2408_, sizeof(void*)*2 + 1);
v_returnsEarly_2411_ = lean_ctor_get_uint8(v_info_2408_, sizeof(void*)*2 + 2);
v_numRegularExits_2412_ = lean_ctor_get(v_info_2408_, 0);
lean_inc(v_numRegularExits_2412_);
v_noFallthrough_2413_ = lean_ctor_get_uint8(v_info_2408_, sizeof(void*)*2 + 3);
v_reassigns_2414_ = lean_ctor_get(v_info_2408_, 1);
lean_inc(v_reassigns_2414_);
lean_dec_ref(v_info_2408_);
v_sz_2415_ = lean_array_size(v_reassigned_2382_);
v___x_2416_ = ((size_t)0ULL);
v___x_2417_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__22(v_sz_2415_, v___x_2416_, v_reassigned_2382_);
v___x_2418_ = lean_unsigned_to_nat(0u);
v___x_2419_ = lean_array_get_size(v___x_2417_);
v___x_2420_ = lean_nat_dec_lt(v___x_2418_, v___x_2419_);
if (v___x_2420_ == 0)
{
lean_dec_ref(v___x_2417_);
v___y_2395_ = v_numRegularExits_2412_;
v___y_2396_ = v_returnsEarly_2411_;
v___y_2397_ = v_breaks_2409_;
v___y_2398_ = v_noFallthrough_2413_;
v___y_2399_ = v_continues_2410_;
v___y_2400_ = v_reassigns_2414_;
goto v___jp_2394_;
}
else
{
size_t v___x_2421_; lean_object* v___x_2422_; 
v___x_2421_ = lean_usize_of_nat(v___x_2419_);
v___x_2422_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofLetOrReassign_spec__23(v___x_2417_, v___x_2416_, v___x_2421_, v_reassigns_2414_);
lean_dec_ref(v___x_2417_);
v___y_2395_ = v_numRegularExits_2412_;
v___y_2396_ = v_returnsEarly_2411_;
v___y_2397_ = v_breaks_2409_;
v___y_2398_ = v_noFallthrough_2413_;
v___y_2399_ = v_continues_2410_;
v___y_2400_ = v___x_2422_;
goto v___jp_2394_;
}
}
v___jp_2423_:
{
if (!lean_is_scalar(v_body_x3f_2385_))
{
lean_object* v_val_2434_; lean_object* v___y_2435_; uint8_t v___y_2436_; 
v_val_2434_ = lean_ctor_get(v_body_x3f_2385_, 0);
lean_inc(v_val_2434_);
lean_dec_ref_known(v_body_x3f_2385_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v_val_2434_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_, v___y_2431_, v___y_2432_);
v___y_2435_ = _res.v0;
v___y_2436_ = _res.v1;
}
if (v___y_2436_ == 0)
{
v___y_2404_ = v_otherwise_2425_;
v___y_2405_ = v___y_2424_;
v_body_2406_ = v___y_2435_;
goto v___jp_2403_;
}
else
{
lean_dec_ref(v_otherwise_2425_);
lean_dec_ref(v___y_2424_);
lean_dec_ref(v_reassigned_2382_);
struct lean_results_1 _res = {v___y_2435_, v___y_2436_};
return _res;
}
}
else
{
lean_object* v___x_2433_; 
v___x_2433_ = lean_obj_once(&l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0, &l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0_once, _init_l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0);
v___y_2404_ = v_otherwise_2425_;
v___y_2405_ = v___y_2424_;
v_body_2406_ = v___x_2433_;
goto v___jp_2403_;
}
}
v___jp_2437_:
{
if (!lean_is_scalar(v_otherwise_x3f_2384_))
{
lean_object* v_val_2447_; lean_object* v___y_2448_; uint8_t v___y_2449_; 
v_val_2447_ = lean_ctor_get(v_otherwise_x3f_2384_, 0);
lean_inc(v_val_2447_);
lean_dec_ref_known(v_otherwise_x3f_2384_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v_val_2447_, v___y_2439_, v___y_2440_, v___y_2441_, v___y_2442_, v___y_2443_, v___y_2444_, v___y_2445_);
v___y_2448_ = _res.v0;
v___y_2449_ = _res.v1;
}
if (v___y_2449_ == 0)
{
v___y_2424_ = v_rhs_2438_;
v_otherwise_2425_ = v___y_2448_;
v___y_2426_ = v___y_2439_;
v___y_2427_ = v___y_2440_;
v___y_2428_ = v___y_2441_;
v___y_2429_ = v___y_2442_;
v___y_2430_ = v___y_2443_;
v___y_2431_ = v___y_2444_;
v___y_2432_ = v___y_2445_;
goto v___jp_2423_;
}
else
{
lean_dec_ref(v_rhs_2438_);
lean_dec(v_body_x3f_2385_);
lean_dec_ref(v_reassigned_2382_);
struct lean_results_1 _res = {v___y_2448_, v___y_2449_};
return _res;
}
}
else
{
lean_object* v___x_2446_; 
v___x_2446_ = lean_obj_once(&l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0, &l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0_once, _init_l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0);
v___y_2424_ = v_rhs_2438_;
v_otherwise_2425_ = v___x_2446_;
v___y_2426_ = v___y_2439_;
v___y_2427_ = v___y_2440_;
v___y_2428_ = v___y_2441_;
v___y_2429_ = v___y_2442_;
v___y_2430_ = v___y_2443_;
v___y_2431_ = v___y_2444_;
v___y_2432_ = v___y_2445_;
goto v___jp_2423_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__3(lean_object* v_as_2454_, size_t v_i_2455_, size_t v_stop_2456_, lean_object* v_b_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_){
_start:
{
uint8_t v___x_2466_; 
v___x_2466_ = lean_usize_dec_eq(v_i_2455_, v_stop_2456_);
if (v___x_2466_ == 0)
{
lean_object* v___x_2467_; lean_object* v___y_2468_; uint8_t v___y_2469_; 
v___x_2467_ = lean_array_uget_borrowed(v_as_2454_, v_i_2455_);
lean_inc(v___x_2467_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofElem(v___x_2467_, v___y_2458_, v___y_2459_, v___y_2460_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2464_);
v___y_2468_ = _res.v0;
v___y_2469_ = _res.v1;
}
if (v___y_2469_ == 0)
{
lean_object* v___x_2470_; size_t v___x_2471_; size_t v___x_2472_; 
v___x_2470_ = l_Lean_Elab_Do_ControlInfo_sequence(v_b_2457_, v___y_2468_);
v___x_2471_ = ((size_t)1ULL);
v___x_2472_ = lean_usize_add(v_i_2455_, v___x_2471_);
v_i_2455_ = v___x_2472_;
v_b_2457_ = v___x_2470_;
goto _start;
}
else
{
lean_dec_ref(v_b_2457_);
struct lean_results_1 _res = {v___y_2468_, v___y_2469_};
return _res;
}
}
else
{
uint8_t v_tag_2475_; 
v_tag_2475_ = 0;
struct lean_results_1 _res = {v_b_2457_, v_tag_2475_};
return _res;
}
}
}
static lean_object* _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3(void){
_start:
{
lean_object* v___x_2483_; lean_object* v___x_2484_; 
v___x_2483_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__2));
v___x_2484_ = l_Lean_stringToMessageData(v___x_2483_);
return v___x_2484_;
}
}
static lean_object* _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5(void){
_start:
{
lean_object* v___x_2486_; lean_object* v___x_2487_; 
v___x_2486_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__4));
v___x_2487_ = l_Lean_stringToMessageData(v___x_2486_);
return v___x_2487_;
}
}
static lean_object* _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7(void){
_start:
{
lean_object* v___x_2489_; lean_object* v___x_2490_; 
v___x_2489_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__6));
v___x_2490_ = l_Lean_stringToMessageData(v___x_2489_);
return v___x_2490_;
}
}
static lean_object* _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9(void){
_start:
{
lean_object* v___x_2492_; lean_object* v___x_2493_; 
v___x_2492_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__8));
v___x_2493_ = l_Lean_stringToMessageData(v___x_2492_);
return v___x_2493_;
}
}
static lean_object* _init_l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5(void){
_start:
{
lean_object* v___x_2567_; lean_object* v___x_2568_; 
v___x_2567_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__4));
v___x_2568_ = l_Lean_stringToMessageData(v___x_2567_);
return v___x_2568_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow(uint8_t v_reassignment_2578_, lean_object* v_decl_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_, lean_object* v_a_2586_){
_start:
{
lean_object* v___y_2589_; lean_object* v___y_2590_; lean_object* v___y_2591_; lean_object* v___y_2592_; lean_object* v___y_2593_; lean_object* v___y_2594_; lean_object* v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2603_; lean_object* v___y_2604_; lean_object* v___y_2605_; lean_object* v_reassigns_2606_; lean_object* v___y_2607_; lean_object* v___y_2608_; lean_object* v___y_2609_; lean_object* v___y_2610_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v___x_2621_; uint8_t v___x_2622_; 
v___x_2621_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1));
lean_inc(v_decl_2579_);
v___x_2622_ = l_Lean_Syntax_isOfKind(v_decl_2579_, v___x_2621_);
if (v___x_2622_ == 0)
{
lean_object* v___x_2623_; uint8_t v___x_2624_; 
v___x_2623_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3));
lean_inc(v_decl_2579_);
v___x_2624_ = l_Lean_Syntax_isOfKind(v_decl_2579_, v___x_2623_);
if (v___x_2624_ == 0)
{
lean_object* v___x_2625_; lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; 
v___x_2625_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5);
v___x_2626_ = lean_box(0);
v___x_2627_ = l_Lean_Syntax_formatStx(v_decl_2579_, v___x_2626_, v___x_2624_);
v___x_2628_ = l_Std_Format_defWidth;
v___x_2629_ = lean_unsigned_to_nat(0u);
v___x_2630_ = l_Std_Format_pretty(v___x_2627_, v___x_2628_, v___x_2629_, v___x_2629_);
v___x_2631_ = l_Lean_stringToMessageData(v___x_2630_);
v___x_2632_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2632_, 0, v___x_2625_);
lean_ctor_set(v___x_2632_, 1, v___x_2631_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_2632_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_);
}
else
{
lean_object* v___x_2635_; lean_object* v_pattern_2636_; lean_object* v___y_2638_; lean_object* v_otherwise_x3f_2639_; lean_object* v_body_x3f_x3f_2640_; lean_object* v___y_2641_; lean_object* v___y_2642_; lean_object* v___y_2643_; lean_object* v___y_2644_; lean_object* v___y_2645_; lean_object* v___y_2646_; lean_object* v___y_2647_; lean_object* v___y_2653_; lean_object* v___y_2654_; lean_object* v_body_x3f_x3f_2655_; lean_object* v___y_2656_; lean_object* v___y_2657_; lean_object* v___y_2658_; lean_object* v___y_2659_; lean_object* v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2662_; lean_object* v___x_2665_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v___y_2670_; lean_object* v___y_2671_; lean_object* v___y_2672_; lean_object* v___y_2673_; lean_object* v___x_2707_; uint8_t v___x_2708_; 
v___x_2635_ = lean_unsigned_to_nat(0u);
v_pattern_2636_ = l_Lean_Syntax_getArg(v_decl_2579_, v___x_2635_);
v___x_2665_ = lean_unsigned_to_nat(1u);
v___x_2707_ = l_Lean_Syntax_getArg(v_decl_2579_, v___x_2665_);
v___x_2708_ = l_Lean_Syntax_isNone(v___x_2707_);
if (v___x_2708_ == 0)
{
uint8_t v___x_2709_; 
lean_inc(v___x_2707_);
v___x_2709_ = l_Lean_Syntax_matchesNull(v___x_2707_, v___x_2665_);
if (v___x_2709_ == 0)
{
lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___x_2714_; lean_object* v___x_2715_; lean_object* v___x_2716_; 
lean_dec(v___x_2707_);
lean_dec(v_pattern_2636_);
v___x_2710_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5);
v___x_2711_ = lean_box(0);
v___x_2712_ = l_Lean_Syntax_formatStx(v_decl_2579_, v___x_2711_, v___x_2709_);
v___x_2713_ = l_Std_Format_defWidth;
v___x_2714_ = l_Std_Format_pretty(v___x_2712_, v___x_2713_, v___x_2635_, v___x_2635_);
v___x_2715_ = l_Lean_stringToMessageData(v___x_2714_);
v___x_2716_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2716_, 0, v___x_2710_);
lean_ctor_set(v___x_2716_, 1, v___x_2715_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_2716_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_);
}
else
{
lean_object* v___x_2719_; lean_object* v___x_2720_; uint8_t v___x_2721_; 
v___x_2719_ = l_Lean_Syntax_getArg(v___x_2707_, v___x_2635_);
lean_dec(v___x_2707_);
v___x_2720_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8));
v___x_2721_ = l_Lean_Syntax_isOfKind(v___x_2719_, v___x_2720_);
if (v___x_2721_ == 0)
{
lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___x_2728_; 
lean_dec(v_pattern_2636_);
v___x_2722_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5);
v___x_2723_ = lean_box(0);
v___x_2724_ = l_Lean_Syntax_formatStx(v_decl_2579_, v___x_2723_, v___x_2721_);
v___x_2725_ = l_Std_Format_defWidth;
v___x_2726_ = l_Std_Format_pretty(v___x_2724_, v___x_2725_, v___x_2635_, v___x_2635_);
v___x_2727_ = l_Lean_stringToMessageData(v___x_2726_);
v___x_2728_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2728_, 0, v___x_2722_);
lean_ctor_set(v___x_2728_, 1, v___x_2727_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_2728_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_);
}
else
{
v___y_2667_ = v_a_2580_;
v___y_2668_ = v_a_2581_;
v___y_2669_ = v_a_2582_;
v___y_2670_ = v_a_2583_;
v___y_2671_ = v_a_2584_;
v___y_2672_ = v_a_2585_;
v___y_2673_ = v_a_2586_;
goto v___jp_2666_;
}
}
}
else
{
lean_dec(v___x_2707_);
v___y_2667_ = v_a_2580_;
v___y_2668_ = v_a_2581_;
v___y_2669_ = v_a_2582_;
v___y_2670_ = v_a_2583_;
v___y_2671_ = v_a_2584_;
v___y_2672_ = v_a_2585_;
v___y_2673_ = v_a_2586_;
goto v___jp_2666_;
}
v___jp_2637_:
{
if (v_reassignment_2578_ == 0)
{
lean_object* v___x_2648_; 
lean_dec(v_pattern_2636_);
v___x_2648_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__6));
v___y_2603_ = v_body_x3f_x3f_2640_;
v___y_2604_ = v___y_2638_;
v___y_2605_ = v_otherwise_x3f_2639_;
v_reassigns_2606_ = v___x_2648_;
v___y_2607_ = v___y_2641_;
v___y_2608_ = v___y_2642_;
v___y_2609_ = v___y_2643_;
v___y_2610_ = v___y_2644_;
v___y_2611_ = v___y_2645_;
v___y_2612_ = v___y_2646_;
v___y_2613_ = v___y_2647_;
goto v___jp_2602_;
}
else
{
lean_object* v___y_2649_; uint8_t v___y_2650_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_getPatternVarsEx(v_pattern_2636_, v___y_2642_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_, v___y_2647_);
v___y_2649_ = _res.v0;
v___y_2650_ = _res.v1;
}
if (v___y_2650_ == 0)
{
v___y_2603_ = v_body_x3f_x3f_2640_;
v___y_2604_ = v___y_2638_;
v___y_2605_ = v_otherwise_x3f_2639_;
v_reassigns_2606_ = v___y_2649_;
v___y_2607_ = v___y_2641_;
v___y_2608_ = v___y_2642_;
v___y_2609_ = v___y_2643_;
v___y_2610_ = v___y_2644_;
v___y_2611_ = v___y_2645_;
v___y_2612_ = v___y_2646_;
v___y_2613_ = v___y_2647_;
goto v___jp_2602_;
}
else
{
uint8_t v_tag_2651_; 
lean_dec(v_body_x3f_x3f_2640_);
lean_dec(v_otherwise_x3f_2639_);
lean_dec(v___y_2638_);
v_tag_2651_ = 1;
struct lean_results_1 _res = {v___y_2649_, v_tag_2651_};
return _res;
}
}
}
v___jp_2652_:
{
lean_object* v___x_2663_; lean_object* v___x_2664_; 
v___x_2663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2663_, 0, v___y_2654_);
v___x_2664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2664_, 0, v_body_x3f_x3f_2655_);
v___y_2638_ = v___y_2653_;
v_otherwise_x3f_2639_ = v___x_2663_;
v_body_x3f_x3f_2640_ = v___x_2664_;
v___y_2641_ = v___y_2656_;
v___y_2642_ = v___y_2657_;
v___y_2643_ = v___y_2658_;
v___y_2644_ = v___y_2659_;
v___y_2645_ = v___y_2660_;
v___y_2646_ = v___y_2661_;
v___y_2647_ = v___y_2662_;
goto v___jp_2637_;
}
v___jp_2666_:
{
lean_object* v___x_2674_; lean_object* v_rhs_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; uint8_t v___x_2678_; 
v___x_2674_ = lean_unsigned_to_nat(3u);
v_rhs_2675_ = l_Lean_Syntax_getArg(v_decl_2579_, v___x_2674_);
v___x_2676_ = lean_unsigned_to_nat(4u);
v___x_2677_ = l_Lean_Syntax_getArg(v_decl_2579_, v___x_2676_);
v___x_2678_ = l_Lean_Syntax_isNone(v___x_2677_);
if (v___x_2678_ == 0)
{
uint8_t v___x_2679_; 
lean_inc(v___x_2677_);
v___x_2679_ = l_Lean_Syntax_matchesNull(v___x_2677_, v___x_2674_);
if (v___x_2679_ == 0)
{
lean_object* v___x_2680_; lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; 
lean_dec(v___x_2677_);
lean_dec(v_rhs_2675_);
lean_dec(v_pattern_2636_);
v___x_2680_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5);
v___x_2681_ = lean_box(0);
v___x_2682_ = l_Lean_Syntax_formatStx(v_decl_2579_, v___x_2681_, v___x_2679_);
v___x_2683_ = l_Std_Format_defWidth;
v___x_2684_ = l_Std_Format_pretty(v___x_2682_, v___x_2683_, v___x_2635_, v___x_2635_);
v___x_2685_ = l_Lean_stringToMessageData(v___x_2684_);
v___x_2686_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2686_, 0, v___x_2680_);
lean_ctor_set(v___x_2686_, 1, v___x_2685_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_2686_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
lean_object* v___x_2689_; lean_object* v_otherwise_x3f_2690_; lean_object* v___x_2691_; uint8_t v___x_2692_; 
v___x_2689_ = lean_unsigned_to_nat(2u);
v_otherwise_x3f_2690_ = l_Lean_Syntax_getArg(v___x_2677_, v___x_2665_);
v___x_2691_ = l_Lean_Syntax_getArg(v___x_2677_, v___x_2689_);
lean_dec(v___x_2677_);
v___x_2692_ = l_Lean_Syntax_isNone(v___x_2691_);
if (v___x_2692_ == 0)
{
uint8_t v___x_2693_; 
lean_inc(v___x_2691_);
v___x_2693_ = l_Lean_Syntax_matchesNull(v___x_2691_, v___x_2665_);
if (v___x_2693_ == 0)
{
lean_object* v___x_2694_; lean_object* v___x_2695_; lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; 
lean_dec(v___x_2691_);
lean_dec(v_otherwise_x3f_2690_);
lean_dec(v_rhs_2675_);
lean_dec(v_pattern_2636_);
v___x_2694_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5);
v___x_2695_ = lean_box(0);
v___x_2696_ = l_Lean_Syntax_formatStx(v_decl_2579_, v___x_2695_, v___x_2693_);
v___x_2697_ = l_Std_Format_defWidth;
v___x_2698_ = l_Std_Format_pretty(v___x_2696_, v___x_2697_, v___x_2635_, v___x_2635_);
v___x_2699_ = l_Lean_stringToMessageData(v___x_2698_);
v___x_2700_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2700_, 0, v___x_2694_);
lean_ctor_set(v___x_2700_, 1, v___x_2699_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_2700_, v___y_2670_, v___y_2671_, v___y_2672_, v___y_2673_);
}
else
{
lean_object* v_body_x3f_x3f_2703_; lean_object* v___x_2704_; 
lean_dec(v_decl_2579_);
v_body_x3f_x3f_2703_ = l_Lean_Syntax_getArg(v___x_2691_, v___x_2635_);
lean_dec(v___x_2691_);
v___x_2704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2704_, 0, v_body_x3f_x3f_2703_);
v___y_2653_ = v_rhs_2675_;
v___y_2654_ = v_otherwise_x3f_2690_;
v_body_x3f_x3f_2655_ = v___x_2704_;
v___y_2656_ = v___y_2667_;
v___y_2657_ = v___y_2668_;
v___y_2658_ = v___y_2669_;
v___y_2659_ = v___y_2670_;
v___y_2660_ = v___y_2671_;
v___y_2661_ = v___y_2672_;
v___y_2662_ = v___y_2673_;
goto v___jp_2652_;
}
}
else
{
lean_object* v___x_2705_; 
lean_dec(v___x_2691_);
lean_dec(v_decl_2579_);
v___x_2705_ = lean_box(0);
v___y_2653_ = v_rhs_2675_;
v___y_2654_ = v_otherwise_x3f_2690_;
v_body_x3f_x3f_2655_ = v___x_2705_;
v___y_2656_ = v___y_2667_;
v___y_2657_ = v___y_2668_;
v___y_2658_ = v___y_2669_;
v___y_2659_ = v___y_2670_;
v___y_2660_ = v___y_2671_;
v___y_2661_ = v___y_2672_;
v___y_2662_ = v___y_2673_;
goto v___jp_2652_;
}
}
}
else
{
lean_object* v___x_2706_; 
lean_dec(v___x_2677_);
lean_dec(v_decl_2579_);
v___x_2706_ = lean_box(0);
v___y_2638_ = v_rhs_2675_;
v_otherwise_x3f_2639_ = v___x_2706_;
v_body_x3f_x3f_2640_ = v___x_2706_;
v___y_2641_ = v___y_2667_;
v___y_2642_ = v___y_2668_;
v___y_2643_ = v___y_2669_;
v___y_2644_ = v___y_2670_;
v___y_2645_ = v___y_2671_;
v___y_2646_ = v___y_2672_;
v___y_2647_ = v___y_2673_;
goto v___jp_2637_;
}
}
}
}
else
{
lean_object* v___x_2731_; lean_object* v_x_2732_; lean_object* v___y_2734_; lean_object* v___y_2735_; lean_object* v___y_2736_; lean_object* v___y_2737_; lean_object* v___y_2738_; lean_object* v___y_2739_; lean_object* v___y_2740_; lean_object* v___x_2747_; uint8_t v___x_2748_; 
v___x_2731_ = lean_unsigned_to_nat(0u);
v_x_2732_ = l_Lean_Syntax_getArg(v_decl_2579_, v___x_2731_);
v___x_2747_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__10));
lean_inc(v_x_2732_);
v___x_2748_ = l_Lean_Syntax_isOfKind(v_x_2732_, v___x_2747_);
if (v___x_2748_ == 0)
{
lean_object* v___x_2749_; lean_object* v___x_2750_; lean_object* v___x_2751_; lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v___x_2754_; lean_object* v___x_2755_; 
lean_dec(v_x_2732_);
v___x_2749_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5);
v___x_2750_ = lean_box(0);
v___x_2751_ = l_Lean_Syntax_formatStx(v_decl_2579_, v___x_2750_, v___x_2748_);
v___x_2752_ = l_Std_Format_defWidth;
v___x_2753_ = l_Std_Format_pretty(v___x_2751_, v___x_2752_, v___x_2731_, v___x_2731_);
v___x_2754_ = l_Lean_stringToMessageData(v___x_2753_);
v___x_2755_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2755_, 0, v___x_2749_);
lean_ctor_set(v___x_2755_, 1, v___x_2754_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_2755_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_);
}
else
{
lean_object* v___x_2758_; lean_object* v___x_2759_; uint8_t v___x_2760_; 
v___x_2758_ = lean_unsigned_to_nat(1u);
v___x_2759_ = l_Lean_Syntax_getArg(v_decl_2579_, v___x_2758_);
v___x_2760_ = l_Lean_Syntax_isNone(v___x_2759_);
if (v___x_2760_ == 0)
{
uint8_t v___x_2761_; 
lean_inc(v___x_2759_);
v___x_2761_ = l_Lean_Syntax_matchesNull(v___x_2759_, v___x_2758_);
if (v___x_2761_ == 0)
{
lean_object* v___x_2762_; lean_object* v___x_2763_; lean_object* v___x_2764_; lean_object* v___x_2765_; lean_object* v___x_2766_; lean_object* v___x_2767_; lean_object* v___x_2768_; 
lean_dec(v___x_2759_);
lean_dec(v_x_2732_);
v___x_2762_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5);
v___x_2763_ = lean_box(0);
v___x_2764_ = l_Lean_Syntax_formatStx(v_decl_2579_, v___x_2763_, v___x_2761_);
v___x_2765_ = l_Std_Format_defWidth;
v___x_2766_ = l_Std_Format_pretty(v___x_2764_, v___x_2765_, v___x_2731_, v___x_2731_);
v___x_2767_ = l_Lean_stringToMessageData(v___x_2766_);
v___x_2768_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2768_, 0, v___x_2762_);
lean_ctor_set(v___x_2768_, 1, v___x_2767_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_2768_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_);
}
else
{
lean_object* v___x_2771_; lean_object* v___x_2772_; uint8_t v___x_2773_; 
v___x_2771_ = l_Lean_Syntax_getArg(v___x_2759_, v___x_2731_);
lean_dec(v___x_2759_);
v___x_2772_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__8));
v___x_2773_ = l_Lean_Syntax_isOfKind(v___x_2771_, v___x_2772_);
if (v___x_2773_ == 0)
{
lean_object* v___x_2774_; lean_object* v___x_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; 
lean_dec(v_x_2732_);
v___x_2774_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__5);
v___x_2775_ = lean_box(0);
v___x_2776_ = l_Lean_Syntax_formatStx(v_decl_2579_, v___x_2775_, v___x_2773_);
v___x_2777_ = l_Std_Format_defWidth;
v___x_2778_ = l_Std_Format_pretty(v___x_2776_, v___x_2777_, v___x_2731_, v___x_2731_);
v___x_2779_ = l_Lean_stringToMessageData(v___x_2778_);
v___x_2780_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2780_, 0, v___x_2774_);
lean_ctor_set(v___x_2780_, 1, v___x_2779_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_2780_, v_a_2583_, v_a_2584_, v_a_2585_, v_a_2586_);
}
else
{
v___y_2734_ = v_a_2580_;
v___y_2735_ = v_a_2581_;
v___y_2736_ = v_a_2582_;
v___y_2737_ = v_a_2583_;
v___y_2738_ = v_a_2584_;
v___y_2739_ = v_a_2585_;
v___y_2740_ = v_a_2586_;
goto v___jp_2733_;
}
}
}
else
{
lean_dec(v___x_2759_);
v___y_2734_ = v_a_2580_;
v___y_2735_ = v_a_2581_;
v___y_2736_ = v_a_2582_;
v___y_2737_ = v_a_2583_;
v___y_2738_ = v_a_2584_;
v___y_2739_ = v_a_2585_;
v___y_2740_ = v_a_2586_;
goto v___jp_2733_;
}
}
v___jp_2733_:
{
lean_object* v___x_2741_; lean_object* v_rhs_2742_; 
v___x_2741_ = lean_unsigned_to_nat(3u);
v_rhs_2742_ = l_Lean_Syntax_getArg(v_decl_2579_, v___x_2741_);
lean_dec(v_decl_2579_);
if (v_reassignment_2578_ == 0)
{
lean_object* v___x_2743_; 
lean_dec(v_x_2732_);
v___x_2743_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__6));
v___y_2589_ = v___y_2735_;
v___y_2590_ = v___y_2736_;
v___y_2591_ = v___y_2740_;
v___y_2592_ = v_rhs_2742_;
v___y_2593_ = v___y_2737_;
v___y_2594_ = v___y_2734_;
v___y_2595_ = v___y_2738_;
v___y_2596_ = v___y_2739_;
v___y_2597_ = v___x_2743_;
goto v___jp_2588_;
}
else
{
lean_object* v___x_2744_; lean_object* v___x_2745_; lean_object* v___x_2746_; 
v___x_2744_ = lean_unsigned_to_nat(1u);
v___x_2745_ = lean_mk_empty_array_with_capacity(v___x_2744_);
v___x_2746_ = lean_array_push(v___x_2745_, v_x_2732_);
v___y_2589_ = v___y_2735_;
v___y_2590_ = v___y_2736_;
v___y_2591_ = v___y_2740_;
v___y_2592_ = v_rhs_2742_;
v___y_2593_ = v___y_2737_;
v___y_2594_ = v___y_2734_;
v___y_2595_ = v___y_2738_;
v___y_2596_ = v___y_2739_;
v___y_2597_ = v___x_2746_;
goto v___jp_2588_;
}
}
}
v___jp_2588_:
{
lean_object* v___x_2598_; lean_object* v___x_2599_; 
v___x_2598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2598_, 0, v___y_2592_);
v___x_2599_ = lean_box(0);
return l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign(v___y_2597_, v___x_2598_, v___x_2599_, v___x_2599_, v___y_2594_, v___y_2589_, v___y_2590_, v___y_2593_, v___y_2595_, v___y_2596_, v___y_2591_);
}
v___jp_2602_:
{
lean_object* v___x_2614_; 
v___x_2614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2614_, 0, v___y_2604_);
if (!lean_is_scalar(v___y_2603_))
{
lean_object* v_val_2618_; 
v_val_2618_ = lean_ctor_get(v___y_2603_, 0);
lean_inc(v_val_2618_);
lean_dec_ref_known(v___y_2603_, 1);
return l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign(v_reassigns_2606_, v___x_2614_, v___y_2605_, v_val_2618_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_, v___y_2613_);
}
else
{
lean_object* v___x_2615_; 
v___x_2615_ = lean_box(0);
return l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign(v_reassigns_2606_, v___x_2614_, v___y_2605_, v___x_2615_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_, v___y_2611_, v___y_2612_, v___y_2613_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__16(uint8_t v___x_2818_, lean_object* v_as_2819_, size_t v_sz_2820_, size_t v_i_2821_, lean_object* v_b_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_){
_start:
{
lean_object* v_a_2832_; uint8_t v___x_2837_; 
v___x_2837_ = lean_usize_dec_lt(v_i_2821_, v_sz_2820_);
if (v___x_2837_ == 0)
{
uint8_t v_tag_2838_; 
v_tag_2838_ = 0;
struct lean_results_1 _res = {v_b_2822_, v_tag_2838_};
return _res;
}
else
{
lean_object* v___x_2839_; lean_object* v_a_2840_; uint8_t v___x_2841_; 
v___x_2839_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1));
v_a_2840_ = lean_array_uget_borrowed(v_as_2819_, v_i_2821_);
lean_inc(v_a_2840_);
v___x_2841_ = l_Lean_Syntax_isOfKind(v_a_2840_, v___x_2839_);
if (v___x_2841_ == 0)
{
lean_object* v___y_2842_; uint8_t v___y_2843_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg();
v___y_2842_ = _res.v0;
v___y_2843_ = _res.v1;
}
if (v___y_2843_ == 0)
{
lean_dec(v___y_2842_);
v_a_2832_ = v_b_2822_;
goto v___jp_2831_;
}
else
{
uint8_t v_tag_2844_; 
lean_dec_ref(v_b_2822_);
v_tag_2844_ = 1;
struct lean_results_1 _res = {v___y_2842_, v_tag_2844_};
return _res;
}
}
else
{
lean_object* v___x_2845_; lean_object* v___y_2847_; lean_object* v___x_2858_; lean_object* v___x_2859_; lean_object* v___x_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; uint8_t v___x_2864_; 
v___x_2845_ = lean_unsigned_to_nat(3u);
v___x_2858_ = lean_unsigned_to_nat(1u);
v___x_2859_ = l_Lean_Syntax_getArg(v_a_2840_, v___x_2858_);
v___x_2860_ = l_Lean_Syntax_getArgs(v___x_2859_);
lean_dec(v___x_2859_);
v___x_2861_ = lean_unsigned_to_nat(0u);
v___x_2862_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__2));
v___x_2863_ = lean_array_get_size(v___x_2860_);
v___x_2864_ = lean_nat_dec_lt(v___x_2861_, v___x_2863_);
if (v___x_2864_ == 0)
{
lean_dec_ref(v___x_2860_);
v___y_2847_ = v___x_2862_;
goto v___jp_2846_;
}
else
{
lean_object* v___x_2865_; lean_object* v___x_2866_; size_t v___x_2867_; size_t v___x_2868_; lean_object* v___x_2869_; lean_object* v_snd_2870_; 
v___x_2865_ = lean_box(v___x_2864_);
v___x_2866_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2866_, 0, v___x_2865_);
lean_ctor_set(v___x_2866_, 1, v___x_2862_);
v___x_2867_ = ((size_t)0ULL);
v___x_2868_ = lean_usize_of_nat(v___x_2863_);
v___x_2869_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__11(v___x_2841_, v___x_2818_, v___x_2860_, v___x_2867_, v___x_2868_, v___x_2866_);
lean_dec_ref(v___x_2860_);
v_snd_2870_ = lean_ctor_get(v___x_2869_, 1);
lean_inc(v_snd_2870_);
lean_dec_ref(v___x_2869_);
v___y_2847_ = v_snd_2870_;
goto v___jp_2846_;
}
v___jp_2846_:
{
size_t v_sz_2848_; size_t v___x_2849_; lean_object* v___x_2850_; 
v_sz_2848_ = lean_array_size(v___y_2847_);
v___x_2849_ = ((size_t)0ULL);
v___x_2850_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__9(v_sz_2848_, v___x_2849_, v___y_2847_);
if (!lean_is_scalar(v___x_2850_))
{
lean_object* v___x_2854_; lean_object* v___y_2855_; uint8_t v___y_2856_; 
lean_dec_ref_known(v___x_2850_, 1);
v___x_2854_ = l_Lean_Syntax_getArg(v_a_2840_, v___x_2845_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_2854_, v___y_2823_, v___y_2824_, v___y_2825_, v___y_2826_, v___y_2827_, v___y_2828_, v___y_2829_);
v___y_2855_ = _res.v0;
v___y_2856_ = _res.v1;
}
if (v___y_2856_ == 0)
{
lean_object* v___x_2857_; 
v___x_2857_ = l_Lean_Elab_Do_ControlInfo_alternative(v_b_2822_, v___y_2855_);
v_a_2832_ = v___x_2857_;
goto v___jp_2831_;
}
else
{
lean_dec_ref(v_b_2822_);
struct lean_results_1 _res = {v___y_2855_, v___y_2856_};
return _res;
}
}
else
{
lean_object* v___y_2851_; uint8_t v___y_2852_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg();
v___y_2851_ = _res.v0;
v___y_2852_ = _res.v1;
}
if (v___y_2852_ == 0)
{
lean_dec(v___y_2851_);
v_a_2832_ = v_b_2822_;
goto v___jp_2831_;
}
else
{
uint8_t v_tag_2853_; 
lean_dec_ref(v_b_2822_);
v_tag_2853_ = 1;
struct lean_results_1 _res = {v___y_2851_, v_tag_2853_};
return _res;
}
}
}
}
}
v___jp_2831_:
{
size_t v___x_2833_; size_t v___x_2834_; 
v___x_2833_ = ((size_t)1ULL);
v___x_2834_ = lean_usize_add(v_i_2821_, v___x_2833_);
v_i_2821_ = v___x_2834_;
v_b_2822_ = v_a_2832_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__7(lean_object* v_as_2975_, size_t v_sz_2976_, size_t v_i_2977_, lean_object* v_b_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_){
_start:
{
uint8_t v___x_2987_; 
v___x_2987_ = lean_usize_dec_lt(v_i_2977_, v_sz_2976_);
if (v___x_2987_ == 0)
{
uint8_t v_tag_2988_; 
v_tag_2988_ = 0;
struct lean_results_1 _res = {v_b_2978_, v_tag_2988_};
return _res;
}
else
{
lean_object* v_a_2989_; lean_object* v___y_2990_; uint8_t v___y_2991_; 
v_a_2989_ = lean_array_uget_borrowed(v_as_2975_, v_i_2977_);
lean_inc(v_a_2989_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v_a_2989_, v___y_2979_, v___y_2980_, v___y_2981_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_);
v___y_2990_ = _res.v0;
v___y_2991_ = _res.v1;
}
if (v___y_2991_ == 0)
{
lean_object* v___x_2992_; size_t v___x_2993_; size_t v___x_2994_; 
v___x_2992_ = l_Lean_Elab_Do_ControlInfo_alternative(v___y_2990_, v_b_2978_);
v___x_2993_ = ((size_t)1ULL);
v___x_2994_ = lean_usize_add(v_i_2977_, v___x_2993_);
v_i_2977_ = v___x_2994_;
v_b_2978_ = v___x_2992_;
goto _start;
}
else
{
lean_dec_ref(v_b_2978_);
struct lean_results_1 _res = {v___y_2990_, v___y_2991_};
return _res;
}
}
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5(void){
_start:
{
lean_object* v___x_3010_; lean_object* v___x_3011_; 
v___x_3010_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__4));
v___x_3011_ = l_Lean_stringToMessageData(v___x_3010_);
return v___x_3011_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12(uint8_t v___x_3012_, lean_object* v_as_3013_, size_t v_sz_3014_, size_t v_i_3015_, lean_object* v_b_3016_, lean_object* v___y_3017_, lean_object* v___y_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_, lean_object* v___y_3021_, lean_object* v___y_3022_, lean_object* v___y_3023_){
_start:
{
lean_object* v_a_3026_; uint8_t v___x_3031_; 
v___x_3031_ = lean_usize_dec_lt(v_i_3015_, v_sz_3014_);
if (v___x_3031_ == 0)
{
uint8_t v_tag_3032_; 
v_tag_3032_ = 0;
struct lean_results_1 _res = {v_b_3016_, v_tag_3032_};
return _res;
}
else
{
lean_object* v___x_3033_; lean_object* v_a_3034_; uint8_t v___x_3035_; 
v___x_3033_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__1));
v_a_3034_ = lean_array_uget_borrowed(v_as_3013_, v_i_3015_);
lean_inc(v_a_3034_);
v___x_3035_ = l_Lean_Syntax_isOfKind(v_a_3034_, v___x_3033_);
if (v___x_3035_ == 0)
{
lean_object* v___y_3036_; uint8_t v___y_3037_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg();
v___y_3036_ = _res.v0;
v___y_3037_ = _res.v1;
}
if (v___y_3037_ == 0)
{
lean_dec(v___y_3036_);
v_a_3026_ = v_b_3016_;
goto v___jp_3025_;
}
else
{
uint8_t v_tag_3038_; 
lean_dec_ref(v_b_3016_);
v_tag_3038_ = 1;
struct lean_results_1 _res = {v___y_3036_, v_tag_3038_};
return _res;
}
}
else
{
lean_object* v___x_3039_; lean_object* v___y_3041_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; lean_object* v___x_3056_; lean_object* v___x_3057_; uint8_t v___x_3058_; 
v___x_3039_ = lean_unsigned_to_nat(3u);
v___x_3052_ = lean_unsigned_to_nat(1u);
v___x_3053_ = l_Lean_Syntax_getArg(v_a_3034_, v___x_3052_);
v___x_3054_ = l_Lean_Syntax_getArgs(v___x_3053_);
lean_dec(v___x_3053_);
v___x_3055_ = lean_unsigned_to_nat(0u);
v___x_3056_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__2));
v___x_3057_ = lean_array_get_size(v___x_3054_);
v___x_3058_ = lean_nat_dec_lt(v___x_3055_, v___x_3057_);
if (v___x_3058_ == 0)
{
lean_dec_ref(v___x_3054_);
v___y_3041_ = v___x_3056_;
goto v___jp_3040_;
}
else
{
lean_object* v___x_3059_; lean_object* v___x_3060_; size_t v___x_3061_; size_t v___x_3062_; lean_object* v___x_3063_; lean_object* v_snd_3064_; 
v___x_3059_ = lean_box(v___x_3058_);
v___x_3060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3060_, 0, v___x_3059_);
lean_ctor_set(v___x_3060_, 1, v___x_3056_);
v___x_3061_ = ((size_t)0ULL);
v___x_3062_ = lean_usize_of_nat(v___x_3057_);
v___x_3063_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__11(v___x_3035_, v___x_3012_, v___x_3054_, v___x_3061_, v___x_3062_, v___x_3060_);
lean_dec_ref(v___x_3054_);
v_snd_3064_ = lean_ctor_get(v___x_3063_, 1);
lean_inc(v_snd_3064_);
lean_dec_ref(v___x_3063_);
v___y_3041_ = v_snd_3064_;
goto v___jp_3040_;
}
v___jp_3040_:
{
size_t v_sz_3042_; size_t v___x_3043_; lean_object* v___x_3044_; 
v_sz_3042_ = lean_array_size(v___y_3041_);
v___x_3043_ = ((size_t)0ULL);
v___x_3044_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__9(v_sz_3042_, v___x_3043_, v___y_3041_);
if (!lean_is_scalar(v___x_3044_))
{
lean_object* v___x_3048_; lean_object* v___y_3049_; uint8_t v___y_3050_; 
lean_dec_ref_known(v___x_3044_, 1);
v___x_3048_ = l_Lean_Syntax_getArg(v_a_3034_, v___x_3039_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_3048_, v___y_3017_, v___y_3018_, v___y_3019_, v___y_3020_, v___y_3021_, v___y_3022_, v___y_3023_);
v___y_3049_ = _res.v0;
v___y_3050_ = _res.v1;
}
if (v___y_3050_ == 0)
{
lean_object* v___x_3051_; 
v___x_3051_ = l_Lean_Elab_Do_ControlInfo_alternative(v_b_3016_, v___y_3049_);
v_a_3026_ = v___x_3051_;
goto v___jp_3025_;
}
else
{
lean_dec_ref(v_b_3016_);
struct lean_results_1 _res = {v___y_3049_, v___y_3050_};
return _res;
}
}
else
{
lean_object* v___y_3045_; uint8_t v___y_3046_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg();
v___y_3045_ = _res.v0;
v___y_3046_ = _res.v1;
}
if (v___y_3046_ == 0)
{
lean_dec(v___y_3045_);
v_a_3026_ = v_b_3016_;
goto v___jp_3025_;
}
else
{
uint8_t v_tag_3047_; 
lean_dec_ref(v_b_3016_);
v_tag_3047_ = 1;
struct lean_results_1 _res = {v___y_3045_, v_tag_3047_};
return _res;
}
}
}
}
}
v___jp_3025_:
{
size_t v___x_3027_; size_t v___x_3028_; 
v___x_3027_ = ((size_t)1ULL);
v___x_3028_ = lean_usize_add(v_i_3015_, v___x_3027_);
v_i_3015_ = v___x_3028_;
v_b_3016_ = v_a_3026_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13(lean_object* v_as_3065_, size_t v_sz_3066_, size_t v_i_3067_, lean_object* v_b_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_){
_start:
{
lean_object* v_a_3078_; uint8_t v___x_3083_; 
v___x_3083_ = lean_usize_dec_lt(v_i_3067_, v_sz_3066_);
if (v___x_3083_ == 0)
{
uint8_t v_tag_3084_; 
v_tag_3084_ = 0;
struct lean_results_1 _res = {v_b_3068_, v_tag_3084_};
return _res;
}
else
{
lean_object* v___x_3085_; lean_object* v_a_3086_; lean_object* v___y_3088_; lean_object* v___y_3089_; lean_object* v___y_3090_; lean_object* v___y_3091_; lean_object* v___y_3092_; lean_object* v___y_3093_; lean_object* v___y_3094_; lean_object* v___x_3100_; uint8_t v___x_3101_; 
v___x_3085_ = lean_unsigned_to_nat(0u);
v_a_3086_ = lean_array_uget_borrowed(v_as_3065_, v_i_3067_);
v___x_3100_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__1));
lean_inc(v_a_3086_);
v___x_3101_ = l_Lean_Syntax_isOfKind(v_a_3086_, v___x_3100_);
if (v___x_3101_ == 0)
{
lean_object* v___x_3102_; uint8_t v___x_3103_; 
v___x_3102_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__3));
lean_inc(v_a_3086_);
v___x_3103_ = l_Lean_Syntax_isOfKind(v_a_3086_, v___x_3102_);
if (v___x_3103_ == 0)
{
lean_object* v___x_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; lean_object* v___y_3111_; uint8_t v___y_3112_; 
v___x_3104_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5);
v___x_3105_ = lean_box(0);
lean_inc(v_a_3086_);
v___x_3106_ = l_Lean_Syntax_formatStx(v_a_3086_, v___x_3105_, v___x_3103_);
v___x_3107_ = l_Std_Format_defWidth;
v___x_3108_ = l_Std_Format_pretty(v___x_3106_, v___x_3107_, v___x_3085_, v___x_3085_);
v___x_3109_ = l_Lean_stringToMessageData(v___x_3108_);
v___x_3110_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3110_, 0, v___x_3104_);
lean_ctor_set(v___x_3110_, 1, v___x_3109_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3110_, v___y_3072_, v___y_3073_, v___y_3074_, v___y_3075_);
v___y_3111_ = _res.v0;
v___y_3112_ = _res.v1;
}
if (v___y_3112_ == 0)
{
lean_dec(v___y_3111_);
v_a_3078_ = v_b_3068_;
goto v___jp_3077_;
}
else
{
uint8_t v_tag_3113_; 
lean_dec_ref(v_b_3068_);
v_tag_3113_ = 1;
struct lean_results_1 _res = {v___y_3111_, v_tag_3113_};
return _res;
}
}
else
{
lean_object* v___x_3114_; lean_object* v___x_3115_; lean_object* v___x_3116_; uint8_t v___x_3117_; 
v___x_3114_ = lean_unsigned_to_nat(1u);
v___x_3115_ = l_Lean_Syntax_getArg(v_a_3086_, v___x_3114_);
v___x_3116_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7));
lean_inc(v___x_3115_);
v___x_3117_ = l_Lean_Syntax_isOfKind(v___x_3115_, v___x_3116_);
if (v___x_3117_ == 0)
{
lean_object* v___x_3118_; lean_object* v___x_3119_; lean_object* v___x_3120_; lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___y_3125_; uint8_t v___y_3126_; 
lean_dec(v___x_3115_);
v___x_3118_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5);
v___x_3119_ = lean_box(0);
lean_inc(v_a_3086_);
v___x_3120_ = l_Lean_Syntax_formatStx(v_a_3086_, v___x_3119_, v___x_3117_);
v___x_3121_ = l_Std_Format_defWidth;
v___x_3122_ = l_Std_Format_pretty(v___x_3120_, v___x_3121_, v___x_3085_, v___x_3085_);
v___x_3123_ = l_Lean_stringToMessageData(v___x_3122_);
v___x_3124_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3124_, 0, v___x_3118_);
lean_ctor_set(v___x_3124_, 1, v___x_3123_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3124_, v___y_3072_, v___y_3073_, v___y_3074_, v___y_3075_);
v___y_3125_ = _res.v0;
v___y_3126_ = _res.v1;
}
if (v___y_3126_ == 0)
{
lean_dec(v___y_3125_);
v_a_3078_ = v_b_3068_;
goto v___jp_3077_;
}
else
{
uint8_t v_tag_3127_; 
lean_dec_ref(v_b_3068_);
v_tag_3127_ = 1;
struct lean_results_1 _res = {v___y_3125_, v_tag_3127_};
return _res;
}
}
else
{
lean_object* v___x_3128_; lean_object* v___x_3129_; size_t v_sz_3130_; size_t v___x_3131_; lean_object* v___y_3132_; uint8_t v___y_3133_; 
v___x_3128_ = l_Lean_Syntax_getArg(v___x_3115_, v___x_3085_);
lean_dec(v___x_3115_);
v___x_3129_ = l_Lean_Syntax_getArgs(v___x_3128_);
lean_dec(v___x_3128_);
v_sz_3130_ = lean_array_size(v___x_3129_);
v___x_3131_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12(v___x_3101_, v___x_3129_, v_sz_3130_, v___x_3131_, v_b_3068_, v___y_3069_, v___y_3070_, v___y_3071_, v___y_3072_, v___y_3073_, v___y_3074_, v___y_3075_);
v___y_3132_ = _res.v0;
v___y_3133_ = _res.v1;
}
lean_dec_ref(v___x_3129_);
if (v___y_3133_ == 0)
{
v_a_3078_ = v___y_3132_;
goto v___jp_3077_;
}
else
{
struct lean_results_1 _res = {v___y_3132_, v___y_3133_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3134_; lean_object* v___x_3135_; uint8_t v___x_3136_; 
v___x_3134_ = lean_unsigned_to_nat(2u);
v___x_3135_ = l_Lean_Syntax_getArg(v_a_3086_, v___x_3134_);
v___x_3136_ = l_Lean_Syntax_isNone(v___x_3135_);
if (v___x_3136_ == 0)
{
uint8_t v___x_3137_; 
v___x_3137_ = l_Lean_Syntax_matchesNull(v___x_3135_, v___x_3134_);
if (v___x_3137_ == 0)
{
lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___y_3145_; uint8_t v___y_3146_; 
v___x_3138_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__5);
v___x_3139_ = lean_box(0);
lean_inc(v_a_3086_);
v___x_3140_ = l_Lean_Syntax_formatStx(v_a_3086_, v___x_3139_, v___x_3137_);
v___x_3141_ = l_Std_Format_defWidth;
v___x_3142_ = l_Std_Format_pretty(v___x_3140_, v___x_3141_, v___x_3085_, v___x_3085_);
v___x_3143_ = l_Lean_stringToMessageData(v___x_3142_);
v___x_3144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3144_, 0, v___x_3138_);
lean_ctor_set(v___x_3144_, 1, v___x_3143_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3144_, v___y_3072_, v___y_3073_, v___y_3074_, v___y_3075_);
v___y_3145_ = _res.v0;
v___y_3146_ = _res.v1;
}
if (v___y_3146_ == 0)
{
lean_dec(v___y_3145_);
v_a_3078_ = v_b_3068_;
goto v___jp_3077_;
}
else
{
uint8_t v_tag_3147_; 
lean_dec_ref(v_b_3068_);
v_tag_3147_ = 1;
struct lean_results_1 _res = {v___y_3145_, v_tag_3147_};
return _res;
}
}
else
{
v___y_3088_ = v___y_3069_;
v___y_3089_ = v___y_3070_;
v___y_3090_ = v___y_3071_;
v___y_3091_ = v___y_3072_;
v___y_3092_ = v___y_3073_;
v___y_3093_ = v___y_3074_;
v___y_3094_ = v___y_3075_;
goto v___jp_3087_;
}
}
else
{
lean_dec(v___x_3135_);
v___y_3088_ = v___y_3069_;
v___y_3089_ = v___y_3070_;
v___y_3090_ = v___y_3071_;
v___y_3091_ = v___y_3072_;
v___y_3092_ = v___y_3073_;
v___y_3093_ = v___y_3074_;
v___y_3094_ = v___y_3075_;
goto v___jp_3087_;
}
}
v___jp_3087_:
{
lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___y_3097_; uint8_t v___y_3098_; 
v___x_3095_ = lean_unsigned_to_nat(4u);
v___x_3096_ = l_Lean_Syntax_getArg(v_a_3086_, v___x_3095_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_3096_, v___y_3088_, v___y_3089_, v___y_3090_, v___y_3091_, v___y_3092_, v___y_3093_, v___y_3094_);
v___y_3097_ = _res.v0;
v___y_3098_ = _res.v1;
}
if (v___y_3098_ == 0)
{
lean_object* v___x_3099_; 
v___x_3099_ = l_Lean_Elab_Do_ControlInfo_alternative(v___y_3097_, v_b_3068_);
v_a_3078_ = v___x_3099_;
goto v___jp_3077_;
}
else
{
lean_dec_ref(v_b_3068_);
struct lean_results_1 _res = {v___y_3097_, v___y_3098_};
return _res;
}
}
}
v___jp_3077_:
{
size_t v___x_3079_; size_t v___x_3080_; 
v___x_3079_ = ((size_t)1ULL);
v___x_3080_ = lean_usize_add(v_i_3067_, v___x_3079_);
v_i_3067_ = v___x_3080_;
v_b_3068_ = v_a_3078_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_InferControlInfo_ofElem(lean_object* v_stx_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_, lean_object* v_a_3218_, lean_object* v_a_3219_, lean_object* v_a_3220_, lean_object* v_a_3221_){
_start:
{
lean_object* v___y_3224_; lean_object* v_bodyInfo_3225_; lean_object* v___y_3232_; lean_object* v_bodyInfo_3233_; lean_object* v___x_3236_; lean_object* v_env_3237_; lean_object* v_toCold_3238_; lean_object* v_currRecDepth_3239_; lean_object* v_ref_3240_; uint16_t v_optionFlags_3241_; uint8_t v_suppressElabErrors_3242_; uint8_t v_checkDeprecated_3243_; uint8_t v_isRecordingDeps_3244_; lean_object* v___x_3245_; lean_object* v_ref_3246_; lean_object* v___x_3247_; lean_object* v___y_3248_; uint8_t v___y_3249_; 
v___x_3236_ = lean_st_ref_get(v_a_3221_);
v_env_3237_ = lean_ctor_get(v___x_3236_, 0);
lean_inc_ref(v_env_3237_);
lean_dec(v___x_3236_);
v_toCold_3238_ = lean_ctor_get(v_a_3220_, 0);
v_currRecDepth_3239_ = lean_ctor_get(v_a_3220_, 1);
v_ref_3240_ = lean_ctor_get(v_a_3220_, 2);
v_optionFlags_3241_ = lean_ctor_get_uint16(v_a_3220_, sizeof(void*)*3);
v_suppressElabErrors_3242_ = lean_ctor_get_uint8(v_a_3220_, sizeof(void*)*3 + 2);
v_checkDeprecated_3243_ = lean_ctor_get_uint8(v_a_3220_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3244_ = lean_ctor_get_uint8(v_a_3220_, sizeof(void*)*3 + 4);
lean_inc(v_stx_3214_);
v___x_3245_ = lean_alloc_closure((void*)(l_Lean_Elab_expandMacroImpl_x3f___boxed), 4, 2);
lean_closure_set(v___x_3245_, 0, v_env_3237_);
lean_closure_set(v___x_3245_, 1, v_stx_3214_);
v_ref_3246_ = l_Lean_replaceRef(v_stx_3214_, v_ref_3240_);
lean_inc(v_currRecDepth_3239_);
lean_inc_ref(v_toCold_3238_);
v___x_3247_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3247_, 0, v_toCold_3238_);
lean_ctor_set(v___x_3247_, 1, v_currRecDepth_3239_);
lean_ctor_set(v___x_3247_, 2, v_ref_3246_);
lean_ctor_set_uint16(v___x_3247_, sizeof(void*)*3, v_optionFlags_3241_);
lean_ctor_set_uint8(v___x_3247_, sizeof(void*)*3 + 2, v_suppressElabErrors_3242_);
lean_ctor_set_uint8(v___x_3247_, sizeof(void*)*3 + 3, v_checkDeprecated_3243_);
lean_ctor_set_uint8(v___x_3247_, sizeof(void*)*3 + 4, v_isRecordingDeps_3244_);
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg(v___x_3245_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v___x_3247_, v_a_3221_);
v___y_3248_ = _res.v0;
v___y_3249_ = _res.v1;
}
if (v___y_3249_ == 0)
{
if (lean_obj_tag(v___y_3248_) == 1)
{
lean_object* v_val_3250_; lean_object* v_snd_3251_; lean_object* v___x_3252_; lean_object* v___y_3253_; uint8_t v___y_3254_; 
lean_dec(v_stx_3214_);
v_val_3250_ = lean_ctor_get(v___y_3248_, 0);
lean_inc(v_val_3250_);
lean_dec_ref_known(v___y_3248_, 1);
v_snd_3251_ = lean_ctor_get(v_val_3250_, 1);
lean_inc(v_snd_3251_);
lean_dec(v_val_3250_);
v___x_3252_ = lean_alloc_closure((void*)(l_liftExcept___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__1___boxed), 4, 2);
lean_closure_set(v___x_3252_, 0, lean_box(0));
lean_closure_set(v___x_3252_, 1, v_snd_3251_);
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2___redArg(v___x_3252_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v___x_3247_, v_a_3221_);
v___y_3253_ = _res.v0;
v___y_3254_ = _res.v1;
}
lean_dec_ref_known(v___x_3247_, 3);
if (v___y_3254_ == 0)
{
v_stx_3214_ = v___y_3253_;
goto _start;
}
else
{
uint8_t v_tag_3257_; 
v_tag_3257_ = 1;
struct lean_results_1 _res = {v___y_3253_, v_tag_3257_};
return _res;
}
}
else
{
lean_object* v___y_3258_; uint8_t v___y_3259_; 
lean_dec(v___y_3248_);
lean_dec_ref_known(v___x_3247_, 3);
lean_inc(v_stx_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_expandNestedActions___redArg(v_stx_3214_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_3258_ = _res.v0;
v___y_3259_ = _res.v1;
}
if (v___y_3259_ == 0)
{
lean_object* v_fst_3260_; lean_object* v_snd_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_5403_; 
v_fst_3260_ = lean_ctor_get(v___y_3258_, 0);
v_snd_3261_ = lean_ctor_get(v___y_3258_, 1);
v_isSharedCheck_5403_ = !lean_is_exclusive(v___y_3258_);
if (v_isSharedCheck_5403_ == 0)
{
v___x_3263_ = v___y_3258_;
v_isShared_3264_ = v_isSharedCheck_5403_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_snd_3261_);
lean_inc(v_fst_3260_);
lean_dec(v___y_3258_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_5403_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v___x_3265_; lean_object* v___x_3266_; lean_object* v___y_3268_; lean_object* v___y_3269_; lean_object* v___y_3270_; lean_object* v___y_3271_; lean_object* v___y_3272_; lean_object* v___y_3273_; lean_object* v___y_3274_; lean_object* v___y_3275_; lean_object* v___y_3276_; uint8_t v___x_3282_; 
v___x_3265_ = lean_array_get_size(v_fst_3260_);
v___x_3266_ = lean_unsigned_to_nat(0u);
v___x_3282_ = lean_nat_dec_eq(v___x_3265_, v___x_3266_);
if (v___x_3282_ == 0)
{
lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; uint8_t v___x_3286_; 
lean_del_object(v___x_3263_);
lean_dec(v_stx_3214_);
v___x_3283_ = l_Lean_Elab_Do_ControlInfo_pure;
v___x_3284_ = lean_array_push(v_fst_3260_, v_snd_3261_);
v___x_3285_ = lean_array_get_size(v___x_3284_);
v___x_3286_ = lean_nat_dec_lt(v___x_3266_, v___x_3285_);
if (v___x_3286_ == 0)
{
uint8_t v_tag_3287_; 
lean_dec_ref(v___x_3284_);
v_tag_3287_ = 0;
struct lean_results_1 _res = {v___x_3283_, v_tag_3287_};
return _res;
}
else
{
size_t v___x_3288_; size_t v___x_3289_; lean_object* v___y_3290_; uint8_t v___y_3291_; 
v___x_3288_ = ((size_t)0ULL);
v___x_3289_ = lean_usize_of_nat(v___x_3285_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__3(v___x_3284_, v___x_3288_, v___x_3289_, v___x_3283_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_3290_ = _res.v0;
v___y_3291_ = _res.v1;
}
lean_dec_ref(v___x_3284_);
struct lean_results_1 _res = {v___y_3290_, v___y_3291_};
return _res;
}
}
else
{
lean_object* v___y_3293_; lean_object* v___y_3294_; lean_object* v___y_3295_; lean_object* v___y_3296_; lean_object* v___y_3297_; lean_object* v___y_3298_; lean_object* v___y_3299_; lean_object* v___y_3353_; lean_object* v___y_3354_; lean_object* v___y_3355_; lean_object* v___y_3356_; lean_object* v___y_3357_; lean_object* v___y_3358_; lean_object* v___y_3359_; lean_object* v___x_3438_; uint8_t v___x_3439_; 
lean_dec(v_snd_3261_);
lean_dec(v_fst_3260_);
v___x_3438_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__13));
lean_inc(v_stx_3214_);
v___x_3439_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3438_);
if (v___x_3439_ == 0)
{
lean_object* v___x_3440_; uint8_t v___x_3441_; 
v___x_3440_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__15));
lean_inc(v_stx_3214_);
v___x_3441_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3440_);
if (v___x_3441_ == 0)
{
lean_object* v___x_3446_; uint8_t v___x_3447_; 
v___x_3446_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__17));
lean_inc(v_stx_3214_);
v___x_3447_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3446_);
if (v___x_3447_ == 0)
{
lean_object* v___x_3448_; uint8_t v___x_3449_; 
v___x_3448_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__19));
lean_inc(v_stx_3214_);
v___x_3449_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3448_);
if (v___x_3449_ == 0)
{
lean_object* v___x_3450_; uint8_t v___x_3451_; 
v___x_3450_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__21));
lean_inc(v_stx_3214_);
v___x_3451_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3450_);
if (v___x_3451_ == 0)
{
lean_object* v___x_3452_; uint8_t v___x_3453_; 
v___x_3452_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__23));
lean_inc(v_stx_3214_);
v___x_3453_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3452_);
if (v___x_3453_ == 0)
{
lean_object* v___x_3454_; uint8_t v___x_3455_; 
v___x_3454_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__25));
lean_inc(v_stx_3214_);
v___x_3455_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3454_);
if (v___x_3455_ == 0)
{
lean_object* v___x_3456_; uint8_t v___x_3457_; 
v___x_3456_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__27));
lean_inc(v_stx_3214_);
v___x_3457_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3456_);
if (v___x_3457_ == 0)
{
lean_object* v___x_3458_; uint8_t v___x_3459_; lean_object* v___y_3461_; lean_object* v___y_3462_; lean_object* v___y_3463_; lean_object* v___y_3464_; lean_object* v___y_3465_; lean_object* v___y_3466_; lean_object* v___y_3467_; 
v___x_3458_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__29));
lean_inc(v_stx_3214_);
v___x_3459_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3458_);
if (v___x_3459_ == 0)
{
lean_object* v___x_3510_; uint8_t v___x_3511_; 
v___x_3510_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__31));
lean_inc(v_stx_3214_);
v___x_3511_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3510_);
if (v___x_3511_ == 0)
{
lean_object* v___x_3512_; uint8_t v___x_3513_; 
v___x_3512_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__33));
lean_inc(v_stx_3214_);
v___x_3513_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3512_);
if (v___x_3513_ == 0)
{
lean_object* v___x_3514_; uint8_t v___x_3515_; 
v___x_3514_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__35));
lean_inc(v_stx_3214_);
v___x_3515_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3514_);
if (v___x_3515_ == 0)
{
lean_object* v___x_3516_; uint8_t v___x_3517_; lean_object* v___y_3519_; lean_object* v___y_3520_; lean_object* v___y_3521_; lean_object* v___y_3522_; lean_object* v___y_3523_; lean_object* v___y_3524_; lean_object* v___y_3525_; 
v___x_3516_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__37));
lean_inc(v_stx_3214_);
v___x_3517_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3516_);
if (v___x_3517_ == 0)
{
lean_object* v___x_3571_; uint8_t v___x_3572_; 
v___x_3571_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__39));
lean_inc(v_stx_3214_);
v___x_3572_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3571_);
if (v___x_3572_ == 0)
{
lean_object* v___x_3573_; uint8_t v___x_3574_; 
v___x_3573_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__41));
lean_inc(v_stx_3214_);
v___x_3574_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3573_);
if (v___x_3574_ == 0)
{
lean_object* v___x_3575_; uint8_t v___x_3576_; 
v___x_3575_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__43));
lean_inc(v_stx_3214_);
v___x_3576_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3575_);
if (v___x_3576_ == 0)
{
lean_object* v___x_3577_; uint8_t v___x_3578_; lean_object* v___y_3580_; uint8_t v___y_3581_; lean_object* v___y_3582_; uint8_t v___y_3583_; 
v___x_3577_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__45));
lean_inc(v_stx_3214_);
v___x_3578_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3577_);
if (v___x_3578_ == 0)
{
lean_object* v___x_3586_; uint8_t v___x_3587_; 
lean_del_object(v___x_3263_);
v___x_3586_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__47));
lean_inc(v_stx_3214_);
v___x_3587_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3586_);
if (v___x_3587_ == 0)
{
lean_object* v___x_3588_; uint8_t v___x_3589_; 
v___x_3588_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__49));
lean_inc(v_stx_3214_);
v___x_3589_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3588_);
if (v___x_3589_ == 0)
{
lean_object* v___x_3590_; uint8_t v___x_3591_; 
v___x_3590_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__52));
lean_inc(v_stx_3214_);
v___x_3591_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3590_);
if (v___x_3591_ == 0)
{
lean_object* v___x_3592_; uint8_t v___x_3593_; 
v___x_3592_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__54));
lean_inc(v_stx_3214_);
v___x_3593_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3592_);
if (v___x_3593_ == 0)
{
lean_object* v___x_3594_; uint8_t v___x_3595_; 
v___x_3594_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__56));
lean_inc(v_stx_3214_);
v___x_3595_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3594_);
if (v___x_3595_ == 0)
{
lean_object* v___x_3596_; uint8_t v___x_3597_; 
v___x_3596_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__58));
lean_inc(v_stx_3214_);
v___x_3597_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3596_);
if (v___x_3597_ == 0)
{
lean_object* v___x_3598_; uint8_t v___x_3599_; 
v___x_3598_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__60));
lean_inc(v_stx_3214_);
v___x_3599_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3598_);
if (v___x_3599_ == 0)
{
lean_object* v___x_3600_; uint8_t v___x_3601_; 
v___x_3600_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__62));
lean_inc(v_stx_3214_);
v___x_3601_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3600_);
if (v___x_3601_ == 0)
{
lean_object* v___x_3602_; uint8_t v___x_3603_; 
v___x_3602_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__64));
lean_inc(v_stx_3214_);
v___x_3603_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3602_);
if (v___x_3603_ == 0)
{
lean_object* v___x_3604_; uint8_t v___x_3605_; 
v___x_3604_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__66));
lean_inc(v_stx_3214_);
v___x_3605_ = l_Lean_Syntax_isOfKind(v_stx_3214_, v___x_3604_);
if (v___x_3605_ == 0)
{
lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v_env_3608_; lean_object* v___x_3609_; lean_object* v___x_3610_; lean_object* v___x_3611_; lean_object* v___y_3612_; uint8_t v___y_3613_; 
lean_inc_n(v_stx_3214_, 2);
v___x_3606_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3607_ = lean_st_ref_get(v_a_3221_);
v_env_3608_ = lean_ctor_get(v___x_3607_, 0);
lean_inc_ref(v_env_3608_);
lean_dec(v___x_3607_);
v___x_3609_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3610_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3609_, v_env_3608_, v___x_3606_);
lean_dec_ref(v_env_3608_);
v___x_3611_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3610_, v___x_3611_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_3612_ = _res.v0;
v___y_3613_ = _res.v1;
}
lean_dec(v___x_3610_);
if (v___y_3613_ == 0)
{
lean_object* v_fst_3614_; lean_object* v___x_3616_; uint8_t v_isShared_3617_; uint8_t v_isSharedCheck_3637_; 
v_fst_3614_ = lean_ctor_get(v___y_3612_, 0);
v_isSharedCheck_3637_ = !lean_is_exclusive(v___y_3612_);
if (v_isSharedCheck_3637_ == 0)
{
lean_object* v_unused_3638_; 
v_unused_3638_ = lean_ctor_get(v___y_3612_, 1);
lean_dec(v_unused_3638_);
v___x_3616_ = v___y_3612_;
v_isShared_3617_ = v_isSharedCheck_3637_;
goto v_resetjp_3615_;
}
else
{
lean_inc(v_fst_3614_);
lean_dec(v___y_3612_);
v___x_3616_ = lean_box(0);
v_isShared_3617_ = v_isSharedCheck_3637_;
goto v_resetjp_3615_;
}
v_resetjp_3615_:
{
if (!lean_is_scalar(v_fst_3614_))
{
lean_object* v_val_3635_; uint8_t v_tag_3636_; 
lean_del_object(v___x_3616_);
lean_dec(v___x_3606_);
lean_dec(v_stx_3214_);
v_val_3635_ = lean_ctor_get(v_fst_3614_, 0);
lean_inc(v_val_3635_);
lean_dec_ref_known(v_fst_3614_, 1);
v_tag_3636_ = 0;
struct lean_results_1 _res = {v_val_3635_, v_tag_3636_};
return _res;
}
else
{
lean_object* v___x_3618_; lean_object* v___x_3619_; lean_object* v___x_3621_; 
v___x_3618_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3619_ = l_Lean_MessageData_ofName(v___x_3606_);
lean_inc_ref(v___x_3619_);
if (v_isShared_3617_ == 0)
{
lean_ctor_set_tag(v___x_3616_, 8);
lean_ctor_set(v___x_3616_, 1, v___x_3619_);
lean_ctor_set(v___x_3616_, 0, v___x_3618_);
v___x_3621_ = v___x_3616_;
goto v_reusejp_3620_;
}
else
{
lean_object* v_reuseFailAlloc_3634_; 
v_reuseFailAlloc_3634_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3634_, 0, v___x_3618_);
lean_ctor_set(v_reuseFailAlloc_3634_, 1, v___x_3619_);
v___x_3621_ = v_reuseFailAlloc_3634_;
goto v_reusejp_3620_;
}
v_reusejp_3620_:
{
lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; 
v___x_3622_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3623_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3623_, 0, v___x_3621_);
lean_ctor_set(v___x_3623_, 1, v___x_3622_);
v___x_3624_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3625_ = l_Lean_indentD(v___x_3624_);
v___x_3626_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3626_, 0, v___x_3623_);
lean_ctor_set(v___x_3626_, 1, v___x_3625_);
v___x_3627_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3628_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3628_, 0, v___x_3626_);
lean_ctor_set(v___x_3628_, 1, v___x_3627_);
v___x_3629_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3629_, 0, v___x_3628_);
lean_ctor_set(v___x_3629_, 1, v___x_3619_);
v___x_3630_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3631_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3631_, 0, v___x_3629_);
lean_ctor_set(v___x_3631_, 1, v___x_3630_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3631_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_3639_; 
lean_dec(v___x_3606_);
lean_dec(v_stx_3214_);
v_tag_3639_ = 1;
struct lean_results_1 _res = {v___y_3612_, v_tag_3639_};
return _res;
}
}
else
{
lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; lean_object* v___y_3644_; lean_object* v___x_3652_; lean_object* v___x_3653_; lean_object* v___x_3654_; 
v___x_3640_ = lean_unsigned_to_nat(1u);
v___x_3641_ = lean_unsigned_to_nat(5u);
v___x_3642_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3641_);
v___x_3652_ = lean_unsigned_to_nat(6u);
v___x_3653_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3652_);
lean_dec(v_stx_3214_);
v___x_3654_ = l_Lean_Syntax_getOptional_x3f(v___x_3653_);
lean_dec(v___x_3653_);
if (!lean_is_scalar(v___x_3654_))
{
lean_object* v_val_3656_; lean_object* v___x_3658_; uint8_t v_isShared_3659_; uint8_t v_isSharedCheck_3663_; 
v_val_3656_ = lean_ctor_get(v___x_3654_, 0);
v_isSharedCheck_3663_ = !lean_is_exclusive(v___x_3654_);
if (v_isSharedCheck_3663_ == 0)
{
v___x_3658_ = v___x_3654_;
v_isShared_3659_ = v_isSharedCheck_3663_;
goto v_resetjp_3657_;
}
else
{
lean_inc(v_val_3656_);
lean_dec(v___x_3654_);
v___x_3658_ = lean_box(0);
v_isShared_3659_ = v_isSharedCheck_3663_;
goto v_resetjp_3657_;
}
v_resetjp_3657_:
{
lean_object* v___x_3661_; 
if (v_isShared_3659_ == 0)
{
v___x_3661_ = v___x_3658_;
goto v_reusejp_3660_;
}
else
{
lean_object* v_reuseFailAlloc_3662_; 
v_reuseFailAlloc_3662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3662_, 0, v_val_3656_);
v___x_3661_ = v_reuseFailAlloc_3662_;
goto v_reusejp_3660_;
}
v_reusejp_3660_:
{
v___y_3644_ = v___x_3661_;
goto v___jp_3643_;
}
}
}
else
{
lean_object* v___x_3655_; 
v___x_3655_ = lean_box(0);
v___y_3644_ = v___x_3655_;
goto v___jp_3643_;
}
v___jp_3643_:
{
lean_object* v___y_3645_; uint8_t v___y_3646_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_3642_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_3645_ = _res.v0;
v___y_3646_ = _res.v1;
}
if (v___y_3646_ == 0)
{
if (!lean_is_scalar(v___y_3644_))
{
lean_object* v_val_3649_; lean_object* v___y_3650_; uint8_t v___y_3651_; 
v_val_3649_ = lean_ctor_get(v___y_3644_, 0);
lean_inc(v_val_3649_);
lean_dec_ref_known(v___y_3644_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v_val_3649_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_3650_ = _res.v0;
v___y_3651_ = _res.v1;
}
if (v___y_3651_ == 0)
{
v___y_3224_ = v___y_3645_;
v_bodyInfo_3225_ = v___y_3650_;
goto v___jp_3223_;
}
else
{
lean_dec(v___y_3645_);
struct lean_results_1 _res = {v___y_3650_, v___y_3651_};
return _res;
}
}
else
{
lean_object* v___x_3647_; lean_object* v___x_3648_; 
v___x_3647_ = l_Lean_NameSet_empty;
v___x_3648_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_3648_, 0, v___x_3640_);
lean_ctor_set(v___x_3648_, 1, v___x_3647_);
lean_ctor_set_uint8(v___x_3648_, sizeof(void*)*2, v___x_3603_);
lean_ctor_set_uint8(v___x_3648_, sizeof(void*)*2 + 1, v___x_3603_);
lean_ctor_set_uint8(v___x_3648_, sizeof(void*)*2 + 2, v___x_3603_);
lean_ctor_set_uint8(v___x_3648_, sizeof(void*)*2 + 3, v___x_3603_);
v___y_3224_ = v___y_3645_;
v_bodyInfo_3225_ = v___x_3648_;
goto v___jp_3223_;
}
}
else
{
lean_dec(v___y_3644_);
struct lean_results_1 _res = {v___y_3645_, v___y_3646_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___y_3668_; lean_object* v___x_3676_; lean_object* v___x_3677_; lean_object* v___x_3678_; 
v___x_3664_ = lean_unsigned_to_nat(1u);
v___x_3665_ = lean_unsigned_to_nat(5u);
v___x_3666_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3665_);
v___x_3676_ = lean_unsigned_to_nat(6u);
v___x_3677_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3676_);
lean_dec(v_stx_3214_);
v___x_3678_ = l_Lean_Syntax_getOptional_x3f(v___x_3677_);
lean_dec(v___x_3677_);
if (!lean_is_scalar(v___x_3678_))
{
lean_object* v_val_3680_; lean_object* v___x_3682_; uint8_t v_isShared_3683_; uint8_t v_isSharedCheck_3687_; 
v_val_3680_ = lean_ctor_get(v___x_3678_, 0);
v_isSharedCheck_3687_ = !lean_is_exclusive(v___x_3678_);
if (v_isSharedCheck_3687_ == 0)
{
v___x_3682_ = v___x_3678_;
v_isShared_3683_ = v_isSharedCheck_3687_;
goto v_resetjp_3681_;
}
else
{
lean_inc(v_val_3680_);
lean_dec(v___x_3678_);
v___x_3682_ = lean_box(0);
v_isShared_3683_ = v_isSharedCheck_3687_;
goto v_resetjp_3681_;
}
v_resetjp_3681_:
{
lean_object* v___x_3685_; 
if (v_isShared_3683_ == 0)
{
v___x_3685_ = v___x_3682_;
goto v_reusejp_3684_;
}
else
{
lean_object* v_reuseFailAlloc_3686_; 
v_reuseFailAlloc_3686_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3686_, 0, v_val_3680_);
v___x_3685_ = v_reuseFailAlloc_3686_;
goto v_reusejp_3684_;
}
v_reusejp_3684_:
{
v___y_3668_ = v___x_3685_;
goto v___jp_3667_;
}
}
}
else
{
lean_object* v___x_3679_; 
v___x_3679_ = lean_box(0);
v___y_3668_ = v___x_3679_;
goto v___jp_3667_;
}
v___jp_3667_:
{
lean_object* v___y_3669_; uint8_t v___y_3670_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_3666_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_3669_ = _res.v0;
v___y_3670_ = _res.v1;
}
if (v___y_3670_ == 0)
{
if (!lean_is_scalar(v___y_3668_))
{
lean_object* v_val_3673_; lean_object* v___y_3674_; uint8_t v___y_3675_; 
v_val_3673_ = lean_ctor_get(v___y_3668_, 0);
lean_inc(v_val_3673_);
lean_dec_ref_known(v___y_3668_, 1);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v_val_3673_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_3674_ = _res.v0;
v___y_3675_ = _res.v1;
}
if (v___y_3675_ == 0)
{
v___y_3232_ = v___y_3669_;
v_bodyInfo_3233_ = v___y_3674_;
goto v___jp_3231_;
}
else
{
lean_dec(v___y_3669_);
struct lean_results_1 _res = {v___y_3674_, v___y_3675_};
return _res;
}
}
else
{
lean_object* v___x_3671_; lean_object* v___x_3672_; 
v___x_3671_ = l_Lean_NameSet_empty;
v___x_3672_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_3672_, 0, v___x_3664_);
lean_ctor_set(v___x_3672_, 1, v___x_3671_);
lean_ctor_set_uint8(v___x_3672_, sizeof(void*)*2, v___x_3601_);
lean_ctor_set_uint8(v___x_3672_, sizeof(void*)*2 + 1, v___x_3601_);
lean_ctor_set_uint8(v___x_3672_, sizeof(void*)*2 + 2, v___x_3601_);
lean_ctor_set_uint8(v___x_3672_, sizeof(void*)*2 + 3, v___x_3601_);
v___y_3232_ = v___y_3669_;
v_bodyInfo_3233_ = v___x_3672_;
goto v___jp_3231_;
}
}
else
{
lean_dec(v___y_3668_);
struct lean_results_1 _res = {v___y_3669_, v___y_3670_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3688_; lean_object* v___y_3690_; lean_object* v___y_3691_; lean_object* v___y_3692_; lean_object* v___y_3693_; lean_object* v___y_3694_; lean_object* v___y_3695_; lean_object* v___y_3696_; lean_object* v___x_3856_; uint8_t v___x_3857_; 
v___x_3688_ = lean_unsigned_to_nat(1u);
v___x_3856_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3688_);
v___x_3857_ = l_Lean_Syntax_isNone(v___x_3856_);
if (v___x_3857_ == 0)
{
lean_object* v___x_3858_; uint8_t v___x_3859_; 
v___x_3858_ = lean_unsigned_to_nat(5u);
v___x_3859_ = l_Lean_Syntax_matchesNull(v___x_3856_, v___x_3858_);
if (v___x_3859_ == 0)
{
lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v_env_3862_; lean_object* v___x_3863_; lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___y_3866_; uint8_t v___y_3867_; 
lean_inc_n(v_stx_3214_, 2);
v___x_3860_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3861_ = lean_st_ref_get(v_a_3221_);
v_env_3862_ = lean_ctor_get(v___x_3861_, 0);
lean_inc_ref(v_env_3862_);
lean_dec(v___x_3861_);
v___x_3863_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3864_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3863_, v_env_3862_, v___x_3860_);
lean_dec_ref(v_env_3862_);
v___x_3865_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3864_, v___x_3865_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_3866_ = _res.v0;
v___y_3867_ = _res.v1;
}
lean_dec(v___x_3864_);
if (v___y_3867_ == 0)
{
lean_object* v_fst_3868_; lean_object* v___x_3870_; uint8_t v_isShared_3871_; uint8_t v_isSharedCheck_3891_; 
v_fst_3868_ = lean_ctor_get(v___y_3866_, 0);
v_isSharedCheck_3891_ = !lean_is_exclusive(v___y_3866_);
if (v_isSharedCheck_3891_ == 0)
{
lean_object* v_unused_3892_; 
v_unused_3892_ = lean_ctor_get(v___y_3866_, 1);
lean_dec(v_unused_3892_);
v___x_3870_ = v___y_3866_;
v_isShared_3871_ = v_isSharedCheck_3891_;
goto v_resetjp_3869_;
}
else
{
lean_inc(v_fst_3868_);
lean_dec(v___y_3866_);
v___x_3870_ = lean_box(0);
v_isShared_3871_ = v_isSharedCheck_3891_;
goto v_resetjp_3869_;
}
v_resetjp_3869_:
{
if (!lean_is_scalar(v_fst_3868_))
{
lean_object* v_val_3889_; uint8_t v_tag_3890_; 
lean_del_object(v___x_3870_);
lean_dec(v___x_3860_);
lean_dec(v_stx_3214_);
v_val_3889_ = lean_ctor_get(v_fst_3868_, 0);
lean_inc(v_val_3889_);
lean_dec_ref_known(v_fst_3868_, 1);
v_tag_3890_ = 0;
struct lean_results_1 _res = {v_val_3889_, v_tag_3890_};
return _res;
}
else
{
lean_object* v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3875_; 
v___x_3872_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3873_ = l_Lean_MessageData_ofName(v___x_3860_);
lean_inc_ref(v___x_3873_);
if (v_isShared_3871_ == 0)
{
lean_ctor_set_tag(v___x_3870_, 8);
lean_ctor_set(v___x_3870_, 1, v___x_3873_);
lean_ctor_set(v___x_3870_, 0, v___x_3872_);
v___x_3875_ = v___x_3870_;
goto v_reusejp_3874_;
}
else
{
lean_object* v_reuseFailAlloc_3888_; 
v_reuseFailAlloc_3888_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3888_, 0, v___x_3872_);
lean_ctor_set(v_reuseFailAlloc_3888_, 1, v___x_3873_);
v___x_3875_ = v_reuseFailAlloc_3888_;
goto v_reusejp_3874_;
}
v_reusejp_3874_:
{
lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; lean_object* v___x_3885_; 
v___x_3876_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3877_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3877_, 0, v___x_3875_);
lean_ctor_set(v___x_3877_, 1, v___x_3876_);
v___x_3878_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3879_ = l_Lean_indentD(v___x_3878_);
v___x_3880_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3880_, 0, v___x_3877_);
lean_ctor_set(v___x_3880_, 1, v___x_3879_);
v___x_3881_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3882_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3882_, 0, v___x_3880_);
lean_ctor_set(v___x_3882_, 1, v___x_3881_);
v___x_3883_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3883_, 0, v___x_3882_);
lean_ctor_set(v___x_3883_, 1, v___x_3873_);
v___x_3884_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3885_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3885_, 0, v___x_3883_);
lean_ctor_set(v___x_3885_, 1, v___x_3884_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3885_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_3893_; 
lean_dec(v___x_3860_);
lean_dec(v_stx_3214_);
v_tag_3893_ = 1;
struct lean_results_1 _res = {v___y_3866_, v_tag_3893_};
return _res;
}
}
else
{
v___y_3690_ = v_a_3215_;
v___y_3691_ = v_a_3216_;
v___y_3692_ = v_a_3217_;
v___y_3693_ = v_a_3218_;
v___y_3694_ = v_a_3219_;
v___y_3695_ = v_a_3220_;
v___y_3696_ = v_a_3221_;
goto v___jp_3689_;
}
}
else
{
lean_dec(v___x_3856_);
v___y_3690_ = v_a_3215_;
v___y_3691_ = v_a_3216_;
v___y_3692_ = v_a_3217_;
v___y_3693_ = v_a_3218_;
v___y_3694_ = v_a_3219_;
v___y_3695_ = v_a_3220_;
v___y_3696_ = v_a_3221_;
goto v___jp_3689_;
}
v___jp_3689_:
{
lean_object* v___x_3697_; lean_object* v___x_3698_; lean_object* v___x_3699_; uint8_t v___x_3700_; 
v___x_3697_ = lean_unsigned_to_nat(4u);
v___x_3698_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3697_);
v___x_3699_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__68));
lean_inc(v___x_3698_);
v___x_3700_ = l_Lean_Syntax_isOfKind(v___x_3698_, v___x_3699_);
if (v___x_3700_ == 0)
{
lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v_env_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___y_3707_; uint8_t v___y_3708_; 
lean_dec(v___x_3698_);
lean_inc_n(v_stx_3214_, 2);
v___x_3701_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3702_ = lean_st_ref_get(v___y_3696_);
v_env_3703_ = lean_ctor_get(v___x_3702_, 0);
lean_inc_ref(v_env_3703_);
lean_dec(v___x_3702_);
v___x_3704_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3705_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3704_, v_env_3703_, v___x_3701_);
lean_dec_ref(v_env_3703_);
v___x_3706_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3705_, v___x_3706_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
v___y_3707_ = _res.v0;
v___y_3708_ = _res.v1;
}
lean_dec(v___x_3705_);
if (v___y_3708_ == 0)
{
lean_object* v_fst_3709_; lean_object* v___x_3711_; uint8_t v_isShared_3712_; uint8_t v_isSharedCheck_3732_; 
v_fst_3709_ = lean_ctor_get(v___y_3707_, 0);
v_isSharedCheck_3732_ = !lean_is_exclusive(v___y_3707_);
if (v_isSharedCheck_3732_ == 0)
{
lean_object* v_unused_3733_; 
v_unused_3733_ = lean_ctor_get(v___y_3707_, 1);
lean_dec(v_unused_3733_);
v___x_3711_ = v___y_3707_;
v_isShared_3712_ = v_isSharedCheck_3732_;
goto v_resetjp_3710_;
}
else
{
lean_inc(v_fst_3709_);
lean_dec(v___y_3707_);
v___x_3711_ = lean_box(0);
v_isShared_3712_ = v_isSharedCheck_3732_;
goto v_resetjp_3710_;
}
v_resetjp_3710_:
{
if (!lean_is_scalar(v_fst_3709_))
{
lean_object* v_val_3730_; uint8_t v_tag_3731_; 
lean_del_object(v___x_3711_);
lean_dec(v___x_3701_);
lean_dec(v_stx_3214_);
v_val_3730_ = lean_ctor_get(v_fst_3709_, 0);
lean_inc(v_val_3730_);
lean_dec_ref_known(v_fst_3709_, 1);
v_tag_3731_ = 0;
struct lean_results_1 _res = {v_val_3730_, v_tag_3731_};
return _res;
}
else
{
lean_object* v___x_3713_; lean_object* v___x_3714_; lean_object* v___x_3716_; 
v___x_3713_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3714_ = l_Lean_MessageData_ofName(v___x_3701_);
lean_inc_ref(v___x_3714_);
if (v_isShared_3712_ == 0)
{
lean_ctor_set_tag(v___x_3711_, 8);
lean_ctor_set(v___x_3711_, 1, v___x_3714_);
lean_ctor_set(v___x_3711_, 0, v___x_3713_);
v___x_3716_ = v___x_3711_;
goto v_reusejp_3715_;
}
else
{
lean_object* v_reuseFailAlloc_3729_; 
v_reuseFailAlloc_3729_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3729_, 0, v___x_3713_);
lean_ctor_set(v_reuseFailAlloc_3729_, 1, v___x_3714_);
v___x_3716_ = v_reuseFailAlloc_3729_;
goto v_reusejp_3715_;
}
v_reusejp_3715_:
{
lean_object* v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___x_3722_; lean_object* v___x_3723_; lean_object* v___x_3724_; lean_object* v___x_3725_; lean_object* v___x_3726_; 
v___x_3717_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3718_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3718_, 0, v___x_3716_);
lean_ctor_set(v___x_3718_, 1, v___x_3717_);
v___x_3719_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3720_ = l_Lean_indentD(v___x_3719_);
v___x_3721_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3721_, 0, v___x_3718_);
lean_ctor_set(v___x_3721_, 1, v___x_3720_);
v___x_3722_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3723_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3723_, 0, v___x_3721_);
lean_ctor_set(v___x_3723_, 1, v___x_3722_);
v___x_3724_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3724_, 0, v___x_3723_);
lean_ctor_set(v___x_3724_, 1, v___x_3714_);
v___x_3725_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3726_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3726_, 0, v___x_3724_);
lean_ctor_set(v___x_3726_, 1, v___x_3725_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3726_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
}
}
}
}
else
{
uint8_t v_tag_3734_; 
lean_dec(v___x_3701_);
lean_dec(v_stx_3214_);
v_tag_3734_ = 1;
struct lean_results_1 _res = {v___y_3707_, v_tag_3734_};
return _res;
}
}
else
{
lean_object* v___x_3735_; lean_object* v___x_3736_; size_t v_sz_3737_; size_t v___x_3738_; lean_object* v___x_3739_; 
v___x_3735_ = l_Lean_Syntax_getArg(v___x_3698_, v___x_3266_);
v___x_3736_ = l_Lean_Syntax_getArgs(v___x_3735_);
lean_dec(v___x_3735_);
v_sz_3737_ = lean_array_size(v___x_3736_);
v___x_3738_ = ((size_t)0ULL);
v___x_3739_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__6(v_sz_3737_, v___x_3738_, v___x_3736_);
if (!lean_is_scalar(v___x_3739_))
{
lean_object* v_val_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; uint8_t v___x_3777_; 
v_val_3774_ = lean_ctor_get(v___x_3739_, 0);
lean_inc(v_val_3774_);
lean_dec_ref_known(v___x_3739_, 1);
v___x_3775_ = l_Lean_Syntax_getArg(v___x_3698_, v___x_3688_);
lean_dec(v___x_3698_);
v___x_3776_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__70));
lean_inc(v___x_3775_);
v___x_3777_ = l_Lean_Syntax_isOfKind(v___x_3775_, v___x_3776_);
if (v___x_3777_ == 0)
{
lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v_env_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; lean_object* v___y_3784_; uint8_t v___y_3785_; 
lean_dec(v___x_3775_);
lean_dec(v_val_3774_);
lean_inc_n(v_stx_3214_, 2);
v___x_3778_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3779_ = lean_st_ref_get(v___y_3696_);
v_env_3780_ = lean_ctor_get(v___x_3779_, 0);
lean_inc_ref(v_env_3780_);
lean_dec(v___x_3779_);
v___x_3781_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3782_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3781_, v_env_3780_, v___x_3778_);
lean_dec_ref(v_env_3780_);
v___x_3783_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3782_, v___x_3783_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
v___y_3784_ = _res.v0;
v___y_3785_ = _res.v1;
}
lean_dec(v___x_3782_);
if (v___y_3785_ == 0)
{
lean_object* v_fst_3786_; lean_object* v___x_3788_; uint8_t v_isShared_3789_; uint8_t v_isSharedCheck_3809_; 
v_fst_3786_ = lean_ctor_get(v___y_3784_, 0);
v_isSharedCheck_3809_ = !lean_is_exclusive(v___y_3784_);
if (v_isSharedCheck_3809_ == 0)
{
lean_object* v_unused_3810_; 
v_unused_3810_ = lean_ctor_get(v___y_3784_, 1);
lean_dec(v_unused_3810_);
v___x_3788_ = v___y_3784_;
v_isShared_3789_ = v_isSharedCheck_3809_;
goto v_resetjp_3787_;
}
else
{
lean_inc(v_fst_3786_);
lean_dec(v___y_3784_);
v___x_3788_ = lean_box(0);
v_isShared_3789_ = v_isSharedCheck_3809_;
goto v_resetjp_3787_;
}
v_resetjp_3787_:
{
if (!lean_is_scalar(v_fst_3786_))
{
lean_object* v_val_3807_; uint8_t v_tag_3808_; 
lean_del_object(v___x_3788_);
lean_dec(v___x_3778_);
lean_dec(v_stx_3214_);
v_val_3807_ = lean_ctor_get(v_fst_3786_, 0);
lean_inc(v_val_3807_);
lean_dec_ref_known(v_fst_3786_, 1);
v_tag_3808_ = 0;
struct lean_results_1 _res = {v_val_3807_, v_tag_3808_};
return _res;
}
else
{
lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___x_3793_; 
v___x_3790_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3791_ = l_Lean_MessageData_ofName(v___x_3778_);
lean_inc_ref(v___x_3791_);
if (v_isShared_3789_ == 0)
{
lean_ctor_set_tag(v___x_3788_, 8);
lean_ctor_set(v___x_3788_, 1, v___x_3791_);
lean_ctor_set(v___x_3788_, 0, v___x_3790_);
v___x_3793_ = v___x_3788_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3806_; 
v_reuseFailAlloc_3806_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3806_, 0, v___x_3790_);
lean_ctor_set(v_reuseFailAlloc_3806_, 1, v___x_3791_);
v___x_3793_ = v_reuseFailAlloc_3806_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
lean_object* v___x_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; 
v___x_3794_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3795_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3795_, 0, v___x_3793_);
lean_ctor_set(v___x_3795_, 1, v___x_3794_);
v___x_3796_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3797_ = l_Lean_indentD(v___x_3796_);
v___x_3798_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3798_, 0, v___x_3795_);
lean_ctor_set(v___x_3798_, 1, v___x_3797_);
v___x_3799_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3800_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3800_, 0, v___x_3798_);
lean_ctor_set(v___x_3800_, 1, v___x_3799_);
v___x_3801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3801_, 0, v___x_3800_);
lean_ctor_set(v___x_3801_, 1, v___x_3791_);
v___x_3802_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3803_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3803_, 0, v___x_3801_);
lean_ctor_set(v___x_3803_, 1, v___x_3802_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3803_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
}
}
}
}
else
{
uint8_t v_tag_3811_; 
lean_dec(v___x_3778_);
lean_dec(v_stx_3214_);
v_tag_3811_ = 1;
struct lean_results_1 _res = {v___y_3784_, v_tag_3811_};
return _res;
}
}
else
{
lean_object* v___x_3812_; lean_object* v___x_3813_; uint8_t v___x_3814_; 
v___x_3812_ = l_Lean_Syntax_getArg(v___x_3775_, v___x_3688_);
v___x_3813_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__72));
v___x_3814_ = l_Lean_Syntax_isOfKind(v___x_3812_, v___x_3813_);
if (v___x_3814_ == 0)
{
lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v_env_3817_; lean_object* v___x_3818_; lean_object* v___x_3819_; lean_object* v___x_3820_; lean_object* v___y_3821_; uint8_t v___y_3822_; 
lean_dec(v___x_3775_);
lean_dec(v_val_3774_);
lean_inc_n(v_stx_3214_, 2);
v___x_3815_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3816_ = lean_st_ref_get(v___y_3696_);
v_env_3817_ = lean_ctor_get(v___x_3816_, 0);
lean_inc_ref(v_env_3817_);
lean_dec(v___x_3816_);
v___x_3818_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3819_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3818_, v_env_3817_, v___x_3815_);
lean_dec_ref(v_env_3817_);
v___x_3820_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3819_, v___x_3820_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
v___y_3821_ = _res.v0;
v___y_3822_ = _res.v1;
}
lean_dec(v___x_3819_);
if (v___y_3822_ == 0)
{
lean_object* v_fst_3823_; lean_object* v___x_3825_; uint8_t v_isShared_3826_; uint8_t v_isSharedCheck_3846_; 
v_fst_3823_ = lean_ctor_get(v___y_3821_, 0);
v_isSharedCheck_3846_ = !lean_is_exclusive(v___y_3821_);
if (v_isSharedCheck_3846_ == 0)
{
lean_object* v_unused_3847_; 
v_unused_3847_ = lean_ctor_get(v___y_3821_, 1);
lean_dec(v_unused_3847_);
v___x_3825_ = v___y_3821_;
v_isShared_3826_ = v_isSharedCheck_3846_;
goto v_resetjp_3824_;
}
else
{
lean_inc(v_fst_3823_);
lean_dec(v___y_3821_);
v___x_3825_ = lean_box(0);
v_isShared_3826_ = v_isSharedCheck_3846_;
goto v_resetjp_3824_;
}
v_resetjp_3824_:
{
if (!lean_is_scalar(v_fst_3823_))
{
lean_object* v_val_3844_; uint8_t v_tag_3845_; 
lean_del_object(v___x_3825_);
lean_dec(v___x_3815_);
lean_dec(v_stx_3214_);
v_val_3844_ = lean_ctor_get(v_fst_3823_, 0);
lean_inc(v_val_3844_);
lean_dec_ref_known(v_fst_3823_, 1);
v_tag_3845_ = 0;
struct lean_results_1 _res = {v_val_3844_, v_tag_3845_};
return _res;
}
else
{
lean_object* v___x_3827_; lean_object* v___x_3828_; lean_object* v___x_3830_; 
v___x_3827_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3828_ = l_Lean_MessageData_ofName(v___x_3815_);
lean_inc_ref(v___x_3828_);
if (v_isShared_3826_ == 0)
{
lean_ctor_set_tag(v___x_3825_, 8);
lean_ctor_set(v___x_3825_, 1, v___x_3828_);
lean_ctor_set(v___x_3825_, 0, v___x_3827_);
v___x_3830_ = v___x_3825_;
goto v_reusejp_3829_;
}
else
{
lean_object* v_reuseFailAlloc_3843_; 
v_reuseFailAlloc_3843_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3843_, 0, v___x_3827_);
lean_ctor_set(v_reuseFailAlloc_3843_, 1, v___x_3828_);
v___x_3830_ = v_reuseFailAlloc_3843_;
goto v_reusejp_3829_;
}
v_reusejp_3829_:
{
lean_object* v___x_3831_; lean_object* v___x_3832_; lean_object* v___x_3833_; lean_object* v___x_3834_; lean_object* v___x_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; 
v___x_3831_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3832_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3832_, 0, v___x_3830_);
lean_ctor_set(v___x_3832_, 1, v___x_3831_);
v___x_3833_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3834_ = l_Lean_indentD(v___x_3833_);
v___x_3835_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3835_, 0, v___x_3832_);
lean_ctor_set(v___x_3835_, 1, v___x_3834_);
v___x_3836_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3837_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3837_, 0, v___x_3835_);
lean_ctor_set(v___x_3837_, 1, v___x_3836_);
v___x_3838_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3838_, 0, v___x_3837_);
lean_ctor_set(v___x_3838_, 1, v___x_3828_);
v___x_3839_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3840_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3840_, 0, v___x_3838_);
lean_ctor_set(v___x_3840_, 1, v___x_3839_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3840_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
}
}
}
}
else
{
uint8_t v_tag_3848_; 
lean_dec(v___x_3815_);
lean_dec(v_stx_3214_);
v_tag_3848_ = 1;
struct lean_results_1 _res = {v___y_3821_, v_tag_3848_};
return _res;
}
}
else
{
lean_object* v___x_3849_; lean_object* v___x_3850_; lean_object* v___y_3851_; uint8_t v___y_3852_; 
lean_dec(v_stx_3214_);
v___x_3849_ = lean_unsigned_to_nat(3u);
v___x_3850_ = l_Lean_Syntax_getArg(v___x_3775_, v___x_3849_);
lean_dec(v___x_3775_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_3850_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
v___y_3851_ = _res.v0;
v___y_3852_ = _res.v1;
}
if (v___y_3852_ == 0)
{
size_t v_sz_3853_; lean_object* v___y_3854_; uint8_t v___y_3855_; 
v_sz_3853_ = lean_array_size(v_val_3774_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__7(v_val_3774_, v_sz_3853_, v___x_3738_, v___y_3851_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
v___y_3854_ = _res.v0;
v___y_3855_ = _res.v1;
}
lean_dec(v_val_3774_);
struct lean_results_1 _res = {v___y_3854_, v___y_3855_};
return _res;
}
else
{
lean_dec(v_val_3774_);
struct lean_results_1 _res = {v___y_3851_, v___y_3852_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v_env_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___y_3746_; uint8_t v___y_3747_; 
lean_dec(v___x_3698_);
lean_inc_n(v_stx_3214_, 2);
v___x_3740_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3741_ = lean_st_ref_get(v___y_3696_);
v_env_3742_ = lean_ctor_get(v___x_3741_, 0);
lean_inc_ref(v_env_3742_);
lean_dec(v___x_3741_);
v___x_3743_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3744_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3743_, v_env_3742_, v___x_3740_);
lean_dec_ref(v_env_3742_);
v___x_3745_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3744_, v___x_3745_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
v___y_3746_ = _res.v0;
v___y_3747_ = _res.v1;
}
lean_dec(v___x_3744_);
if (v___y_3747_ == 0)
{
lean_object* v_fst_3748_; lean_object* v___x_3750_; uint8_t v_isShared_3751_; uint8_t v_isSharedCheck_3771_; 
v_fst_3748_ = lean_ctor_get(v___y_3746_, 0);
v_isSharedCheck_3771_ = !lean_is_exclusive(v___y_3746_);
if (v_isSharedCheck_3771_ == 0)
{
lean_object* v_unused_3772_; 
v_unused_3772_ = lean_ctor_get(v___y_3746_, 1);
lean_dec(v_unused_3772_);
v___x_3750_ = v___y_3746_;
v_isShared_3751_ = v_isSharedCheck_3771_;
goto v_resetjp_3749_;
}
else
{
lean_inc(v_fst_3748_);
lean_dec(v___y_3746_);
v___x_3750_ = lean_box(0);
v_isShared_3751_ = v_isSharedCheck_3771_;
goto v_resetjp_3749_;
}
v_resetjp_3749_:
{
if (!lean_is_scalar(v_fst_3748_))
{
lean_object* v_val_3769_; uint8_t v_tag_3770_; 
lean_del_object(v___x_3750_);
lean_dec(v___x_3740_);
lean_dec(v_stx_3214_);
v_val_3769_ = lean_ctor_get(v_fst_3748_, 0);
lean_inc(v_val_3769_);
lean_dec_ref_known(v_fst_3748_, 1);
v_tag_3770_ = 0;
struct lean_results_1 _res = {v_val_3769_, v_tag_3770_};
return _res;
}
else
{
lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3755_; 
v___x_3752_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3753_ = l_Lean_MessageData_ofName(v___x_3740_);
lean_inc_ref(v___x_3753_);
if (v_isShared_3751_ == 0)
{
lean_ctor_set_tag(v___x_3750_, 8);
lean_ctor_set(v___x_3750_, 1, v___x_3753_);
lean_ctor_set(v___x_3750_, 0, v___x_3752_);
v___x_3755_ = v___x_3750_;
goto v_reusejp_3754_;
}
else
{
lean_object* v_reuseFailAlloc_3768_; 
v_reuseFailAlloc_3768_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3768_, 0, v___x_3752_);
lean_ctor_set(v_reuseFailAlloc_3768_, 1, v___x_3753_);
v___x_3755_ = v_reuseFailAlloc_3768_;
goto v_reusejp_3754_;
}
v_reusejp_3754_:
{
lean_object* v___x_3756_; lean_object* v___x_3757_; lean_object* v___x_3758_; lean_object* v___x_3759_; lean_object* v___x_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; 
v___x_3756_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3757_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3757_, 0, v___x_3755_);
lean_ctor_set(v___x_3757_, 1, v___x_3756_);
v___x_3758_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3759_ = l_Lean_indentD(v___x_3758_);
v___x_3760_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3760_, 0, v___x_3757_);
lean_ctor_set(v___x_3760_, 1, v___x_3759_);
v___x_3761_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3762_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3762_, 0, v___x_3760_);
lean_ctor_set(v___x_3762_, 1, v___x_3761_);
v___x_3763_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3763_, 0, v___x_3762_);
lean_ctor_set(v___x_3763_, 1, v___x_3753_);
v___x_3764_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3765_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3765_, 0, v___x_3763_);
lean_ctor_set(v___x_3765_, 1, v___x_3764_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3765_, v___y_3693_, v___y_3694_, v___y_3695_, v___y_3696_);
}
}
}
}
else
{
uint8_t v_tag_3773_; 
lean_dec(v___x_3740_);
lean_dec(v_stx_3214_);
v_tag_3773_ = 1;
struct lean_results_1 _res = {v___y_3746_, v_tag_3773_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_3894_; uint8_t v_tag_3895_; 
lean_dec(v_stx_3214_);
v___x_3894_ = l_Lean_Elab_Do_ControlInfo_pure;
v_tag_3895_ = 0;
struct lean_results_1 _res = {v___x_3894_, v_tag_3895_};
return _res;
}
}
else
{
lean_object* v___x_3896_; uint8_t v_tag_3897_; 
lean_dec(v_stx_3214_);
v___x_3896_ = l_Lean_Elab_Do_ControlInfo_pure;
v_tag_3897_ = 0;
struct lean_results_1 _res = {v___x_3896_, v_tag_3897_};
return _res;
}
}
else
{
lean_object* v___x_3898_; uint8_t v_tag_3899_; 
lean_dec(v_stx_3214_);
v___x_3898_ = l_Lean_Elab_Do_ControlInfo_pure;
v_tag_3899_ = 0;
struct lean_results_1 _res = {v___x_3898_, v_tag_3899_};
return _res;
}
}
else
{
lean_object* v___x_3900_; uint8_t v_tag_3901_; 
lean_dec(v_stx_3214_);
v___x_3900_ = l_Lean_Elab_Do_ControlInfo_pure;
v_tag_3901_ = 0;
struct lean_results_1 _res = {v___x_3900_, v_tag_3901_};
return _res;
}
}
else
{
lean_object* v___x_3902_; uint8_t v_tag_3903_; 
lean_dec(v_stx_3214_);
v___x_3902_ = l_Lean_Elab_Do_ControlInfo_pure;
v_tag_3903_ = 0;
struct lean_results_1 _res = {v___x_3902_, v_tag_3903_};
return _res;
}
}
else
{
lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; size_t v_sz_3907_; size_t v___x_3908_; lean_object* v___x_3909_; 
v___x_3904_ = lean_unsigned_to_nat(2u);
v___x_3905_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3904_);
v___x_3906_ = l_Lean_Syntax_getArgs(v___x_3905_);
lean_dec(v___x_3905_);
v_sz_3907_ = lean_array_size(v___x_3906_);
v___x_3908_ = ((size_t)0ULL);
v___x_3909_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__8(v_sz_3907_, v___x_3908_, v___x_3906_);
if (!lean_is_scalar(v___x_3909_))
{
lean_object* v_val_3944_; lean_object* v___x_3946_; uint8_t v_isShared_3947_; uint8_t v_isSharedCheck_4048_; 
v_val_3944_ = lean_ctor_get(v___x_3909_, 0);
v_isSharedCheck_4048_ = !lean_is_exclusive(v___x_3909_);
if (v_isSharedCheck_4048_ == 0)
{
v___x_3946_ = v___x_3909_;
v_isShared_3947_ = v_isSharedCheck_4048_;
goto v_resetjp_3945_;
}
else
{
lean_inc(v_val_3944_);
lean_dec(v___x_3909_);
v___x_3946_ = lean_box(0);
v_isShared_3947_ = v_isSharedCheck_4048_;
goto v_resetjp_3945_;
}
v_resetjp_3945_:
{
lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v_finSeq_x3f_3951_; lean_object* v___y_3952_; lean_object* v___y_3953_; lean_object* v___y_3954_; lean_object* v___y_3955_; lean_object* v___y_3956_; lean_object* v___y_3957_; lean_object* v___y_3958_; lean_object* v___x_3968_; lean_object* v___x_3969_; uint8_t v___x_3970_; 
v___x_3948_ = lean_unsigned_to_nat(1u);
v___x_3949_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3948_);
v___x_3968_ = lean_unsigned_to_nat(3u);
v___x_3969_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3968_);
v___x_3970_ = l_Lean_Syntax_isNone(v___x_3969_);
if (v___x_3970_ == 0)
{
uint8_t v___x_3971_; 
lean_inc(v___x_3969_);
v___x_3971_ = l_Lean_Syntax_matchesNull(v___x_3969_, v___x_3948_);
if (v___x_3971_ == 0)
{
lean_object* v___x_3972_; lean_object* v___x_3973_; lean_object* v_env_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___y_3978_; uint8_t v___y_3979_; 
lean_dec(v___x_3969_);
lean_dec(v___x_3949_);
lean_del_object(v___x_3946_);
lean_dec(v_val_3944_);
lean_inc_n(v_stx_3214_, 2);
v___x_3972_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3973_ = lean_st_ref_get(v_a_3221_);
v_env_3974_ = lean_ctor_get(v___x_3973_, 0);
lean_inc_ref(v_env_3974_);
lean_dec(v___x_3973_);
v___x_3975_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3976_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3975_, v_env_3974_, v___x_3972_);
lean_dec_ref(v_env_3974_);
v___x_3977_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3976_, v___x_3977_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_3978_ = _res.v0;
v___y_3979_ = _res.v1;
}
lean_dec(v___x_3976_);
if (v___y_3979_ == 0)
{
lean_object* v_fst_3980_; lean_object* v___x_3982_; uint8_t v_isShared_3983_; uint8_t v_isSharedCheck_4003_; 
v_fst_3980_ = lean_ctor_get(v___y_3978_, 0);
v_isSharedCheck_4003_ = !lean_is_exclusive(v___y_3978_);
if (v_isSharedCheck_4003_ == 0)
{
lean_object* v_unused_4004_; 
v_unused_4004_ = lean_ctor_get(v___y_3978_, 1);
lean_dec(v_unused_4004_);
v___x_3982_ = v___y_3978_;
v_isShared_3983_ = v_isSharedCheck_4003_;
goto v_resetjp_3981_;
}
else
{
lean_inc(v_fst_3980_);
lean_dec(v___y_3978_);
v___x_3982_ = lean_box(0);
v_isShared_3983_ = v_isSharedCheck_4003_;
goto v_resetjp_3981_;
}
v_resetjp_3981_:
{
if (!lean_is_scalar(v_fst_3980_))
{
lean_object* v_val_4001_; uint8_t v_tag_4002_; 
lean_del_object(v___x_3982_);
lean_dec(v___x_3972_);
lean_dec(v_stx_3214_);
v_val_4001_ = lean_ctor_get(v_fst_3980_, 0);
lean_inc(v_val_4001_);
lean_dec_ref_known(v_fst_3980_, 1);
v_tag_4002_ = 0;
struct lean_results_1 _res = {v_val_4001_, v_tag_4002_};
return _res;
}
else
{
lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3987_; 
v___x_3984_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3985_ = l_Lean_MessageData_ofName(v___x_3972_);
lean_inc_ref(v___x_3985_);
if (v_isShared_3983_ == 0)
{
lean_ctor_set_tag(v___x_3982_, 8);
lean_ctor_set(v___x_3982_, 1, v___x_3985_);
lean_ctor_set(v___x_3982_, 0, v___x_3984_);
v___x_3987_ = v___x_3982_;
goto v_reusejp_3986_;
}
else
{
lean_object* v_reuseFailAlloc_4000_; 
v_reuseFailAlloc_4000_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4000_, 0, v___x_3984_);
lean_ctor_set(v_reuseFailAlloc_4000_, 1, v___x_3985_);
v___x_3987_ = v_reuseFailAlloc_4000_;
goto v_reusejp_3986_;
}
v_reusejp_3986_:
{
lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; 
v___x_3988_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3989_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3989_, 0, v___x_3987_);
lean_ctor_set(v___x_3989_, 1, v___x_3988_);
v___x_3990_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3991_ = l_Lean_indentD(v___x_3990_);
v___x_3992_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3992_, 0, v___x_3989_);
lean_ctor_set(v___x_3992_, 1, v___x_3991_);
v___x_3993_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3994_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3994_, 0, v___x_3992_);
lean_ctor_set(v___x_3994_, 1, v___x_3993_);
v___x_3995_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3995_, 0, v___x_3994_);
lean_ctor_set(v___x_3995_, 1, v___x_3985_);
v___x_3996_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3997_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3997_, 0, v___x_3995_);
lean_ctor_set(v___x_3997_, 1, v___x_3996_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3997_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4005_; 
lean_dec(v___x_3972_);
lean_dec(v_stx_3214_);
v_tag_4005_ = 1;
struct lean_results_1 _res = {v___y_3978_, v_tag_4005_};
return _res;
}
}
else
{
lean_object* v___x_4006_; lean_object* v___x_4007_; uint8_t v___x_4008_; 
v___x_4006_ = l_Lean_Syntax_getArg(v___x_3969_, v___x_3266_);
lean_dec(v___x_3969_);
v___x_4007_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__74));
lean_inc(v___x_4006_);
v___x_4008_ = l_Lean_Syntax_isOfKind(v___x_4006_, v___x_4007_);
if (v___x_4008_ == 0)
{
lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v_env_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___y_4015_; uint8_t v___y_4016_; 
lean_dec(v___x_4006_);
lean_dec(v___x_3949_);
lean_del_object(v___x_3946_);
lean_dec(v_val_3944_);
lean_inc_n(v_stx_3214_, 2);
v___x_4009_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4010_ = lean_st_ref_get(v_a_3221_);
v_env_4011_ = lean_ctor_get(v___x_4010_, 0);
lean_inc_ref(v_env_4011_);
lean_dec(v___x_4010_);
v___x_4012_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4013_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4012_, v_env_4011_, v___x_4009_);
lean_dec_ref(v_env_4011_);
v___x_4014_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4013_, v___x_4014_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4015_ = _res.v0;
v___y_4016_ = _res.v1;
}
lean_dec(v___x_4013_);
if (v___y_4016_ == 0)
{
lean_object* v_fst_4017_; lean_object* v___x_4019_; uint8_t v_isShared_4020_; uint8_t v_isSharedCheck_4040_; 
v_fst_4017_ = lean_ctor_get(v___y_4015_, 0);
v_isSharedCheck_4040_ = !lean_is_exclusive(v___y_4015_);
if (v_isSharedCheck_4040_ == 0)
{
lean_object* v_unused_4041_; 
v_unused_4041_ = lean_ctor_get(v___y_4015_, 1);
lean_dec(v_unused_4041_);
v___x_4019_ = v___y_4015_;
v_isShared_4020_ = v_isSharedCheck_4040_;
goto v_resetjp_4018_;
}
else
{
lean_inc(v_fst_4017_);
lean_dec(v___y_4015_);
v___x_4019_ = lean_box(0);
v_isShared_4020_ = v_isSharedCheck_4040_;
goto v_resetjp_4018_;
}
v_resetjp_4018_:
{
if (!lean_is_scalar(v_fst_4017_))
{
lean_object* v_val_4038_; uint8_t v_tag_4039_; 
lean_del_object(v___x_4019_);
lean_dec(v___x_4009_);
lean_dec(v_stx_3214_);
v_val_4038_ = lean_ctor_get(v_fst_4017_, 0);
lean_inc(v_val_4038_);
lean_dec_ref_known(v_fst_4017_, 1);
v_tag_4039_ = 0;
struct lean_results_1 _res = {v_val_4038_, v_tag_4039_};
return _res;
}
else
{
lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4024_; 
v___x_4021_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4022_ = l_Lean_MessageData_ofName(v___x_4009_);
lean_inc_ref(v___x_4022_);
if (v_isShared_4020_ == 0)
{
lean_ctor_set_tag(v___x_4019_, 8);
lean_ctor_set(v___x_4019_, 1, v___x_4022_);
lean_ctor_set(v___x_4019_, 0, v___x_4021_);
v___x_4024_ = v___x_4019_;
goto v_reusejp_4023_;
}
else
{
lean_object* v_reuseFailAlloc_4037_; 
v_reuseFailAlloc_4037_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4037_, 0, v___x_4021_);
lean_ctor_set(v_reuseFailAlloc_4037_, 1, v___x_4022_);
v___x_4024_ = v_reuseFailAlloc_4037_;
goto v_reusejp_4023_;
}
v_reusejp_4023_:
{
lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; lean_object* v___x_4030_; lean_object* v___x_4031_; lean_object* v___x_4032_; lean_object* v___x_4033_; lean_object* v___x_4034_; 
v___x_4025_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4026_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4026_, 0, v___x_4024_);
lean_ctor_set(v___x_4026_, 1, v___x_4025_);
v___x_4027_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4028_ = l_Lean_indentD(v___x_4027_);
v___x_4029_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4029_, 0, v___x_4026_);
lean_ctor_set(v___x_4029_, 1, v___x_4028_);
v___x_4030_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4031_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4031_, 0, v___x_4029_);
lean_ctor_set(v___x_4031_, 1, v___x_4030_);
v___x_4032_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4032_, 0, v___x_4031_);
lean_ctor_set(v___x_4032_, 1, v___x_4022_);
v___x_4033_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4034_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4034_, 0, v___x_4032_);
lean_ctor_set(v___x_4034_, 1, v___x_4033_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4034_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4042_; 
lean_dec(v___x_4009_);
lean_dec(v_stx_3214_);
v_tag_4042_ = 1;
struct lean_results_1 _res = {v___y_4015_, v_tag_4042_};
return _res;
}
}
else
{
lean_object* v___x_4043_; lean_object* v___x_4045_; 
lean_dec(v_stx_3214_);
v___x_4043_ = l_Lean_Syntax_getArg(v___x_4006_, v___x_3948_);
lean_dec(v___x_4006_);
if (v_isShared_3947_ == 0)
{
lean_ctor_set(v___x_3946_, 0, v___x_4043_);
v___x_4045_ = v___x_3946_;
goto v_reusejp_4044_;
}
else
{
lean_object* v_reuseFailAlloc_4046_; 
v_reuseFailAlloc_4046_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4046_, 0, v___x_4043_);
v___x_4045_ = v_reuseFailAlloc_4046_;
goto v_reusejp_4044_;
}
v_reusejp_4044_:
{
v_finSeq_x3f_3951_ = v___x_4045_;
v___y_3952_ = v_a_3215_;
v___y_3953_ = v_a_3216_;
v___y_3954_ = v_a_3217_;
v___y_3955_ = v_a_3218_;
v___y_3956_ = v_a_3219_;
v___y_3957_ = v_a_3220_;
v___y_3958_ = v_a_3221_;
goto v___jp_3950_;
}
}
}
}
else
{
lean_object* v___x_4047_; 
lean_dec(v___x_3969_);
lean_del_object(v___x_3946_);
lean_dec(v_stx_3214_);
v___x_4047_ = lean_box(0);
v_finSeq_x3f_3951_ = v___x_4047_;
v___y_3952_ = v_a_3215_;
v___y_3953_ = v_a_3216_;
v___y_3954_ = v_a_3217_;
v___y_3955_ = v_a_3218_;
v___y_3956_ = v_a_3219_;
v___y_3957_ = v_a_3220_;
v___y_3958_ = v_a_3221_;
goto v___jp_3950_;
}
v___jp_3950_:
{
lean_object* v___y_3959_; uint8_t v___y_3960_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_3949_, v___y_3952_, v___y_3953_, v___y_3954_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v___y_3959_ = _res.v0;
v___y_3960_ = _res.v1;
}
if (v___y_3960_ == 0)
{
size_t v_sz_3961_; lean_object* v___y_3962_; uint8_t v___y_3963_; 
v_sz_3961_ = lean_array_size(v_val_3944_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13(v_val_3944_, v_sz_3961_, v___x_3908_, v___y_3959_, v___y_3952_, v___y_3953_, v___y_3954_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v___y_3962_ = _res.v0;
v___y_3963_ = _res.v1;
}
lean_dec(v_val_3944_);
if (v___y_3963_ == 0)
{
lean_object* v___y_3964_; uint8_t v___y_3965_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofOptionSeq(v_finSeq_x3f_3951_, v___y_3952_, v___y_3953_, v___y_3954_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v___y_3964_ = _res.v0;
v___y_3965_ = _res.v1;
}
if (v___y_3965_ == 0)
{
lean_object* v___x_3966_; uint8_t v_tag_3967_; 
v___x_3966_ = l_Lean_Elab_Do_ControlInfo_sequence(v___y_3962_, v___y_3964_);
v_tag_3967_ = 0;
struct lean_results_1 _res = {v___x_3966_, v_tag_3967_};
return _res;
}
else
{
lean_dec(v___y_3962_);
struct lean_results_1 _res = {v___y_3964_, v___y_3965_};
return _res;
}
}
else
{
lean_dec(v_finSeq_x3f_3951_);
struct lean_results_1 _res = {v___y_3962_, v___y_3963_};
return _res;
}
}
else
{
lean_dec(v_finSeq_x3f_3951_);
lean_dec(v_val_3944_);
struct lean_results_1 _res = {v___y_3959_, v___y_3960_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v_env_3912_; lean_object* v___x_3913_; lean_object* v___x_3914_; lean_object* v___x_3915_; lean_object* v___y_3916_; uint8_t v___y_3917_; 
lean_inc_n(v_stx_3214_, 2);
v___x_3910_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3911_ = lean_st_ref_get(v_a_3221_);
v_env_3912_ = lean_ctor_get(v___x_3911_, 0);
lean_inc_ref(v_env_3912_);
lean_dec(v___x_3911_);
v___x_3913_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3914_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3913_, v_env_3912_, v___x_3910_);
lean_dec_ref(v_env_3912_);
v___x_3915_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3914_, v___x_3915_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_3916_ = _res.v0;
v___y_3917_ = _res.v1;
}
lean_dec(v___x_3914_);
if (v___y_3917_ == 0)
{
lean_object* v_fst_3918_; lean_object* v___x_3920_; uint8_t v_isShared_3921_; uint8_t v_isSharedCheck_3941_; 
v_fst_3918_ = lean_ctor_get(v___y_3916_, 0);
v_isSharedCheck_3941_ = !lean_is_exclusive(v___y_3916_);
if (v_isSharedCheck_3941_ == 0)
{
lean_object* v_unused_3942_; 
v_unused_3942_ = lean_ctor_get(v___y_3916_, 1);
lean_dec(v_unused_3942_);
v___x_3920_ = v___y_3916_;
v_isShared_3921_ = v_isSharedCheck_3941_;
goto v_resetjp_3919_;
}
else
{
lean_inc(v_fst_3918_);
lean_dec(v___y_3916_);
v___x_3920_ = lean_box(0);
v_isShared_3921_ = v_isSharedCheck_3941_;
goto v_resetjp_3919_;
}
v_resetjp_3919_:
{
if (!lean_is_scalar(v_fst_3918_))
{
lean_object* v_val_3939_; uint8_t v_tag_3940_; 
lean_del_object(v___x_3920_);
lean_dec(v___x_3910_);
lean_dec(v_stx_3214_);
v_val_3939_ = lean_ctor_get(v_fst_3918_, 0);
lean_inc(v_val_3939_);
lean_dec_ref_known(v_fst_3918_, 1);
v_tag_3940_ = 0;
struct lean_results_1 _res = {v_val_3939_, v_tag_3940_};
return _res;
}
else
{
lean_object* v___x_3922_; lean_object* v___x_3923_; lean_object* v___x_3925_; 
v___x_3922_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3923_ = l_Lean_MessageData_ofName(v___x_3910_);
lean_inc_ref(v___x_3923_);
if (v_isShared_3921_ == 0)
{
lean_ctor_set_tag(v___x_3920_, 8);
lean_ctor_set(v___x_3920_, 1, v___x_3923_);
lean_ctor_set(v___x_3920_, 0, v___x_3922_);
v___x_3925_ = v___x_3920_;
goto v_reusejp_3924_;
}
else
{
lean_object* v_reuseFailAlloc_3938_; 
v_reuseFailAlloc_3938_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3938_, 0, v___x_3922_);
lean_ctor_set(v_reuseFailAlloc_3938_, 1, v___x_3923_);
v___x_3925_ = v_reuseFailAlloc_3938_;
goto v_reusejp_3924_;
}
v_reusejp_3924_:
{
lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3932_; lean_object* v___x_3933_; lean_object* v___x_3934_; lean_object* v___x_3935_; 
v___x_3926_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3927_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3927_, 0, v___x_3925_);
lean_ctor_set(v___x_3927_, 1, v___x_3926_);
v___x_3928_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3929_ = l_Lean_indentD(v___x_3928_);
v___x_3930_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3930_, 0, v___x_3927_);
lean_ctor_set(v___x_3930_, 1, v___x_3929_);
v___x_3931_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3932_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3932_, 0, v___x_3930_);
lean_ctor_set(v___x_3932_, 1, v___x_3931_);
v___x_3933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3933_, 0, v___x_3932_);
lean_ctor_set(v___x_3933_, 1, v___x_3923_);
v___x_3934_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3935_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3935_, 0, v___x_3933_);
lean_ctor_set(v___x_3935_, 1, v___x_3934_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3935_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_3943_; 
lean_dec(v___x_3910_);
lean_dec(v_stx_3214_);
v_tag_3943_ = 1;
struct lean_results_1 _res = {v___y_3916_, v_tag_3943_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4049_; lean_object* v___y_4051_; lean_object* v___y_4052_; lean_object* v___y_4053_; lean_object* v___y_4054_; lean_object* v___y_4055_; lean_object* v___y_4056_; lean_object* v___y_4057_; lean_object* v___y_4068_; lean_object* v___y_4069_; lean_object* v___y_4070_; lean_object* v___y_4071_; lean_object* v___y_4072_; lean_object* v___y_4073_; lean_object* v___y_4074_; lean_object* v___x_4150_; uint8_t v___x_4151_; 
v___x_4049_ = lean_unsigned_to_nat(1u);
v___x_4150_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4049_);
v___x_4151_ = l_Lean_Syntax_isNone(v___x_4150_);
if (v___x_4151_ == 0)
{
uint8_t v___x_4152_; 
lean_inc(v___x_4150_);
v___x_4152_ = l_Lean_Syntax_matchesNull(v___x_4150_, v___x_4049_);
if (v___x_4152_ == 0)
{
lean_object* v___x_4153_; lean_object* v___x_4154_; lean_object* v_env_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___y_4159_; uint8_t v___y_4160_; 
lean_dec(v___x_4150_);
lean_inc_n(v_stx_3214_, 2);
v___x_4153_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4154_ = lean_st_ref_get(v_a_3221_);
v_env_4155_ = lean_ctor_get(v___x_4154_, 0);
lean_inc_ref(v_env_4155_);
lean_dec(v___x_4154_);
v___x_4156_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4157_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4156_, v_env_4155_, v___x_4153_);
lean_dec_ref(v_env_4155_);
v___x_4158_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4157_, v___x_4158_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4159_ = _res.v0;
v___y_4160_ = _res.v1;
}
lean_dec(v___x_4157_);
if (v___y_4160_ == 0)
{
lean_object* v_fst_4161_; lean_object* v___x_4163_; uint8_t v_isShared_4164_; uint8_t v_isSharedCheck_4184_; 
v_fst_4161_ = lean_ctor_get(v___y_4159_, 0);
v_isSharedCheck_4184_ = !lean_is_exclusive(v___y_4159_);
if (v_isSharedCheck_4184_ == 0)
{
lean_object* v_unused_4185_; 
v_unused_4185_ = lean_ctor_get(v___y_4159_, 1);
lean_dec(v_unused_4185_);
v___x_4163_ = v___y_4159_;
v_isShared_4164_ = v_isSharedCheck_4184_;
goto v_resetjp_4162_;
}
else
{
lean_inc(v_fst_4161_);
lean_dec(v___y_4159_);
v___x_4163_ = lean_box(0);
v_isShared_4164_ = v_isSharedCheck_4184_;
goto v_resetjp_4162_;
}
v_resetjp_4162_:
{
if (!lean_is_scalar(v_fst_4161_))
{
lean_object* v_val_4182_; uint8_t v_tag_4183_; 
lean_del_object(v___x_4163_);
lean_dec(v___x_4153_);
lean_dec(v_stx_3214_);
v_val_4182_ = lean_ctor_get(v_fst_4161_, 0);
lean_inc(v_val_4182_);
lean_dec_ref_known(v_fst_4161_, 1);
v_tag_4183_ = 0;
struct lean_results_1 _res = {v_val_4182_, v_tag_4183_};
return _res;
}
else
{
lean_object* v___x_4165_; lean_object* v___x_4166_; lean_object* v___x_4168_; 
v___x_4165_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4166_ = l_Lean_MessageData_ofName(v___x_4153_);
lean_inc_ref(v___x_4166_);
if (v_isShared_4164_ == 0)
{
lean_ctor_set_tag(v___x_4163_, 8);
lean_ctor_set(v___x_4163_, 1, v___x_4166_);
lean_ctor_set(v___x_4163_, 0, v___x_4165_);
v___x_4168_ = v___x_4163_;
goto v_reusejp_4167_;
}
else
{
lean_object* v_reuseFailAlloc_4181_; 
v_reuseFailAlloc_4181_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4181_, 0, v___x_4165_);
lean_ctor_set(v_reuseFailAlloc_4181_, 1, v___x_4166_);
v___x_4168_ = v_reuseFailAlloc_4181_;
goto v_reusejp_4167_;
}
v_reusejp_4167_:
{
lean_object* v___x_4169_; lean_object* v___x_4170_; lean_object* v___x_4171_; lean_object* v___x_4172_; lean_object* v___x_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4169_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4170_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4170_, 0, v___x_4168_);
lean_ctor_set(v___x_4170_, 1, v___x_4169_);
v___x_4171_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4172_ = l_Lean_indentD(v___x_4171_);
v___x_4173_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4173_, 0, v___x_4170_);
lean_ctor_set(v___x_4173_, 1, v___x_4172_);
v___x_4174_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4175_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4175_, 0, v___x_4173_);
lean_ctor_set(v___x_4175_, 1, v___x_4174_);
v___x_4176_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4176_, 0, v___x_4175_);
lean_ctor_set(v___x_4176_, 1, v___x_4166_);
v___x_4177_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4178_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4178_, 0, v___x_4176_);
lean_ctor_set(v___x_4178_, 1, v___x_4177_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4178_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4186_; 
lean_dec(v___x_4153_);
lean_dec(v_stx_3214_);
v_tag_4186_ = 1;
struct lean_results_1 _res = {v___y_4159_, v_tag_4186_};
return _res;
}
}
else
{
lean_object* v___x_4187_; lean_object* v___x_4188_; uint8_t v___x_4189_; 
v___x_4187_ = l_Lean_Syntax_getArg(v___x_4150_, v___x_3266_);
lean_dec(v___x_4150_);
v___x_4188_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78));
v___x_4189_ = l_Lean_Syntax_isOfKind(v___x_4187_, v___x_4188_);
if (v___x_4189_ == 0)
{
lean_object* v___x_4190_; lean_object* v___x_4191_; lean_object* v_env_4192_; lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___y_4196_; uint8_t v___y_4197_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4190_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4191_ = lean_st_ref_get(v_a_3221_);
v_env_4192_ = lean_ctor_get(v___x_4191_, 0);
lean_inc_ref(v_env_4192_);
lean_dec(v___x_4191_);
v___x_4193_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4194_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4193_, v_env_4192_, v___x_4190_);
lean_dec_ref(v_env_4192_);
v___x_4195_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4194_, v___x_4195_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4196_ = _res.v0;
v___y_4197_ = _res.v1;
}
lean_dec(v___x_4194_);
if (v___y_4197_ == 0)
{
lean_object* v_fst_4198_; lean_object* v___x_4200_; uint8_t v_isShared_4201_; uint8_t v_isSharedCheck_4221_; 
v_fst_4198_ = lean_ctor_get(v___y_4196_, 0);
v_isSharedCheck_4221_ = !lean_is_exclusive(v___y_4196_);
if (v_isSharedCheck_4221_ == 0)
{
lean_object* v_unused_4222_; 
v_unused_4222_ = lean_ctor_get(v___y_4196_, 1);
lean_dec(v_unused_4222_);
v___x_4200_ = v___y_4196_;
v_isShared_4201_ = v_isSharedCheck_4221_;
goto v_resetjp_4199_;
}
else
{
lean_inc(v_fst_4198_);
lean_dec(v___y_4196_);
v___x_4200_ = lean_box(0);
v_isShared_4201_ = v_isSharedCheck_4221_;
goto v_resetjp_4199_;
}
v_resetjp_4199_:
{
if (!lean_is_scalar(v_fst_4198_))
{
lean_object* v_val_4219_; uint8_t v_tag_4220_; 
lean_del_object(v___x_4200_);
lean_dec(v___x_4190_);
lean_dec(v_stx_3214_);
v_val_4219_ = lean_ctor_get(v_fst_4198_, 0);
lean_inc(v_val_4219_);
lean_dec_ref_known(v_fst_4198_, 1);
v_tag_4220_ = 0;
struct lean_results_1 _res = {v_val_4219_, v_tag_4220_};
return _res;
}
else
{
lean_object* v___x_4202_; lean_object* v___x_4203_; lean_object* v___x_4205_; 
v___x_4202_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4203_ = l_Lean_MessageData_ofName(v___x_4190_);
lean_inc_ref(v___x_4203_);
if (v_isShared_4201_ == 0)
{
lean_ctor_set_tag(v___x_4200_, 8);
lean_ctor_set(v___x_4200_, 1, v___x_4203_);
lean_ctor_set(v___x_4200_, 0, v___x_4202_);
v___x_4205_ = v___x_4200_;
goto v_reusejp_4204_;
}
else
{
lean_object* v_reuseFailAlloc_4218_; 
v_reuseFailAlloc_4218_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4218_, 0, v___x_4202_);
lean_ctor_set(v_reuseFailAlloc_4218_, 1, v___x_4203_);
v___x_4205_ = v_reuseFailAlloc_4218_;
goto v_reusejp_4204_;
}
v_reusejp_4204_:
{
lean_object* v___x_4206_; lean_object* v___x_4207_; lean_object* v___x_4208_; lean_object* v___x_4209_; lean_object* v___x_4210_; lean_object* v___x_4211_; lean_object* v___x_4212_; lean_object* v___x_4213_; lean_object* v___x_4214_; lean_object* v___x_4215_; 
v___x_4206_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4207_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4207_, 0, v___x_4205_);
lean_ctor_set(v___x_4207_, 1, v___x_4206_);
v___x_4208_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4209_ = l_Lean_indentD(v___x_4208_);
v___x_4210_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4210_, 0, v___x_4207_);
lean_ctor_set(v___x_4210_, 1, v___x_4209_);
v___x_4211_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4212_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4212_, 0, v___x_4210_);
lean_ctor_set(v___x_4212_, 1, v___x_4211_);
v___x_4213_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4213_, 0, v___x_4212_);
lean_ctor_set(v___x_4213_, 1, v___x_4203_);
v___x_4214_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4215_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4215_, 0, v___x_4213_);
lean_ctor_set(v___x_4215_, 1, v___x_4214_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4215_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4223_; 
lean_dec(v___x_4190_);
lean_dec(v_stx_3214_);
v_tag_4223_ = 1;
struct lean_results_1 _res = {v___y_4196_, v_tag_4223_};
return _res;
}
}
else
{
v___y_4068_ = v_a_3215_;
v___y_4069_ = v_a_3216_;
v___y_4070_ = v_a_3217_;
v___y_4071_ = v_a_3218_;
v___y_4072_ = v_a_3219_;
v___y_4073_ = v_a_3220_;
v___y_4074_ = v_a_3221_;
goto v___jp_4067_;
}
}
}
else
{
lean_dec(v___x_4150_);
v___y_4068_ = v_a_3215_;
v___y_4069_ = v_a_3216_;
v___y_4070_ = v_a_3217_;
v___y_4071_ = v_a_3218_;
v___y_4072_ = v_a_3219_;
v___y_4073_ = v_a_3220_;
v___y_4074_ = v_a_3221_;
goto v___jp_4067_;
}
v___jp_4050_:
{
lean_object* v___x_4058_; lean_object* v___x_4059_; lean_object* v___y_4060_; uint8_t v___y_4061_; 
v___x_4058_ = lean_unsigned_to_nat(3u);
v___x_4059_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4058_);
lean_dec(v_stx_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_4059_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_, v___y_4057_);
v___y_4060_ = _res.v0;
v___y_4061_ = _res.v1;
}
if (v___y_4061_ == 0)
{
uint8_t v_breaks_4062_; 
v_breaks_4062_ = lean_ctor_get_uint8(v___y_4060_, sizeof(void*)*2);
if (v_breaks_4062_ == 0)
{
uint8_t v_returnsEarly_4063_; lean_object* v_reassigns_4064_; 
v_returnsEarly_4063_ = lean_ctor_get_uint8(v___y_4060_, sizeof(void*)*2 + 2);
v_reassigns_4064_ = lean_ctor_get(v___y_4060_, 1);
lean_inc(v_reassigns_4064_);
lean_dec(v___y_4060_);
v___y_3580_ = v___x_3266_;
v___y_3581_ = v_returnsEarly_4063_;
v___y_3582_ = v_reassigns_4064_;
v___y_3583_ = v___x_3587_;
goto v___jp_3579_;
}
else
{
uint8_t v_returnsEarly_4065_; lean_object* v_reassigns_4066_; 
v_returnsEarly_4065_ = lean_ctor_get_uint8(v___y_4060_, sizeof(void*)*2 + 2);
v_reassigns_4066_ = lean_ctor_get(v___y_4060_, 1);
lean_inc(v_reassigns_4066_);
lean_dec(v___y_4060_);
v___y_3580_ = v___x_4049_;
v___y_3581_ = v_returnsEarly_4065_;
v___y_3582_ = v_reassigns_4066_;
v___y_3583_ = v___x_3578_;
goto v___jp_3579_;
}
}
else
{
struct lean_results_1 _res = {v___y_4060_, v___y_4061_};
return _res;
}
}
v___jp_4067_:
{
lean_object* v___x_4075_; lean_object* v___x_4076_; uint8_t v___x_4077_; 
v___x_4075_ = lean_unsigned_to_nat(2u);
v___x_4076_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4075_);
v___x_4077_ = l_Lean_Syntax_isNone(v___x_4076_);
if (v___x_4077_ == 0)
{
uint8_t v___x_4078_; 
lean_inc(v___x_4076_);
v___x_4078_ = l_Lean_Syntax_matchesNull(v___x_4076_, v___x_4049_);
if (v___x_4078_ == 0)
{
lean_object* v___x_4079_; lean_object* v___x_4080_; lean_object* v_env_4081_; lean_object* v___x_4082_; lean_object* v___x_4083_; lean_object* v___x_4084_; lean_object* v___y_4085_; uint8_t v___y_4086_; 
lean_dec(v___x_4076_);
lean_inc_n(v_stx_3214_, 2);
v___x_4079_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4080_ = lean_st_ref_get(v___y_4074_);
v_env_4081_ = lean_ctor_get(v___x_4080_, 0);
lean_inc_ref(v_env_4081_);
lean_dec(v___x_4080_);
v___x_4082_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4083_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4082_, v_env_4081_, v___x_4079_);
lean_dec_ref(v_env_4081_);
v___x_4084_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4083_, v___x_4084_, v___y_4068_, v___y_4069_, v___y_4070_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_);
v___y_4085_ = _res.v0;
v___y_4086_ = _res.v1;
}
lean_dec(v___x_4083_);
if (v___y_4086_ == 0)
{
lean_object* v_fst_4087_; lean_object* v___x_4089_; uint8_t v_isShared_4090_; uint8_t v_isSharedCheck_4110_; 
v_fst_4087_ = lean_ctor_get(v___y_4085_, 0);
v_isSharedCheck_4110_ = !lean_is_exclusive(v___y_4085_);
if (v_isSharedCheck_4110_ == 0)
{
lean_object* v_unused_4111_; 
v_unused_4111_ = lean_ctor_get(v___y_4085_, 1);
lean_dec(v_unused_4111_);
v___x_4089_ = v___y_4085_;
v_isShared_4090_ = v_isSharedCheck_4110_;
goto v_resetjp_4088_;
}
else
{
lean_inc(v_fst_4087_);
lean_dec(v___y_4085_);
v___x_4089_ = lean_box(0);
v_isShared_4090_ = v_isSharedCheck_4110_;
goto v_resetjp_4088_;
}
v_resetjp_4088_:
{
if (!lean_is_scalar(v_fst_4087_))
{
lean_object* v_val_4108_; uint8_t v_tag_4109_; 
lean_del_object(v___x_4089_);
lean_dec(v___x_4079_);
lean_dec(v_stx_3214_);
v_val_4108_ = lean_ctor_get(v_fst_4087_, 0);
lean_inc(v_val_4108_);
lean_dec_ref_known(v_fst_4087_, 1);
v_tag_4109_ = 0;
struct lean_results_1 _res = {v_val_4108_, v_tag_4109_};
return _res;
}
else
{
lean_object* v___x_4091_; lean_object* v___x_4092_; lean_object* v___x_4094_; 
v___x_4091_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4092_ = l_Lean_MessageData_ofName(v___x_4079_);
lean_inc_ref(v___x_4092_);
if (v_isShared_4090_ == 0)
{
lean_ctor_set_tag(v___x_4089_, 8);
lean_ctor_set(v___x_4089_, 1, v___x_4092_);
lean_ctor_set(v___x_4089_, 0, v___x_4091_);
v___x_4094_ = v___x_4089_;
goto v_reusejp_4093_;
}
else
{
lean_object* v_reuseFailAlloc_4107_; 
v_reuseFailAlloc_4107_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4107_, 0, v___x_4091_);
lean_ctor_set(v_reuseFailAlloc_4107_, 1, v___x_4092_);
v___x_4094_ = v_reuseFailAlloc_4107_;
goto v_reusejp_4093_;
}
v_reusejp_4093_:
{
lean_object* v___x_4095_; lean_object* v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; lean_object* v___x_4103_; lean_object* v___x_4104_; 
v___x_4095_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4096_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4096_, 0, v___x_4094_);
lean_ctor_set(v___x_4096_, 1, v___x_4095_);
v___x_4097_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4098_ = l_Lean_indentD(v___x_4097_);
v___x_4099_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4099_, 0, v___x_4096_);
lean_ctor_set(v___x_4099_, 1, v___x_4098_);
v___x_4100_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4101_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4101_, 0, v___x_4099_);
lean_ctor_set(v___x_4101_, 1, v___x_4100_);
v___x_4102_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4102_, 0, v___x_4101_);
lean_ctor_set(v___x_4102_, 1, v___x_4092_);
v___x_4103_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4104_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4104_, 0, v___x_4102_);
lean_ctor_set(v___x_4104_, 1, v___x_4103_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4104_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_);
}
}
}
}
else
{
uint8_t v_tag_4112_; 
lean_dec(v___x_4079_);
lean_dec(v_stx_3214_);
v_tag_4112_ = 1;
struct lean_results_1 _res = {v___y_4085_, v_tag_4112_};
return _res;
}
}
else
{
lean_object* v___x_4113_; lean_object* v___x_4114_; uint8_t v___x_4115_; 
v___x_4113_ = l_Lean_Syntax_getArg(v___x_4076_, v___x_3266_);
lean_dec(v___x_4076_);
v___x_4114_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76));
v___x_4115_ = l_Lean_Syntax_isOfKind(v___x_4113_, v___x_4114_);
if (v___x_4115_ == 0)
{
lean_object* v___x_4116_; lean_object* v___x_4117_; lean_object* v_env_4118_; lean_object* v___x_4119_; lean_object* v___x_4120_; lean_object* v___x_4121_; lean_object* v___y_4122_; uint8_t v___y_4123_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4116_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4117_ = lean_st_ref_get(v___y_4074_);
v_env_4118_ = lean_ctor_get(v___x_4117_, 0);
lean_inc_ref(v_env_4118_);
lean_dec(v___x_4117_);
v___x_4119_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4120_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4119_, v_env_4118_, v___x_4116_);
lean_dec_ref(v_env_4118_);
v___x_4121_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4120_, v___x_4121_, v___y_4068_, v___y_4069_, v___y_4070_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_);
v___y_4122_ = _res.v0;
v___y_4123_ = _res.v1;
}
lean_dec(v___x_4120_);
if (v___y_4123_ == 0)
{
lean_object* v_fst_4124_; lean_object* v___x_4126_; uint8_t v_isShared_4127_; uint8_t v_isSharedCheck_4147_; 
v_fst_4124_ = lean_ctor_get(v___y_4122_, 0);
v_isSharedCheck_4147_ = !lean_is_exclusive(v___y_4122_);
if (v_isSharedCheck_4147_ == 0)
{
lean_object* v_unused_4148_; 
v_unused_4148_ = lean_ctor_get(v___y_4122_, 1);
lean_dec(v_unused_4148_);
v___x_4126_ = v___y_4122_;
v_isShared_4127_ = v_isSharedCheck_4147_;
goto v_resetjp_4125_;
}
else
{
lean_inc(v_fst_4124_);
lean_dec(v___y_4122_);
v___x_4126_ = lean_box(0);
v_isShared_4127_ = v_isSharedCheck_4147_;
goto v_resetjp_4125_;
}
v_resetjp_4125_:
{
if (!lean_is_scalar(v_fst_4124_))
{
lean_object* v_val_4145_; uint8_t v_tag_4146_; 
lean_del_object(v___x_4126_);
lean_dec(v___x_4116_);
lean_dec(v_stx_3214_);
v_val_4145_ = lean_ctor_get(v_fst_4124_, 0);
lean_inc(v_val_4145_);
lean_dec_ref_known(v_fst_4124_, 1);
v_tag_4146_ = 0;
struct lean_results_1 _res = {v_val_4145_, v_tag_4146_};
return _res;
}
else
{
lean_object* v___x_4128_; lean_object* v___x_4129_; lean_object* v___x_4131_; 
v___x_4128_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4129_ = l_Lean_MessageData_ofName(v___x_4116_);
lean_inc_ref(v___x_4129_);
if (v_isShared_4127_ == 0)
{
lean_ctor_set_tag(v___x_4126_, 8);
lean_ctor_set(v___x_4126_, 1, v___x_4129_);
lean_ctor_set(v___x_4126_, 0, v___x_4128_);
v___x_4131_ = v___x_4126_;
goto v_reusejp_4130_;
}
else
{
lean_object* v_reuseFailAlloc_4144_; 
v_reuseFailAlloc_4144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4144_, 0, v___x_4128_);
lean_ctor_set(v_reuseFailAlloc_4144_, 1, v___x_4129_);
v___x_4131_ = v_reuseFailAlloc_4144_;
goto v_reusejp_4130_;
}
v_reusejp_4130_:
{
lean_object* v___x_4132_; lean_object* v___x_4133_; lean_object* v___x_4134_; lean_object* v___x_4135_; lean_object* v___x_4136_; lean_object* v___x_4137_; lean_object* v___x_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; 
v___x_4132_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4133_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4133_, 0, v___x_4131_);
lean_ctor_set(v___x_4133_, 1, v___x_4132_);
v___x_4134_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4135_ = l_Lean_indentD(v___x_4134_);
v___x_4136_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4136_, 0, v___x_4133_);
lean_ctor_set(v___x_4136_, 1, v___x_4135_);
v___x_4137_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4138_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4138_, 0, v___x_4136_);
lean_ctor_set(v___x_4138_, 1, v___x_4137_);
v___x_4139_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4139_, 0, v___x_4138_);
lean_ctor_set(v___x_4139_, 1, v___x_4129_);
v___x_4140_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4141_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4141_, 0, v___x_4139_);
lean_ctor_set(v___x_4141_, 1, v___x_4140_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4141_, v___y_4071_, v___y_4072_, v___y_4073_, v___y_4074_);
}
}
}
}
else
{
uint8_t v_tag_4149_; 
lean_dec(v___x_4116_);
lean_dec(v_stx_3214_);
v_tag_4149_ = 1;
struct lean_results_1 _res = {v___y_4122_, v_tag_4149_};
return _res;
}
}
else
{
v___y_4051_ = v___y_4068_;
v___y_4052_ = v___y_4069_;
v___y_4053_ = v___y_4070_;
v___y_4054_ = v___y_4071_;
v___y_4055_ = v___y_4072_;
v___y_4056_ = v___y_4073_;
v___y_4057_ = v___y_4074_;
goto v___jp_4050_;
}
}
}
else
{
lean_dec(v___x_4076_);
v___y_4051_ = v___y_4068_;
v___y_4052_ = v___y_4069_;
v___y_4053_ = v___y_4070_;
v___y_4054_ = v___y_4071_;
v___y_4055_ = v___y_4072_;
v___y_4056_ = v___y_4073_;
v___y_4057_ = v___y_4074_;
goto v___jp_4050_;
}
}
}
}
else
{
lean_object* v___x_4224_; lean_object* v___y_4226_; lean_object* v___y_4227_; lean_object* v___y_4228_; lean_object* v___y_4229_; lean_object* v___y_4230_; lean_object* v___y_4231_; lean_object* v___y_4232_; lean_object* v___y_4249_; lean_object* v___y_4250_; lean_object* v___y_4251_; lean_object* v___y_4252_; lean_object* v___y_4253_; lean_object* v___y_4254_; lean_object* v___y_4255_; lean_object* v___y_4332_; lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; lean_object* v___x_4448_; uint8_t v___x_4449_; 
v___x_4224_ = lean_unsigned_to_nat(1u);
v___x_4445_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4224_);
v___x_4446_ = l_Lean_Syntax_getArgs(v___x_4445_);
lean_dec(v___x_4445_);
v___x_4447_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___closed__2));
v___x_4448_ = lean_array_get_size(v___x_4446_);
v___x_4449_ = lean_nat_dec_lt(v___x_3266_, v___x_4448_);
if (v___x_4449_ == 0)
{
lean_dec_ref(v___x_4446_);
lean_del_object(v___x_3263_);
v___y_4332_ = v___x_4447_;
goto v___jp_4331_;
}
else
{
lean_object* v___x_4450_; lean_object* v___x_4452_; 
v___x_4450_ = lean_box(v___x_4449_);
if (v_isShared_3264_ == 0)
{
lean_ctor_set(v___x_3263_, 1, v___x_4447_);
lean_ctor_set(v___x_3263_, 0, v___x_4450_);
v___x_4452_ = v___x_3263_;
goto v_reusejp_4451_;
}
else
{
lean_object* v_reuseFailAlloc_4457_; 
v_reuseFailAlloc_4457_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4457_, 0, v___x_4450_);
lean_ctor_set(v_reuseFailAlloc_4457_, 1, v___x_4447_);
v___x_4452_ = v_reuseFailAlloc_4457_;
goto v_reusejp_4451_;
}
v_reusejp_4451_:
{
size_t v___x_4453_; size_t v___x_4454_; lean_object* v___x_4455_; lean_object* v_snd_4456_; 
v___x_4453_ = ((size_t)0ULL);
v___x_4454_ = lean_usize_of_nat(v___x_4448_);
v___x_4455_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__11(v___x_3578_, v___x_3576_, v___x_4446_, v___x_4453_, v___x_4454_, v___x_4452_);
lean_dec_ref(v___x_4446_);
v_snd_4456_ = lean_ctor_get(v___x_4455_, 1);
lean_inc(v_snd_4456_);
lean_dec_ref(v___x_4455_);
v___y_4332_ = v_snd_4456_;
goto v___jp_4331_;
}
}
v___jp_4225_:
{
lean_object* v___x_4233_; lean_object* v___x_4234_; lean_object* v___y_4235_; uint8_t v___y_4236_; 
v___x_4233_ = lean_unsigned_to_nat(5u);
v___x_4234_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4233_);
lean_dec(v_stx_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_4234_, v___y_4226_, v___y_4227_, v___y_4228_, v___y_4229_, v___y_4230_, v___y_4231_, v___y_4232_);
v___y_4235_ = _res.v0;
v___y_4236_ = _res.v1;
}
if (v___y_4236_ == 0)
{
uint8_t v_returnsEarly_4237_; lean_object* v_reassigns_4238_; lean_object* v___x_4240_; uint8_t v_isShared_4241_; uint8_t v_isSharedCheck_4246_; 
v_returnsEarly_4237_ = lean_ctor_get_uint8(v___y_4235_, sizeof(void*)*2 + 2);
v_reassigns_4238_ = lean_ctor_get(v___y_4235_, 1);
v_isSharedCheck_4246_ = !lean_is_exclusive(v___y_4235_);
if (v_isSharedCheck_4246_ == 0)
{
lean_object* v_unused_4247_; 
v_unused_4247_ = lean_ctor_get(v___y_4235_, 0);
lean_dec(v_unused_4247_);
v___x_4240_ = v___y_4235_;
v_isShared_4241_ = v_isSharedCheck_4246_;
goto v_resetjp_4239_;
}
else
{
lean_inc(v_reassigns_4238_);
lean_dec(v___y_4235_);
v___x_4240_ = lean_box(0);
v_isShared_4241_ = v_isSharedCheck_4246_;
goto v_resetjp_4239_;
}
v_resetjp_4239_:
{
lean_object* v___x_4243_; 
if (v_isShared_4241_ == 0)
{
lean_ctor_set(v___x_4240_, 0, v___x_4224_);
v___x_4243_ = v___x_4240_;
goto v_reusejp_4242_;
}
else
{
lean_object* v_reuseFailAlloc_4245_; 
v_reuseFailAlloc_4245_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v_reuseFailAlloc_4245_, 0, v___x_4224_);
lean_ctor_set(v_reuseFailAlloc_4245_, 1, v_reassigns_4238_);
lean_ctor_set_uint8(v_reuseFailAlloc_4245_, sizeof(void*)*2 + 2, v_returnsEarly_4237_);
v___x_4243_ = v_reuseFailAlloc_4245_;
goto v_reusejp_4242_;
}
v_reusejp_4242_:
{
uint8_t v_tag_4244_; 
lean_ctor_set_uint8(v___x_4243_, sizeof(void*)*2, v___x_3576_);
lean_ctor_set_uint8(v___x_4243_, sizeof(void*)*2 + 1, v___x_3576_);
lean_ctor_set_uint8(v___x_4243_, sizeof(void*)*2 + 3, v___x_3576_);
v_tag_4244_ = 0;
struct lean_results_1 _res = {v___x_4243_, v_tag_4244_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_4235_, v___y_4236_};
return _res;
}
}
v___jp_4248_:
{
lean_object* v___x_4256_; lean_object* v___x_4257_; uint8_t v___x_4258_; 
v___x_4256_ = lean_unsigned_to_nat(3u);
v___x_4257_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4256_);
v___x_4258_ = l_Lean_Syntax_isNone(v___x_4257_);
if (v___x_4258_ == 0)
{
uint8_t v___x_4259_; 
lean_inc(v___x_4257_);
v___x_4259_ = l_Lean_Syntax_matchesNull(v___x_4257_, v___x_4224_);
if (v___x_4259_ == 0)
{
lean_object* v___x_4260_; lean_object* v___x_4261_; lean_object* v_env_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; lean_object* v___x_4265_; lean_object* v___y_4266_; uint8_t v___y_4267_; 
lean_dec(v___x_4257_);
lean_inc_n(v_stx_3214_, 2);
v___x_4260_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4261_ = lean_st_ref_get(v___y_4255_);
v_env_4262_ = lean_ctor_get(v___x_4261_, 0);
lean_inc_ref(v_env_4262_);
lean_dec(v___x_4261_);
v___x_4263_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4264_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4263_, v_env_4262_, v___x_4260_);
lean_dec_ref(v_env_4262_);
v___x_4265_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4264_, v___x_4265_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_, v___y_4255_);
v___y_4266_ = _res.v0;
v___y_4267_ = _res.v1;
}
lean_dec(v___x_4264_);
if (v___y_4267_ == 0)
{
lean_object* v_fst_4268_; lean_object* v___x_4270_; uint8_t v_isShared_4271_; uint8_t v_isSharedCheck_4291_; 
v_fst_4268_ = lean_ctor_get(v___y_4266_, 0);
v_isSharedCheck_4291_ = !lean_is_exclusive(v___y_4266_);
if (v_isSharedCheck_4291_ == 0)
{
lean_object* v_unused_4292_; 
v_unused_4292_ = lean_ctor_get(v___y_4266_, 1);
lean_dec(v_unused_4292_);
v___x_4270_ = v___y_4266_;
v_isShared_4271_ = v_isSharedCheck_4291_;
goto v_resetjp_4269_;
}
else
{
lean_inc(v_fst_4268_);
lean_dec(v___y_4266_);
v___x_4270_ = lean_box(0);
v_isShared_4271_ = v_isSharedCheck_4291_;
goto v_resetjp_4269_;
}
v_resetjp_4269_:
{
if (!lean_is_scalar(v_fst_4268_))
{
lean_object* v_val_4289_; uint8_t v_tag_4290_; 
lean_del_object(v___x_4270_);
lean_dec(v___x_4260_);
lean_dec(v_stx_3214_);
v_val_4289_ = lean_ctor_get(v_fst_4268_, 0);
lean_inc(v_val_4289_);
lean_dec_ref_known(v_fst_4268_, 1);
v_tag_4290_ = 0;
struct lean_results_1 _res = {v_val_4289_, v_tag_4290_};
return _res;
}
else
{
lean_object* v___x_4272_; lean_object* v___x_4273_; lean_object* v___x_4275_; 
v___x_4272_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4273_ = l_Lean_MessageData_ofName(v___x_4260_);
lean_inc_ref(v___x_4273_);
if (v_isShared_4271_ == 0)
{
lean_ctor_set_tag(v___x_4270_, 8);
lean_ctor_set(v___x_4270_, 1, v___x_4273_);
lean_ctor_set(v___x_4270_, 0, v___x_4272_);
v___x_4275_ = v___x_4270_;
goto v_reusejp_4274_;
}
else
{
lean_object* v_reuseFailAlloc_4288_; 
v_reuseFailAlloc_4288_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4288_, 0, v___x_4272_);
lean_ctor_set(v_reuseFailAlloc_4288_, 1, v___x_4273_);
v___x_4275_ = v_reuseFailAlloc_4288_;
goto v_reusejp_4274_;
}
v_reusejp_4274_:
{
lean_object* v___x_4276_; lean_object* v___x_4277_; lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; 
v___x_4276_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4277_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4277_, 0, v___x_4275_);
lean_ctor_set(v___x_4277_, 1, v___x_4276_);
v___x_4278_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4279_ = l_Lean_indentD(v___x_4278_);
v___x_4280_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4280_, 0, v___x_4277_);
lean_ctor_set(v___x_4280_, 1, v___x_4279_);
v___x_4281_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4282_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4282_, 0, v___x_4280_);
lean_ctor_set(v___x_4282_, 1, v___x_4281_);
v___x_4283_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4283_, 0, v___x_4282_);
lean_ctor_set(v___x_4283_, 1, v___x_4273_);
v___x_4284_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4285_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4285_, 0, v___x_4283_);
lean_ctor_set(v___x_4285_, 1, v___x_4284_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4285_, v___y_4252_, v___y_4253_, v___y_4254_, v___y_4255_);
}
}
}
}
else
{
uint8_t v_tag_4293_; 
lean_dec(v___x_4260_);
lean_dec(v_stx_3214_);
v_tag_4293_ = 1;
struct lean_results_1 _res = {v___y_4266_, v_tag_4293_};
return _res;
}
}
else
{
lean_object* v___x_4294_; lean_object* v___x_4295_; uint8_t v___x_4296_; 
v___x_4294_ = l_Lean_Syntax_getArg(v___x_4257_, v___x_3266_);
lean_dec(v___x_4257_);
v___x_4295_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__76));
v___x_4296_ = l_Lean_Syntax_isOfKind(v___x_4294_, v___x_4295_);
if (v___x_4296_ == 0)
{
lean_object* v___x_4297_; lean_object* v___x_4298_; lean_object* v_env_4299_; lean_object* v___x_4300_; lean_object* v___x_4301_; lean_object* v___x_4302_; lean_object* v___y_4303_; uint8_t v___y_4304_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4297_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4298_ = lean_st_ref_get(v___y_4255_);
v_env_4299_ = lean_ctor_get(v___x_4298_, 0);
lean_inc_ref(v_env_4299_);
lean_dec(v___x_4298_);
v___x_4300_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4301_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4300_, v_env_4299_, v___x_4297_);
lean_dec_ref(v_env_4299_);
v___x_4302_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4301_, v___x_4302_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_, v___y_4255_);
v___y_4303_ = _res.v0;
v___y_4304_ = _res.v1;
}
lean_dec(v___x_4301_);
if (v___y_4304_ == 0)
{
lean_object* v_fst_4305_; lean_object* v___x_4307_; uint8_t v_isShared_4308_; uint8_t v_isSharedCheck_4328_; 
v_fst_4305_ = lean_ctor_get(v___y_4303_, 0);
v_isSharedCheck_4328_ = !lean_is_exclusive(v___y_4303_);
if (v_isSharedCheck_4328_ == 0)
{
lean_object* v_unused_4329_; 
v_unused_4329_ = lean_ctor_get(v___y_4303_, 1);
lean_dec(v_unused_4329_);
v___x_4307_ = v___y_4303_;
v_isShared_4308_ = v_isSharedCheck_4328_;
goto v_resetjp_4306_;
}
else
{
lean_inc(v_fst_4305_);
lean_dec(v___y_4303_);
v___x_4307_ = lean_box(0);
v_isShared_4308_ = v_isSharedCheck_4328_;
goto v_resetjp_4306_;
}
v_resetjp_4306_:
{
if (!lean_is_scalar(v_fst_4305_))
{
lean_object* v_val_4326_; uint8_t v_tag_4327_; 
lean_del_object(v___x_4307_);
lean_dec(v___x_4297_);
lean_dec(v_stx_3214_);
v_val_4326_ = lean_ctor_get(v_fst_4305_, 0);
lean_inc(v_val_4326_);
lean_dec_ref_known(v_fst_4305_, 1);
v_tag_4327_ = 0;
struct lean_results_1 _res = {v_val_4326_, v_tag_4327_};
return _res;
}
else
{
lean_object* v___x_4309_; lean_object* v___x_4310_; lean_object* v___x_4312_; 
v___x_4309_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4310_ = l_Lean_MessageData_ofName(v___x_4297_);
lean_inc_ref(v___x_4310_);
if (v_isShared_4308_ == 0)
{
lean_ctor_set_tag(v___x_4307_, 8);
lean_ctor_set(v___x_4307_, 1, v___x_4310_);
lean_ctor_set(v___x_4307_, 0, v___x_4309_);
v___x_4312_ = v___x_4307_;
goto v_reusejp_4311_;
}
else
{
lean_object* v_reuseFailAlloc_4325_; 
v_reuseFailAlloc_4325_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4325_, 0, v___x_4309_);
lean_ctor_set(v_reuseFailAlloc_4325_, 1, v___x_4310_);
v___x_4312_ = v_reuseFailAlloc_4325_;
goto v_reusejp_4311_;
}
v_reusejp_4311_:
{
lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4315_; lean_object* v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; 
v___x_4313_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4314_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4314_, 0, v___x_4312_);
lean_ctor_set(v___x_4314_, 1, v___x_4313_);
v___x_4315_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4316_ = l_Lean_indentD(v___x_4315_);
v___x_4317_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4317_, 0, v___x_4314_);
lean_ctor_set(v___x_4317_, 1, v___x_4316_);
v___x_4318_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4319_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4319_, 0, v___x_4317_);
lean_ctor_set(v___x_4319_, 1, v___x_4318_);
v___x_4320_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4320_, 0, v___x_4319_);
lean_ctor_set(v___x_4320_, 1, v___x_4310_);
v___x_4321_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4322_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4322_, 0, v___x_4320_);
lean_ctor_set(v___x_4322_, 1, v___x_4321_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4322_, v___y_4252_, v___y_4253_, v___y_4254_, v___y_4255_);
}
}
}
}
else
{
uint8_t v_tag_4330_; 
lean_dec(v___x_4297_);
lean_dec(v_stx_3214_);
v_tag_4330_ = 1;
struct lean_results_1 _res = {v___y_4303_, v_tag_4330_};
return _res;
}
}
else
{
v___y_4226_ = v___y_4249_;
v___y_4227_ = v___y_4250_;
v___y_4228_ = v___y_4251_;
v___y_4229_ = v___y_4252_;
v___y_4230_ = v___y_4253_;
v___y_4231_ = v___y_4254_;
v___y_4232_ = v___y_4255_;
goto v___jp_4225_;
}
}
}
else
{
lean_dec(v___x_4257_);
v___y_4226_ = v___y_4249_;
v___y_4227_ = v___y_4250_;
v___y_4228_ = v___y_4251_;
v___y_4229_ = v___y_4252_;
v___y_4230_ = v___y_4253_;
v___y_4231_ = v___y_4254_;
v___y_4232_ = v___y_4255_;
goto v___jp_4225_;
}
}
v___jp_4331_:
{
size_t v_sz_4333_; size_t v___x_4334_; lean_object* v___x_4335_; 
v_sz_4333_ = lean_array_size(v___y_4332_);
v___x_4334_ = ((size_t)0ULL);
v___x_4335_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__14(v_sz_4333_, v___x_4334_, v___y_4332_);
if (!lean_is_scalar(v___x_4335_))
{
lean_object* v___x_4370_; lean_object* v___x_4371_; uint8_t v___x_4372_; 
lean_dec_ref_known(v___x_4335_, 1);
v___x_4370_ = lean_unsigned_to_nat(2u);
v___x_4371_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4370_);
v___x_4372_ = l_Lean_Syntax_isNone(v___x_4371_);
if (v___x_4372_ == 0)
{
uint8_t v___x_4373_; 
lean_inc(v___x_4371_);
v___x_4373_ = l_Lean_Syntax_matchesNull(v___x_4371_, v___x_4224_);
if (v___x_4373_ == 0)
{
lean_object* v___x_4374_; lean_object* v___x_4375_; lean_object* v_env_4376_; lean_object* v___x_4377_; lean_object* v___x_4378_; lean_object* v___x_4379_; lean_object* v___y_4380_; uint8_t v___y_4381_; 
lean_dec(v___x_4371_);
lean_inc_n(v_stx_3214_, 2);
v___x_4374_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4375_ = lean_st_ref_get(v_a_3221_);
v_env_4376_ = lean_ctor_get(v___x_4375_, 0);
lean_inc_ref(v_env_4376_);
lean_dec(v___x_4375_);
v___x_4377_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4378_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4377_, v_env_4376_, v___x_4374_);
lean_dec_ref(v_env_4376_);
v___x_4379_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4378_, v___x_4379_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4380_ = _res.v0;
v___y_4381_ = _res.v1;
}
lean_dec(v___x_4378_);
if (v___y_4381_ == 0)
{
lean_object* v_fst_4382_; lean_object* v___x_4384_; uint8_t v_isShared_4385_; uint8_t v_isSharedCheck_4405_; 
v_fst_4382_ = lean_ctor_get(v___y_4380_, 0);
v_isSharedCheck_4405_ = !lean_is_exclusive(v___y_4380_);
if (v_isSharedCheck_4405_ == 0)
{
lean_object* v_unused_4406_; 
v_unused_4406_ = lean_ctor_get(v___y_4380_, 1);
lean_dec(v_unused_4406_);
v___x_4384_ = v___y_4380_;
v_isShared_4385_ = v_isSharedCheck_4405_;
goto v_resetjp_4383_;
}
else
{
lean_inc(v_fst_4382_);
lean_dec(v___y_4380_);
v___x_4384_ = lean_box(0);
v_isShared_4385_ = v_isSharedCheck_4405_;
goto v_resetjp_4383_;
}
v_resetjp_4383_:
{
if (!lean_is_scalar(v_fst_4382_))
{
lean_object* v_val_4403_; uint8_t v_tag_4404_; 
lean_del_object(v___x_4384_);
lean_dec(v___x_4374_);
lean_dec(v_stx_3214_);
v_val_4403_ = lean_ctor_get(v_fst_4382_, 0);
lean_inc(v_val_4403_);
lean_dec_ref_known(v_fst_4382_, 1);
v_tag_4404_ = 0;
struct lean_results_1 _res = {v_val_4403_, v_tag_4404_};
return _res;
}
else
{
lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v___x_4389_; 
v___x_4386_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4387_ = l_Lean_MessageData_ofName(v___x_4374_);
lean_inc_ref(v___x_4387_);
if (v_isShared_4385_ == 0)
{
lean_ctor_set_tag(v___x_4384_, 8);
lean_ctor_set(v___x_4384_, 1, v___x_4387_);
lean_ctor_set(v___x_4384_, 0, v___x_4386_);
v___x_4389_ = v___x_4384_;
goto v_reusejp_4388_;
}
else
{
lean_object* v_reuseFailAlloc_4402_; 
v_reuseFailAlloc_4402_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4402_, 0, v___x_4386_);
lean_ctor_set(v_reuseFailAlloc_4402_, 1, v___x_4387_);
v___x_4389_ = v_reuseFailAlloc_4402_;
goto v_reusejp_4388_;
}
v_reusejp_4388_:
{
lean_object* v___x_4390_; lean_object* v___x_4391_; lean_object* v___x_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; lean_object* v___x_4395_; lean_object* v___x_4396_; lean_object* v___x_4397_; lean_object* v___x_4398_; lean_object* v___x_4399_; 
v___x_4390_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4391_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4391_, 0, v___x_4389_);
lean_ctor_set(v___x_4391_, 1, v___x_4390_);
v___x_4392_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4393_ = l_Lean_indentD(v___x_4392_);
v___x_4394_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4394_, 0, v___x_4391_);
lean_ctor_set(v___x_4394_, 1, v___x_4393_);
v___x_4395_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4396_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4396_, 0, v___x_4394_);
lean_ctor_set(v___x_4396_, 1, v___x_4395_);
v___x_4397_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4397_, 0, v___x_4396_);
lean_ctor_set(v___x_4397_, 1, v___x_4387_);
v___x_4398_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4399_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4399_, 0, v___x_4397_);
lean_ctor_set(v___x_4399_, 1, v___x_4398_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4399_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4407_; 
lean_dec(v___x_4374_);
lean_dec(v_stx_3214_);
v_tag_4407_ = 1;
struct lean_results_1 _res = {v___y_4380_, v_tag_4407_};
return _res;
}
}
else
{
lean_object* v___x_4408_; lean_object* v___x_4409_; uint8_t v___x_4410_; 
v___x_4408_ = l_Lean_Syntax_getArg(v___x_4371_, v___x_3266_);
lean_dec(v___x_4371_);
v___x_4409_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__78));
v___x_4410_ = l_Lean_Syntax_isOfKind(v___x_4408_, v___x_4409_);
if (v___x_4410_ == 0)
{
lean_object* v___x_4411_; lean_object* v___x_4412_; lean_object* v_env_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; lean_object* v___x_4416_; lean_object* v___y_4417_; uint8_t v___y_4418_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4411_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4412_ = lean_st_ref_get(v_a_3221_);
v_env_4413_ = lean_ctor_get(v___x_4412_, 0);
lean_inc_ref(v_env_4413_);
lean_dec(v___x_4412_);
v___x_4414_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4415_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4414_, v_env_4413_, v___x_4411_);
lean_dec_ref(v_env_4413_);
v___x_4416_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4415_, v___x_4416_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4417_ = _res.v0;
v___y_4418_ = _res.v1;
}
lean_dec(v___x_4415_);
if (v___y_4418_ == 0)
{
lean_object* v_fst_4419_; lean_object* v___x_4421_; uint8_t v_isShared_4422_; uint8_t v_isSharedCheck_4442_; 
v_fst_4419_ = lean_ctor_get(v___y_4417_, 0);
v_isSharedCheck_4442_ = !lean_is_exclusive(v___y_4417_);
if (v_isSharedCheck_4442_ == 0)
{
lean_object* v_unused_4443_; 
v_unused_4443_ = lean_ctor_get(v___y_4417_, 1);
lean_dec(v_unused_4443_);
v___x_4421_ = v___y_4417_;
v_isShared_4422_ = v_isSharedCheck_4442_;
goto v_resetjp_4420_;
}
else
{
lean_inc(v_fst_4419_);
lean_dec(v___y_4417_);
v___x_4421_ = lean_box(0);
v_isShared_4422_ = v_isSharedCheck_4442_;
goto v_resetjp_4420_;
}
v_resetjp_4420_:
{
if (!lean_is_scalar(v_fst_4419_))
{
lean_object* v_val_4440_; uint8_t v_tag_4441_; 
lean_del_object(v___x_4421_);
lean_dec(v___x_4411_);
lean_dec(v_stx_3214_);
v_val_4440_ = lean_ctor_get(v_fst_4419_, 0);
lean_inc(v_val_4440_);
lean_dec_ref_known(v_fst_4419_, 1);
v_tag_4441_ = 0;
struct lean_results_1 _res = {v_val_4440_, v_tag_4441_};
return _res;
}
else
{
lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4426_; 
v___x_4423_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4424_ = l_Lean_MessageData_ofName(v___x_4411_);
lean_inc_ref(v___x_4424_);
if (v_isShared_4422_ == 0)
{
lean_ctor_set_tag(v___x_4421_, 8);
lean_ctor_set(v___x_4421_, 1, v___x_4424_);
lean_ctor_set(v___x_4421_, 0, v___x_4423_);
v___x_4426_ = v___x_4421_;
goto v_reusejp_4425_;
}
else
{
lean_object* v_reuseFailAlloc_4439_; 
v_reuseFailAlloc_4439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4439_, 0, v___x_4423_);
lean_ctor_set(v_reuseFailAlloc_4439_, 1, v___x_4424_);
v___x_4426_ = v_reuseFailAlloc_4439_;
goto v_reusejp_4425_;
}
v_reusejp_4425_:
{
lean_object* v___x_4427_; lean_object* v___x_4428_; lean_object* v___x_4429_; lean_object* v___x_4430_; lean_object* v___x_4431_; lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; lean_object* v___x_4436_; 
v___x_4427_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4428_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4428_, 0, v___x_4426_);
lean_ctor_set(v___x_4428_, 1, v___x_4427_);
v___x_4429_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4430_ = l_Lean_indentD(v___x_4429_);
v___x_4431_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4431_, 0, v___x_4428_);
lean_ctor_set(v___x_4431_, 1, v___x_4430_);
v___x_4432_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4433_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4433_, 0, v___x_4431_);
lean_ctor_set(v___x_4433_, 1, v___x_4432_);
v___x_4434_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4434_, 0, v___x_4433_);
lean_ctor_set(v___x_4434_, 1, v___x_4424_);
v___x_4435_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4436_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4436_, 0, v___x_4434_);
lean_ctor_set(v___x_4436_, 1, v___x_4435_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4436_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4444_; 
lean_dec(v___x_4411_);
lean_dec(v_stx_3214_);
v_tag_4444_ = 1;
struct lean_results_1 _res = {v___y_4417_, v_tag_4444_};
return _res;
}
}
else
{
v___y_4249_ = v_a_3215_;
v___y_4250_ = v_a_3216_;
v___y_4251_ = v_a_3217_;
v___y_4252_ = v_a_3218_;
v___y_4253_ = v_a_3219_;
v___y_4254_ = v_a_3220_;
v___y_4255_ = v_a_3221_;
goto v___jp_4248_;
}
}
}
else
{
lean_dec(v___x_4371_);
v___y_4249_ = v_a_3215_;
v___y_4250_ = v_a_3216_;
v___y_4251_ = v_a_3217_;
v___y_4252_ = v_a_3218_;
v___y_4253_ = v_a_3219_;
v___y_4254_ = v_a_3220_;
v___y_4255_ = v_a_3221_;
goto v___jp_4248_;
}
}
else
{
lean_object* v___x_4336_; lean_object* v___x_4337_; lean_object* v_env_4338_; lean_object* v___x_4339_; lean_object* v___x_4340_; lean_object* v___x_4341_; lean_object* v___y_4342_; uint8_t v___y_4343_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4336_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4337_ = lean_st_ref_get(v_a_3221_);
v_env_4338_ = lean_ctor_get(v___x_4337_, 0);
lean_inc_ref(v_env_4338_);
lean_dec(v___x_4337_);
v___x_4339_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4340_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4339_, v_env_4338_, v___x_4336_);
lean_dec_ref(v_env_4338_);
v___x_4341_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4340_, v___x_4341_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4342_ = _res.v0;
v___y_4343_ = _res.v1;
}
lean_dec(v___x_4340_);
if (v___y_4343_ == 0)
{
lean_object* v_fst_4344_; lean_object* v___x_4346_; uint8_t v_isShared_4347_; uint8_t v_isSharedCheck_4367_; 
v_fst_4344_ = lean_ctor_get(v___y_4342_, 0);
v_isSharedCheck_4367_ = !lean_is_exclusive(v___y_4342_);
if (v_isSharedCheck_4367_ == 0)
{
lean_object* v_unused_4368_; 
v_unused_4368_ = lean_ctor_get(v___y_4342_, 1);
lean_dec(v_unused_4368_);
v___x_4346_ = v___y_4342_;
v_isShared_4347_ = v_isSharedCheck_4367_;
goto v_resetjp_4345_;
}
else
{
lean_inc(v_fst_4344_);
lean_dec(v___y_4342_);
v___x_4346_ = lean_box(0);
v_isShared_4347_ = v_isSharedCheck_4367_;
goto v_resetjp_4345_;
}
v_resetjp_4345_:
{
if (!lean_is_scalar(v_fst_4344_))
{
lean_object* v_val_4365_; uint8_t v_tag_4366_; 
lean_del_object(v___x_4346_);
lean_dec(v___x_4336_);
lean_dec(v_stx_3214_);
v_val_4365_ = lean_ctor_get(v_fst_4344_, 0);
lean_inc(v_val_4365_);
lean_dec_ref_known(v_fst_4344_, 1);
v_tag_4366_ = 0;
struct lean_results_1 _res = {v_val_4365_, v_tag_4366_};
return _res;
}
else
{
lean_object* v___x_4348_; lean_object* v___x_4349_; lean_object* v___x_4351_; 
v___x_4348_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4349_ = l_Lean_MessageData_ofName(v___x_4336_);
lean_inc_ref(v___x_4349_);
if (v_isShared_4347_ == 0)
{
lean_ctor_set_tag(v___x_4346_, 8);
lean_ctor_set(v___x_4346_, 1, v___x_4349_);
lean_ctor_set(v___x_4346_, 0, v___x_4348_);
v___x_4351_ = v___x_4346_;
goto v_reusejp_4350_;
}
else
{
lean_object* v_reuseFailAlloc_4364_; 
v_reuseFailAlloc_4364_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4364_, 0, v___x_4348_);
lean_ctor_set(v_reuseFailAlloc_4364_, 1, v___x_4349_);
v___x_4351_ = v_reuseFailAlloc_4364_;
goto v_reusejp_4350_;
}
v_reusejp_4350_:
{
lean_object* v___x_4352_; lean_object* v___x_4353_; lean_object* v___x_4354_; lean_object* v___x_4355_; lean_object* v___x_4356_; lean_object* v___x_4357_; lean_object* v___x_4358_; lean_object* v___x_4359_; lean_object* v___x_4360_; lean_object* v___x_4361_; 
v___x_4352_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4353_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4353_, 0, v___x_4351_);
lean_ctor_set(v___x_4353_, 1, v___x_4352_);
v___x_4354_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4355_ = l_Lean_indentD(v___x_4354_);
v___x_4356_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4356_, 0, v___x_4353_);
lean_ctor_set(v___x_4356_, 1, v___x_4355_);
v___x_4357_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4358_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4358_, 0, v___x_4356_);
lean_ctor_set(v___x_4358_, 1, v___x_4357_);
v___x_4359_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4359_, 0, v___x_4358_);
lean_ctor_set(v___x_4359_, 1, v___x_4349_);
v___x_4360_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4361_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4361_, 0, v___x_4359_);
lean_ctor_set(v___x_4361_, 1, v___x_4360_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4361_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4369_; 
lean_dec(v___x_4336_);
lean_dec(v_stx_3214_);
v_tag_4369_ = 1;
struct lean_results_1 _res = {v___y_4342_, v_tag_4369_};
return _res;
}
}
}
}
v___jp_3579_:
{
lean_object* v___x_3584_; uint8_t v_tag_3585_; 
v___x_3584_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_3584_, 0, v___y_3580_);
lean_ctor_set(v___x_3584_, 1, v___y_3582_);
lean_ctor_set_uint8(v___x_3584_, sizeof(void*)*2, v___x_3578_);
lean_ctor_set_uint8(v___x_3584_, sizeof(void*)*2 + 1, v___x_3578_);
lean_ctor_set_uint8(v___x_3584_, sizeof(void*)*2 + 2, v___y_3581_);
lean_ctor_set_uint8(v___x_3584_, sizeof(void*)*2 + 3, v___y_3583_);
v_tag_3585_ = 0;
struct lean_results_1 _res = {v___x_3584_, v_tag_3585_};
return _res;
}
}
else
{
lean_object* v___x_4458_; lean_object* v___x_4459_; lean_object* v___x_4460_; lean_object* v___x_4461_; lean_object* v___x_4462_; lean_object* v___y_4463_; uint8_t v___y_4464_; 
lean_del_object(v___x_3263_);
v___x_4458_ = lean_unsigned_to_nat(1u);
v___x_4459_ = lean_unsigned_to_nat(3u);
v___x_4460_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4459_);
lean_dec(v_stx_3214_);
v___x_4461_ = l_Lean_NameSet_empty;
v___x_4462_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_4462_, 0, v___x_4458_);
lean_ctor_set(v___x_4462_, 1, v___x_4461_);
lean_ctor_set_uint8(v___x_4462_, sizeof(void*)*2, v___x_3574_);
lean_ctor_set_uint8(v___x_4462_, sizeof(void*)*2 + 1, v___x_3574_);
lean_ctor_set_uint8(v___x_4462_, sizeof(void*)*2 + 2, v___x_3574_);
lean_ctor_set_uint8(v___x_4462_, sizeof(void*)*2 + 3, v___x_3574_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_4460_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4463_ = _res.v0;
v___y_4464_ = _res.v1;
}
if (v___y_4464_ == 0)
{
lean_object* v___x_4465_; uint8_t v_tag_4466_; 
v___x_4465_ = l_Lean_Elab_Do_ControlInfo_alternative(v___x_4462_, v___y_4463_);
v_tag_4466_ = 0;
struct lean_results_1 _res = {v___x_4465_, v_tag_4466_};
return _res;
}
else
{
lean_dec_ref_known(v___x_4462_, 2);
struct lean_results_1 _res = {v___y_4463_, v___y_4464_};
return _res;
}
}
}
else
{
lean_object* v___x_4467_; lean_object* v___x_4468_; lean_object* v___x_4469_; size_t v_sz_4470_; size_t v___x_4471_; lean_object* v___x_4472_; 
lean_del_object(v___x_3263_);
v___x_4467_ = lean_unsigned_to_nat(4u);
v___x_4468_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4467_);
v___x_4469_ = l_Lean_Syntax_getArgs(v___x_4468_);
lean_dec(v___x_4468_);
v_sz_4470_ = lean_array_size(v___x_4469_);
v___x_4471_ = ((size_t)0ULL);
v___x_4472_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15(v_sz_4470_, v___x_4471_, v___x_4469_);
if (!lean_is_scalar(v___x_4472_))
{
lean_object* v_val_4507_; lean_object* v___x_4509_; uint8_t v_isShared_4510_; uint8_t v_isSharedCheck_4577_; 
v_val_4507_ = lean_ctor_get(v___x_4472_, 0);
v_isSharedCheck_4577_ = !lean_is_exclusive(v___x_4472_);
if (v_isSharedCheck_4577_ == 0)
{
v___x_4509_ = v___x_4472_;
v_isShared_4510_ = v_isSharedCheck_4577_;
goto v_resetjp_4508_;
}
else
{
lean_inc(v_val_4507_);
lean_dec(v___x_4472_);
v___x_4509_ = lean_box(0);
v_isShared_4510_ = v_isSharedCheck_4577_;
goto v_resetjp_4508_;
}
v_resetjp_4508_:
{
lean_object* v___x_4511_; lean_object* v___x_4512_; lean_object* v_elseSeq_x3f_4514_; lean_object* v___y_4515_; lean_object* v___y_4516_; lean_object* v___y_4517_; lean_object* v___y_4518_; lean_object* v___y_4519_; lean_object* v___y_4520_; lean_object* v___y_4521_; lean_object* v___x_4532_; lean_object* v___x_4533_; uint8_t v___x_4534_; 
v___x_4511_ = lean_unsigned_to_nat(3u);
v___x_4512_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4511_);
v___x_4532_ = lean_unsigned_to_nat(5u);
v___x_4533_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4532_);
v___x_4534_ = l_Lean_Syntax_isNone(v___x_4533_);
if (v___x_4534_ == 0)
{
lean_object* v___x_4535_; uint8_t v___x_4536_; 
v___x_4535_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_4533_);
v___x_4536_ = l_Lean_Syntax_matchesNull(v___x_4533_, v___x_4535_);
if (v___x_4536_ == 0)
{
lean_object* v___x_4537_; lean_object* v___x_4538_; lean_object* v_env_4539_; lean_object* v___x_4540_; lean_object* v___x_4541_; lean_object* v___x_4542_; lean_object* v___y_4543_; uint8_t v___y_4544_; 
lean_dec(v___x_4533_);
lean_dec(v___x_4512_);
lean_del_object(v___x_4509_);
lean_dec(v_val_4507_);
lean_inc_n(v_stx_3214_, 2);
v___x_4537_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4538_ = lean_st_ref_get(v_a_3221_);
v_env_4539_ = lean_ctor_get(v___x_4538_, 0);
lean_inc_ref(v_env_4539_);
lean_dec(v___x_4538_);
v___x_4540_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4541_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4540_, v_env_4539_, v___x_4537_);
lean_dec_ref(v_env_4539_);
v___x_4542_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4541_, v___x_4542_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4543_ = _res.v0;
v___y_4544_ = _res.v1;
}
lean_dec(v___x_4541_);
if (v___y_4544_ == 0)
{
lean_object* v_fst_4545_; lean_object* v___x_4547_; uint8_t v_isShared_4548_; uint8_t v_isSharedCheck_4568_; 
v_fst_4545_ = lean_ctor_get(v___y_4543_, 0);
v_isSharedCheck_4568_ = !lean_is_exclusive(v___y_4543_);
if (v_isSharedCheck_4568_ == 0)
{
lean_object* v_unused_4569_; 
v_unused_4569_ = lean_ctor_get(v___y_4543_, 1);
lean_dec(v_unused_4569_);
v___x_4547_ = v___y_4543_;
v_isShared_4548_ = v_isSharedCheck_4568_;
goto v_resetjp_4546_;
}
else
{
lean_inc(v_fst_4545_);
lean_dec(v___y_4543_);
v___x_4547_ = lean_box(0);
v_isShared_4548_ = v_isSharedCheck_4568_;
goto v_resetjp_4546_;
}
v_resetjp_4546_:
{
if (!lean_is_scalar(v_fst_4545_))
{
lean_object* v_val_4566_; uint8_t v_tag_4567_; 
lean_del_object(v___x_4547_);
lean_dec(v___x_4537_);
lean_dec(v_stx_3214_);
v_val_4566_ = lean_ctor_get(v_fst_4545_, 0);
lean_inc(v_val_4566_);
lean_dec_ref_known(v_fst_4545_, 1);
v_tag_4567_ = 0;
struct lean_results_1 _res = {v_val_4566_, v_tag_4567_};
return _res;
}
else
{
lean_object* v___x_4549_; lean_object* v___x_4550_; lean_object* v___x_4552_; 
v___x_4549_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4550_ = l_Lean_MessageData_ofName(v___x_4537_);
lean_inc_ref(v___x_4550_);
if (v_isShared_4548_ == 0)
{
lean_ctor_set_tag(v___x_4547_, 8);
lean_ctor_set(v___x_4547_, 1, v___x_4550_);
lean_ctor_set(v___x_4547_, 0, v___x_4549_);
v___x_4552_ = v___x_4547_;
goto v_reusejp_4551_;
}
else
{
lean_object* v_reuseFailAlloc_4565_; 
v_reuseFailAlloc_4565_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4565_, 0, v___x_4549_);
lean_ctor_set(v_reuseFailAlloc_4565_, 1, v___x_4550_);
v___x_4552_ = v_reuseFailAlloc_4565_;
goto v_reusejp_4551_;
}
v_reusejp_4551_:
{
lean_object* v___x_4553_; lean_object* v___x_4554_; lean_object* v___x_4555_; lean_object* v___x_4556_; lean_object* v___x_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4561_; lean_object* v___x_4562_; 
v___x_4553_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4554_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4554_, 0, v___x_4552_);
lean_ctor_set(v___x_4554_, 1, v___x_4553_);
v___x_4555_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4556_ = l_Lean_indentD(v___x_4555_);
v___x_4557_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4557_, 0, v___x_4554_);
lean_ctor_set(v___x_4557_, 1, v___x_4556_);
v___x_4558_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4559_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4559_, 0, v___x_4557_);
lean_ctor_set(v___x_4559_, 1, v___x_4558_);
v___x_4560_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4560_, 0, v___x_4559_);
lean_ctor_set(v___x_4560_, 1, v___x_4550_);
v___x_4561_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4562_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4562_, 0, v___x_4560_);
lean_ctor_set(v___x_4562_, 1, v___x_4561_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4562_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4570_; 
lean_dec(v___x_4537_);
lean_dec(v_stx_3214_);
v_tag_4570_ = 1;
struct lean_results_1 _res = {v___y_4543_, v_tag_4570_};
return _res;
}
}
else
{
lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4574_; 
lean_dec(v_stx_3214_);
v___x_4571_ = lean_unsigned_to_nat(1u);
v___x_4572_ = l_Lean_Syntax_getArg(v___x_4533_, v___x_4571_);
lean_dec(v___x_4533_);
if (v_isShared_4510_ == 0)
{
lean_ctor_set(v___x_4509_, 0, v___x_4572_);
v___x_4574_ = v___x_4509_;
goto v_reusejp_4573_;
}
else
{
lean_object* v_reuseFailAlloc_4575_; 
v_reuseFailAlloc_4575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4575_, 0, v___x_4572_);
v___x_4574_ = v_reuseFailAlloc_4575_;
goto v_reusejp_4573_;
}
v_reusejp_4573_:
{
v_elseSeq_x3f_4514_ = v___x_4574_;
v___y_4515_ = v_a_3215_;
v___y_4516_ = v_a_3216_;
v___y_4517_ = v_a_3217_;
v___y_4518_ = v_a_3218_;
v___y_4519_ = v_a_3219_;
v___y_4520_ = v_a_3220_;
v___y_4521_ = v_a_3221_;
goto v___jp_4513_;
}
}
}
else
{
lean_object* v___x_4576_; 
lean_dec(v___x_4533_);
lean_del_object(v___x_4509_);
lean_dec(v_stx_3214_);
v___x_4576_ = lean_box(0);
v_elseSeq_x3f_4514_ = v___x_4576_;
v___y_4515_ = v_a_3215_;
v___y_4516_ = v_a_3216_;
v___y_4517_ = v_a_3217_;
v___y_4518_ = v_a_3218_;
v___y_4519_ = v_a_3219_;
v___y_4520_ = v_a_3220_;
v___y_4521_ = v_a_3221_;
goto v___jp_4513_;
}
v___jp_4513_:
{
lean_object* v___y_4522_; uint8_t v___y_4523_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofOptionSeq(v_elseSeq_x3f_4514_, v___y_4515_, v___y_4516_, v___y_4517_, v___y_4518_, v___y_4519_, v___y_4520_, v___y_4521_);
v___y_4522_ = _res.v0;
v___y_4523_ = _res.v1;
}
if (v___y_4523_ == 0)
{
lean_object* v___x_4524_; size_t v_sz_4525_; lean_object* v___y_4526_; uint8_t v___y_4527_; 
v___x_4524_ = l_Array_reverse___redArg(v_val_4507_);
v_sz_4525_ = lean_array_size(v___x_4524_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__7(v___x_4524_, v_sz_4525_, v___x_4471_, v___y_4522_, v___y_4515_, v___y_4516_, v___y_4517_, v___y_4518_, v___y_4519_, v___y_4520_, v___y_4521_);
v___y_4526_ = _res.v0;
v___y_4527_ = _res.v1;
}
lean_dec_ref(v___x_4524_);
if (v___y_4527_ == 0)
{
lean_object* v___y_4528_; uint8_t v___y_4529_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_4512_, v___y_4515_, v___y_4516_, v___y_4517_, v___y_4518_, v___y_4519_, v___y_4520_, v___y_4521_);
v___y_4528_ = _res.v0;
v___y_4529_ = _res.v1;
}
if (v___y_4529_ == 0)
{
lean_object* v___x_4530_; uint8_t v_tag_4531_; 
v___x_4530_ = l_Lean_Elab_Do_ControlInfo_alternative(v___y_4528_, v___y_4526_);
v_tag_4531_ = 0;
struct lean_results_1 _res = {v___x_4530_, v_tag_4531_};
return _res;
}
else
{
lean_dec(v___y_4526_);
struct lean_results_1 _res = {v___y_4528_, v___y_4529_};
return _res;
}
}
else
{
lean_dec(v___x_4512_);
struct lean_results_1 _res = {v___y_4526_, v___y_4527_};
return _res;
}
}
else
{
lean_dec(v___x_4512_);
lean_dec(v_val_4507_);
struct lean_results_1 _res = {v___y_4522_, v___y_4523_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4473_; lean_object* v___x_4474_; lean_object* v_env_4475_; lean_object* v___x_4476_; lean_object* v___x_4477_; lean_object* v___x_4478_; lean_object* v___y_4479_; uint8_t v___y_4480_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4473_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4474_ = lean_st_ref_get(v_a_3221_);
v_env_4475_ = lean_ctor_get(v___x_4474_, 0);
lean_inc_ref(v_env_4475_);
lean_dec(v___x_4474_);
v___x_4476_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4477_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4476_, v_env_4475_, v___x_4473_);
lean_dec_ref(v_env_4475_);
v___x_4478_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4477_, v___x_4478_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4479_ = _res.v0;
v___y_4480_ = _res.v1;
}
lean_dec(v___x_4477_);
if (v___y_4480_ == 0)
{
lean_object* v_fst_4481_; lean_object* v___x_4483_; uint8_t v_isShared_4484_; uint8_t v_isSharedCheck_4504_; 
v_fst_4481_ = lean_ctor_get(v___y_4479_, 0);
v_isSharedCheck_4504_ = !lean_is_exclusive(v___y_4479_);
if (v_isSharedCheck_4504_ == 0)
{
lean_object* v_unused_4505_; 
v_unused_4505_ = lean_ctor_get(v___y_4479_, 1);
lean_dec(v_unused_4505_);
v___x_4483_ = v___y_4479_;
v_isShared_4484_ = v_isSharedCheck_4504_;
goto v_resetjp_4482_;
}
else
{
lean_inc(v_fst_4481_);
lean_dec(v___y_4479_);
v___x_4483_ = lean_box(0);
v_isShared_4484_ = v_isSharedCheck_4504_;
goto v_resetjp_4482_;
}
v_resetjp_4482_:
{
if (!lean_is_scalar(v_fst_4481_))
{
lean_object* v_val_4502_; uint8_t v_tag_4503_; 
lean_del_object(v___x_4483_);
lean_dec(v___x_4473_);
lean_dec(v_stx_3214_);
v_val_4502_ = lean_ctor_get(v_fst_4481_, 0);
lean_inc(v_val_4502_);
lean_dec_ref_known(v_fst_4481_, 1);
v_tag_4503_ = 0;
struct lean_results_1 _res = {v_val_4502_, v_tag_4503_};
return _res;
}
else
{
lean_object* v___x_4485_; lean_object* v___x_4486_; lean_object* v___x_4488_; 
v___x_4485_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4486_ = l_Lean_MessageData_ofName(v___x_4473_);
lean_inc_ref(v___x_4486_);
if (v_isShared_4484_ == 0)
{
lean_ctor_set_tag(v___x_4483_, 8);
lean_ctor_set(v___x_4483_, 1, v___x_4486_);
lean_ctor_set(v___x_4483_, 0, v___x_4485_);
v___x_4488_ = v___x_4483_;
goto v_reusejp_4487_;
}
else
{
lean_object* v_reuseFailAlloc_4501_; 
v_reuseFailAlloc_4501_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4501_, 0, v___x_4485_);
lean_ctor_set(v_reuseFailAlloc_4501_, 1, v___x_4486_);
v___x_4488_ = v_reuseFailAlloc_4501_;
goto v_reusejp_4487_;
}
v_reusejp_4487_:
{
lean_object* v___x_4489_; lean_object* v___x_4490_; lean_object* v___x_4491_; lean_object* v___x_4492_; lean_object* v___x_4493_; lean_object* v___x_4494_; lean_object* v___x_4495_; lean_object* v___x_4496_; lean_object* v___x_4497_; lean_object* v___x_4498_; 
v___x_4489_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4490_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4490_, 0, v___x_4488_);
lean_ctor_set(v___x_4490_, 1, v___x_4489_);
v___x_4491_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4492_ = l_Lean_indentD(v___x_4491_);
v___x_4493_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4493_, 0, v___x_4490_);
lean_ctor_set(v___x_4493_, 1, v___x_4492_);
v___x_4494_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4495_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4495_, 0, v___x_4493_);
lean_ctor_set(v___x_4495_, 1, v___x_4494_);
v___x_4496_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4496_, 0, v___x_4495_);
lean_ctor_set(v___x_4496_, 1, v___x_4486_);
v___x_4497_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4498_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4498_, 0, v___x_4496_);
lean_ctor_set(v___x_4498_, 1, v___x_4497_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4498_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4506_; 
lean_dec(v___x_4473_);
lean_dec(v_stx_3214_);
v_tag_4506_ = 1;
struct lean_results_1 _res = {v___y_4479_, v_tag_4506_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4578_; lean_object* v___y_4580_; lean_object* v___y_4581_; lean_object* v___y_4582_; lean_object* v___y_4583_; lean_object* v___y_4584_; lean_object* v___y_4585_; lean_object* v___y_4586_; lean_object* v___x_4662_; uint8_t v___x_4663_; 
lean_del_object(v___x_3263_);
v___x_4578_ = lean_unsigned_to_nat(1u);
v___x_4662_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4578_);
v___x_4663_ = l_Lean_Syntax_isNone(v___x_4662_);
if (v___x_4663_ == 0)
{
uint8_t v___x_4664_; 
lean_inc(v___x_4662_);
v___x_4664_ = l_Lean_Syntax_matchesNull(v___x_4662_, v___x_4578_);
if (v___x_4664_ == 0)
{
lean_object* v___x_4665_; lean_object* v___x_4666_; lean_object* v_env_4667_; lean_object* v___x_4668_; lean_object* v___x_4669_; lean_object* v___x_4670_; lean_object* v___y_4671_; uint8_t v___y_4672_; 
lean_dec(v___x_4662_);
lean_inc_n(v_stx_3214_, 2);
v___x_4665_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4666_ = lean_st_ref_get(v_a_3221_);
v_env_4667_ = lean_ctor_get(v___x_4666_, 0);
lean_inc_ref(v_env_4667_);
lean_dec(v___x_4666_);
v___x_4668_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4669_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4668_, v_env_4667_, v___x_4665_);
lean_dec_ref(v_env_4667_);
v___x_4670_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4669_, v___x_4670_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4671_ = _res.v0;
v___y_4672_ = _res.v1;
}
lean_dec(v___x_4669_);
if (v___y_4672_ == 0)
{
lean_object* v_fst_4673_; lean_object* v___x_4675_; uint8_t v_isShared_4676_; uint8_t v_isSharedCheck_4696_; 
v_fst_4673_ = lean_ctor_get(v___y_4671_, 0);
v_isSharedCheck_4696_ = !lean_is_exclusive(v___y_4671_);
if (v_isSharedCheck_4696_ == 0)
{
lean_object* v_unused_4697_; 
v_unused_4697_ = lean_ctor_get(v___y_4671_, 1);
lean_dec(v_unused_4697_);
v___x_4675_ = v___y_4671_;
v_isShared_4676_ = v_isSharedCheck_4696_;
goto v_resetjp_4674_;
}
else
{
lean_inc(v_fst_4673_);
lean_dec(v___y_4671_);
v___x_4675_ = lean_box(0);
v_isShared_4676_ = v_isSharedCheck_4696_;
goto v_resetjp_4674_;
}
v_resetjp_4674_:
{
if (!lean_is_scalar(v_fst_4673_))
{
lean_object* v_val_4694_; uint8_t v_tag_4695_; 
lean_del_object(v___x_4675_);
lean_dec(v___x_4665_);
lean_dec(v_stx_3214_);
v_val_4694_ = lean_ctor_get(v_fst_4673_, 0);
lean_inc(v_val_4694_);
lean_dec_ref_known(v_fst_4673_, 1);
v_tag_4695_ = 0;
struct lean_results_1 _res = {v_val_4694_, v_tag_4695_};
return _res;
}
else
{
lean_object* v___x_4677_; lean_object* v___x_4678_; lean_object* v___x_4680_; 
v___x_4677_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4678_ = l_Lean_MessageData_ofName(v___x_4665_);
lean_inc_ref(v___x_4678_);
if (v_isShared_4676_ == 0)
{
lean_ctor_set_tag(v___x_4675_, 8);
lean_ctor_set(v___x_4675_, 1, v___x_4678_);
lean_ctor_set(v___x_4675_, 0, v___x_4677_);
v___x_4680_ = v___x_4675_;
goto v_reusejp_4679_;
}
else
{
lean_object* v_reuseFailAlloc_4693_; 
v_reuseFailAlloc_4693_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4693_, 0, v___x_4677_);
lean_ctor_set(v_reuseFailAlloc_4693_, 1, v___x_4678_);
v___x_4680_ = v_reuseFailAlloc_4693_;
goto v_reusejp_4679_;
}
v_reusejp_4679_:
{
lean_object* v___x_4681_; lean_object* v___x_4682_; lean_object* v___x_4683_; lean_object* v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; 
v___x_4681_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4682_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4682_, 0, v___x_4680_);
lean_ctor_set(v___x_4682_, 1, v___x_4681_);
v___x_4683_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4684_ = l_Lean_indentD(v___x_4683_);
v___x_4685_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4685_, 0, v___x_4682_);
lean_ctor_set(v___x_4685_, 1, v___x_4684_);
v___x_4686_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4687_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4687_, 0, v___x_4685_);
lean_ctor_set(v___x_4687_, 1, v___x_4686_);
v___x_4688_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4688_, 0, v___x_4687_);
lean_ctor_set(v___x_4688_, 1, v___x_4678_);
v___x_4689_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4690_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4690_, 0, v___x_4688_);
lean_ctor_set(v___x_4690_, 1, v___x_4689_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4690_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4698_; 
lean_dec(v___x_4665_);
lean_dec(v_stx_3214_);
v_tag_4698_ = 1;
struct lean_results_1 _res = {v___y_4671_, v_tag_4698_};
return _res;
}
}
else
{
lean_object* v___x_4699_; lean_object* v___x_4700_; uint8_t v___x_4701_; 
v___x_4699_ = l_Lean_Syntax_getArg(v___x_4662_, v___x_3266_);
lean_dec(v___x_4662_);
v___x_4700_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__82));
v___x_4701_ = l_Lean_Syntax_isOfKind(v___x_4699_, v___x_4700_);
if (v___x_4701_ == 0)
{
lean_object* v___x_4702_; lean_object* v___x_4703_; lean_object* v_env_4704_; lean_object* v___x_4705_; lean_object* v___x_4706_; lean_object* v___x_4707_; lean_object* v___y_4708_; uint8_t v___y_4709_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4702_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4703_ = lean_st_ref_get(v_a_3221_);
v_env_4704_ = lean_ctor_get(v___x_4703_, 0);
lean_inc_ref(v_env_4704_);
lean_dec(v___x_4703_);
v___x_4705_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4706_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4705_, v_env_4704_, v___x_4702_);
lean_dec_ref(v_env_4704_);
v___x_4707_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4706_, v___x_4707_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4708_ = _res.v0;
v___y_4709_ = _res.v1;
}
lean_dec(v___x_4706_);
if (v___y_4709_ == 0)
{
lean_object* v_fst_4710_; lean_object* v___x_4712_; uint8_t v_isShared_4713_; uint8_t v_isSharedCheck_4733_; 
v_fst_4710_ = lean_ctor_get(v___y_4708_, 0);
v_isSharedCheck_4733_ = !lean_is_exclusive(v___y_4708_);
if (v_isSharedCheck_4733_ == 0)
{
lean_object* v_unused_4734_; 
v_unused_4734_ = lean_ctor_get(v___y_4708_, 1);
lean_dec(v_unused_4734_);
v___x_4712_ = v___y_4708_;
v_isShared_4713_ = v_isSharedCheck_4733_;
goto v_resetjp_4711_;
}
else
{
lean_inc(v_fst_4710_);
lean_dec(v___y_4708_);
v___x_4712_ = lean_box(0);
v_isShared_4713_ = v_isSharedCheck_4733_;
goto v_resetjp_4711_;
}
v_resetjp_4711_:
{
if (!lean_is_scalar(v_fst_4710_))
{
lean_object* v_val_4731_; uint8_t v_tag_4732_; 
lean_del_object(v___x_4712_);
lean_dec(v___x_4702_);
lean_dec(v_stx_3214_);
v_val_4731_ = lean_ctor_get(v_fst_4710_, 0);
lean_inc(v_val_4731_);
lean_dec_ref_known(v_fst_4710_, 1);
v_tag_4732_ = 0;
struct lean_results_1 _res = {v_val_4731_, v_tag_4732_};
return _res;
}
else
{
lean_object* v___x_4714_; lean_object* v___x_4715_; lean_object* v___x_4717_; 
v___x_4714_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4715_ = l_Lean_MessageData_ofName(v___x_4702_);
lean_inc_ref(v___x_4715_);
if (v_isShared_4713_ == 0)
{
lean_ctor_set_tag(v___x_4712_, 8);
lean_ctor_set(v___x_4712_, 1, v___x_4715_);
lean_ctor_set(v___x_4712_, 0, v___x_4714_);
v___x_4717_ = v___x_4712_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4730_; 
v_reuseFailAlloc_4730_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4730_, 0, v___x_4714_);
lean_ctor_set(v_reuseFailAlloc_4730_, 1, v___x_4715_);
v___x_4717_ = v_reuseFailAlloc_4730_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
lean_object* v___x_4718_; lean_object* v___x_4719_; lean_object* v___x_4720_; lean_object* v___x_4721_; lean_object* v___x_4722_; lean_object* v___x_4723_; lean_object* v___x_4724_; lean_object* v___x_4725_; lean_object* v___x_4726_; lean_object* v___x_4727_; 
v___x_4718_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4719_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4719_, 0, v___x_4717_);
lean_ctor_set(v___x_4719_, 1, v___x_4718_);
v___x_4720_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4721_ = l_Lean_indentD(v___x_4720_);
v___x_4722_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4722_, 0, v___x_4719_);
lean_ctor_set(v___x_4722_, 1, v___x_4721_);
v___x_4723_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4724_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4724_, 0, v___x_4722_);
lean_ctor_set(v___x_4724_, 1, v___x_4723_);
v___x_4725_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4725_, 0, v___x_4724_);
lean_ctor_set(v___x_4725_, 1, v___x_4715_);
v___x_4726_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4727_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4727_, 0, v___x_4725_);
lean_ctor_set(v___x_4727_, 1, v___x_4726_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4727_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4735_; 
lean_dec(v___x_4702_);
lean_dec(v_stx_3214_);
v_tag_4735_ = 1;
struct lean_results_1 _res = {v___y_4708_, v_tag_4735_};
return _res;
}
}
else
{
v___y_4580_ = v_a_3215_;
v___y_4581_ = v_a_3216_;
v___y_4582_ = v_a_3217_;
v___y_4583_ = v_a_3218_;
v___y_4584_ = v_a_3219_;
v___y_4585_ = v_a_3220_;
v___y_4586_ = v_a_3221_;
goto v___jp_4579_;
}
}
}
else
{
lean_dec(v___x_4662_);
v___y_4580_ = v_a_3215_;
v___y_4581_ = v_a_3216_;
v___y_4582_ = v_a_3217_;
v___y_4583_ = v_a_3218_;
v___y_4584_ = v_a_3219_;
v___y_4585_ = v_a_3220_;
v___y_4586_ = v_a_3221_;
goto v___jp_4579_;
}
v___jp_4579_:
{
lean_object* v___x_4587_; lean_object* v___x_4588_; uint8_t v___x_4589_; 
v___x_4587_ = lean_unsigned_to_nat(2u);
v___x_4588_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4587_);
v___x_4589_ = l_Lean_Syntax_isNone(v___x_4588_);
if (v___x_4589_ == 0)
{
uint8_t v___x_4590_; 
lean_inc(v___x_4588_);
v___x_4590_ = l_Lean_Syntax_matchesNull(v___x_4588_, v___x_4578_);
if (v___x_4590_ == 0)
{
lean_object* v___x_4591_; lean_object* v___x_4592_; lean_object* v_env_4593_; lean_object* v___x_4594_; lean_object* v___x_4595_; lean_object* v___x_4596_; lean_object* v___y_4597_; uint8_t v___y_4598_; 
lean_dec(v___x_4588_);
lean_inc_n(v_stx_3214_, 2);
v___x_4591_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4592_ = lean_st_ref_get(v___y_4586_);
v_env_4593_ = lean_ctor_get(v___x_4592_, 0);
lean_inc_ref(v_env_4593_);
lean_dec(v___x_4592_);
v___x_4594_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4595_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4594_, v_env_4593_, v___x_4591_);
lean_dec_ref(v_env_4593_);
v___x_4596_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4595_, v___x_4596_, v___y_4580_, v___y_4581_, v___y_4582_, v___y_4583_, v___y_4584_, v___y_4585_, v___y_4586_);
v___y_4597_ = _res.v0;
v___y_4598_ = _res.v1;
}
lean_dec(v___x_4595_);
if (v___y_4598_ == 0)
{
lean_object* v_fst_4599_; lean_object* v___x_4601_; uint8_t v_isShared_4602_; uint8_t v_isSharedCheck_4622_; 
v_fst_4599_ = lean_ctor_get(v___y_4597_, 0);
v_isSharedCheck_4622_ = !lean_is_exclusive(v___y_4597_);
if (v_isSharedCheck_4622_ == 0)
{
lean_object* v_unused_4623_; 
v_unused_4623_ = lean_ctor_get(v___y_4597_, 1);
lean_dec(v_unused_4623_);
v___x_4601_ = v___y_4597_;
v_isShared_4602_ = v_isSharedCheck_4622_;
goto v_resetjp_4600_;
}
else
{
lean_inc(v_fst_4599_);
lean_dec(v___y_4597_);
v___x_4601_ = lean_box(0);
v_isShared_4602_ = v_isSharedCheck_4622_;
goto v_resetjp_4600_;
}
v_resetjp_4600_:
{
if (!lean_is_scalar(v_fst_4599_))
{
lean_object* v_val_4620_; uint8_t v_tag_4621_; 
lean_del_object(v___x_4601_);
lean_dec(v___x_4591_);
lean_dec(v_stx_3214_);
v_val_4620_ = lean_ctor_get(v_fst_4599_, 0);
lean_inc(v_val_4620_);
lean_dec_ref_known(v_fst_4599_, 1);
v_tag_4621_ = 0;
struct lean_results_1 _res = {v_val_4620_, v_tag_4621_};
return _res;
}
else
{
lean_object* v___x_4603_; lean_object* v___x_4604_; lean_object* v___x_4606_; 
v___x_4603_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4604_ = l_Lean_MessageData_ofName(v___x_4591_);
lean_inc_ref(v___x_4604_);
if (v_isShared_4602_ == 0)
{
lean_ctor_set_tag(v___x_4601_, 8);
lean_ctor_set(v___x_4601_, 1, v___x_4604_);
lean_ctor_set(v___x_4601_, 0, v___x_4603_);
v___x_4606_ = v___x_4601_;
goto v_reusejp_4605_;
}
else
{
lean_object* v_reuseFailAlloc_4619_; 
v_reuseFailAlloc_4619_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4619_, 0, v___x_4603_);
lean_ctor_set(v_reuseFailAlloc_4619_, 1, v___x_4604_);
v___x_4606_ = v_reuseFailAlloc_4619_;
goto v_reusejp_4605_;
}
v_reusejp_4605_:
{
lean_object* v___x_4607_; lean_object* v___x_4608_; lean_object* v___x_4609_; lean_object* v___x_4610_; lean_object* v___x_4611_; lean_object* v___x_4612_; lean_object* v___x_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; 
v___x_4607_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4608_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4608_, 0, v___x_4606_);
lean_ctor_set(v___x_4608_, 1, v___x_4607_);
v___x_4609_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4610_ = l_Lean_indentD(v___x_4609_);
v___x_4611_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4611_, 0, v___x_4608_);
lean_ctor_set(v___x_4611_, 1, v___x_4610_);
v___x_4612_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4613_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4613_, 0, v___x_4611_);
lean_ctor_set(v___x_4613_, 1, v___x_4612_);
v___x_4614_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4614_, 0, v___x_4613_);
lean_ctor_set(v___x_4614_, 1, v___x_4604_);
v___x_4615_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4616_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4616_, 0, v___x_4614_);
lean_ctor_set(v___x_4616_, 1, v___x_4615_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4616_, v___y_4583_, v___y_4584_, v___y_4585_, v___y_4586_);
}
}
}
}
else
{
uint8_t v_tag_4624_; 
lean_dec(v___x_4591_);
lean_dec(v_stx_3214_);
v_tag_4624_ = 1;
struct lean_results_1 _res = {v___y_4597_, v_tag_4624_};
return _res;
}
}
else
{
lean_object* v___x_4625_; lean_object* v___x_4626_; uint8_t v___x_4627_; 
v___x_4625_ = l_Lean_Syntax_getArg(v___x_4588_, v___x_3266_);
lean_dec(v___x_4588_);
v___x_4626_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__80));
v___x_4627_ = l_Lean_Syntax_isOfKind(v___x_4625_, v___x_4626_);
if (v___x_4627_ == 0)
{
lean_object* v___x_4628_; lean_object* v___x_4629_; lean_object* v_env_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___y_4634_; uint8_t v___y_4635_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4628_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4629_ = lean_st_ref_get(v___y_4586_);
v_env_4630_ = lean_ctor_get(v___x_4629_, 0);
lean_inc_ref(v_env_4630_);
lean_dec(v___x_4629_);
v___x_4631_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4632_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4631_, v_env_4630_, v___x_4628_);
lean_dec_ref(v_env_4630_);
v___x_4633_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4632_, v___x_4633_, v___y_4580_, v___y_4581_, v___y_4582_, v___y_4583_, v___y_4584_, v___y_4585_, v___y_4586_);
v___y_4634_ = _res.v0;
v___y_4635_ = _res.v1;
}
lean_dec(v___x_4632_);
if (v___y_4635_ == 0)
{
lean_object* v_fst_4636_; lean_object* v___x_4638_; uint8_t v_isShared_4639_; uint8_t v_isSharedCheck_4659_; 
v_fst_4636_ = lean_ctor_get(v___y_4634_, 0);
v_isSharedCheck_4659_ = !lean_is_exclusive(v___y_4634_);
if (v_isSharedCheck_4659_ == 0)
{
lean_object* v_unused_4660_; 
v_unused_4660_ = lean_ctor_get(v___y_4634_, 1);
lean_dec(v_unused_4660_);
v___x_4638_ = v___y_4634_;
v_isShared_4639_ = v_isSharedCheck_4659_;
goto v_resetjp_4637_;
}
else
{
lean_inc(v_fst_4636_);
lean_dec(v___y_4634_);
v___x_4638_ = lean_box(0);
v_isShared_4639_ = v_isSharedCheck_4659_;
goto v_resetjp_4637_;
}
v_resetjp_4637_:
{
if (!lean_is_scalar(v_fst_4636_))
{
lean_object* v_val_4657_; uint8_t v_tag_4658_; 
lean_del_object(v___x_4638_);
lean_dec(v___x_4628_);
lean_dec(v_stx_3214_);
v_val_4657_ = lean_ctor_get(v_fst_4636_, 0);
lean_inc(v_val_4657_);
lean_dec_ref_known(v_fst_4636_, 1);
v_tag_4658_ = 0;
struct lean_results_1 _res = {v_val_4657_, v_tag_4658_};
return _res;
}
else
{
lean_object* v___x_4640_; lean_object* v___x_4641_; lean_object* v___x_4643_; 
v___x_4640_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4641_ = l_Lean_MessageData_ofName(v___x_4628_);
lean_inc_ref(v___x_4641_);
if (v_isShared_4639_ == 0)
{
lean_ctor_set_tag(v___x_4638_, 8);
lean_ctor_set(v___x_4638_, 1, v___x_4641_);
lean_ctor_set(v___x_4638_, 0, v___x_4640_);
v___x_4643_ = v___x_4638_;
goto v_reusejp_4642_;
}
else
{
lean_object* v_reuseFailAlloc_4656_; 
v_reuseFailAlloc_4656_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4656_, 0, v___x_4640_);
lean_ctor_set(v_reuseFailAlloc_4656_, 1, v___x_4641_);
v___x_4643_ = v_reuseFailAlloc_4656_;
goto v_reusejp_4642_;
}
v_reusejp_4642_:
{
lean_object* v___x_4644_; lean_object* v___x_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; lean_object* v___x_4648_; lean_object* v___x_4649_; lean_object* v___x_4650_; lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; 
v___x_4644_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4645_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4645_, 0, v___x_4643_);
lean_ctor_set(v___x_4645_, 1, v___x_4644_);
v___x_4646_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4647_ = l_Lean_indentD(v___x_4646_);
v___x_4648_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4648_, 0, v___x_4645_);
lean_ctor_set(v___x_4648_, 1, v___x_4647_);
v___x_4649_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4650_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4650_, 0, v___x_4648_);
lean_ctor_set(v___x_4650_, 1, v___x_4649_);
v___x_4651_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4651_, 0, v___x_4650_);
lean_ctor_set(v___x_4651_, 1, v___x_4641_);
v___x_4652_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4653_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4653_, 0, v___x_4651_);
lean_ctor_set(v___x_4653_, 1, v___x_4652_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4653_, v___y_4583_, v___y_4584_, v___y_4585_, v___y_4586_);
}
}
}
}
else
{
uint8_t v_tag_4661_; 
lean_dec(v___x_4628_);
lean_dec(v_stx_3214_);
v_tag_4661_ = 1;
struct lean_results_1 _res = {v___y_4634_, v_tag_4661_};
return _res;
}
}
else
{
v___y_3519_ = v___y_4580_;
v___y_3520_ = v___y_4581_;
v___y_3521_ = v___y_4582_;
v___y_3522_ = v___y_4583_;
v___y_3523_ = v___y_4584_;
v___y_3524_ = v___y_4585_;
v___y_3525_ = v___y_4586_;
goto v___jp_3518_;
}
}
}
else
{
lean_dec(v___x_4588_);
v___y_3519_ = v___y_4580_;
v___y_3520_ = v___y_4581_;
v___y_3521_ = v___y_4582_;
v___y_3522_ = v___y_4583_;
v___y_3523_ = v___y_4584_;
v___y_3524_ = v___y_4585_;
v___y_3525_ = v___y_4586_;
goto v___jp_3518_;
}
}
}
}
else
{
lean_object* v___x_4736_; lean_object* v___x_4737_; uint8_t v___x_4738_; 
lean_del_object(v___x_3263_);
v___x_4736_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3266_);
v___x_4737_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__1));
lean_inc(v___x_4736_);
v___x_4738_ = l_Lean_Syntax_isOfKind(v___x_4736_, v___x_4737_);
if (v___x_4738_ == 0)
{
lean_object* v___x_4739_; uint8_t v___x_4740_; 
v___x_4739_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__3));
lean_inc(v___x_4736_);
v___x_4740_ = l_Lean_Syntax_isOfKind(v___x_4736_, v___x_4739_);
if (v___x_4740_ == 0)
{
lean_object* v___x_4741_; lean_object* v___x_4742_; lean_object* v_env_4743_; lean_object* v___x_4744_; lean_object* v___x_4745_; lean_object* v___x_4746_; lean_object* v___y_4747_; uint8_t v___y_4748_; 
lean_dec(v___x_4736_);
lean_inc_n(v_stx_3214_, 2);
v___x_4741_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4742_ = lean_st_ref_get(v_a_3221_);
v_env_4743_ = lean_ctor_get(v___x_4742_, 0);
lean_inc_ref(v_env_4743_);
lean_dec(v___x_4742_);
v___x_4744_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4745_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4744_, v_env_4743_, v___x_4741_);
lean_dec_ref(v_env_4743_);
v___x_4746_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4745_, v___x_4746_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4747_ = _res.v0;
v___y_4748_ = _res.v1;
}
lean_dec(v___x_4745_);
if (v___y_4748_ == 0)
{
lean_object* v_fst_4749_; lean_object* v___x_4751_; uint8_t v_isShared_4752_; uint8_t v_isSharedCheck_4772_; 
v_fst_4749_ = lean_ctor_get(v___y_4747_, 0);
v_isSharedCheck_4772_ = !lean_is_exclusive(v___y_4747_);
if (v_isSharedCheck_4772_ == 0)
{
lean_object* v_unused_4773_; 
v_unused_4773_ = lean_ctor_get(v___y_4747_, 1);
lean_dec(v_unused_4773_);
v___x_4751_ = v___y_4747_;
v_isShared_4752_ = v_isSharedCheck_4772_;
goto v_resetjp_4750_;
}
else
{
lean_inc(v_fst_4749_);
lean_dec(v___y_4747_);
v___x_4751_ = lean_box(0);
v_isShared_4752_ = v_isSharedCheck_4772_;
goto v_resetjp_4750_;
}
v_resetjp_4750_:
{
if (!lean_is_scalar(v_fst_4749_))
{
lean_object* v_val_4770_; uint8_t v_tag_4771_; 
lean_del_object(v___x_4751_);
lean_dec(v___x_4741_);
lean_dec(v_stx_3214_);
v_val_4770_ = lean_ctor_get(v_fst_4749_, 0);
lean_inc(v_val_4770_);
lean_dec_ref_known(v_fst_4749_, 1);
v_tag_4771_ = 0;
struct lean_results_1 _res = {v_val_4770_, v_tag_4771_};
return _res;
}
else
{
lean_object* v___x_4753_; lean_object* v___x_4754_; lean_object* v___x_4756_; 
v___x_4753_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4754_ = l_Lean_MessageData_ofName(v___x_4741_);
lean_inc_ref(v___x_4754_);
if (v_isShared_4752_ == 0)
{
lean_ctor_set_tag(v___x_4751_, 8);
lean_ctor_set(v___x_4751_, 1, v___x_4754_);
lean_ctor_set(v___x_4751_, 0, v___x_4753_);
v___x_4756_ = v___x_4751_;
goto v_reusejp_4755_;
}
else
{
lean_object* v_reuseFailAlloc_4769_; 
v_reuseFailAlloc_4769_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4769_, 0, v___x_4753_);
lean_ctor_set(v_reuseFailAlloc_4769_, 1, v___x_4754_);
v___x_4756_ = v_reuseFailAlloc_4769_;
goto v_reusejp_4755_;
}
v_reusejp_4755_:
{
lean_object* v___x_4757_; lean_object* v___x_4758_; lean_object* v___x_4759_; lean_object* v___x_4760_; lean_object* v___x_4761_; lean_object* v___x_4762_; lean_object* v___x_4763_; lean_object* v___x_4764_; lean_object* v___x_4765_; lean_object* v___x_4766_; 
v___x_4757_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4758_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4758_, 0, v___x_4756_);
lean_ctor_set(v___x_4758_, 1, v___x_4757_);
v___x_4759_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4760_ = l_Lean_indentD(v___x_4759_);
v___x_4761_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4761_, 0, v___x_4758_);
lean_ctor_set(v___x_4761_, 1, v___x_4760_);
v___x_4762_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4763_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4763_, 0, v___x_4761_);
lean_ctor_set(v___x_4763_, 1, v___x_4762_);
v___x_4764_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4764_, 0, v___x_4763_);
lean_ctor_set(v___x_4764_, 1, v___x_4754_);
v___x_4765_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4766_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4766_, 0, v___x_4764_);
lean_ctor_set(v___x_4766_, 1, v___x_4765_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4766_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4774_; 
lean_dec(v___x_4741_);
lean_dec(v_stx_3214_);
v_tag_4774_ = 1;
struct lean_results_1 _res = {v___y_4747_, v_tag_4774_};
return _res;
}
}
else
{
lean_dec(v_stx_3214_);
return l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow(v___x_3282_, v___x_4736_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
else
{
lean_dec(v_stx_3214_);
return l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow(v___x_3282_, v___x_4736_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
v___jp_3518_:
{
lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; uint8_t v___x_3529_; 
v___x_3526_ = lean_unsigned_to_nat(6u);
v___x_3527_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3526_);
v___x_3528_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___closed__7));
lean_inc(v___x_3527_);
v___x_3529_ = l_Lean_Syntax_isOfKind(v___x_3527_, v___x_3528_);
if (v___x_3529_ == 0)
{
lean_object* v___x_3530_; lean_object* v___x_3531_; lean_object* v_env_3532_; lean_object* v___x_3533_; lean_object* v___x_3534_; lean_object* v___x_3535_; lean_object* v___y_3536_; uint8_t v___y_3537_; 
lean_dec(v___x_3527_);
lean_inc_n(v_stx_3214_, 2);
v___x_3530_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3531_ = lean_st_ref_get(v___y_3525_);
v_env_3532_ = lean_ctor_get(v___x_3531_, 0);
lean_inc_ref(v_env_3532_);
lean_dec(v___x_3531_);
v___x_3533_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3534_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3533_, v_env_3532_, v___x_3530_);
lean_dec_ref(v_env_3532_);
v___x_3535_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3534_, v___x_3535_, v___y_3519_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_);
v___y_3536_ = _res.v0;
v___y_3537_ = _res.v1;
}
lean_dec(v___x_3534_);
if (v___y_3537_ == 0)
{
lean_object* v_fst_3538_; lean_object* v___x_3540_; uint8_t v_isShared_3541_; uint8_t v_isSharedCheck_3561_; 
v_fst_3538_ = lean_ctor_get(v___y_3536_, 0);
v_isSharedCheck_3561_ = !lean_is_exclusive(v___y_3536_);
if (v_isSharedCheck_3561_ == 0)
{
lean_object* v_unused_3562_; 
v_unused_3562_ = lean_ctor_get(v___y_3536_, 1);
lean_dec(v_unused_3562_);
v___x_3540_ = v___y_3536_;
v_isShared_3541_ = v_isSharedCheck_3561_;
goto v_resetjp_3539_;
}
else
{
lean_inc(v_fst_3538_);
lean_dec(v___y_3536_);
v___x_3540_ = lean_box(0);
v_isShared_3541_ = v_isSharedCheck_3561_;
goto v_resetjp_3539_;
}
v_resetjp_3539_:
{
if (!lean_is_scalar(v_fst_3538_))
{
lean_object* v_val_3559_; uint8_t v_tag_3560_; 
lean_del_object(v___x_3540_);
lean_dec(v___x_3530_);
lean_dec(v_stx_3214_);
v_val_3559_ = lean_ctor_get(v_fst_3538_, 0);
lean_inc(v_val_3559_);
lean_dec_ref_known(v_fst_3538_, 1);
v_tag_3560_ = 0;
struct lean_results_1 _res = {v_val_3559_, v_tag_3560_};
return _res;
}
else
{
lean_object* v___x_3542_; lean_object* v___x_3543_; lean_object* v___x_3545_; 
v___x_3542_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3543_ = l_Lean_MessageData_ofName(v___x_3530_);
lean_inc_ref(v___x_3543_);
if (v_isShared_3541_ == 0)
{
lean_ctor_set_tag(v___x_3540_, 8);
lean_ctor_set(v___x_3540_, 1, v___x_3543_);
lean_ctor_set(v___x_3540_, 0, v___x_3542_);
v___x_3545_ = v___x_3540_;
goto v_reusejp_3544_;
}
else
{
lean_object* v_reuseFailAlloc_3558_; 
v_reuseFailAlloc_3558_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3558_, 0, v___x_3542_);
lean_ctor_set(v_reuseFailAlloc_3558_, 1, v___x_3543_);
v___x_3545_ = v_reuseFailAlloc_3558_;
goto v_reusejp_3544_;
}
v_reusejp_3544_:
{
lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; lean_object* v___x_3552_; lean_object* v___x_3553_; lean_object* v___x_3554_; lean_object* v___x_3555_; 
v___x_3546_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3547_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3547_, 0, v___x_3545_);
lean_ctor_set(v___x_3547_, 1, v___x_3546_);
v___x_3548_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3549_ = l_Lean_indentD(v___x_3548_);
v___x_3550_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3550_, 0, v___x_3547_);
lean_ctor_set(v___x_3550_, 1, v___x_3549_);
v___x_3551_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3552_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3552_, 0, v___x_3550_);
lean_ctor_set(v___x_3552_, 1, v___x_3551_);
v___x_3553_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3553_, 0, v___x_3552_);
lean_ctor_set(v___x_3553_, 1, v___x_3543_);
v___x_3554_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3555_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3555_, 0, v___x_3553_);
lean_ctor_set(v___x_3555_, 1, v___x_3554_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3555_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_);
}
}
}
}
else
{
uint8_t v_tag_3563_; 
lean_dec(v___x_3530_);
lean_dec(v_stx_3214_);
v_tag_3563_ = 1;
struct lean_results_1 _res = {v___y_3536_, v_tag_3563_};
return _res;
}
}
else
{
lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; size_t v_sz_3567_; size_t v___x_3568_; lean_object* v___y_3569_; uint8_t v___y_3570_; 
lean_dec(v_stx_3214_);
v___x_3564_ = l_Lean_Syntax_getArg(v___x_3527_, v___x_3266_);
lean_dec(v___x_3527_);
v___x_3565_ = l_Lean_Syntax_getArgs(v___x_3564_);
lean_dec(v___x_3564_);
v___x_3566_ = l_Lean_Elab_Do_ControlInfo_empty;
v_sz_3567_ = lean_array_size(v___x_3565_);
v___x_3568_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__16(v___x_3517_, v___x_3565_, v_sz_3567_, v___x_3568_, v___x_3566_, v___y_3519_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_, v___y_3524_, v___y_3525_);
v___y_3569_ = _res.v0;
v___y_3570_ = _res.v1;
}
lean_dec_ref(v___x_3565_);
struct lean_results_1 _res = {v___y_3569_, v___y_3570_};
return _res;
}
}
}
else
{
lean_object* v___x_4779_; lean_object* v___x_4780_; uint8_t v___x_4781_; 
lean_del_object(v___x_3263_);
v___x_4779_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3266_);
v___x_4780_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__84));
lean_inc(v___x_4779_);
v___x_4781_ = l_Lean_Syntax_isOfKind(v___x_4779_, v___x_4780_);
if (v___x_4781_ == 0)
{
lean_object* v___x_4782_; uint8_t v___x_4783_; 
v___x_4782_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__86));
lean_inc(v___x_4779_);
v___x_4783_ = l_Lean_Syntax_isOfKind(v___x_4779_, v___x_4782_);
if (v___x_4783_ == 0)
{
lean_object* v___x_4784_; lean_object* v___x_4785_; lean_object* v_env_4786_; lean_object* v___x_4787_; lean_object* v___x_4788_; lean_object* v___x_4789_; lean_object* v___y_4790_; uint8_t v___y_4791_; 
lean_dec(v___x_4779_);
lean_inc_n(v_stx_3214_, 2);
v___x_4784_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4785_ = lean_st_ref_get(v_a_3221_);
v_env_4786_ = lean_ctor_get(v___x_4785_, 0);
lean_inc_ref(v_env_4786_);
lean_dec(v___x_4785_);
v___x_4787_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4788_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4787_, v_env_4786_, v___x_4784_);
lean_dec_ref(v_env_4786_);
v___x_4789_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4788_, v___x_4789_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4790_ = _res.v0;
v___y_4791_ = _res.v1;
}
lean_dec(v___x_4788_);
if (v___y_4791_ == 0)
{
lean_object* v_fst_4792_; lean_object* v___x_4794_; uint8_t v_isShared_4795_; uint8_t v_isSharedCheck_4815_; 
v_fst_4792_ = lean_ctor_get(v___y_4790_, 0);
v_isSharedCheck_4815_ = !lean_is_exclusive(v___y_4790_);
if (v_isSharedCheck_4815_ == 0)
{
lean_object* v_unused_4816_; 
v_unused_4816_ = lean_ctor_get(v___y_4790_, 1);
lean_dec(v_unused_4816_);
v___x_4794_ = v___y_4790_;
v_isShared_4795_ = v_isSharedCheck_4815_;
goto v_resetjp_4793_;
}
else
{
lean_inc(v_fst_4792_);
lean_dec(v___y_4790_);
v___x_4794_ = lean_box(0);
v_isShared_4795_ = v_isSharedCheck_4815_;
goto v_resetjp_4793_;
}
v_resetjp_4793_:
{
if (!lean_is_scalar(v_fst_4792_))
{
lean_object* v_val_4813_; uint8_t v_tag_4814_; 
lean_del_object(v___x_4794_);
lean_dec(v___x_4784_);
lean_dec(v_stx_3214_);
v_val_4813_ = lean_ctor_get(v_fst_4792_, 0);
lean_inc(v_val_4813_);
lean_dec_ref_known(v_fst_4792_, 1);
v_tag_4814_ = 0;
struct lean_results_1 _res = {v_val_4813_, v_tag_4814_};
return _res;
}
else
{
lean_object* v___x_4796_; lean_object* v___x_4797_; lean_object* v___x_4799_; 
v___x_4796_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4797_ = l_Lean_MessageData_ofName(v___x_4784_);
lean_inc_ref(v___x_4797_);
if (v_isShared_4795_ == 0)
{
lean_ctor_set_tag(v___x_4794_, 8);
lean_ctor_set(v___x_4794_, 1, v___x_4797_);
lean_ctor_set(v___x_4794_, 0, v___x_4796_);
v___x_4799_ = v___x_4794_;
goto v_reusejp_4798_;
}
else
{
lean_object* v_reuseFailAlloc_4812_; 
v_reuseFailAlloc_4812_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4812_, 0, v___x_4796_);
lean_ctor_set(v_reuseFailAlloc_4812_, 1, v___x_4797_);
v___x_4799_ = v_reuseFailAlloc_4812_;
goto v_reusejp_4798_;
}
v_reusejp_4798_:
{
lean_object* v___x_4800_; lean_object* v___x_4801_; lean_object* v___x_4802_; lean_object* v___x_4803_; lean_object* v___x_4804_; lean_object* v___x_4805_; lean_object* v___x_4806_; lean_object* v___x_4807_; lean_object* v___x_4808_; lean_object* v___x_4809_; 
v___x_4800_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4801_, 0, v___x_4799_);
lean_ctor_set(v___x_4801_, 1, v___x_4800_);
v___x_4802_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4803_ = l_Lean_indentD(v___x_4802_);
v___x_4804_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4804_, 0, v___x_4801_);
lean_ctor_set(v___x_4804_, 1, v___x_4803_);
v___x_4805_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4806_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4806_, 0, v___x_4804_);
lean_ctor_set(v___x_4806_, 1, v___x_4805_);
v___x_4807_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4807_, 0, v___x_4806_);
lean_ctor_set(v___x_4807_, 1, v___x_4797_);
v___x_4808_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4809_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4809_, 0, v___x_4807_);
lean_ctor_set(v___x_4809_, 1, v___x_4808_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4809_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4817_; 
lean_dec(v___x_4784_);
lean_dec(v_stx_3214_);
v_tag_4817_ = 1;
struct lean_results_1 _res = {v___y_4790_, v_tag_4817_};
return _res;
}
}
else
{
lean_object* v___y_4818_; uint8_t v___y_4819_; 
lean_dec(v_stx_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_getLetPatDeclVars(v___x_4779_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4818_ = _res.v0;
v___y_4819_ = _res.v1;
}
lean_dec(v___x_4779_);
if (v___y_4819_ == 0)
{
lean_object* v___x_4820_; 
v___x_4820_ = lean_box(0);
return l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign(v___y_4818_, v___x_4820_, v___x_4820_, v___x_4820_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
else
{
uint8_t v_tag_4823_; 
v_tag_4823_ = 1;
struct lean_results_1 _res = {v___y_4818_, v_tag_4823_};
return _res;
}
}
}
else
{
lean_object* v___y_4824_; uint8_t v___y_4825_; 
lean_dec(v_stx_3214_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_getLetIdDeclVars(v___x_4779_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4824_ = _res.v0;
v___y_4825_ = _res.v1;
}
lean_dec(v___x_4779_);
if (v___y_4825_ == 0)
{
lean_object* v___x_4826_; 
v___x_4826_ = lean_box(0);
return l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign(v___y_4824_, v___x_4826_, v___x_4826_, v___x_4826_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
else
{
uint8_t v_tag_4829_; 
v_tag_4829_ = 1;
struct lean_results_1 _res = {v___y_4824_, v_tag_4829_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4830_; lean_object* v___x_4831_; uint8_t v___x_4832_; 
lean_del_object(v___x_3263_);
v___x_4830_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3266_);
v___x_4831_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__88));
lean_inc(v___x_4830_);
v___x_4832_ = l_Lean_Syntax_isOfKind(v___x_4830_, v___x_4831_);
if (v___x_4832_ == 0)
{
lean_object* v___x_4833_; lean_object* v___x_4834_; lean_object* v_env_4835_; lean_object* v___x_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___y_4839_; uint8_t v___y_4840_; 
lean_dec(v___x_4830_);
lean_inc_n(v_stx_3214_, 2);
v___x_4833_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4834_ = lean_st_ref_get(v_a_3221_);
v_env_4835_ = lean_ctor_get(v___x_4834_, 0);
lean_inc_ref(v_env_4835_);
lean_dec(v___x_4834_);
v___x_4836_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4837_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4836_, v_env_4835_, v___x_4833_);
lean_dec_ref(v_env_4835_);
v___x_4838_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4837_, v___x_4838_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4839_ = _res.v0;
v___y_4840_ = _res.v1;
}
lean_dec(v___x_4837_);
if (v___y_4840_ == 0)
{
lean_object* v_fst_4841_; lean_object* v___x_4843_; uint8_t v_isShared_4844_; uint8_t v_isSharedCheck_4864_; 
v_fst_4841_ = lean_ctor_get(v___y_4839_, 0);
v_isSharedCheck_4864_ = !lean_is_exclusive(v___y_4839_);
if (v_isSharedCheck_4864_ == 0)
{
lean_object* v_unused_4865_; 
v_unused_4865_ = lean_ctor_get(v___y_4839_, 1);
lean_dec(v_unused_4865_);
v___x_4843_ = v___y_4839_;
v_isShared_4844_ = v_isSharedCheck_4864_;
goto v_resetjp_4842_;
}
else
{
lean_inc(v_fst_4841_);
lean_dec(v___y_4839_);
v___x_4843_ = lean_box(0);
v_isShared_4844_ = v_isSharedCheck_4864_;
goto v_resetjp_4842_;
}
v_resetjp_4842_:
{
if (!lean_is_scalar(v_fst_4841_))
{
lean_object* v_val_4862_; uint8_t v_tag_4863_; 
lean_del_object(v___x_4843_);
lean_dec(v___x_4833_);
lean_dec(v_stx_3214_);
v_val_4862_ = lean_ctor_get(v_fst_4841_, 0);
lean_inc(v_val_4862_);
lean_dec_ref_known(v_fst_4841_, 1);
v_tag_4863_ = 0;
struct lean_results_1 _res = {v_val_4862_, v_tag_4863_};
return _res;
}
else
{
lean_object* v___x_4845_; lean_object* v___x_4846_; lean_object* v___x_4848_; 
v___x_4845_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4846_ = l_Lean_MessageData_ofName(v___x_4833_);
lean_inc_ref(v___x_4846_);
if (v_isShared_4844_ == 0)
{
lean_ctor_set_tag(v___x_4843_, 8);
lean_ctor_set(v___x_4843_, 1, v___x_4846_);
lean_ctor_set(v___x_4843_, 0, v___x_4845_);
v___x_4848_ = v___x_4843_;
goto v_reusejp_4847_;
}
else
{
lean_object* v_reuseFailAlloc_4861_; 
v_reuseFailAlloc_4861_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4861_, 0, v___x_4845_);
lean_ctor_set(v_reuseFailAlloc_4861_, 1, v___x_4846_);
v___x_4848_ = v_reuseFailAlloc_4861_;
goto v_reusejp_4847_;
}
v_reusejp_4847_:
{
lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___x_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; lean_object* v___x_4855_; lean_object* v___x_4856_; lean_object* v___x_4857_; lean_object* v___x_4858_; 
v___x_4849_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4850_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4850_, 0, v___x_4848_);
lean_ctor_set(v___x_4850_, 1, v___x_4849_);
v___x_4851_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4852_ = l_Lean_indentD(v___x_4851_);
v___x_4853_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4853_, 0, v___x_4850_);
lean_ctor_set(v___x_4853_, 1, v___x_4852_);
v___x_4854_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4855_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4855_, 0, v___x_4853_);
lean_ctor_set(v___x_4855_, 1, v___x_4854_);
v___x_4856_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4856_, 0, v___x_4855_);
lean_ctor_set(v___x_4856_, 1, v___x_4846_);
v___x_4857_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4858_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4858_, 0, v___x_4856_);
lean_ctor_set(v___x_4858_, 1, v___x_4857_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4858_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4866_; 
lean_dec(v___x_4833_);
lean_dec(v_stx_3214_);
v_tag_4866_ = 1;
struct lean_results_1 _res = {v___y_4839_, v_tag_4866_};
return _res;
}
}
else
{
lean_object* v___x_4867_; lean_object* v___y_4869_; lean_object* v___y_4870_; lean_object* v___y_4871_; lean_object* v___y_4872_; lean_object* v___y_4873_; lean_object* v___y_4874_; lean_object* v___y_4875_; lean_object* v___x_4950_; uint8_t v___x_4951_; 
v___x_4867_ = lean_unsigned_to_nat(1u);
v___x_4950_ = l_Lean_Syntax_getArg(v___x_4830_, v___x_4867_);
lean_dec(v___x_4830_);
v___x_4951_ = l_Lean_Syntax_isNone(v___x_4950_);
if (v___x_4951_ == 0)
{
uint8_t v___x_4952_; 
v___x_4952_ = l_Lean_Syntax_matchesNull(v___x_4950_, v___x_4867_);
if (v___x_4952_ == 0)
{
lean_object* v___x_4953_; lean_object* v___x_4954_; lean_object* v_env_4955_; lean_object* v___x_4956_; lean_object* v___x_4957_; lean_object* v___x_4958_; lean_object* v___y_4959_; uint8_t v___y_4960_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4953_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4954_ = lean_st_ref_get(v_a_3221_);
v_env_4955_ = lean_ctor_get(v___x_4954_, 0);
lean_inc_ref(v_env_4955_);
lean_dec(v___x_4954_);
v___x_4956_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4957_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4956_, v_env_4955_, v___x_4953_);
lean_dec_ref(v_env_4955_);
v___x_4958_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4957_, v___x_4958_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4959_ = _res.v0;
v___y_4960_ = _res.v1;
}
lean_dec(v___x_4957_);
if (v___y_4960_ == 0)
{
lean_object* v_fst_4961_; lean_object* v___x_4963_; uint8_t v_isShared_4964_; uint8_t v_isSharedCheck_4984_; 
v_fst_4961_ = lean_ctor_get(v___y_4959_, 0);
v_isSharedCheck_4984_ = !lean_is_exclusive(v___y_4959_);
if (v_isSharedCheck_4984_ == 0)
{
lean_object* v_unused_4985_; 
v_unused_4985_ = lean_ctor_get(v___y_4959_, 1);
lean_dec(v_unused_4985_);
v___x_4963_ = v___y_4959_;
v_isShared_4964_ = v_isSharedCheck_4984_;
goto v_resetjp_4962_;
}
else
{
lean_inc(v_fst_4961_);
lean_dec(v___y_4959_);
v___x_4963_ = lean_box(0);
v_isShared_4964_ = v_isSharedCheck_4984_;
goto v_resetjp_4962_;
}
v_resetjp_4962_:
{
if (!lean_is_scalar(v_fst_4961_))
{
lean_object* v_val_4982_; uint8_t v_tag_4983_; 
lean_del_object(v___x_4963_);
lean_dec(v___x_4953_);
lean_dec(v_stx_3214_);
v_val_4982_ = lean_ctor_get(v_fst_4961_, 0);
lean_inc(v_val_4982_);
lean_dec_ref_known(v_fst_4961_, 1);
v_tag_4983_ = 0;
struct lean_results_1 _res = {v_val_4982_, v_tag_4983_};
return _res;
}
else
{
lean_object* v___x_4965_; lean_object* v___x_4966_; lean_object* v___x_4968_; 
v___x_4965_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4966_ = l_Lean_MessageData_ofName(v___x_4953_);
lean_inc_ref(v___x_4966_);
if (v_isShared_4964_ == 0)
{
lean_ctor_set_tag(v___x_4963_, 8);
lean_ctor_set(v___x_4963_, 1, v___x_4966_);
lean_ctor_set(v___x_4963_, 0, v___x_4965_);
v___x_4968_ = v___x_4963_;
goto v_reusejp_4967_;
}
else
{
lean_object* v_reuseFailAlloc_4981_; 
v_reuseFailAlloc_4981_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4981_, 0, v___x_4965_);
lean_ctor_set(v_reuseFailAlloc_4981_, 1, v___x_4966_);
v___x_4968_ = v_reuseFailAlloc_4981_;
goto v_reusejp_4967_;
}
v_reusejp_4967_:
{
lean_object* v___x_4969_; lean_object* v___x_4970_; lean_object* v___x_4971_; lean_object* v___x_4972_; lean_object* v___x_4973_; lean_object* v___x_4974_; lean_object* v___x_4975_; lean_object* v___x_4976_; lean_object* v___x_4977_; lean_object* v___x_4978_; 
v___x_4969_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4970_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4970_, 0, v___x_4968_);
lean_ctor_set(v___x_4970_, 1, v___x_4969_);
v___x_4971_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4972_ = l_Lean_indentD(v___x_4971_);
v___x_4973_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4973_, 0, v___x_4970_);
lean_ctor_set(v___x_4973_, 1, v___x_4972_);
v___x_4974_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4975_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4975_, 0, v___x_4973_);
lean_ctor_set(v___x_4975_, 1, v___x_4974_);
v___x_4976_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4976_, 0, v___x_4975_);
lean_ctor_set(v___x_4976_, 1, v___x_4966_);
v___x_4977_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4978_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4978_, 0, v___x_4976_);
lean_ctor_set(v___x_4978_, 1, v___x_4977_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4978_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_4986_; 
lean_dec(v___x_4953_);
lean_dec(v_stx_3214_);
v_tag_4986_ = 1;
struct lean_results_1 _res = {v___y_4959_, v_tag_4986_};
return _res;
}
}
else
{
v___y_4869_ = v_a_3215_;
v___y_4870_ = v_a_3216_;
v___y_4871_ = v_a_3217_;
v___y_4872_ = v_a_3218_;
v___y_4873_ = v_a_3219_;
v___y_4874_ = v_a_3220_;
v___y_4875_ = v_a_3221_;
goto v___jp_4868_;
}
}
else
{
lean_dec(v___x_4950_);
v___y_4869_ = v_a_3215_;
v___y_4870_ = v_a_3216_;
v___y_4871_ = v_a_3217_;
v___y_4872_ = v_a_3218_;
v___y_4873_ = v_a_3219_;
v___y_4874_ = v_a_3220_;
v___y_4875_ = v_a_3221_;
goto v___jp_4868_;
}
v___jp_4868_:
{
lean_object* v___x_4876_; lean_object* v___x_4877_; uint8_t v___x_4878_; 
v___x_4876_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4867_);
v___x_4877_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__90));
lean_inc(v___x_4876_);
v___x_4878_ = l_Lean_Syntax_isOfKind(v___x_4876_, v___x_4877_);
if (v___x_4878_ == 0)
{
lean_object* v___x_4879_; lean_object* v___x_4880_; lean_object* v_env_4881_; lean_object* v___x_4882_; lean_object* v___x_4883_; lean_object* v___x_4884_; lean_object* v___y_4885_; uint8_t v___y_4886_; 
lean_dec(v___x_4876_);
lean_inc_n(v_stx_3214_, 2);
v___x_4879_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4880_ = lean_st_ref_get(v___y_4875_);
v_env_4881_ = lean_ctor_get(v___x_4880_, 0);
lean_inc_ref(v_env_4881_);
lean_dec(v___x_4880_);
v___x_4882_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4883_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4882_, v_env_4881_, v___x_4879_);
lean_dec_ref(v_env_4881_);
v___x_4884_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4883_, v___x_4884_, v___y_4869_, v___y_4870_, v___y_4871_, v___y_4872_, v___y_4873_, v___y_4874_, v___y_4875_);
v___y_4885_ = _res.v0;
v___y_4886_ = _res.v1;
}
lean_dec(v___x_4883_);
if (v___y_4886_ == 0)
{
lean_object* v_fst_4887_; lean_object* v___x_4889_; uint8_t v_isShared_4890_; uint8_t v_isSharedCheck_4910_; 
v_fst_4887_ = lean_ctor_get(v___y_4885_, 0);
v_isSharedCheck_4910_ = !lean_is_exclusive(v___y_4885_);
if (v_isSharedCheck_4910_ == 0)
{
lean_object* v_unused_4911_; 
v_unused_4911_ = lean_ctor_get(v___y_4885_, 1);
lean_dec(v_unused_4911_);
v___x_4889_ = v___y_4885_;
v_isShared_4890_ = v_isSharedCheck_4910_;
goto v_resetjp_4888_;
}
else
{
lean_inc(v_fst_4887_);
lean_dec(v___y_4885_);
v___x_4889_ = lean_box(0);
v_isShared_4890_ = v_isSharedCheck_4910_;
goto v_resetjp_4888_;
}
v_resetjp_4888_:
{
if (!lean_is_scalar(v_fst_4887_))
{
lean_object* v_val_4908_; uint8_t v_tag_4909_; 
lean_del_object(v___x_4889_);
lean_dec(v___x_4879_);
lean_dec(v_stx_3214_);
v_val_4908_ = lean_ctor_get(v_fst_4887_, 0);
lean_inc(v_val_4908_);
lean_dec_ref_known(v_fst_4887_, 1);
v_tag_4909_ = 0;
struct lean_results_1 _res = {v_val_4908_, v_tag_4909_};
return _res;
}
else
{
lean_object* v___x_4891_; lean_object* v___x_4892_; lean_object* v___x_4894_; 
v___x_4891_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4892_ = l_Lean_MessageData_ofName(v___x_4879_);
lean_inc_ref(v___x_4892_);
if (v_isShared_4890_ == 0)
{
lean_ctor_set_tag(v___x_4889_, 8);
lean_ctor_set(v___x_4889_, 1, v___x_4892_);
lean_ctor_set(v___x_4889_, 0, v___x_4891_);
v___x_4894_ = v___x_4889_;
goto v_reusejp_4893_;
}
else
{
lean_object* v_reuseFailAlloc_4907_; 
v_reuseFailAlloc_4907_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4907_, 0, v___x_4891_);
lean_ctor_set(v_reuseFailAlloc_4907_, 1, v___x_4892_);
v___x_4894_ = v_reuseFailAlloc_4907_;
goto v_reusejp_4893_;
}
v_reusejp_4893_:
{
lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v___x_4900_; lean_object* v___x_4901_; lean_object* v___x_4902_; lean_object* v___x_4903_; lean_object* v___x_4904_; 
v___x_4895_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4896_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4896_, 0, v___x_4894_);
lean_ctor_set(v___x_4896_, 1, v___x_4895_);
v___x_4897_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4898_ = l_Lean_indentD(v___x_4897_);
v___x_4899_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4899_, 0, v___x_4896_);
lean_ctor_set(v___x_4899_, 1, v___x_4898_);
v___x_4900_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4901_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4901_, 0, v___x_4899_);
lean_ctor_set(v___x_4901_, 1, v___x_4900_);
v___x_4902_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4902_, 0, v___x_4901_);
lean_ctor_set(v___x_4902_, 1, v___x_4892_);
v___x_4903_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4904_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4904_, 0, v___x_4902_);
lean_ctor_set(v___x_4904_, 1, v___x_4903_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4904_, v___y_4872_, v___y_4873_, v___y_4874_, v___y_4875_);
}
}
}
}
else
{
uint8_t v_tag_4912_; 
lean_dec(v___x_4879_);
lean_dec(v_stx_3214_);
v_tag_4912_ = 1;
struct lean_results_1 _res = {v___y_4885_, v_tag_4912_};
return _res;
}
}
else
{
lean_object* v___x_4913_; uint8_t v___x_4914_; 
v___x_4913_ = l_Lean_Syntax_getArg(v___x_4876_, v___x_4867_);
lean_dec(v___x_4876_);
v___x_4914_ = l_Lean_Syntax_isNone(v___x_4913_);
if (v___x_4914_ == 0)
{
uint8_t v___x_4915_; 
v___x_4915_ = l_Lean_Syntax_matchesNull(v___x_4913_, v___x_4867_);
if (v___x_4915_ == 0)
{
lean_object* v___x_4916_; lean_object* v___x_4917_; lean_object* v_env_4918_; lean_object* v___x_4919_; lean_object* v___x_4920_; lean_object* v___x_4921_; lean_object* v___y_4922_; uint8_t v___y_4923_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4916_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4917_ = lean_st_ref_get(v___y_4875_);
v_env_4918_ = lean_ctor_get(v___x_4917_, 0);
lean_inc_ref(v_env_4918_);
lean_dec(v___x_4917_);
v___x_4919_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4920_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4919_, v_env_4918_, v___x_4916_);
lean_dec_ref(v_env_4918_);
v___x_4921_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4920_, v___x_4921_, v___y_4869_, v___y_4870_, v___y_4871_, v___y_4872_, v___y_4873_, v___y_4874_, v___y_4875_);
v___y_4922_ = _res.v0;
v___y_4923_ = _res.v1;
}
lean_dec(v___x_4920_);
if (v___y_4923_ == 0)
{
lean_object* v_fst_4924_; lean_object* v___x_4926_; uint8_t v_isShared_4927_; uint8_t v_isSharedCheck_4947_; 
v_fst_4924_ = lean_ctor_get(v___y_4922_, 0);
v_isSharedCheck_4947_ = !lean_is_exclusive(v___y_4922_);
if (v_isSharedCheck_4947_ == 0)
{
lean_object* v_unused_4948_; 
v_unused_4948_ = lean_ctor_get(v___y_4922_, 1);
lean_dec(v_unused_4948_);
v___x_4926_ = v___y_4922_;
v_isShared_4927_ = v_isSharedCheck_4947_;
goto v_resetjp_4925_;
}
else
{
lean_inc(v_fst_4924_);
lean_dec(v___y_4922_);
v___x_4926_ = lean_box(0);
v_isShared_4927_ = v_isSharedCheck_4947_;
goto v_resetjp_4925_;
}
v_resetjp_4925_:
{
if (!lean_is_scalar(v_fst_4924_))
{
lean_object* v_val_4945_; uint8_t v_tag_4946_; 
lean_del_object(v___x_4926_);
lean_dec(v___x_4916_);
lean_dec(v_stx_3214_);
v_val_4945_ = lean_ctor_get(v_fst_4924_, 0);
lean_inc(v_val_4945_);
lean_dec_ref_known(v_fst_4924_, 1);
v_tag_4946_ = 0;
struct lean_results_1 _res = {v_val_4945_, v_tag_4946_};
return _res;
}
else
{
lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4931_; 
v___x_4928_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_4929_ = l_Lean_MessageData_ofName(v___x_4916_);
lean_inc_ref(v___x_4929_);
if (v_isShared_4927_ == 0)
{
lean_ctor_set_tag(v___x_4926_, 8);
lean_ctor_set(v___x_4926_, 1, v___x_4929_);
lean_ctor_set(v___x_4926_, 0, v___x_4928_);
v___x_4931_ = v___x_4926_;
goto v_reusejp_4930_;
}
else
{
lean_object* v_reuseFailAlloc_4944_; 
v_reuseFailAlloc_4944_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4944_, 0, v___x_4928_);
lean_ctor_set(v_reuseFailAlloc_4944_, 1, v___x_4929_);
v___x_4931_ = v_reuseFailAlloc_4944_;
goto v_reusejp_4930_;
}
v_reusejp_4930_:
{
lean_object* v___x_4932_; lean_object* v___x_4933_; lean_object* v___x_4934_; lean_object* v___x_4935_; lean_object* v___x_4936_; lean_object* v___x_4937_; lean_object* v___x_4938_; lean_object* v___x_4939_; lean_object* v___x_4940_; lean_object* v___x_4941_; 
v___x_4932_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_4933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4933_, 0, v___x_4931_);
lean_ctor_set(v___x_4933_, 1, v___x_4932_);
v___x_4934_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_4935_ = l_Lean_indentD(v___x_4934_);
v___x_4936_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4936_, 0, v___x_4933_);
lean_ctor_set(v___x_4936_, 1, v___x_4935_);
v___x_4937_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_4938_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4938_, 0, v___x_4936_);
lean_ctor_set(v___x_4938_, 1, v___x_4937_);
v___x_4939_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4939_, 0, v___x_4938_);
lean_ctor_set(v___x_4939_, 1, v___x_4929_);
v___x_4940_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_4941_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4941_, 0, v___x_4939_);
lean_ctor_set(v___x_4941_, 1, v___x_4940_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_4941_, v___y_4872_, v___y_4873_, v___y_4874_, v___y_4875_);
}
}
}
}
else
{
uint8_t v_tag_4949_; 
lean_dec(v___x_4916_);
lean_dec(v_stx_3214_);
v_tag_4949_ = 1;
struct lean_results_1 _res = {v___y_4922_, v_tag_4949_};
return _res;
}
}
else
{
lean_dec(v_stx_3214_);
goto v___jp_3228_;
}
}
else
{
lean_dec(v___x_4913_);
lean_dec(v_stx_3214_);
goto v___jp_3228_;
}
}
}
}
}
}
else
{
lean_object* v___x_4987_; lean_object* v___x_4988_; uint8_t v___x_4989_; 
lean_del_object(v___x_3263_);
v___x_4987_ = lean_unsigned_to_nat(1u);
v___x_4988_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_4987_);
v___x_4989_ = l_Lean_Syntax_isNone(v___x_4988_);
if (v___x_4989_ == 0)
{
uint8_t v___x_4990_; 
v___x_4990_ = l_Lean_Syntax_matchesNull(v___x_4988_, v___x_4987_);
if (v___x_4990_ == 0)
{
lean_object* v___x_4991_; lean_object* v___x_4992_; lean_object* v_env_4993_; lean_object* v___x_4994_; lean_object* v___x_4995_; lean_object* v___x_4996_; lean_object* v___y_4997_; uint8_t v___y_4998_; 
lean_inc_n(v_stx_3214_, 2);
v___x_4991_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_4992_ = lean_st_ref_get(v_a_3221_);
v_env_4993_ = lean_ctor_get(v___x_4992_, 0);
lean_inc_ref(v_env_4993_);
lean_dec(v___x_4992_);
v___x_4994_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_4995_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_4994_, v_env_4993_, v___x_4991_);
lean_dec_ref(v_env_4993_);
v___x_4996_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_4995_, v___x_4996_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_4997_ = _res.v0;
v___y_4998_ = _res.v1;
}
lean_dec(v___x_4995_);
if (v___y_4998_ == 0)
{
lean_object* v_fst_4999_; lean_object* v___x_5001_; uint8_t v_isShared_5002_; uint8_t v_isSharedCheck_5022_; 
v_fst_4999_ = lean_ctor_get(v___y_4997_, 0);
v_isSharedCheck_5022_ = !lean_is_exclusive(v___y_4997_);
if (v_isSharedCheck_5022_ == 0)
{
lean_object* v_unused_5023_; 
v_unused_5023_ = lean_ctor_get(v___y_4997_, 1);
lean_dec(v_unused_5023_);
v___x_5001_ = v___y_4997_;
v_isShared_5002_ = v_isSharedCheck_5022_;
goto v_resetjp_5000_;
}
else
{
lean_inc(v_fst_4999_);
lean_dec(v___y_4997_);
v___x_5001_ = lean_box(0);
v_isShared_5002_ = v_isSharedCheck_5022_;
goto v_resetjp_5000_;
}
v_resetjp_5000_:
{
if (!lean_is_scalar(v_fst_4999_))
{
lean_object* v_val_5020_; uint8_t v_tag_5021_; 
lean_del_object(v___x_5001_);
lean_dec(v___x_4991_);
lean_dec(v_stx_3214_);
v_val_5020_ = lean_ctor_get(v_fst_4999_, 0);
lean_inc(v_val_5020_);
lean_dec_ref_known(v_fst_4999_, 1);
v_tag_5021_ = 0;
struct lean_results_1 _res = {v_val_5020_, v_tag_5021_};
return _res;
}
else
{
lean_object* v___x_5003_; lean_object* v___x_5004_; lean_object* v___x_5006_; 
v___x_5003_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_5004_ = l_Lean_MessageData_ofName(v___x_4991_);
lean_inc_ref(v___x_5004_);
if (v_isShared_5002_ == 0)
{
lean_ctor_set_tag(v___x_5001_, 8);
lean_ctor_set(v___x_5001_, 1, v___x_5004_);
lean_ctor_set(v___x_5001_, 0, v___x_5003_);
v___x_5006_ = v___x_5001_;
goto v_reusejp_5005_;
}
else
{
lean_object* v_reuseFailAlloc_5019_; 
v_reuseFailAlloc_5019_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5019_, 0, v___x_5003_);
lean_ctor_set(v_reuseFailAlloc_5019_, 1, v___x_5004_);
v___x_5006_ = v_reuseFailAlloc_5019_;
goto v_reusejp_5005_;
}
v_reusejp_5005_:
{
lean_object* v___x_5007_; lean_object* v___x_5008_; lean_object* v___x_5009_; lean_object* v___x_5010_; lean_object* v___x_5011_; lean_object* v___x_5012_; lean_object* v___x_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; lean_object* v___x_5016_; 
v___x_5007_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_5008_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5008_, 0, v___x_5006_);
lean_ctor_set(v___x_5008_, 1, v___x_5007_);
v___x_5009_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_5010_ = l_Lean_indentD(v___x_5009_);
v___x_5011_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5011_, 0, v___x_5008_);
lean_ctor_set(v___x_5011_, 1, v___x_5010_);
v___x_5012_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_5013_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5013_, 0, v___x_5011_);
lean_ctor_set(v___x_5013_, 1, v___x_5012_);
v___x_5014_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5014_, 0, v___x_5013_);
lean_ctor_set(v___x_5014_, 1, v___x_5004_);
v___x_5015_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_5016_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5016_, 0, v___x_5014_);
lean_ctor_set(v___x_5016_, 1, v___x_5015_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_5016_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_5024_; 
lean_dec(v___x_4991_);
lean_dec(v_stx_3214_);
v_tag_5024_ = 1;
struct lean_results_1 _res = {v___y_4997_, v_tag_5024_};
return _res;
}
}
else
{
v___y_3461_ = v_a_3215_;
v___y_3462_ = v_a_3216_;
v___y_3463_ = v_a_3217_;
v___y_3464_ = v_a_3218_;
v___y_3465_ = v_a_3219_;
v___y_3466_ = v_a_3220_;
v___y_3467_ = v_a_3221_;
goto v___jp_3460_;
}
}
else
{
lean_dec(v___x_4988_);
v___y_3461_ = v_a_3215_;
v___y_3462_ = v_a_3216_;
v___y_3463_ = v_a_3217_;
v___y_3464_ = v_a_3218_;
v___y_3465_ = v_a_3219_;
v___y_3466_ = v_a_3220_;
v___y_3467_ = v_a_3221_;
goto v___jp_3460_;
}
}
}
else
{
lean_object* v___x_5025_; lean_object* v___x_5026_; uint8_t v___x_5027_; 
lean_del_object(v___x_3263_);
v___x_5025_ = lean_unsigned_to_nat(1u);
v___x_5026_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_5025_);
v___x_5027_ = l_Lean_Syntax_isNone(v___x_5026_);
if (v___x_5027_ == 0)
{
uint8_t v___x_5028_; 
v___x_5028_ = l_Lean_Syntax_matchesNull(v___x_5026_, v___x_5025_);
if (v___x_5028_ == 0)
{
lean_object* v___x_5029_; lean_object* v___x_5030_; lean_object* v_env_5031_; lean_object* v___x_5032_; lean_object* v___x_5033_; lean_object* v___x_5034_; lean_object* v___y_5035_; uint8_t v___y_5036_; 
lean_inc_n(v_stx_3214_, 2);
v___x_5029_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_5030_ = lean_st_ref_get(v_a_3221_);
v_env_5031_ = lean_ctor_get(v___x_5030_, 0);
lean_inc_ref(v_env_5031_);
lean_dec(v___x_5030_);
v___x_5032_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_5033_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_5032_, v_env_5031_, v___x_5029_);
lean_dec_ref(v_env_5031_);
v___x_5034_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_5033_, v___x_5034_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_5035_ = _res.v0;
v___y_5036_ = _res.v1;
}
lean_dec(v___x_5033_);
if (v___y_5036_ == 0)
{
lean_object* v_fst_5037_; lean_object* v___x_5039_; uint8_t v_isShared_5040_; uint8_t v_isSharedCheck_5060_; 
v_fst_5037_ = lean_ctor_get(v___y_5035_, 0);
v_isSharedCheck_5060_ = !lean_is_exclusive(v___y_5035_);
if (v_isSharedCheck_5060_ == 0)
{
lean_object* v_unused_5061_; 
v_unused_5061_ = lean_ctor_get(v___y_5035_, 1);
lean_dec(v_unused_5061_);
v___x_5039_ = v___y_5035_;
v_isShared_5040_ = v_isSharedCheck_5060_;
goto v_resetjp_5038_;
}
else
{
lean_inc(v_fst_5037_);
lean_dec(v___y_5035_);
v___x_5039_ = lean_box(0);
v_isShared_5040_ = v_isSharedCheck_5060_;
goto v_resetjp_5038_;
}
v_resetjp_5038_:
{
if (!lean_is_scalar(v_fst_5037_))
{
lean_object* v_val_5058_; uint8_t v_tag_5059_; 
lean_del_object(v___x_5039_);
lean_dec(v___x_5029_);
lean_dec(v_stx_3214_);
v_val_5058_ = lean_ctor_get(v_fst_5037_, 0);
lean_inc(v_val_5058_);
lean_dec_ref_known(v_fst_5037_, 1);
v_tag_5059_ = 0;
struct lean_results_1 _res = {v_val_5058_, v_tag_5059_};
return _res;
}
else
{
lean_object* v___x_5041_; lean_object* v___x_5042_; lean_object* v___x_5044_; 
v___x_5041_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_5042_ = l_Lean_MessageData_ofName(v___x_5029_);
lean_inc_ref(v___x_5042_);
if (v_isShared_5040_ == 0)
{
lean_ctor_set_tag(v___x_5039_, 8);
lean_ctor_set(v___x_5039_, 1, v___x_5042_);
lean_ctor_set(v___x_5039_, 0, v___x_5041_);
v___x_5044_ = v___x_5039_;
goto v_reusejp_5043_;
}
else
{
lean_object* v_reuseFailAlloc_5057_; 
v_reuseFailAlloc_5057_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5057_, 0, v___x_5041_);
lean_ctor_set(v_reuseFailAlloc_5057_, 1, v___x_5042_);
v___x_5044_ = v_reuseFailAlloc_5057_;
goto v_reusejp_5043_;
}
v_reusejp_5043_:
{
lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5050_; lean_object* v___x_5051_; lean_object* v___x_5052_; lean_object* v___x_5053_; lean_object* v___x_5054_; 
v___x_5045_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_5046_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5046_, 0, v___x_5044_);
lean_ctor_set(v___x_5046_, 1, v___x_5045_);
v___x_5047_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_5048_ = l_Lean_indentD(v___x_5047_);
v___x_5049_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5049_, 0, v___x_5046_);
lean_ctor_set(v___x_5049_, 1, v___x_5048_);
v___x_5050_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_5051_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5051_, 0, v___x_5049_);
lean_ctor_set(v___x_5051_, 1, v___x_5050_);
v___x_5052_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5052_, 0, v___x_5051_);
lean_ctor_set(v___x_5052_, 1, v___x_5042_);
v___x_5053_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_5054_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5054_, 0, v___x_5052_);
lean_ctor_set(v___x_5054_, 1, v___x_5053_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_5054_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_5062_; 
lean_dec(v___x_5029_);
lean_dec(v_stx_3214_);
v_tag_5062_ = 1;
struct lean_results_1 _res = {v___y_5035_, v_tag_5062_};
return _res;
}
}
else
{
v___y_3293_ = v_a_3215_;
v___y_3294_ = v_a_3216_;
v___y_3295_ = v_a_3217_;
v___y_3296_ = v_a_3218_;
v___y_3297_ = v_a_3219_;
v___y_3298_ = v_a_3220_;
v___y_3299_ = v_a_3221_;
goto v___jp_3292_;
}
}
else
{
lean_dec(v___x_5026_);
v___y_3293_ = v_a_3215_;
v___y_3294_ = v_a_3216_;
v___y_3295_ = v_a_3217_;
v___y_3296_ = v_a_3218_;
v___y_3297_ = v_a_3219_;
v___y_3298_ = v_a_3220_;
v___y_3299_ = v_a_3221_;
goto v___jp_3292_;
}
}
v___jp_3460_:
{
lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; uint8_t v___x_3471_; 
v___x_3468_ = lean_unsigned_to_nat(2u);
v___x_3469_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3468_);
v___x_3470_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1));
v___x_3471_ = l_Lean_Syntax_isOfKind(v___x_3469_, v___x_3470_);
if (v___x_3471_ == 0)
{
lean_object* v___x_3472_; lean_object* v___x_3473_; lean_object* v_env_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___y_3478_; uint8_t v___y_3479_; 
lean_inc_n(v_stx_3214_, 2);
v___x_3472_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3473_ = lean_st_ref_get(v___y_3467_);
v_env_3474_ = lean_ctor_get(v___x_3473_, 0);
lean_inc_ref(v_env_3474_);
lean_dec(v___x_3473_);
v___x_3475_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3476_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3475_, v_env_3474_, v___x_3472_);
lean_dec_ref(v_env_3474_);
v___x_3477_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3476_, v___x_3477_, v___y_3461_, v___y_3462_, v___y_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_);
v___y_3478_ = _res.v0;
v___y_3479_ = _res.v1;
}
lean_dec(v___x_3476_);
if (v___y_3479_ == 0)
{
lean_object* v_fst_3480_; lean_object* v___x_3482_; uint8_t v_isShared_3483_; uint8_t v_isSharedCheck_3503_; 
v_fst_3480_ = lean_ctor_get(v___y_3478_, 0);
v_isSharedCheck_3503_ = !lean_is_exclusive(v___y_3478_);
if (v_isSharedCheck_3503_ == 0)
{
lean_object* v_unused_3504_; 
v_unused_3504_ = lean_ctor_get(v___y_3478_, 1);
lean_dec(v_unused_3504_);
v___x_3482_ = v___y_3478_;
v_isShared_3483_ = v_isSharedCheck_3503_;
goto v_resetjp_3481_;
}
else
{
lean_inc(v_fst_3480_);
lean_dec(v___y_3478_);
v___x_3482_ = lean_box(0);
v_isShared_3483_ = v_isSharedCheck_3503_;
goto v_resetjp_3481_;
}
v_resetjp_3481_:
{
if (!lean_is_scalar(v_fst_3480_))
{
lean_object* v_val_3501_; uint8_t v_tag_3502_; 
lean_del_object(v___x_3482_);
lean_dec(v___x_3472_);
lean_dec(v_stx_3214_);
v_val_3501_ = lean_ctor_get(v_fst_3480_, 0);
lean_inc(v_val_3501_);
lean_dec_ref_known(v_fst_3480_, 1);
v_tag_3502_ = 0;
struct lean_results_1 _res = {v_val_3501_, v_tag_3502_};
return _res;
}
else
{
lean_object* v___x_3484_; lean_object* v___x_3485_; lean_object* v___x_3487_; 
v___x_3484_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3485_ = l_Lean_MessageData_ofName(v___x_3472_);
lean_inc_ref(v___x_3485_);
if (v_isShared_3483_ == 0)
{
lean_ctor_set_tag(v___x_3482_, 8);
lean_ctor_set(v___x_3482_, 1, v___x_3485_);
lean_ctor_set(v___x_3482_, 0, v___x_3484_);
v___x_3487_ = v___x_3482_;
goto v_reusejp_3486_;
}
else
{
lean_object* v_reuseFailAlloc_3500_; 
v_reuseFailAlloc_3500_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3500_, 0, v___x_3484_);
lean_ctor_set(v_reuseFailAlloc_3500_, 1, v___x_3485_);
v___x_3487_ = v_reuseFailAlloc_3500_;
goto v_reusejp_3486_;
}
v_reusejp_3486_:
{
lean_object* v___x_3488_; lean_object* v___x_3489_; lean_object* v___x_3490_; lean_object* v___x_3491_; lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; 
v___x_3488_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3489_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3489_, 0, v___x_3487_);
lean_ctor_set(v___x_3489_, 1, v___x_3488_);
v___x_3490_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3491_ = l_Lean_indentD(v___x_3490_);
v___x_3492_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3492_, 0, v___x_3489_);
lean_ctor_set(v___x_3492_, 1, v___x_3491_);
v___x_3493_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3494_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3494_, 0, v___x_3492_);
lean_ctor_set(v___x_3494_, 1, v___x_3493_);
v___x_3495_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3495_, 0, v___x_3494_);
lean_ctor_set(v___x_3495_, 1, v___x_3485_);
v___x_3496_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3497_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3497_, 0, v___x_3495_);
lean_ctor_set(v___x_3497_, 1, v___x_3496_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3497_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_);
}
}
}
}
else
{
uint8_t v_tag_3505_; 
lean_dec(v___x_3472_);
lean_dec(v_stx_3214_);
v_tag_3505_ = 1;
struct lean_results_1 _res = {v___y_3478_, v_tag_3505_};
return _res;
}
}
else
{
lean_object* v___x_3506_; lean_object* v___x_3507_; 
v___x_3506_ = lean_unsigned_to_nat(3u);
v___x_3507_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3506_);
lean_dec(v_stx_3214_);
return l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow(v___x_3459_, v___x_3507_, v___y_3461_, v___y_3462_, v___y_3463_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_);
}
}
}
else
{
lean_object* v___x_5063_; lean_object* v___x_5064_; uint8_t v___x_5065_; 
lean_del_object(v___x_3263_);
v___x_5063_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3266_);
v___x_5064_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__15___closed__1));
v___x_5065_ = l_Lean_Syntax_isOfKind(v___x_5063_, v___x_5064_);
if (v___x_5065_ == 0)
{
lean_object* v___x_5066_; lean_object* v___x_5067_; lean_object* v_env_5068_; lean_object* v___x_5069_; lean_object* v___x_5070_; lean_object* v___x_5071_; lean_object* v___y_5072_; uint8_t v___y_5073_; 
lean_inc_n(v_stx_3214_, 2);
v___x_5066_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_5067_ = lean_st_ref_get(v_a_3221_);
v_env_5068_ = lean_ctor_get(v___x_5067_, 0);
lean_inc_ref(v_env_5068_);
lean_dec(v___x_5067_);
v___x_5069_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_5070_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_5069_, v_env_5068_, v___x_5066_);
lean_dec_ref(v_env_5068_);
v___x_5071_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_5070_, v___x_5071_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_5072_ = _res.v0;
v___y_5073_ = _res.v1;
}
lean_dec(v___x_5070_);
if (v___y_5073_ == 0)
{
lean_object* v_fst_5074_; lean_object* v___x_5076_; uint8_t v_isShared_5077_; uint8_t v_isSharedCheck_5097_; 
v_fst_5074_ = lean_ctor_get(v___y_5072_, 0);
v_isSharedCheck_5097_ = !lean_is_exclusive(v___y_5072_);
if (v_isSharedCheck_5097_ == 0)
{
lean_object* v_unused_5098_; 
v_unused_5098_ = lean_ctor_get(v___y_5072_, 1);
lean_dec(v_unused_5098_);
v___x_5076_ = v___y_5072_;
v_isShared_5077_ = v_isSharedCheck_5097_;
goto v_resetjp_5075_;
}
else
{
lean_inc(v_fst_5074_);
lean_dec(v___y_5072_);
v___x_5076_ = lean_box(0);
v_isShared_5077_ = v_isSharedCheck_5097_;
goto v_resetjp_5075_;
}
v_resetjp_5075_:
{
if (!lean_is_scalar(v_fst_5074_))
{
lean_object* v_val_5095_; uint8_t v_tag_5096_; 
lean_del_object(v___x_5076_);
lean_dec(v___x_5066_);
lean_dec(v_stx_3214_);
v_val_5095_ = lean_ctor_get(v_fst_5074_, 0);
lean_inc(v_val_5095_);
lean_dec_ref_known(v_fst_5074_, 1);
v_tag_5096_ = 0;
struct lean_results_1 _res = {v_val_5095_, v_tag_5096_};
return _res;
}
else
{
lean_object* v___x_5078_; lean_object* v___x_5079_; lean_object* v___x_5081_; 
v___x_5078_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_5079_ = l_Lean_MessageData_ofName(v___x_5066_);
lean_inc_ref(v___x_5079_);
if (v_isShared_5077_ == 0)
{
lean_ctor_set_tag(v___x_5076_, 8);
lean_ctor_set(v___x_5076_, 1, v___x_5079_);
lean_ctor_set(v___x_5076_, 0, v___x_5078_);
v___x_5081_ = v___x_5076_;
goto v_reusejp_5080_;
}
else
{
lean_object* v_reuseFailAlloc_5094_; 
v_reuseFailAlloc_5094_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5094_, 0, v___x_5078_);
lean_ctor_set(v_reuseFailAlloc_5094_, 1, v___x_5079_);
v___x_5081_ = v_reuseFailAlloc_5094_;
goto v_reusejp_5080_;
}
v_reusejp_5080_:
{
lean_object* v___x_5082_; lean_object* v___x_5083_; lean_object* v___x_5084_; lean_object* v___x_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; lean_object* v___x_5088_; lean_object* v___x_5089_; lean_object* v___x_5090_; lean_object* v___x_5091_; 
v___x_5082_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_5083_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5083_, 0, v___x_5081_);
lean_ctor_set(v___x_5083_, 1, v___x_5082_);
v___x_5084_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_5085_ = l_Lean_indentD(v___x_5084_);
v___x_5086_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5086_, 0, v___x_5083_);
lean_ctor_set(v___x_5086_, 1, v___x_5085_);
v___x_5087_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_5088_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5088_, 0, v___x_5086_);
lean_ctor_set(v___x_5088_, 1, v___x_5087_);
v___x_5089_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5089_, 0, v___x_5088_);
lean_ctor_set(v___x_5089_, 1, v___x_5079_);
v___x_5090_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_5091_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5091_, 0, v___x_5089_);
lean_ctor_set(v___x_5091_, 1, v___x_5090_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_5091_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_5099_; 
lean_dec(v___x_5066_);
lean_dec(v_stx_3214_);
v_tag_5099_ = 1;
struct lean_results_1 _res = {v___y_5072_, v_tag_5099_};
return _res;
}
}
else
{
lean_object* v___x_5100_; lean_object* v___x_5101_; lean_object* v___x_5102_; uint8_t v___x_5103_; 
v___x_5100_ = lean_unsigned_to_nat(1u);
v___x_5101_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_5100_);
v___x_5102_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__92));
lean_inc(v___x_5101_);
v___x_5103_ = l_Lean_Syntax_isOfKind(v___x_5101_, v___x_5102_);
if (v___x_5103_ == 0)
{
lean_object* v___x_5104_; lean_object* v___x_5105_; lean_object* v_env_5106_; lean_object* v___x_5107_; lean_object* v___x_5108_; lean_object* v___x_5109_; lean_object* v___y_5110_; uint8_t v___y_5111_; 
lean_dec(v___x_5101_);
lean_inc_n(v_stx_3214_, 2);
v___x_5104_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_5105_ = lean_st_ref_get(v_a_3221_);
v_env_5106_ = lean_ctor_get(v___x_5105_, 0);
lean_inc_ref(v_env_5106_);
lean_dec(v___x_5105_);
v___x_5107_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_5108_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_5107_, v_env_5106_, v___x_5104_);
lean_dec_ref(v_env_5106_);
v___x_5109_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_5108_, v___x_5109_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_5110_ = _res.v0;
v___y_5111_ = _res.v1;
}
lean_dec(v___x_5108_);
if (v___y_5111_ == 0)
{
lean_object* v_fst_5112_; lean_object* v___x_5114_; uint8_t v_isShared_5115_; uint8_t v_isSharedCheck_5135_; 
v_fst_5112_ = lean_ctor_get(v___y_5110_, 0);
v_isSharedCheck_5135_ = !lean_is_exclusive(v___y_5110_);
if (v_isSharedCheck_5135_ == 0)
{
lean_object* v_unused_5136_; 
v_unused_5136_ = lean_ctor_get(v___y_5110_, 1);
lean_dec(v_unused_5136_);
v___x_5114_ = v___y_5110_;
v_isShared_5115_ = v_isSharedCheck_5135_;
goto v_resetjp_5113_;
}
else
{
lean_inc(v_fst_5112_);
lean_dec(v___y_5110_);
v___x_5114_ = lean_box(0);
v_isShared_5115_ = v_isSharedCheck_5135_;
goto v_resetjp_5113_;
}
v_resetjp_5113_:
{
if (!lean_is_scalar(v_fst_5112_))
{
lean_object* v_val_5133_; uint8_t v_tag_5134_; 
lean_del_object(v___x_5114_);
lean_dec(v___x_5104_);
lean_dec(v_stx_3214_);
v_val_5133_ = lean_ctor_get(v_fst_5112_, 0);
lean_inc(v_val_5133_);
lean_dec_ref_known(v_fst_5112_, 1);
v_tag_5134_ = 0;
struct lean_results_1 _res = {v_val_5133_, v_tag_5134_};
return _res;
}
else
{
lean_object* v___x_5116_; lean_object* v___x_5117_; lean_object* v___x_5119_; 
v___x_5116_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_5117_ = l_Lean_MessageData_ofName(v___x_5104_);
lean_inc_ref(v___x_5117_);
if (v_isShared_5115_ == 0)
{
lean_ctor_set_tag(v___x_5114_, 8);
lean_ctor_set(v___x_5114_, 1, v___x_5117_);
lean_ctor_set(v___x_5114_, 0, v___x_5116_);
v___x_5119_ = v___x_5114_;
goto v_reusejp_5118_;
}
else
{
lean_object* v_reuseFailAlloc_5132_; 
v_reuseFailAlloc_5132_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5132_, 0, v___x_5116_);
lean_ctor_set(v_reuseFailAlloc_5132_, 1, v___x_5117_);
v___x_5119_ = v_reuseFailAlloc_5132_;
goto v_reusejp_5118_;
}
v_reusejp_5118_:
{
lean_object* v___x_5120_; lean_object* v___x_5121_; lean_object* v___x_5122_; lean_object* v___x_5123_; lean_object* v___x_5124_; lean_object* v___x_5125_; lean_object* v___x_5126_; lean_object* v___x_5127_; lean_object* v___x_5128_; lean_object* v___x_5129_; 
v___x_5120_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_5121_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5121_, 0, v___x_5119_);
lean_ctor_set(v___x_5121_, 1, v___x_5120_);
v___x_5122_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_5123_ = l_Lean_indentD(v___x_5122_);
v___x_5124_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5124_, 0, v___x_5121_);
lean_ctor_set(v___x_5124_, 1, v___x_5123_);
v___x_5125_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_5126_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5126_, 0, v___x_5124_);
lean_ctor_set(v___x_5126_, 1, v___x_5125_);
v___x_5127_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5127_, 0, v___x_5126_);
lean_ctor_set(v___x_5127_, 1, v___x_5117_);
v___x_5128_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_5129_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5129_, 0, v___x_5127_);
lean_ctor_set(v___x_5129_, 1, v___x_5128_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_5129_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_5137_; 
lean_dec(v___x_5104_);
lean_dec(v_stx_3214_);
v_tag_5137_ = 1;
struct lean_results_1 _res = {v___y_5110_, v_tag_5137_};
return _res;
}
}
else
{
lean_object* v___x_5138_; uint8_t v___x_5139_; 
v___x_5138_ = l_Lean_Syntax_getArg(v___x_5101_, v___x_3266_);
lean_dec(v___x_5101_);
lean_inc(v___x_5138_);
v___x_5139_ = l_Lean_Syntax_matchesNull(v___x_5138_, v___x_5100_);
if (v___x_5139_ == 0)
{
lean_object* v___x_5140_; lean_object* v___x_5141_; lean_object* v_env_5142_; lean_object* v___x_5143_; lean_object* v___x_5144_; lean_object* v___x_5145_; lean_object* v___y_5146_; uint8_t v___y_5147_; 
lean_dec(v___x_5138_);
lean_inc_n(v_stx_3214_, 2);
v___x_5140_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_5141_ = lean_st_ref_get(v_a_3221_);
v_env_5142_ = lean_ctor_get(v___x_5141_, 0);
lean_inc_ref(v_env_5142_);
lean_dec(v___x_5141_);
v___x_5143_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_5144_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_5143_, v_env_5142_, v___x_5140_);
lean_dec_ref(v_env_5142_);
v___x_5145_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_5144_, v___x_5145_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_5146_ = _res.v0;
v___y_5147_ = _res.v1;
}
lean_dec(v___x_5144_);
if (v___y_5147_ == 0)
{
lean_object* v_fst_5148_; lean_object* v___x_5150_; uint8_t v_isShared_5151_; uint8_t v_isSharedCheck_5171_; 
v_fst_5148_ = lean_ctor_get(v___y_5146_, 0);
v_isSharedCheck_5171_ = !lean_is_exclusive(v___y_5146_);
if (v_isSharedCheck_5171_ == 0)
{
lean_object* v_unused_5172_; 
v_unused_5172_ = lean_ctor_get(v___y_5146_, 1);
lean_dec(v_unused_5172_);
v___x_5150_ = v___y_5146_;
v_isShared_5151_ = v_isSharedCheck_5171_;
goto v_resetjp_5149_;
}
else
{
lean_inc(v_fst_5148_);
lean_dec(v___y_5146_);
v___x_5150_ = lean_box(0);
v_isShared_5151_ = v_isSharedCheck_5171_;
goto v_resetjp_5149_;
}
v_resetjp_5149_:
{
if (!lean_is_scalar(v_fst_5148_))
{
lean_object* v_val_5169_; uint8_t v_tag_5170_; 
lean_del_object(v___x_5150_);
lean_dec(v___x_5140_);
lean_dec(v_stx_3214_);
v_val_5169_ = lean_ctor_get(v_fst_5148_, 0);
lean_inc(v_val_5169_);
lean_dec_ref_known(v_fst_5148_, 1);
v_tag_5170_ = 0;
struct lean_results_1 _res = {v_val_5169_, v_tag_5170_};
return _res;
}
else
{
lean_object* v___x_5152_; lean_object* v___x_5153_; lean_object* v___x_5155_; 
v___x_5152_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_5153_ = l_Lean_MessageData_ofName(v___x_5140_);
lean_inc_ref(v___x_5153_);
if (v_isShared_5151_ == 0)
{
lean_ctor_set_tag(v___x_5150_, 8);
lean_ctor_set(v___x_5150_, 1, v___x_5153_);
lean_ctor_set(v___x_5150_, 0, v___x_5152_);
v___x_5155_ = v___x_5150_;
goto v_reusejp_5154_;
}
else
{
lean_object* v_reuseFailAlloc_5168_; 
v_reuseFailAlloc_5168_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5168_, 0, v___x_5152_);
lean_ctor_set(v_reuseFailAlloc_5168_, 1, v___x_5153_);
v___x_5155_ = v_reuseFailAlloc_5168_;
goto v_reusejp_5154_;
}
v_reusejp_5154_:
{
lean_object* v___x_5156_; lean_object* v___x_5157_; lean_object* v___x_5158_; lean_object* v___x_5159_; lean_object* v___x_5160_; lean_object* v___x_5161_; lean_object* v___x_5162_; lean_object* v___x_5163_; lean_object* v___x_5164_; lean_object* v___x_5165_; 
v___x_5156_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_5157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5157_, 0, v___x_5155_);
lean_ctor_set(v___x_5157_, 1, v___x_5156_);
v___x_5158_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_5159_ = l_Lean_indentD(v___x_5158_);
v___x_5160_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5160_, 0, v___x_5157_);
lean_ctor_set(v___x_5160_, 1, v___x_5159_);
v___x_5161_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_5162_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5162_, 0, v___x_5160_);
lean_ctor_set(v___x_5162_, 1, v___x_5161_);
v___x_5163_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5163_, 0, v___x_5162_);
lean_ctor_set(v___x_5163_, 1, v___x_5153_);
v___x_5164_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_5165_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5165_, 0, v___x_5163_);
lean_ctor_set(v___x_5165_, 1, v___x_5164_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_5165_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_5173_; 
lean_dec(v___x_5140_);
lean_dec(v_stx_3214_);
v_tag_5173_ = 1;
struct lean_results_1 _res = {v___y_5146_, v_tag_5173_};
return _res;
}
}
else
{
lean_object* v___x_5174_; lean_object* v___x_5175_; uint8_t v___x_5176_; 
v___x_5174_ = l_Lean_Syntax_getArg(v___x_5138_, v___x_3266_);
lean_dec(v___x_5138_);
v___x_5175_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__94));
v___x_5176_ = l_Lean_Syntax_isOfKind(v___x_5174_, v___x_5175_);
if (v___x_5176_ == 0)
{
lean_object* v___x_5177_; lean_object* v___x_5178_; lean_object* v_env_5179_; lean_object* v___x_5180_; lean_object* v___x_5181_; lean_object* v___x_5182_; lean_object* v___y_5183_; uint8_t v___y_5184_; 
lean_inc_n(v_stx_3214_, 2);
v___x_5177_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_5178_ = lean_st_ref_get(v_a_3221_);
v_env_5179_ = lean_ctor_get(v___x_5178_, 0);
lean_inc_ref(v_env_5179_);
lean_dec(v___x_5178_);
v___x_5180_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_5181_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_5180_, v_env_5179_, v___x_5177_);
lean_dec_ref(v_env_5179_);
v___x_5182_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_5181_, v___x_5182_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_5183_ = _res.v0;
v___y_5184_ = _res.v1;
}
lean_dec(v___x_5181_);
if (v___y_5184_ == 0)
{
lean_object* v_fst_5185_; lean_object* v___x_5187_; uint8_t v_isShared_5188_; uint8_t v_isSharedCheck_5208_; 
v_fst_5185_ = lean_ctor_get(v___y_5183_, 0);
v_isSharedCheck_5208_ = !lean_is_exclusive(v___y_5183_);
if (v_isSharedCheck_5208_ == 0)
{
lean_object* v_unused_5209_; 
v_unused_5209_ = lean_ctor_get(v___y_5183_, 1);
lean_dec(v_unused_5209_);
v___x_5187_ = v___y_5183_;
v_isShared_5188_ = v_isSharedCheck_5208_;
goto v_resetjp_5186_;
}
else
{
lean_inc(v_fst_5185_);
lean_dec(v___y_5183_);
v___x_5187_ = lean_box(0);
v_isShared_5188_ = v_isSharedCheck_5208_;
goto v_resetjp_5186_;
}
v_resetjp_5186_:
{
if (!lean_is_scalar(v_fst_5185_))
{
lean_object* v_val_5206_; uint8_t v_tag_5207_; 
lean_del_object(v___x_5187_);
lean_dec(v___x_5177_);
lean_dec(v_stx_3214_);
v_val_5206_ = lean_ctor_get(v_fst_5185_, 0);
lean_inc(v_val_5206_);
lean_dec_ref_known(v_fst_5185_, 1);
v_tag_5207_ = 0;
struct lean_results_1 _res = {v_val_5206_, v_tag_5207_};
return _res;
}
else
{
lean_object* v___x_5189_; lean_object* v___x_5190_; lean_object* v___x_5192_; 
v___x_5189_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_5190_ = l_Lean_MessageData_ofName(v___x_5177_);
lean_inc_ref(v___x_5190_);
if (v_isShared_5188_ == 0)
{
lean_ctor_set_tag(v___x_5187_, 8);
lean_ctor_set(v___x_5187_, 1, v___x_5190_);
lean_ctor_set(v___x_5187_, 0, v___x_5189_);
v___x_5192_ = v___x_5187_;
goto v_reusejp_5191_;
}
else
{
lean_object* v_reuseFailAlloc_5205_; 
v_reuseFailAlloc_5205_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5205_, 0, v___x_5189_);
lean_ctor_set(v_reuseFailAlloc_5205_, 1, v___x_5190_);
v___x_5192_ = v_reuseFailAlloc_5205_;
goto v_reusejp_5191_;
}
v_reusejp_5191_:
{
lean_object* v___x_5193_; lean_object* v___x_5194_; lean_object* v___x_5195_; lean_object* v___x_5196_; lean_object* v___x_5197_; lean_object* v___x_5198_; lean_object* v___x_5199_; lean_object* v___x_5200_; lean_object* v___x_5201_; lean_object* v___x_5202_; 
v___x_5193_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_5194_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5194_, 0, v___x_5192_);
lean_ctor_set(v___x_5194_, 1, v___x_5193_);
v___x_5195_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_5196_ = l_Lean_indentD(v___x_5195_);
v___x_5197_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5197_, 0, v___x_5194_);
lean_ctor_set(v___x_5197_, 1, v___x_5196_);
v___x_5198_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_5199_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5199_, 0, v___x_5197_);
lean_ctor_set(v___x_5199_, 1, v___x_5198_);
v___x_5200_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5200_, 0, v___x_5199_);
lean_ctor_set(v___x_5200_, 1, v___x_5190_);
v___x_5201_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_5202_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5202_, 0, v___x_5200_);
lean_ctor_set(v___x_5202_, 1, v___x_5201_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_5202_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_5210_; 
lean_dec(v___x_5177_);
lean_dec(v_stx_3214_);
v_tag_5210_ = 1;
struct lean_results_1 _res = {v___y_5183_, v_tag_5210_};
return _res;
}
}
else
{
lean_object* v___x_5211_; uint8_t v_tag_5212_; 
lean_dec(v_stx_3214_);
v___x_5211_ = l_Lean_Elab_Do_ControlInfo_pure;
v_tag_5212_ = 0;
struct lean_results_1 _res = {v___x_5211_, v_tag_5212_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_5213_; lean_object* v___x_5214_; lean_object* v___x_5215_; uint8_t v___x_5216_; 
lean_del_object(v___x_3263_);
v___x_5213_ = lean_unsigned_to_nat(1u);
v___x_5214_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_5213_);
v___x_5215_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1));
v___x_5216_ = l_Lean_Syntax_isOfKind(v___x_5214_, v___x_5215_);
if (v___x_5216_ == 0)
{
lean_object* v___x_5217_; lean_object* v___x_5218_; lean_object* v_env_5219_; lean_object* v___x_5220_; lean_object* v___x_5221_; lean_object* v___x_5222_; lean_object* v___y_5223_; uint8_t v___y_5224_; 
lean_inc_n(v_stx_3214_, 2);
v___x_5217_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_5218_ = lean_st_ref_get(v_a_3221_);
v_env_5219_ = lean_ctor_get(v___x_5218_, 0);
lean_inc_ref(v_env_5219_);
lean_dec(v___x_5218_);
v___x_5220_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_5221_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_5220_, v_env_5219_, v___x_5217_);
lean_dec_ref(v_env_5219_);
v___x_5222_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_5221_, v___x_5222_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_5223_ = _res.v0;
v___y_5224_ = _res.v1;
}
lean_dec(v___x_5221_);
if (v___y_5224_ == 0)
{
lean_object* v_fst_5225_; lean_object* v___x_5227_; uint8_t v_isShared_5228_; uint8_t v_isSharedCheck_5248_; 
v_fst_5225_ = lean_ctor_get(v___y_5223_, 0);
v_isSharedCheck_5248_ = !lean_is_exclusive(v___y_5223_);
if (v_isSharedCheck_5248_ == 0)
{
lean_object* v_unused_5249_; 
v_unused_5249_ = lean_ctor_get(v___y_5223_, 1);
lean_dec(v_unused_5249_);
v___x_5227_ = v___y_5223_;
v_isShared_5228_ = v_isSharedCheck_5248_;
goto v_resetjp_5226_;
}
else
{
lean_inc(v_fst_5225_);
lean_dec(v___y_5223_);
v___x_5227_ = lean_box(0);
v_isShared_5228_ = v_isSharedCheck_5248_;
goto v_resetjp_5226_;
}
v_resetjp_5226_:
{
if (!lean_is_scalar(v_fst_5225_))
{
lean_object* v_val_5246_; uint8_t v_tag_5247_; 
lean_del_object(v___x_5227_);
lean_dec(v___x_5217_);
lean_dec(v_stx_3214_);
v_val_5246_ = lean_ctor_get(v_fst_5225_, 0);
lean_inc(v_val_5246_);
lean_dec_ref_known(v_fst_5225_, 1);
v_tag_5247_ = 0;
struct lean_results_1 _res = {v_val_5246_, v_tag_5247_};
return _res;
}
else
{
lean_object* v___x_5229_; lean_object* v___x_5230_; lean_object* v___x_5232_; 
v___x_5229_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_5230_ = l_Lean_MessageData_ofName(v___x_5217_);
lean_inc_ref(v___x_5230_);
if (v_isShared_5228_ == 0)
{
lean_ctor_set_tag(v___x_5227_, 8);
lean_ctor_set(v___x_5227_, 1, v___x_5230_);
lean_ctor_set(v___x_5227_, 0, v___x_5229_);
v___x_5232_ = v___x_5227_;
goto v_reusejp_5231_;
}
else
{
lean_object* v_reuseFailAlloc_5245_; 
v_reuseFailAlloc_5245_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5245_, 0, v___x_5229_);
lean_ctor_set(v_reuseFailAlloc_5245_, 1, v___x_5230_);
v___x_5232_ = v_reuseFailAlloc_5245_;
goto v_reusejp_5231_;
}
v_reusejp_5231_:
{
lean_object* v___x_5233_; lean_object* v___x_5234_; lean_object* v___x_5235_; lean_object* v___x_5236_; lean_object* v___x_5237_; lean_object* v___x_5238_; lean_object* v___x_5239_; lean_object* v___x_5240_; lean_object* v___x_5241_; lean_object* v___x_5242_; 
v___x_5233_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_5234_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5234_, 0, v___x_5232_);
lean_ctor_set(v___x_5234_, 1, v___x_5233_);
v___x_5235_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_5236_ = l_Lean_indentD(v___x_5235_);
v___x_5237_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5237_, 0, v___x_5234_);
lean_ctor_set(v___x_5237_, 1, v___x_5236_);
v___x_5238_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_5239_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5239_, 0, v___x_5237_);
lean_ctor_set(v___x_5239_, 1, v___x_5238_);
v___x_5240_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5240_, 0, v___x_5239_);
lean_ctor_set(v___x_5240_, 1, v___x_5230_);
v___x_5241_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_5242_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5242_, 0, v___x_5240_);
lean_ctor_set(v___x_5242_, 1, v___x_5241_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_5242_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_5250_; 
lean_dec(v___x_5217_);
lean_dec(v_stx_3214_);
v_tag_5250_ = 1;
struct lean_results_1 _res = {v___y_5223_, v_tag_5250_};
return _res;
}
}
else
{
lean_object* v___x_5251_; lean_object* v___x_5252_; lean_object* v___x_5253_; uint8_t v___x_5254_; 
v___x_5251_ = lean_unsigned_to_nat(2u);
v___x_5252_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_5251_);
v___x_5253_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11));
v___x_5254_ = l_Lean_Syntax_isOfKind(v___x_5252_, v___x_5253_);
if (v___x_5254_ == 0)
{
lean_object* v___x_5255_; lean_object* v___x_5256_; lean_object* v_env_5257_; lean_object* v___x_5258_; lean_object* v___x_5259_; lean_object* v___x_5260_; lean_object* v___y_5261_; uint8_t v___y_5262_; 
lean_inc_n(v_stx_3214_, 2);
v___x_5255_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_5256_ = lean_st_ref_get(v_a_3221_);
v_env_5257_ = lean_ctor_get(v___x_5256_, 0);
lean_inc_ref(v_env_5257_);
lean_dec(v___x_5256_);
v___x_5258_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_5259_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_5258_, v_env_5257_, v___x_5255_);
lean_dec_ref(v_env_5257_);
v___x_5260_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_5259_, v___x_5260_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_5261_ = _res.v0;
v___y_5262_ = _res.v1;
}
lean_dec(v___x_5259_);
if (v___y_5262_ == 0)
{
lean_object* v_fst_5263_; lean_object* v___x_5265_; uint8_t v_isShared_5266_; uint8_t v_isSharedCheck_5286_; 
v_fst_5263_ = lean_ctor_get(v___y_5261_, 0);
v_isSharedCheck_5286_ = !lean_is_exclusive(v___y_5261_);
if (v_isSharedCheck_5286_ == 0)
{
lean_object* v_unused_5287_; 
v_unused_5287_ = lean_ctor_get(v___y_5261_, 1);
lean_dec(v_unused_5287_);
v___x_5265_ = v___y_5261_;
v_isShared_5266_ = v_isSharedCheck_5286_;
goto v_resetjp_5264_;
}
else
{
lean_inc(v_fst_5263_);
lean_dec(v___y_5261_);
v___x_5265_ = lean_box(0);
v_isShared_5266_ = v_isSharedCheck_5286_;
goto v_resetjp_5264_;
}
v_resetjp_5264_:
{
if (!lean_is_scalar(v_fst_5263_))
{
lean_object* v_val_5284_; uint8_t v_tag_5285_; 
lean_del_object(v___x_5265_);
lean_dec(v___x_5255_);
lean_dec(v_stx_3214_);
v_val_5284_ = lean_ctor_get(v_fst_5263_, 0);
lean_inc(v_val_5284_);
lean_dec_ref_known(v_fst_5263_, 1);
v_tag_5285_ = 0;
struct lean_results_1 _res = {v_val_5284_, v_tag_5285_};
return _res;
}
else
{
lean_object* v___x_5267_; lean_object* v___x_5268_; lean_object* v___x_5270_; 
v___x_5267_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_5268_ = l_Lean_MessageData_ofName(v___x_5255_);
lean_inc_ref(v___x_5268_);
if (v_isShared_5266_ == 0)
{
lean_ctor_set_tag(v___x_5265_, 8);
lean_ctor_set(v___x_5265_, 1, v___x_5268_);
lean_ctor_set(v___x_5265_, 0, v___x_5267_);
v___x_5270_ = v___x_5265_;
goto v_reusejp_5269_;
}
else
{
lean_object* v_reuseFailAlloc_5283_; 
v_reuseFailAlloc_5283_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5283_, 0, v___x_5267_);
lean_ctor_set(v_reuseFailAlloc_5283_, 1, v___x_5268_);
v___x_5270_ = v_reuseFailAlloc_5283_;
goto v_reusejp_5269_;
}
v_reusejp_5269_:
{
lean_object* v___x_5271_; lean_object* v___x_5272_; lean_object* v___x_5273_; lean_object* v___x_5274_; lean_object* v___x_5275_; lean_object* v___x_5276_; lean_object* v___x_5277_; lean_object* v___x_5278_; lean_object* v___x_5279_; lean_object* v___x_5280_; 
v___x_5271_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_5272_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5272_, 0, v___x_5270_);
lean_ctor_set(v___x_5272_, 1, v___x_5271_);
v___x_5273_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_5274_ = l_Lean_indentD(v___x_5273_);
v___x_5275_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5275_, 0, v___x_5272_);
lean_ctor_set(v___x_5275_, 1, v___x_5274_);
v___x_5276_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_5277_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5277_, 0, v___x_5275_);
lean_ctor_set(v___x_5277_, 1, v___x_5276_);
v___x_5278_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5278_, 0, v___x_5277_);
lean_ctor_set(v___x_5278_, 1, v___x_5268_);
v___x_5279_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_5280_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5280_, 0, v___x_5278_);
lean_ctor_set(v___x_5280_, 1, v___x_5279_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_5280_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_5288_; 
lean_dec(v___x_5255_);
lean_dec(v_stx_3214_);
v_tag_5288_ = 1;
struct lean_results_1 _res = {v___y_5261_, v_tag_5288_};
return _res;
}
}
else
{
lean_object* v___x_5289_; uint8_t v_tag_5290_; 
lean_dec(v_stx_3214_);
v___x_5289_ = l_Lean_Elab_Do_ControlInfo_pure;
v_tag_5290_ = 0;
struct lean_results_1 _res = {v___x_5289_, v_tag_5290_};
return _res;
}
}
}
}
else
{
lean_object* v___x_5291_; lean_object* v___x_5292_; uint8_t v___x_5293_; 
lean_del_object(v___x_3263_);
v___x_5291_ = lean_unsigned_to_nat(1u);
v___x_5292_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_5291_);
v___x_5293_ = l_Lean_Syntax_isNone(v___x_5292_);
if (v___x_5293_ == 0)
{
uint8_t v___x_5294_; 
v___x_5294_ = l_Lean_Syntax_matchesNull(v___x_5292_, v___x_5291_);
if (v___x_5294_ == 0)
{
lean_object* v___x_5295_; lean_object* v___x_5296_; lean_object* v_env_5297_; lean_object* v___x_5298_; lean_object* v___x_5299_; lean_object* v___x_5300_; lean_object* v___y_5301_; uint8_t v___y_5302_; 
lean_inc_n(v_stx_3214_, 2);
v___x_5295_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_5296_ = lean_st_ref_get(v_a_3221_);
v_env_5297_ = lean_ctor_get(v___x_5296_, 0);
lean_inc_ref(v_env_5297_);
lean_dec(v___x_5296_);
v___x_5298_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_5299_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_5298_, v_env_5297_, v___x_5295_);
lean_dec_ref(v_env_5297_);
v___x_5300_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_5299_, v___x_5300_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_5301_ = _res.v0;
v___y_5302_ = _res.v1;
}
lean_dec(v___x_5299_);
if (v___y_5302_ == 0)
{
lean_object* v_fst_5303_; lean_object* v___x_5305_; uint8_t v_isShared_5306_; uint8_t v_isSharedCheck_5326_; 
v_fst_5303_ = lean_ctor_get(v___y_5301_, 0);
v_isSharedCheck_5326_ = !lean_is_exclusive(v___y_5301_);
if (v_isSharedCheck_5326_ == 0)
{
lean_object* v_unused_5327_; 
v_unused_5327_ = lean_ctor_get(v___y_5301_, 1);
lean_dec(v_unused_5327_);
v___x_5305_ = v___y_5301_;
v_isShared_5306_ = v_isSharedCheck_5326_;
goto v_resetjp_5304_;
}
else
{
lean_inc(v_fst_5303_);
lean_dec(v___y_5301_);
v___x_5305_ = lean_box(0);
v_isShared_5306_ = v_isSharedCheck_5326_;
goto v_resetjp_5304_;
}
v_resetjp_5304_:
{
if (!lean_is_scalar(v_fst_5303_))
{
lean_object* v_val_5324_; uint8_t v_tag_5325_; 
lean_del_object(v___x_5305_);
lean_dec(v___x_5295_);
lean_dec(v_stx_3214_);
v_val_5324_ = lean_ctor_get(v_fst_5303_, 0);
lean_inc(v_val_5324_);
lean_dec_ref_known(v_fst_5303_, 1);
v_tag_5325_ = 0;
struct lean_results_1 _res = {v_val_5324_, v_tag_5325_};
return _res;
}
else
{
lean_object* v___x_5307_; lean_object* v___x_5308_; lean_object* v___x_5310_; 
v___x_5307_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_5308_ = l_Lean_MessageData_ofName(v___x_5295_);
lean_inc_ref(v___x_5308_);
if (v_isShared_5306_ == 0)
{
lean_ctor_set_tag(v___x_5305_, 8);
lean_ctor_set(v___x_5305_, 1, v___x_5308_);
lean_ctor_set(v___x_5305_, 0, v___x_5307_);
v___x_5310_ = v___x_5305_;
goto v_reusejp_5309_;
}
else
{
lean_object* v_reuseFailAlloc_5323_; 
v_reuseFailAlloc_5323_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5323_, 0, v___x_5307_);
lean_ctor_set(v_reuseFailAlloc_5323_, 1, v___x_5308_);
v___x_5310_ = v_reuseFailAlloc_5323_;
goto v_reusejp_5309_;
}
v_reusejp_5309_:
{
lean_object* v___x_5311_; lean_object* v___x_5312_; lean_object* v___x_5313_; lean_object* v___x_5314_; lean_object* v___x_5315_; lean_object* v___x_5316_; lean_object* v___x_5317_; lean_object* v___x_5318_; lean_object* v___x_5319_; lean_object* v___x_5320_; 
v___x_5311_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_5312_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5312_, 0, v___x_5310_);
lean_ctor_set(v___x_5312_, 1, v___x_5311_);
v___x_5313_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_5314_ = l_Lean_indentD(v___x_5313_);
v___x_5315_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5315_, 0, v___x_5312_);
lean_ctor_set(v___x_5315_, 1, v___x_5314_);
v___x_5316_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_5317_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5317_, 0, v___x_5315_);
lean_ctor_set(v___x_5317_, 1, v___x_5316_);
v___x_5318_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5318_, 0, v___x_5317_);
lean_ctor_set(v___x_5318_, 1, v___x_5308_);
v___x_5319_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_5320_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5320_, 0, v___x_5318_);
lean_ctor_set(v___x_5320_, 1, v___x_5319_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_5320_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_5328_; 
lean_dec(v___x_5295_);
lean_dec(v_stx_3214_);
v_tag_5328_ = 1;
struct lean_results_1 _res = {v___y_5301_, v_tag_5328_};
return _res;
}
}
else
{
v___y_3353_ = v_a_3215_;
v___y_3354_ = v_a_3216_;
v___y_3355_ = v_a_3217_;
v___y_3356_ = v_a_3218_;
v___y_3357_ = v_a_3219_;
v___y_3358_ = v_a_3220_;
v___y_3359_ = v_a_3221_;
goto v___jp_3352_;
}
}
else
{
lean_dec(v___x_5292_);
v___y_3353_ = v_a_3215_;
v___y_3354_ = v_a_3216_;
v___y_3355_ = v_a_3217_;
v___y_3356_ = v_a_3218_;
v___y_3357_ = v_a_3219_;
v___y_3358_ = v_a_3220_;
v___y_3359_ = v_a_3221_;
goto v___jp_3352_;
}
}
}
else
{
lean_object* v___x_5329_; lean_object* v___x_5330_; 
lean_del_object(v___x_3263_);
v___x_5329_ = lean_unsigned_to_nat(1u);
v___x_5330_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_5329_);
lean_dec(v_stx_3214_);
return l_Lean_Elab_Do_InferControlInfo_ofSeq(v___x_5330_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
else
{
lean_object* v___x_5333_; lean_object* v___x_5334_; 
lean_del_object(v___x_3263_);
v___x_5333_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3266_);
lean_dec(v_stx_3214_);
v___x_5334_ = l_Lean_Elab_Do_Forward_matchApp_x3f(v___x_5333_);
if (lean_obj_tag(v___x_5334_) == 1)
{
lean_object* v_val_5335_; lean_object* v_snd_5336_; lean_object* v_body_5337_; lean_object* v___y_5338_; uint8_t v___y_5339_; 
v_val_5335_ = lean_ctor_get(v___x_5334_, 0);
lean_inc(v_val_5335_);
lean_dec_ref_known(v___x_5334_, 1);
v_snd_5336_ = lean_ctor_get(v_val_5335_, 1);
lean_inc(v_snd_5336_);
lean_dec(v_val_5335_);
v_body_5337_ = lean_ctor_get(v_snd_5336_, 1);
lean_inc(v_body_5337_);
lean_dec(v_snd_5336_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v_body_5337_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_5338_ = _res.v0;
v___y_5339_ = _res.v1;
}
if (v___y_5339_ == 0)
{
uint8_t v_breaks_5340_; uint8_t v_continues_5341_; uint8_t v_returnsEarly_5342_; lean_object* v_reassigns_5343_; lean_object* v___x_5345_; uint8_t v_isShared_5346_; uint8_t v_isSharedCheck_5352_; 
v_breaks_5340_ = lean_ctor_get_uint8(v___y_5338_, sizeof(void*)*2);
v_continues_5341_ = lean_ctor_get_uint8(v___y_5338_, sizeof(void*)*2 + 1);
v_returnsEarly_5342_ = lean_ctor_get_uint8(v___y_5338_, sizeof(void*)*2 + 2);
v_reassigns_5343_ = lean_ctor_get(v___y_5338_, 1);
v_isSharedCheck_5352_ = !lean_is_exclusive(v___y_5338_);
if (v_isSharedCheck_5352_ == 0)
{
lean_object* v_unused_5353_; 
v_unused_5353_ = lean_ctor_get(v___y_5338_, 0);
lean_dec(v_unused_5353_);
v___x_5345_ = v___y_5338_;
v_isShared_5346_ = v_isSharedCheck_5352_;
goto v_resetjp_5344_;
}
else
{
lean_inc(v_reassigns_5343_);
lean_dec(v___y_5338_);
v___x_5345_ = lean_box(0);
v_isShared_5346_ = v_isSharedCheck_5352_;
goto v_resetjp_5344_;
}
v_resetjp_5344_:
{
lean_object* v___x_5347_; lean_object* v___x_5349_; 
v___x_5347_ = lean_unsigned_to_nat(1u);
if (v_isShared_5346_ == 0)
{
lean_ctor_set(v___x_5345_, 0, v___x_5347_);
v___x_5349_ = v___x_5345_;
goto v_reusejp_5348_;
}
else
{
lean_object* v_reuseFailAlloc_5351_; 
v_reuseFailAlloc_5351_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v_reuseFailAlloc_5351_, 0, v___x_5347_);
lean_ctor_set(v_reuseFailAlloc_5351_, 1, v_reassigns_5343_);
lean_ctor_set_uint8(v_reuseFailAlloc_5351_, sizeof(void*)*2, v_breaks_5340_);
lean_ctor_set_uint8(v_reuseFailAlloc_5351_, sizeof(void*)*2 + 1, v_continues_5341_);
lean_ctor_set_uint8(v_reuseFailAlloc_5351_, sizeof(void*)*2 + 2, v_returnsEarly_5342_);
v___x_5349_ = v_reuseFailAlloc_5351_;
goto v_reusejp_5348_;
}
v_reusejp_5348_:
{
uint8_t v_tag_5350_; 
lean_ctor_set_uint8(v___x_5349_, sizeof(void*)*2 + 3, v___x_3447_);
v_tag_5350_ = 0;
struct lean_results_1 _res = {v___x_5349_, v_tag_5350_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_5338_, v___y_5339_};
return _res;
}
}
else
{
lean_object* v___x_5354_; lean_object* v___x_5355_; lean_object* v___x_5356_; uint8_t v_tag_5357_; 
lean_dec(v___x_5334_);
v___x_5354_ = lean_unsigned_to_nat(1u);
v___x_5355_ = l_Lean_NameSet_empty;
v___x_5356_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_5356_, 0, v___x_5354_);
lean_ctor_set(v___x_5356_, 1, v___x_5355_);
lean_ctor_set_uint8(v___x_5356_, sizeof(void*)*2, v___x_3447_);
lean_ctor_set_uint8(v___x_5356_, sizeof(void*)*2 + 1, v___x_3447_);
lean_ctor_set_uint8(v___x_5356_, sizeof(void*)*2 + 2, v___x_3447_);
lean_ctor_set_uint8(v___x_5356_, sizeof(void*)*2 + 3, v___x_3447_);
v_tag_5357_ = 0;
struct lean_results_1 _res = {v___x_5356_, v_tag_5357_};
return _res;
}
}
}
else
{
lean_object* v___x_5358_; lean_object* v___x_5359_; uint8_t v___x_5360_; 
lean_del_object(v___x_3263_);
v___x_5358_ = lean_unsigned_to_nat(1u);
v___x_5359_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_5358_);
v___x_5360_ = l_Lean_Syntax_isNone(v___x_5359_);
if (v___x_5360_ == 0)
{
uint8_t v___x_5361_; 
v___x_5361_ = l_Lean_Syntax_matchesNull(v___x_5359_, v___x_5358_);
if (v___x_5361_ == 0)
{
lean_object* v___x_5362_; lean_object* v___x_5363_; lean_object* v_env_5364_; lean_object* v___x_5365_; lean_object* v___x_5366_; lean_object* v___x_5367_; lean_object* v___y_5368_; uint8_t v___y_5369_; 
lean_inc_n(v_stx_3214_, 2);
v___x_5362_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_5363_ = lean_st_ref_get(v_a_3221_);
v_env_5364_ = lean_ctor_get(v___x_5363_, 0);
lean_inc_ref(v_env_5364_);
lean_dec(v___x_5363_);
v___x_5365_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_5366_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_5365_, v_env_5364_, v___x_5362_);
lean_dec_ref(v_env_5364_);
v___x_5367_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_5366_, v___x_5367_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v___y_5368_ = _res.v0;
v___y_5369_ = _res.v1;
}
lean_dec(v___x_5366_);
if (v___y_5369_ == 0)
{
lean_object* v_fst_5370_; lean_object* v___x_5372_; uint8_t v_isShared_5373_; uint8_t v_isSharedCheck_5393_; 
v_fst_5370_ = lean_ctor_get(v___y_5368_, 0);
v_isSharedCheck_5393_ = !lean_is_exclusive(v___y_5368_);
if (v_isSharedCheck_5393_ == 0)
{
lean_object* v_unused_5394_; 
v_unused_5394_ = lean_ctor_get(v___y_5368_, 1);
lean_dec(v_unused_5394_);
v___x_5372_ = v___y_5368_;
v_isShared_5373_ = v_isSharedCheck_5393_;
goto v_resetjp_5371_;
}
else
{
lean_inc(v_fst_5370_);
lean_dec(v___y_5368_);
v___x_5372_ = lean_box(0);
v_isShared_5373_ = v_isSharedCheck_5393_;
goto v_resetjp_5371_;
}
v_resetjp_5371_:
{
if (!lean_is_scalar(v_fst_5370_))
{
lean_object* v_val_5391_; uint8_t v_tag_5392_; 
lean_del_object(v___x_5372_);
lean_dec(v___x_5362_);
lean_dec(v_stx_3214_);
v_val_5391_ = lean_ctor_get(v_fst_5370_, 0);
lean_inc(v_val_5391_);
lean_dec_ref_known(v_fst_5370_, 1);
v_tag_5392_ = 0;
struct lean_results_1 _res = {v_val_5391_, v_tag_5392_};
return _res;
}
else
{
lean_object* v___x_5374_; lean_object* v___x_5375_; lean_object* v___x_5377_; 
v___x_5374_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_5375_ = l_Lean_MessageData_ofName(v___x_5362_);
lean_inc_ref(v___x_5375_);
if (v_isShared_5373_ == 0)
{
lean_ctor_set_tag(v___x_5372_, 8);
lean_ctor_set(v___x_5372_, 1, v___x_5375_);
lean_ctor_set(v___x_5372_, 0, v___x_5374_);
v___x_5377_ = v___x_5372_;
goto v_reusejp_5376_;
}
else
{
lean_object* v_reuseFailAlloc_5390_; 
v_reuseFailAlloc_5390_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5390_, 0, v___x_5374_);
lean_ctor_set(v_reuseFailAlloc_5390_, 1, v___x_5375_);
v___x_5377_ = v_reuseFailAlloc_5390_;
goto v_reusejp_5376_;
}
v_reusejp_5376_:
{
lean_object* v___x_5378_; lean_object* v___x_5379_; lean_object* v___x_5380_; lean_object* v___x_5381_; lean_object* v___x_5382_; lean_object* v___x_5383_; lean_object* v___x_5384_; lean_object* v___x_5385_; lean_object* v___x_5386_; lean_object* v___x_5387_; 
v___x_5378_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_5379_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5379_, 0, v___x_5377_);
lean_ctor_set(v___x_5379_, 1, v___x_5378_);
v___x_5380_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_5381_ = l_Lean_indentD(v___x_5380_);
v___x_5382_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5382_, 0, v___x_5379_);
lean_ctor_set(v___x_5382_, 1, v___x_5381_);
v___x_5383_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_5384_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5384_, 0, v___x_5382_);
lean_ctor_set(v___x_5384_, 1, v___x_5383_);
v___x_5385_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5385_, 0, v___x_5384_);
lean_ctor_set(v___x_5385_, 1, v___x_5375_);
v___x_5386_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_5387_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5387_, 0, v___x_5385_);
lean_ctor_set(v___x_5387_, 1, v___x_5386_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_5387_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
}
}
}
}
else
{
uint8_t v_tag_5395_; 
lean_dec(v___x_5362_);
lean_dec(v_stx_3214_);
v_tag_5395_ = 1;
struct lean_results_1 _res = {v___y_5368_, v_tag_5395_};
return _res;
}
}
else
{
lean_dec(v_stx_3214_);
goto v___jp_3442_;
}
}
else
{
lean_dec(v___x_5359_);
lean_dec(v_stx_3214_);
goto v___jp_3442_;
}
}
}
else
{
lean_object* v___x_5396_; lean_object* v___x_5397_; uint8_t v_tag_5398_; 
lean_del_object(v___x_3263_);
lean_dec(v_stx_3214_);
v___x_5396_ = l_Lean_NameSet_empty;
v___x_5397_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_5397_, 0, v___x_3266_);
lean_ctor_set(v___x_5397_, 1, v___x_5396_);
lean_ctor_set_uint8(v___x_5397_, sizeof(void*)*2, v___x_3439_);
lean_ctor_set_uint8(v___x_5397_, sizeof(void*)*2 + 1, v___x_3282_);
lean_ctor_set_uint8(v___x_5397_, sizeof(void*)*2 + 2, v___x_3439_);
lean_ctor_set_uint8(v___x_5397_, sizeof(void*)*2 + 3, v___x_3282_);
v_tag_5398_ = 0;
struct lean_results_1 _res = {v___x_5397_, v_tag_5398_};
return _res;
}
v___jp_3442_:
{
lean_object* v___x_3443_; lean_object* v___x_3444_; uint8_t v_tag_3445_; 
v___x_3443_ = l_Lean_NameSet_empty;
v___x_3444_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_3444_, 0, v___x_3266_);
lean_ctor_set(v___x_3444_, 1, v___x_3443_);
lean_ctor_set_uint8(v___x_3444_, sizeof(void*)*2, v___x_3441_);
lean_ctor_set_uint8(v___x_3444_, sizeof(void*)*2 + 1, v___x_3441_);
lean_ctor_set_uint8(v___x_3444_, sizeof(void*)*2 + 2, v___x_3282_);
lean_ctor_set_uint8(v___x_3444_, sizeof(void*)*2 + 3, v___x_3282_);
v_tag_3445_ = 0;
struct lean_results_1 _res = {v___x_3444_, v_tag_3445_};
return _res;
}
}
else
{
uint8_t v___x_5399_; lean_object* v___x_5400_; lean_object* v___x_5401_; uint8_t v_tag_5402_; 
lean_del_object(v___x_3263_);
lean_dec(v_stx_3214_);
v___x_5399_ = 0;
v___x_5400_ = l_Lean_NameSet_empty;
v___x_5401_ = lean_alloc_ctor(0, 2, 4);
lean_ctor_set(v___x_5401_, 0, v___x_3266_);
lean_ctor_set(v___x_5401_, 1, v___x_5400_);
lean_ctor_set_uint8(v___x_5401_, sizeof(void*)*2, v___x_3282_);
lean_ctor_set_uint8(v___x_5401_, sizeof(void*)*2 + 1, v___x_5399_);
lean_ctor_set_uint8(v___x_5401_, sizeof(void*)*2 + 2, v___x_5399_);
lean_ctor_set_uint8(v___x_5401_, sizeof(void*)*2 + 3, v___x_3282_);
v_tag_5402_ = 0;
struct lean_results_1 _res = {v___x_5401_, v_tag_5402_};
return _res;
}
v___jp_3292_:
{
lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; uint8_t v___x_3303_; 
v___x_3300_ = lean_unsigned_to_nat(2u);
v___x_3301_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3300_);
v___x_3302_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1));
v___x_3303_ = l_Lean_Syntax_isOfKind(v___x_3301_, v___x_3302_);
if (v___x_3303_ == 0)
{
lean_object* v___x_3304_; lean_object* v___x_3305_; lean_object* v_env_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3309_; lean_object* v___y_3310_; uint8_t v___y_3311_; 
lean_inc_n(v_stx_3214_, 2);
v___x_3304_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3305_ = lean_st_ref_get(v___y_3299_);
v_env_3306_ = lean_ctor_get(v___x_3305_, 0);
lean_inc_ref(v_env_3306_);
lean_dec(v___x_3305_);
v___x_3307_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3308_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3307_, v_env_3306_, v___x_3304_);
lean_dec_ref(v_env_3306_);
v___x_3309_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3308_, v___x_3309_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_);
v___y_3310_ = _res.v0;
v___y_3311_ = _res.v1;
}
lean_dec(v___x_3308_);
if (v___y_3311_ == 0)
{
lean_object* v_fst_3312_; lean_object* v___x_3314_; uint8_t v_isShared_3315_; uint8_t v_isSharedCheck_3335_; 
v_fst_3312_ = lean_ctor_get(v___y_3310_, 0);
v_isSharedCheck_3335_ = !lean_is_exclusive(v___y_3310_);
if (v_isSharedCheck_3335_ == 0)
{
lean_object* v_unused_3336_; 
v_unused_3336_ = lean_ctor_get(v___y_3310_, 1);
lean_dec(v_unused_3336_);
v___x_3314_ = v___y_3310_;
v_isShared_3315_ = v_isSharedCheck_3335_;
goto v_resetjp_3313_;
}
else
{
lean_inc(v_fst_3312_);
lean_dec(v___y_3310_);
v___x_3314_ = lean_box(0);
v_isShared_3315_ = v_isSharedCheck_3335_;
goto v_resetjp_3313_;
}
v_resetjp_3313_:
{
if (!lean_is_scalar(v_fst_3312_))
{
lean_object* v_val_3333_; uint8_t v_tag_3334_; 
lean_del_object(v___x_3314_);
lean_dec(v___x_3304_);
lean_dec(v_stx_3214_);
v_val_3333_ = lean_ctor_get(v_fst_3312_, 0);
lean_inc(v_val_3333_);
lean_dec_ref_known(v_fst_3312_, 1);
v_tag_3334_ = 0;
struct lean_results_1 _res = {v_val_3333_, v_tag_3334_};
return _res;
}
else
{
lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3319_; 
v___x_3316_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3317_ = l_Lean_MessageData_ofName(v___x_3304_);
lean_inc_ref(v___x_3317_);
if (v_isShared_3315_ == 0)
{
lean_ctor_set_tag(v___x_3314_, 8);
lean_ctor_set(v___x_3314_, 1, v___x_3317_);
lean_ctor_set(v___x_3314_, 0, v___x_3316_);
v___x_3319_ = v___x_3314_;
goto v_reusejp_3318_;
}
else
{
lean_object* v_reuseFailAlloc_3332_; 
v_reuseFailAlloc_3332_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3332_, 0, v___x_3316_);
lean_ctor_set(v_reuseFailAlloc_3332_, 1, v___x_3317_);
v___x_3319_ = v_reuseFailAlloc_3332_;
goto v_reusejp_3318_;
}
v_reusejp_3318_:
{
lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3324_; lean_object* v___x_3325_; lean_object* v___x_3326_; lean_object* v___x_3327_; lean_object* v___x_3328_; lean_object* v___x_3329_; 
v___x_3320_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3321_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3321_, 0, v___x_3319_);
lean_ctor_set(v___x_3321_, 1, v___x_3320_);
v___x_3322_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3323_ = l_Lean_indentD(v___x_3322_);
v___x_3324_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3324_, 0, v___x_3321_);
lean_ctor_set(v___x_3324_, 1, v___x_3323_);
v___x_3325_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3326_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3326_, 0, v___x_3324_);
lean_ctor_set(v___x_3326_, 1, v___x_3325_);
v___x_3327_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3327_, 0, v___x_3326_);
lean_ctor_set(v___x_3327_, 1, v___x_3317_);
v___x_3328_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3329_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3329_, 0, v___x_3327_);
lean_ctor_set(v___x_3329_, 1, v___x_3328_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3329_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_);
}
}
}
}
else
{
uint8_t v_tag_3337_; 
lean_dec(v___x_3304_);
lean_dec(v_stx_3214_);
v_tag_3337_ = 1;
struct lean_results_1 _res = {v___y_3310_, v_tag_3337_};
return _res;
}
}
else
{
lean_object* v___x_3338_; lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; lean_object* v___x_3342_; 
v___x_3338_ = lean_unsigned_to_nat(7u);
v___x_3339_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3338_);
v___x_3340_ = lean_unsigned_to_nat(8u);
v___x_3341_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3340_);
lean_dec(v_stx_3214_);
v___x_3342_ = l_Lean_Syntax_getOptional_x3f(v___x_3341_);
lean_dec(v___x_3341_);
if (!lean_is_scalar(v___x_3342_))
{
lean_object* v_val_3344_; lean_object* v___x_3346_; uint8_t v_isShared_3347_; uint8_t v_isSharedCheck_3351_; 
v_val_3344_ = lean_ctor_get(v___x_3342_, 0);
v_isSharedCheck_3351_ = !lean_is_exclusive(v___x_3342_);
if (v_isSharedCheck_3351_ == 0)
{
v___x_3346_ = v___x_3342_;
v_isShared_3347_ = v_isSharedCheck_3351_;
goto v_resetjp_3345_;
}
else
{
lean_inc(v_val_3344_);
lean_dec(v___x_3342_);
v___x_3346_ = lean_box(0);
v_isShared_3347_ = v_isSharedCheck_3351_;
goto v_resetjp_3345_;
}
v_resetjp_3345_:
{
lean_object* v___x_3349_; 
if (v_isShared_3347_ == 0)
{
v___x_3349_ = v___x_3346_;
goto v_reusejp_3348_;
}
else
{
lean_object* v_reuseFailAlloc_3350_; 
v_reuseFailAlloc_3350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3350_, 0, v_val_3344_);
v___x_3349_ = v_reuseFailAlloc_3350_;
goto v_reusejp_3348_;
}
v_reusejp_3348_:
{
v___y_3268_ = v___y_3299_;
v___y_3269_ = v___y_3297_;
v___y_3270_ = v___y_3293_;
v___y_3271_ = v___y_3294_;
v___y_3272_ = v___y_3295_;
v___y_3273_ = v___x_3339_;
v___y_3274_ = v___y_3298_;
v___y_3275_ = v___y_3296_;
v___y_3276_ = v___x_3349_;
goto v___jp_3267_;
}
}
}
else
{
lean_object* v___x_3343_; 
v___x_3343_ = lean_box(0);
v___y_3268_ = v___y_3299_;
v___y_3269_ = v___y_3297_;
v___y_3270_ = v___y_3293_;
v___y_3271_ = v___y_3294_;
v___y_3272_ = v___y_3295_;
v___y_3273_ = v___x_3339_;
v___y_3274_ = v___y_3298_;
v___y_3275_ = v___y_3296_;
v___y_3276_ = v___x_3343_;
goto v___jp_3267_;
}
}
}
v___jp_3352_:
{
lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; uint8_t v___x_3363_; 
v___x_3360_ = lean_unsigned_to_nat(2u);
v___x_3361_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3360_);
v___x_3362_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__1));
v___x_3363_ = l_Lean_Syntax_isOfKind(v___x_3361_, v___x_3362_);
if (v___x_3363_ == 0)
{
lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v_env_3366_; lean_object* v___x_3367_; lean_object* v___x_3368_; lean_object* v___x_3369_; lean_object* v___y_3370_; uint8_t v___y_3371_; 
lean_inc_n(v_stx_3214_, 2);
v___x_3364_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3365_ = lean_st_ref_get(v___y_3359_);
v_env_3366_ = lean_ctor_get(v___x_3365_, 0);
lean_inc_ref(v_env_3366_);
lean_dec(v___x_3365_);
v___x_3367_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3368_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3367_, v_env_3366_, v___x_3364_);
lean_dec_ref(v_env_3366_);
v___x_3369_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3368_, v___x_3369_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_, v___y_3359_);
v___y_3370_ = _res.v0;
v___y_3371_ = _res.v1;
}
lean_dec(v___x_3368_);
if (v___y_3371_ == 0)
{
lean_object* v_fst_3372_; lean_object* v___x_3374_; uint8_t v_isShared_3375_; uint8_t v_isSharedCheck_3395_; 
v_fst_3372_ = lean_ctor_get(v___y_3370_, 0);
v_isSharedCheck_3395_ = !lean_is_exclusive(v___y_3370_);
if (v_isSharedCheck_3395_ == 0)
{
lean_object* v_unused_3396_; 
v_unused_3396_ = lean_ctor_get(v___y_3370_, 1);
lean_dec(v_unused_3396_);
v___x_3374_ = v___y_3370_;
v_isShared_3375_ = v_isSharedCheck_3395_;
goto v_resetjp_3373_;
}
else
{
lean_inc(v_fst_3372_);
lean_dec(v___y_3370_);
v___x_3374_ = lean_box(0);
v_isShared_3375_ = v_isSharedCheck_3395_;
goto v_resetjp_3373_;
}
v_resetjp_3373_:
{
if (!lean_is_scalar(v_fst_3372_))
{
lean_object* v_val_3393_; uint8_t v_tag_3394_; 
lean_del_object(v___x_3374_);
lean_dec(v___x_3364_);
lean_dec(v_stx_3214_);
v_val_3393_ = lean_ctor_get(v_fst_3372_, 0);
lean_inc(v_val_3393_);
lean_dec_ref_known(v_fst_3372_, 1);
v_tag_3394_ = 0;
struct lean_results_1 _res = {v_val_3393_, v_tag_3394_};
return _res;
}
else
{
lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3379_; 
v___x_3376_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3377_ = l_Lean_MessageData_ofName(v___x_3364_);
lean_inc_ref(v___x_3377_);
if (v_isShared_3375_ == 0)
{
lean_ctor_set_tag(v___x_3374_, 8);
lean_ctor_set(v___x_3374_, 1, v___x_3377_);
lean_ctor_set(v___x_3374_, 0, v___x_3376_);
v___x_3379_ = v___x_3374_;
goto v_reusejp_3378_;
}
else
{
lean_object* v_reuseFailAlloc_3392_; 
v_reuseFailAlloc_3392_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3392_, 0, v___x_3376_);
lean_ctor_set(v_reuseFailAlloc_3392_, 1, v___x_3377_);
v___x_3379_ = v_reuseFailAlloc_3392_;
goto v_reusejp_3378_;
}
v_reusejp_3378_:
{
lean_object* v___x_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; 
v___x_3380_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3381_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3381_, 0, v___x_3379_);
lean_ctor_set(v___x_3381_, 1, v___x_3380_);
v___x_3382_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3383_ = l_Lean_indentD(v___x_3382_);
v___x_3384_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3384_, 0, v___x_3381_);
lean_ctor_set(v___x_3384_, 1, v___x_3383_);
v___x_3385_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3386_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3386_, 0, v___x_3384_);
lean_ctor_set(v___x_3386_, 1, v___x_3385_);
v___x_3387_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3387_, 0, v___x_3386_);
lean_ctor_set(v___x_3387_, 1, v___x_3377_);
v___x_3388_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3389_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3389_, 0, v___x_3387_);
lean_ctor_set(v___x_3389_, 1, v___x_3388_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3389_, v___y_3356_, v___y_3357_, v___y_3358_, v___y_3359_);
}
}
}
}
else
{
uint8_t v_tag_3397_; 
lean_dec(v___x_3364_);
lean_dec(v_stx_3214_);
v_tag_3397_ = 1;
struct lean_results_1 _res = {v___y_3370_, v_tag_3397_};
return _res;
}
}
else
{
lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; uint8_t v___x_3401_; 
v___x_3398_ = lean_unsigned_to_nat(3u);
v___x_3399_ = l_Lean_Syntax_getArg(v_stx_3214_, v___x_3398_);
v___x_3400_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofElem___closed__11));
v___x_3401_ = l_Lean_Syntax_isOfKind(v___x_3399_, v___x_3400_);
if (v___x_3401_ == 0)
{
lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v_env_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___y_3408_; uint8_t v___y_3409_; 
lean_inc_n(v_stx_3214_, 2);
v___x_3402_ = l_Lean_Syntax_getKind(v_stx_3214_);
v___x_3403_ = lean_st_ref_get(v___y_3359_);
v_env_3404_ = lean_ctor_get(v___x_3403_, 0);
lean_inc_ref(v_env_3404_);
lean_dec(v___x_3403_);
v___x_3405_ = l_Lean_Elab_Do_controlInfoElemAttribute;
v___x_3406_ = l_Lean_KeyedDeclsAttribute_getEntries___redArg(v___x_3405_, v_env_3404_, v___x_3402_);
lean_dec_ref(v_env_3404_);
v___x_3407_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_3214_, v___x_3406_, v___x_3407_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_, v___y_3359_);
v___y_3408_ = _res.v0;
v___y_3409_ = _res.v1;
}
lean_dec(v___x_3406_);
if (v___y_3409_ == 0)
{
lean_object* v_fst_3410_; lean_object* v___x_3412_; uint8_t v_isShared_3413_; uint8_t v_isSharedCheck_3433_; 
v_fst_3410_ = lean_ctor_get(v___y_3408_, 0);
v_isSharedCheck_3433_ = !lean_is_exclusive(v___y_3408_);
if (v_isSharedCheck_3433_ == 0)
{
lean_object* v_unused_3434_; 
v_unused_3434_ = lean_ctor_get(v___y_3408_, 1);
lean_dec(v_unused_3434_);
v___x_3412_ = v___y_3408_;
v_isShared_3413_ = v_isSharedCheck_3433_;
goto v_resetjp_3411_;
}
else
{
lean_inc(v_fst_3410_);
lean_dec(v___y_3408_);
v___x_3412_ = lean_box(0);
v_isShared_3413_ = v_isSharedCheck_3433_;
goto v_resetjp_3411_;
}
v_resetjp_3411_:
{
if (!lean_is_scalar(v_fst_3410_))
{
lean_object* v_val_3431_; uint8_t v_tag_3432_; 
lean_del_object(v___x_3412_);
lean_dec(v___x_3402_);
lean_dec(v_stx_3214_);
v_val_3431_ = lean_ctor_get(v_fst_3410_, 0);
lean_inc(v_val_3431_);
lean_dec_ref_known(v_fst_3410_, 1);
v_tag_3432_ = 0;
struct lean_results_1 _res = {v_val_3431_, v_tag_3432_};
return _res;
}
else
{
lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3417_; 
v___x_3414_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__3);
v___x_3415_ = l_Lean_MessageData_ofName(v___x_3402_);
lean_inc_ref(v___x_3415_);
if (v_isShared_3413_ == 0)
{
lean_ctor_set_tag(v___x_3412_, 8);
lean_ctor_set(v___x_3412_, 1, v___x_3415_);
lean_ctor_set(v___x_3412_, 0, v___x_3414_);
v___x_3417_ = v___x_3412_;
goto v_reusejp_3416_;
}
else
{
lean_object* v_reuseFailAlloc_3430_; 
v_reuseFailAlloc_3430_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3430_, 0, v___x_3414_);
lean_ctor_set(v_reuseFailAlloc_3430_, 1, v___x_3415_);
v___x_3417_ = v_reuseFailAlloc_3430_;
goto v_reusejp_3416_;
}
v_reusejp_3416_:
{
lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; 
v___x_3418_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__5);
v___x_3419_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3419_, 0, v___x_3417_);
lean_ctor_set(v___x_3419_, 1, v___x_3418_);
v___x_3420_ = l_Lean_MessageData_ofSyntax(v_stx_3214_);
v___x_3421_ = l_Lean_indentD(v___x_3420_);
v___x_3422_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3422_, 0, v___x_3419_);
lean_ctor_set(v___x_3422_, 1, v___x_3421_);
v___x_3423_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__7);
v___x_3424_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3424_, 0, v___x_3422_);
lean_ctor_set(v___x_3424_, 1, v___x_3423_);
v___x_3425_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3425_, 0, v___x_3424_);
lean_ctor_set(v___x_3425_, 1, v___x_3415_);
v___x_3426_ = lean_obj_once(&l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9, &l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9_once, _init_l_Lean_Elab_Do_InferControlInfo_ofElem___closed__9);
v___x_3427_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3427_, 0, v___x_3425_);
lean_ctor_set(v___x_3427_, 1, v___x_3426_);
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v___x_3427_, v___y_3356_, v___y_3357_, v___y_3358_, v___y_3359_);
}
}
}
}
else
{
uint8_t v_tag_3435_; 
lean_dec(v___x_3402_);
lean_dec(v_stx_3214_);
v_tag_3435_ = 1;
struct lean_results_1 _res = {v___y_3408_, v_tag_3435_};
return _res;
}
}
else
{
lean_object* v___x_3436_; uint8_t v_tag_3437_; 
lean_dec(v_stx_3214_);
v___x_3436_ = l_Lean_Elab_Do_ControlInfo_pure;
v_tag_3437_ = 0;
struct lean_results_1 _res = {v___x_3436_, v_tag_3437_};
return _res;
}
}
}
}
v___jp_3267_:
{
lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; 
v___x_3277_ = ((lean_object*)(l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___closed__6));
v___x_3278_ = lean_box(0);
v___x_3279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3279_, 0, v___y_3273_);
return l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign(v___x_3277_, v___x_3278_, v___x_3279_, v___y_3276_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3275_, v___y_3269_, v___y_3274_, v___y_3268_);
}
}
}
else
{
uint8_t v_tag_5404_; 
lean_dec(v_stx_3214_);
v_tag_5404_ = 1;
struct lean_results_1 _res = {v___y_3258_, v_tag_5404_};
return _res;
}
}
}
else
{
uint8_t v_tag_5405_; 
lean_dec_ref_known(v___x_3247_, 3);
lean_dec(v_stx_3214_);
v_tag_5405_ = 1;
struct lean_results_1 _res = {v___y_3248_, v_tag_5405_};
return _res;
}
v___jp_3223_:
{
lean_object* v___x_3226_; uint8_t v_tag_3227_; 
v___x_3226_ = l_Lean_Elab_Do_ControlInfo_alternative(v___y_3224_, v_bodyInfo_3225_);
v_tag_3227_ = 0;
struct lean_results_1 _res = {v___x_3226_, v_tag_3227_};
return _res;
}
v___jp_3228_:
{
lean_object* v___x_3229_; uint8_t v_tag_3230_; 
v___x_3229_ = l_Lean_Elab_Do_ControlInfo_pure;
v_tag_3230_ = 0;
struct lean_results_1 _res = {v___x_3229_, v_tag_3230_};
return _res;
}
v___jp_3231_:
{
lean_object* v___x_3234_; uint8_t v_tag_3235_; 
v___x_3234_ = l_Lean_Elab_Do_ControlInfo_alternative(v___y_3232_, v_bodyInfo_3233_);
v_tag_3235_ = 0;
struct lean_results_1 _res = {v___x_3234_, v_tag_3235_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofSeq_spec__19(lean_object* v_as_5406_, size_t v_sz_5407_, size_t v_i_5408_, lean_object* v_b_5409_, lean_object* v___y_5410_, lean_object* v___y_5411_, lean_object* v___y_5412_, lean_object* v___y_5413_, lean_object* v___y_5414_, lean_object* v___y_5415_, lean_object* v___y_5416_){
_start:
{
uint8_t v___x_5418_; 
v___x_5418_ = lean_usize_dec_lt(v_i_5408_, v_sz_5407_);
if (v___x_5418_ == 0)
{
uint8_t v_tag_5419_; 
v_tag_5419_ = 0;
struct lean_results_1 _res = {v_b_5409_, v_tag_5419_};
return _res;
}
else
{
lean_object* v_a_5420_; lean_object* v___y_5421_; uint8_t v___y_5422_; 
v_a_5420_ = lean_array_uget_borrowed(v_as_5406_, v_i_5408_);
lean_inc(v_a_5420_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofElem(v_a_5420_, v___y_5410_, v___y_5411_, v___y_5412_, v___y_5413_, v___y_5414_, v___y_5415_, v___y_5416_);
v___y_5421_ = _res.v0;
v___y_5422_ = _res.v1;
}
if (v___y_5422_ == 0)
{
lean_object* v___x_5423_; size_t v___x_5424_; size_t v___x_5425_; 
v___x_5423_ = l_Lean_Elab_Do_ControlInfo_sequence(v_b_5409_, v___y_5421_);
v___x_5424_ = ((size_t)1ULL);
v___x_5425_ = lean_usize_add(v_i_5408_, v___x_5424_);
v_i_5408_ = v___x_5425_;
v_b_5409_ = v___x_5423_;
goto _start;
}
else
{
lean_dec_ref(v_b_5409_);
struct lean_results_1 _res = {v___y_5421_, v___y_5422_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_InferControlInfo_ofSeq(lean_object* v_stx_5428_, lean_object* v_a_5429_, lean_object* v_a_5430_, lean_object* v_a_5431_, lean_object* v_a_5432_, lean_object* v_a_5433_, lean_object* v_a_5434_, lean_object* v_a_5435_){
_start:
{
lean_object* v___x_5437_; lean_object* v___x_5438_; 
v___x_5437_ = lean_st_ref_get(v_a_5429_);
v___x_5438_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Elab_Do_ControlInfoMap_find_x3f_spec__0___redArg(v___x_5437_, v_stx_5428_);
lean_dec(v___x_5437_);
if (lean_obj_tag(v___x_5438_) == 1)
{
lean_object* v_val_5439_; uint8_t v_tag_5440_; 
lean_dec(v_stx_5428_);
v_val_5439_ = lean_ctor_get(v___x_5438_, 0);
lean_inc(v_val_5439_);
lean_dec_ref_known(v___x_5438_, 1);
v_tag_5440_ = 0;
struct lean_results_1 _res = {v_val_5439_, v_tag_5440_};
return _res;
}
else
{
lean_object* v___x_5441_; lean_object* v___x_5442_; size_t v_sz_5443_; size_t v___x_5444_; lean_object* v___y_5445_; uint8_t v___y_5446_; 
lean_dec(v___x_5438_);
v___x_5441_ = lean_obj_once(&l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0, &l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0_once, _init_l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0);
lean_inc(v_stx_5428_);
v___x_5442_ = l_Lean_Parser_Term_getDoElems(v_stx_5428_);
v_sz_5443_ = lean_array_size(v___x_5442_);
v___x_5444_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofSeq_spec__19(v___x_5442_, v_sz_5443_, v___x_5444_, v___x_5441_, v_a_5429_, v_a_5430_, v_a_5431_, v_a_5432_, v_a_5433_, v_a_5434_, v_a_5435_);
v___y_5445_ = _res.v0;
v___y_5446_ = _res.v1;
}
lean_dec_ref(v___x_5442_);
if (v___y_5446_ == 0)
{
lean_object* v___x_5447_; lean_object* v___x_5448_; lean_object* v___x_5449_; uint8_t v_tag_5450_; 
v___x_5447_ = lean_st_ref_take(v_a_5429_);
lean_inc(v___y_5445_);
v___x_5448_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Elab_Do_ControlInfoMap_insert_spec__0___redArg(v___x_5447_, v_stx_5428_, v___y_5445_);
v___x_5449_ = lean_st_ref_put(v_a_5429_, v___x_5448_);
v_tag_5450_ = 0;
struct lean_results_1 _res = {v___y_5445_, v_tag_5450_};
return _res;
}
else
{
lean_dec(v_stx_5428_);
struct lean_results_1 _res = {v___y_5445_, v___y_5446_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_InferControlInfo_ofOptionSeq(lean_object* v_stx_x3f_5451_, lean_object* v_a_5452_, lean_object* v_a_5453_, lean_object* v_a_5454_, lean_object* v_a_5455_, lean_object* v_a_5456_, lean_object* v_a_5457_, lean_object* v_a_5458_){
_start:
{
if (!lean_is_scalar(v_stx_x3f_5451_))
{
lean_object* v_val_5462_; 
v_val_5462_ = lean_ctor_get(v_stx_x3f_5451_, 0);
lean_inc(v_val_5462_);
lean_dec_ref_known(v_stx_x3f_5451_, 1);
return l_Lean_Elab_Do_InferControlInfo_ofSeq(v_val_5462_, v_a_5452_, v_a_5453_, v_a_5454_, v_a_5455_, v_a_5456_, v_a_5457_, v_a_5458_);
}
else
{
lean_object* v___x_5460_; uint8_t v_tag_5461_; 
v___x_5460_ = lean_obj_once(&l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0, &l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0_once, _init_l_Lean_Elab_Do_instInhabitedControlInfo_default___closed__0);
v_tag_5461_ = 0;
struct lean_results_1 _res = {v___x_5460_, v_tag_5461_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_InferControlInfo_ofOptionSeq___boxed(lean_object* v_stx_x3f_5465_, lean_object* v_a_5466_, lean_object* v_a_5467_, lean_object* v_a_5468_, lean_object* v_a_5469_, lean_object* v_a_5470_, lean_object* v_a_5471_, lean_object* v_a_5472_, lean_object* v_a_5473_){
_start:
{
lean_object* v_res_5474_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofOptionSeq(v_stx_x3f_5465_, v_a_5466_, v_a_5467_, v_a_5468_, v_a_5469_, v_a_5470_, v_a_5471_, v_a_5472_);
v_res_5474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5474_, 0, _res.v0);
}
lean_dec(v_a_5472_);
lean_dec_ref(v_a_5471_);
lean_dec(v_a_5470_);
lean_dec_ref(v_a_5469_);
lean_dec(v_a_5468_);
lean_dec_ref(v_a_5467_);
lean_dec(v_a_5466_);
return v_res_5474_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__3___boxed(lean_object* v_as_5475_, lean_object* v_i_5476_, lean_object* v_stop_5477_, lean_object* v_b_5478_, lean_object* v___y_5479_, lean_object* v___y_5480_, lean_object* v___y_5481_, lean_object* v___y_5482_, lean_object* v___y_5483_, lean_object* v___y_5484_, lean_object* v___y_5485_, lean_object* v___y_5486_){
_start:
{
size_t v_i_boxed_5487_; size_t v_stop_boxed_5488_; lean_object* v_res_5489_; 
v_i_boxed_5487_ = lean_unbox_usize(v_i_5476_);
lean_dec(v_i_5476_);
v_stop_boxed_5488_ = lean_unbox_usize(v_stop_5477_);
lean_dec(v_stop_5477_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__3(v_as_5475_, v_i_boxed_5487_, v_stop_boxed_5488_, v_b_5478_, v___y_5479_, v___y_5480_, v___y_5481_, v___y_5482_, v___y_5483_, v___y_5484_, v___y_5485_);
v_res_5489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5489_, 0, _res.v0);
}
lean_dec(v___y_5485_);
lean_dec_ref(v___y_5484_);
lean_dec(v___y_5483_);
lean_dec_ref(v___y_5482_);
lean_dec(v___y_5481_);
lean_dec_ref(v___y_5480_);
lean_dec(v___y_5479_);
lean_dec_ref(v_as_5475_);
return v_res_5489_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__7___boxed(lean_object* v_as_5490_, lean_object* v_sz_5491_, lean_object* v_i_5492_, lean_object* v_b_5493_, lean_object* v___y_5494_, lean_object* v___y_5495_, lean_object* v___y_5496_, lean_object* v___y_5497_, lean_object* v___y_5498_, lean_object* v___y_5499_, lean_object* v___y_5500_, lean_object* v___y_5501_){
_start:
{
size_t v_sz_boxed_5502_; size_t v_i_boxed_5503_; lean_object* v_res_5504_; 
v_sz_boxed_5502_ = lean_unbox_usize(v_sz_5491_);
lean_dec(v_sz_5491_);
v_i_boxed_5503_ = lean_unbox_usize(v_i_5492_);
lean_dec(v_i_5492_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__7(v_as_5490_, v_sz_boxed_5502_, v_i_boxed_5503_, v_b_5493_, v___y_5494_, v___y_5495_, v___y_5496_, v___y_5497_, v___y_5498_, v___y_5499_, v___y_5500_);
v_res_5504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5504_, 0, _res.v0);
}
lean_dec(v___y_5500_);
lean_dec_ref(v___y_5499_);
lean_dec(v___y_5498_);
lean_dec_ref(v___y_5497_);
lean_dec(v___y_5496_);
lean_dec_ref(v___y_5495_);
lean_dec(v___y_5494_);
lean_dec_ref(v_as_5490_);
return v_res_5504_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofSeq_spec__19___boxed(lean_object* v_as_5505_, lean_object* v_sz_5506_, lean_object* v_i_5507_, lean_object* v_b_5508_, lean_object* v___y_5509_, lean_object* v___y_5510_, lean_object* v___y_5511_, lean_object* v___y_5512_, lean_object* v___y_5513_, lean_object* v___y_5514_, lean_object* v___y_5515_, lean_object* v___y_5516_){
_start:
{
size_t v_sz_boxed_5517_; size_t v_i_boxed_5518_; lean_object* v_res_5519_; 
v_sz_boxed_5517_ = lean_unbox_usize(v_sz_5506_);
lean_dec(v_sz_5506_);
v_i_boxed_5518_ = lean_unbox_usize(v_i_5507_);
lean_dec(v_i_5507_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofSeq_spec__19(v_as_5505_, v_sz_boxed_5517_, v_i_boxed_5518_, v_b_5508_, v___y_5509_, v___y_5510_, v___y_5511_, v___y_5512_, v___y_5513_, v___y_5514_, v___y_5515_);
v_res_5519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5519_, 0, _res.v0);
}
lean_dec(v___y_5515_);
lean_dec_ref(v___y_5514_);
lean_dec(v___y_5513_);
lean_dec_ref(v___y_5512_);
lean_dec(v___y_5511_);
lean_dec_ref(v___y_5510_);
lean_dec(v___y_5509_);
lean_dec_ref(v_as_5505_);
return v_res_5519_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_InferControlInfo_ofSeq___boxed(lean_object* v_stx_5520_, lean_object* v_a_5521_, lean_object* v_a_5522_, lean_object* v_a_5523_, lean_object* v_a_5524_, lean_object* v_a_5525_, lean_object* v_a_5526_, lean_object* v_a_5527_, lean_object* v_a_5528_){
_start:
{
lean_object* v_res_5529_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofSeq(v_stx_5520_, v_a_5521_, v_a_5522_, v_a_5523_, v_a_5524_, v_a_5525_, v_a_5526_, v_a_5527_);
v_res_5529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5529_, 0, _res.v0);
}
lean_dec(v_a_5527_);
lean_dec_ref(v_a_5526_);
lean_dec(v_a_5525_);
lean_dec_ref(v_a_5524_);
lean_dec(v_a_5523_);
lean_dec_ref(v_a_5522_);
lean_dec(v_a_5521_);
return v_res_5529_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign___boxed(lean_object* v_reassigned_5530_, lean_object* v_rhs_x3f_5531_, lean_object* v_otherwise_x3f_5532_, lean_object* v_body_x3f_5533_, lean_object* v_a_5534_, lean_object* v_a_5535_, lean_object* v_a_5536_, lean_object* v_a_5537_, lean_object* v_a_5538_, lean_object* v_a_5539_, lean_object* v_a_5540_, lean_object* v_a_5541_){
_start:
{
lean_object* v_res_5542_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofLetOrReassign(v_reassigned_5530_, v_rhs_x3f_5531_, v_otherwise_x3f_5532_, v_body_x3f_5533_, v_a_5534_, v_a_5535_, v_a_5536_, v_a_5537_, v_a_5538_, v_a_5539_, v_a_5540_);
v_res_5542_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5542_, 0, _res.v0);
}
lean_dec(v_a_5540_);
lean_dec_ref(v_a_5539_);
lean_dec(v_a_5538_);
lean_dec_ref(v_a_5537_);
lean_dec(v_a_5536_);
lean_dec_ref(v_a_5535_);
lean_dec(v_a_5534_);
return v_res_5542_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12___boxed(lean_object* v___x_5543_, lean_object* v_as_5544_, lean_object* v_sz_5545_, lean_object* v_i_5546_, lean_object* v_b_5547_, lean_object* v___y_5548_, lean_object* v___y_5549_, lean_object* v___y_5550_, lean_object* v___y_5551_, lean_object* v___y_5552_, lean_object* v___y_5553_, lean_object* v___y_5554_, lean_object* v___y_5555_){
_start:
{
uint8_t v___x_274319__boxed_5556_; size_t v_sz_boxed_5557_; size_t v_i_boxed_5558_; lean_object* v_res_5559_; 
v___x_274319__boxed_5556_ = lean_unbox(v___x_5543_);
v_sz_boxed_5557_ = lean_unbox_usize(v_sz_5545_);
lean_dec(v_sz_5545_);
v_i_boxed_5558_ = lean_unbox_usize(v_i_5546_);
lean_dec(v_i_5546_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__12(v___x_274319__boxed_5556_, v_as_5544_, v_sz_boxed_5557_, v_i_boxed_5558_, v_b_5547_, v___y_5548_, v___y_5549_, v___y_5550_, v___y_5551_, v___y_5552_, v___y_5553_, v___y_5554_);
v_res_5559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5559_, 0, _res.v0);
}
lean_dec(v___y_5554_);
lean_dec_ref(v___y_5553_);
lean_dec(v___y_5552_);
lean_dec_ref(v___y_5551_);
lean_dec(v___y_5550_);
lean_dec_ref(v___y_5549_);
lean_dec(v___y_5548_);
lean_dec_ref(v_as_5544_);
return v_res_5559_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__16___boxed(lean_object* v___x_5560_, lean_object* v_as_5561_, lean_object* v_sz_5562_, lean_object* v_i_5563_, lean_object* v_b_5564_, lean_object* v___y_5565_, lean_object* v___y_5566_, lean_object* v___y_5567_, lean_object* v___y_5568_, lean_object* v___y_5569_, lean_object* v___y_5570_, lean_object* v___y_5571_, lean_object* v___y_5572_){
_start:
{
uint8_t v___x_274365__boxed_5573_; size_t v_sz_boxed_5574_; size_t v_i_boxed_5575_; lean_object* v_res_5576_; 
v___x_274365__boxed_5573_ = lean_unbox(v___x_5560_);
v_sz_boxed_5574_ = lean_unbox_usize(v_sz_5562_);
lean_dec(v_sz_5562_);
v_i_boxed_5575_ = lean_unbox_usize(v_i_5563_);
lean_dec(v_i_5563_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__16(v___x_274365__boxed_5573_, v_as_5561_, v_sz_boxed_5574_, v_i_boxed_5575_, v_b_5564_, v___y_5565_, v___y_5566_, v___y_5567_, v___y_5568_, v___y_5569_, v___y_5570_, v___y_5571_);
v_res_5576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5576_, 0, _res.v0);
}
lean_dec(v___y_5571_);
lean_dec_ref(v___y_5570_);
lean_dec(v___y_5569_);
lean_dec_ref(v___y_5568_);
lean_dec(v___y_5567_);
lean_dec_ref(v___y_5566_);
lean_dec(v___y_5565_);
lean_dec_ref(v_as_5561_);
return v_res_5576_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13___boxed(lean_object* v_as_5577_, lean_object* v_sz_5578_, lean_object* v_i_5579_, lean_object* v_b_5580_, lean_object* v___y_5581_, lean_object* v___y_5582_, lean_object* v___y_5583_, lean_object* v___y_5584_, lean_object* v___y_5585_, lean_object* v___y_5586_, lean_object* v___y_5587_, lean_object* v___y_5588_){
_start:
{
size_t v_sz_boxed_5589_; size_t v_i_boxed_5590_; lean_object* v_res_5591_; 
v_sz_boxed_5589_ = lean_unbox_usize(v_sz_5578_);
lean_dec(v_sz_5578_);
v_i_boxed_5590_ = lean_unbox_usize(v_i_5579_);
lean_dec(v_i_5579_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__13(v_as_5577_, v_sz_boxed_5589_, v_i_boxed_5590_, v_b_5580_, v___y_5581_, v___y_5582_, v___y_5583_, v___y_5584_, v___y_5585_, v___y_5586_, v___y_5587_);
v_res_5591_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5591_, 0, _res.v0);
}
lean_dec(v___y_5587_);
lean_dec_ref(v___y_5586_);
lean_dec(v___y_5585_);
lean_dec_ref(v___y_5584_);
lean_dec(v___y_5583_);
lean_dec_ref(v___y_5582_);
lean_dec(v___y_5581_);
lean_dec_ref(v_as_5577_);
return v_res_5591_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow___boxed(lean_object* v_reassignment_5592_, lean_object* v_decl_5593_, lean_object* v_a_5594_, lean_object* v_a_5595_, lean_object* v_a_5596_, lean_object* v_a_5597_, lean_object* v_a_5598_, lean_object* v_a_5599_, lean_object* v_a_5600_, lean_object* v_a_5601_){
_start:
{
uint8_t v_reassignment_boxed_5602_; lean_object* v_res_5603_; 
v_reassignment_boxed_5602_ = lean_unbox(v_reassignment_5592_);
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofLetOrReassignArrow(v_reassignment_boxed_5602_, v_decl_5593_, v_a_5594_, v_a_5595_, v_a_5596_, v_a_5597_, v_a_5598_, v_a_5599_, v_a_5600_);
v_res_5603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5603_, 0, _res.v0);
}
lean_dec(v_a_5600_);
lean_dec_ref(v_a_5599_);
lean_dec(v_a_5598_);
lean_dec_ref(v_a_5597_);
lean_dec(v_a_5596_);
lean_dec_ref(v_a_5595_);
lean_dec(v_a_5594_);
return v_res_5603_;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_InferControlInfo_ofElem___boxed(lean_object* v_stx_5604_, lean_object* v_a_5605_, lean_object* v_a_5606_, lean_object* v_a_5607_, lean_object* v_a_5608_, lean_object* v_a_5609_, lean_object* v_a_5610_, lean_object* v_a_5611_, lean_object* v_a_5612_){
_start:
{
lean_object* v_res_5613_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_InferControlInfo_ofElem(v_stx_5604_, v_a_5605_, v_a_5606_, v_a_5607_, v_a_5608_, v_a_5609_, v_a_5610_, v_a_5611_);
v_res_5613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5613_, 0, _res.v0);
}
lean_dec(v_a_5611_);
lean_dec_ref(v_a_5610_);
lean_dec(v_a_5609_);
lean_dec_ref(v_a_5608_);
lean_dec(v_a_5607_);
lean_dec_ref(v_a_5606_);
lean_dec(v_a_5605_);
return v_res_5613_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10(lean_object* v_00_u03b1_5614_, lean_object* v___y_5615_, lean_object* v___y_5616_, lean_object* v___y_5617_, lean_object* v___y_5618_, lean_object* v___y_5619_, lean_object* v___y_5620_, lean_object* v___y_5621_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10___boxed(lean_object* v_00_u03b1_5625_, lean_object* v___y_5626_, lean_object* v___y_5627_, lean_object* v___y_5628_, lean_object* v___y_5629_, lean_object* v___y_5630_, lean_object* v___y_5631_, lean_object* v___y_5632_, lean_object* v___y_5633_){
_start:
{
lean_object* v_res_5634_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__10(v_00_u03b1_5625_, v___y_5626_, v___y_5627_, v___y_5628_, v___y_5629_, v___y_5630_, v___y_5631_, v___y_5632_);
v_res_5634_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5634_, 0, _res.v0);
}
lean_dec(v___y_5632_);
lean_dec_ref(v___y_5631_);
lean_dec(v___y_5630_);
lean_dec_ref(v___y_5629_);
lean_dec(v___y_5628_);
lean_dec_ref(v___y_5627_);
lean_dec(v___y_5626_);
return v_res_5634_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6(lean_object* v_00_u03b1_5635_, lean_object* v_ref_5636_, lean_object* v___y_5637_, lean_object* v___y_5638_, lean_object* v___y_5639_, lean_object* v___y_5640_, lean_object* v___y_5641_, lean_object* v___y_5642_, lean_object* v___y_5643_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___redArg(v_ref_5636_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6___boxed(lean_object* v_00_u03b1_5647_, lean_object* v_ref_5648_, lean_object* v___y_5649_, lean_object* v___y_5650_, lean_object* v___y_5651_, lean_object* v___y_5652_, lean_object* v___y_5653_, lean_object* v___y_5654_, lean_object* v___y_5655_, lean_object* v___y_5656_){
_start:
{
lean_object* v_res_5657_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__6(v_00_u03b1_5647_, v_ref_5648_, v___y_5649_, v___y_5650_, v___y_5651_, v___y_5652_, v___y_5653_, v___y_5654_, v___y_5655_);
v_res_5657_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5657_, 0, _res.v0);
}
lean_dec(v___y_5655_);
lean_dec_ref(v___y_5654_);
lean_dec(v___y_5653_);
lean_dec_ref(v___y_5652_);
lean_dec(v___y_5651_);
lean_dec_ref(v___y_5650_);
lean_dec(v___y_5649_);
return v_res_5657_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0(lean_object* v_00_u03b1_5658_, lean_object* v_x_5659_, lean_object* v___y_5660_, lean_object* v___y_5661_, lean_object* v___y_5662_, lean_object* v___y_5663_, lean_object* v___y_5664_, lean_object* v___y_5665_, lean_object* v___y_5666_){
_start:
{
return l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___redArg(v_x_5659_, v___y_5660_, v___y_5661_, v___y_5662_, v___y_5663_, v___y_5664_, v___y_5665_, v___y_5666_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0___boxed(lean_object* v_00_u03b1_5670_, lean_object* v_x_5671_, lean_object* v___y_5672_, lean_object* v___y_5673_, lean_object* v___y_5674_, lean_object* v___y_5675_, lean_object* v___y_5676_, lean_object* v___y_5677_, lean_object* v___y_5678_, lean_object* v___y_5679_){
_start:
{
lean_object* v_res_5680_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0(v_00_u03b1_5670_, v_x_5671_, v___y_5672_, v___y_5673_, v___y_5674_, v___y_5675_, v___y_5676_, v___y_5677_, v___y_5678_);
v_res_5680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5680_, 0, _res.v0);
}
lean_dec(v___y_5678_);
lean_dec_ref(v___y_5677_);
lean_dec(v___y_5676_);
lean_dec_ref(v___y_5675_);
lean_dec(v___y_5674_);
lean_dec_ref(v___y_5673_);
lean_dec(v___y_5672_);
return v_res_5680_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14(lean_object* v_00_u03b1_5681_, lean_object* v_ref_5682_, lean_object* v___y_5683_, lean_object* v___y_5684_, lean_object* v___y_5685_, lean_object* v___y_5686_, lean_object* v___y_5687_, lean_object* v___y_5688_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14___redArg(v_ref_5682_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14___boxed(lean_object* v_00_u03b1_5692_, lean_object* v_ref_5693_, lean_object* v___y_5694_, lean_object* v___y_5695_, lean_object* v___y_5696_, lean_object* v___y_5697_, lean_object* v___y_5698_, lean_object* v___y_5699_, lean_object* v___y_5700_){
_start:
{
lean_object* v_res_5701_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__14(v_00_u03b1_5692_, v_ref_5693_, v___y_5694_, v___y_5695_, v___y_5696_, v___y_5697_, v___y_5698_, v___y_5699_);
v_res_5701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5701_, 0, _res.v0);
}
lean_dec(v___y_5699_);
lean_dec_ref(v___y_5698_);
lean_dec(v___y_5697_);
lean_dec_ref(v___y_5696_);
lean_dec(v___y_5695_);
lean_dec_ref(v___y_5694_);
return v_res_5701_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15(lean_object* v_00_u03b1_5702_, lean_object* v___y_5703_, lean_object* v___y_5704_, lean_object* v___y_5705_, lean_object* v___y_5706_, lean_object* v___y_5707_, lean_object* v___y_5708_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15___boxed(lean_object* v_00_u03b1_5712_, lean_object* v___y_5713_, lean_object* v___y_5714_, lean_object* v___y_5715_, lean_object* v___y_5716_, lean_object* v___y_5717_, lean_object* v___y_5718_, lean_object* v___y_5719_){
_start:
{
lean_object* v_res_5720_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__15(v_00_u03b1_5712_, v___y_5713_, v___y_5714_, v___y_5715_, v___y_5716_, v___y_5717_, v___y_5718_);
v_res_5720_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5720_, 0, _res.v0);
}
lean_dec(v___y_5718_);
lean_dec_ref(v___y_5717_);
lean_dec(v___y_5716_);
lean_dec_ref(v___y_5715_);
lean_dec(v___y_5714_);
lean_dec_ref(v___y_5713_);
return v_res_5720_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2(lean_object* v_00_u03b1_5721_, lean_object* v_x_5722_, lean_object* v___y_5723_, lean_object* v___y_5724_, lean_object* v___y_5725_, lean_object* v___y_5726_, lean_object* v___y_5727_, lean_object* v___y_5728_){
_start:
{
return l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2___redArg(v_x_5722_, v___y_5723_, v___y_5724_, v___y_5725_, v___y_5726_, v___y_5727_, v___y_5728_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2___boxed(lean_object* v_00_u03b1_5732_, lean_object* v_x_5733_, lean_object* v___y_5734_, lean_object* v___y_5735_, lean_object* v___y_5736_, lean_object* v___y_5737_, lean_object* v___y_5738_, lean_object* v___y_5739_, lean_object* v___y_5740_){
_start:
{
lean_object* v_res_5741_; 
{
struct lean_results_1 _res = l_Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2(v_00_u03b1_5732_, v_x_5733_, v___y_5734_, v___y_5735_, v___y_5736_, v___y_5737_, v___y_5738_, v___y_5739_);
v_res_5741_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5741_, 0, _res.v0);
}
lean_dec(v___y_5739_);
lean_dec_ref(v___y_5738_);
lean_dec(v___y_5737_);
lean_dec_ref(v___y_5736_);
lean_dec(v___y_5735_);
lean_dec_ref(v___y_5734_);
return v_res_5741_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4(lean_object* v_stx_5742_, lean_object* v_as_5743_, lean_object* v_as_x27_5744_, lean_object* v_b_5745_, lean_object* v_a_5746_, lean_object* v___y_5747_, lean_object* v___y_5748_, lean_object* v___y_5749_, lean_object* v___y_5750_, lean_object* v___y_5751_, lean_object* v___y_5752_, lean_object* v___y_5753_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___redArg(v_stx_5742_, v_as_x27_5744_, v_b_5745_, v___y_5747_, v___y_5748_, v___y_5749_, v___y_5750_, v___y_5751_, v___y_5752_, v___y_5753_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4___boxed(lean_object* v_stx_5757_, lean_object* v_as_5758_, lean_object* v_as_x27_5759_, lean_object* v_b_5760_, lean_object* v_a_5761_, lean_object* v___y_5762_, lean_object* v___y_5763_, lean_object* v___y_5764_, lean_object* v___y_5765_, lean_object* v___y_5766_, lean_object* v___y_5767_, lean_object* v___y_5768_, lean_object* v___y_5769_){
_start:
{
lean_object* v_res_5770_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__4(v_stx_5757_, v_as_5758_, v_as_x27_5759_, v_b_5760_, v_a_5761_, v___y_5762_, v___y_5763_, v___y_5764_, v___y_5765_, v___y_5766_, v___y_5767_, v___y_5768_);
v_res_5770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5770_, 0, _res.v0);
}
lean_dec(v___y_5768_);
lean_dec_ref(v___y_5767_);
lean_dec(v___y_5766_);
lean_dec_ref(v___y_5765_);
lean_dec(v___y_5764_);
lean_dec_ref(v___y_5763_);
lean_dec(v___y_5762_);
lean_dec(v_as_x27_5759_);
lean_dec(v_as_5758_);
return v_res_5770_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5(lean_object* v_00_u03b1_5771_, lean_object* v_msg_5772_, lean_object* v___y_5773_, lean_object* v___y_5774_, lean_object* v___y_5775_, lean_object* v___y_5776_, lean_object* v___y_5777_, lean_object* v___y_5778_, lean_object* v___y_5779_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___redArg(v_msg_5772_, v___y_5776_, v___y_5777_, v___y_5778_, v___y_5779_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5___boxed(lean_object* v_00_u03b1_5783_, lean_object* v_msg_5784_, lean_object* v___y_5785_, lean_object* v___y_5786_, lean_object* v___y_5787_, lean_object* v___y_5788_, lean_object* v___y_5789_, lean_object* v___y_5790_, lean_object* v___y_5791_, lean_object* v___y_5792_){
_start:
{
lean_object* v_res_5793_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__5(v_00_u03b1_5783_, v_msg_5784_, v___y_5785_, v___y_5786_, v___y_5787_, v___y_5788_, v___y_5789_, v___y_5790_, v___y_5791_);
v_res_5793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5793_, 0, _res.v0);
}
lean_dec(v___y_5791_);
lean_dec_ref(v___y_5790_);
lean_dec(v___y_5789_);
lean_dec_ref(v___y_5788_);
lean_dec(v___y_5787_);
lean_dec_ref(v___y_5786_);
lean_dec(v___y_5785_);
return v_res_5793_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1(lean_object* v_cls_5794_, lean_object* v_msg_5795_, lean_object* v___y_5796_, lean_object* v___y_5797_, lean_object* v___y_5798_, lean_object* v___y_5799_, lean_object* v___y_5800_, lean_object* v___y_5801_, lean_object* v___y_5802_){
_start:
{
return l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___redArg(v_cls_5794_, v_msg_5795_, v___y_5799_, v___y_5800_, v___y_5801_, v___y_5802_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1___boxed(lean_object* v_cls_5806_, lean_object* v_msg_5807_, lean_object* v___y_5808_, lean_object* v___y_5809_, lean_object* v___y_5810_, lean_object* v___y_5811_, lean_object* v___y_5812_, lean_object* v___y_5813_, lean_object* v___y_5814_, lean_object* v___y_5815_){
_start:
{
lean_object* v_res_5816_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__1(v_cls_5806_, v_msg_5807_, v___y_5808_, v___y_5809_, v___y_5810_, v___y_5811_, v___y_5812_, v___y_5813_, v___y_5814_);
v_res_5816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5816_, 0, _res.v0);
}
lean_dec(v___y_5814_);
lean_dec_ref(v___y_5813_);
lean_dec(v___y_5812_);
lean_dec_ref(v___y_5811_);
lean_dec(v___y_5810_);
lean_dec_ref(v___y_5809_);
lean_dec(v___y_5808_);
return v_res_5816_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3(lean_object* v_as_5817_, lean_object* v_as_x27_5818_, lean_object* v_b_5819_, lean_object* v_a_5820_, lean_object* v___y_5821_, lean_object* v___y_5822_, lean_object* v___y_5823_, lean_object* v___y_5824_, lean_object* v___y_5825_, lean_object* v___y_5826_, lean_object* v___y_5827_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3___redArg(v_as_x27_5818_, v_b_5819_, v___y_5821_, v___y_5822_, v___y_5823_, v___y_5824_, v___y_5825_, v___y_5826_, v___y_5827_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3___boxed(lean_object* v_as_5831_, lean_object* v_as_x27_5832_, lean_object* v_b_5833_, lean_object* v_a_5834_, lean_object* v___y_5835_, lean_object* v___y_5836_, lean_object* v___y_5837_, lean_object* v___y_5838_, lean_object* v___y_5839_, lean_object* v___y_5840_, lean_object* v___y_5841_, lean_object* v___y_5842_){
_start:
{
lean_object* v_res_5843_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__3(v_as_5831_, v_as_x27_5832_, v_b_5833_, v_a_5834_, v___y_5835_, v___y_5836_, v___y_5837_, v___y_5838_, v___y_5839_, v___y_5840_, v___y_5841_);
v_res_5843_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5843_, 0, _res.v0);
}
lean_dec(v___y_5841_);
lean_dec_ref(v___y_5840_);
lean_dec(v___y_5839_);
lean_dec_ref(v___y_5838_);
lean_dec(v___y_5837_);
lean_dec_ref(v___y_5836_);
lean_dec(v___y_5835_);
lean_dec(v_as_x27_5832_);
lean_dec(v_as_5831_);
return v_res_5843_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5(lean_object* v_00_u03b1_5844_, lean_object* v_ref_5845_, lean_object* v_msg_5846_, lean_object* v___y_5847_, lean_object* v___y_5848_, lean_object* v___y_5849_, lean_object* v___y_5850_, lean_object* v___y_5851_, lean_object* v___y_5852_, lean_object* v___y_5853_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5___redArg(v_ref_5845_, v_msg_5846_, v___y_5847_, v___y_5848_, v___y_5849_, v___y_5850_, v___y_5851_, v___y_5852_, v___y_5853_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5___boxed(lean_object* v_00_u03b1_5857_, lean_object* v_ref_5858_, lean_object* v_msg_5859_, lean_object* v___y_5860_, lean_object* v___y_5861_, lean_object* v___y_5862_, lean_object* v___y_5863_, lean_object* v___y_5864_, lean_object* v___y_5865_, lean_object* v___y_5866_, lean_object* v___y_5867_){
_start:
{
lean_object* v_res_5868_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__5(v_00_u03b1_5857_, v_ref_5858_, v_msg_5859_, v___y_5860_, v___y_5861_, v___y_5862_, v___y_5863_, v___y_5864_, v___y_5865_, v___y_5866_);
v_res_5868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5868_, 0, _res.v0);
}
lean_dec(v___y_5866_);
lean_dec_ref(v___y_5865_);
lean_dec(v___y_5864_);
lean_dec_ref(v___y_5863_);
lean_dec(v___y_5862_);
lean_dec_ref(v___y_5861_);
lean_dec(v___y_5860_);
lean_dec(v_ref_5858_);
return v_res_5868_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9(lean_object* v_cls_5869_, lean_object* v_msg_5870_, lean_object* v___y_5871_, lean_object* v___y_5872_, lean_object* v___y_5873_, lean_object* v___y_5874_, lean_object* v___y_5875_, lean_object* v___y_5876_){
_start:
{
return l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9___redArg(v_cls_5869_, v_msg_5870_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9___boxed(lean_object* v_cls_5880_, lean_object* v_msg_5881_, lean_object* v___y_5882_, lean_object* v___y_5883_, lean_object* v___y_5884_, lean_object* v___y_5885_, lean_object* v___y_5886_, lean_object* v___y_5887_, lean_object* v___y_5888_){
_start:
{
lean_object* v_res_5889_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__9(v_cls_5880_, v_msg_5881_, v___y_5882_, v___y_5883_, v___y_5884_, v___y_5885_, v___y_5886_, v___y_5887_);
v_res_5889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5889_, 0, _res.v0);
}
lean_dec(v___y_5887_);
lean_dec_ref(v___y_5886_);
lean_dec(v___y_5885_);
lean_dec_ref(v___y_5884_);
lean_dec(v___y_5883_);
lean_dec_ref(v___y_5882_);
return v_res_5889_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11(lean_object* v_as_5890_, lean_object* v_as_x27_5891_, lean_object* v_b_5892_, lean_object* v_a_5893_, lean_object* v___y_5894_, lean_object* v___y_5895_, lean_object* v___y_5896_, lean_object* v___y_5897_, lean_object* v___y_5898_, lean_object* v___y_5899_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11___redArg(v_as_x27_5891_, v_b_5892_, v___y_5894_, v___y_5895_, v___y_5896_, v___y_5897_, v___y_5898_, v___y_5899_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11___boxed(lean_object* v_as_5903_, lean_object* v_as_x27_5904_, lean_object* v_b_5905_, lean_object* v_a_5906_, lean_object* v___y_5907_, lean_object* v___y_5908_, lean_object* v___y_5909_, lean_object* v___y_5910_, lean_object* v___y_5911_, lean_object* v___y_5912_, lean_object* v___y_5913_){
_start:
{
lean_object* v_res_5914_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__11(v_as_5903_, v_as_x27_5904_, v_b_5905_, v_a_5906_, v___y_5907_, v___y_5908_, v___y_5909_, v___y_5910_, v___y_5911_, v___y_5912_);
v_res_5914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5914_, 0, _res.v0);
}
lean_dec(v___y_5912_);
lean_dec_ref(v___y_5911_);
lean_dec(v___y_5910_);
lean_dec_ref(v___y_5909_);
lean_dec(v___y_5908_);
lean_dec_ref(v___y_5907_);
lean_dec(v_as_x27_5904_);
lean_dec(v_as_5903_);
return v_res_5914_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13(lean_object* v_00_u03b1_5915_, lean_object* v_ref_5916_, lean_object* v_msg_5917_, lean_object* v___y_5918_, lean_object* v___y_5919_, lean_object* v___y_5920_, lean_object* v___y_5921_, lean_object* v___y_5922_, lean_object* v___y_5923_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13___redArg(v_ref_5916_, v_msg_5917_, v___y_5918_, v___y_5919_, v___y_5920_, v___y_5921_, v___y_5922_, v___y_5923_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13___boxed(lean_object* v_00_u03b1_5927_, lean_object* v_ref_5928_, lean_object* v_msg_5929_, lean_object* v___y_5930_, lean_object* v___y_5931_, lean_object* v___y_5932_, lean_object* v___y_5933_, lean_object* v___y_5934_, lean_object* v___y_5935_, lean_object* v___y_5936_){
_start:
{
lean_object* v_res_5937_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13(v_00_u03b1_5927_, v_ref_5928_, v_msg_5929_, v___y_5930_, v___y_5931_, v___y_5932_, v___y_5933_, v___y_5934_, v___y_5935_);
v_res_5937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5937_, 0, _res.v0);
}
lean_dec(v___y_5935_);
lean_dec_ref(v___y_5934_);
lean_dec(v___y_5933_);
lean_dec_ref(v___y_5932_);
lean_dec(v___y_5931_);
lean_dec_ref(v___y_5930_);
lean_dec(v_ref_5928_);
return v_res_5937_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__32(lean_object* v_00_u03b2_5938_){
_start:
{
lean_object* v___x_5939_; 
v___x_5939_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__5);
return v___x_5939_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10(lean_object* v_00_u03b2_5940_, lean_object* v_m_5941_, lean_object* v_a_5942_){
_start:
{
lean_object* v___x_5943_; 
v___x_5943_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10___redArg(v_m_5941_, v_a_5942_);
return v___x_5943_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10___boxed(lean_object* v_00_u03b2_5944_, lean_object* v_m_5945_, lean_object* v_a_5946_){
_start:
{
lean_object* v_res_5947_; 
v_res_5947_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10(v_00_u03b2_5944_, v_m_5945_, v_a_5946_);
lean_dec(v_a_5946_);
lean_dec_ref(v_m_5945_);
return v_res_5947_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23(lean_object* v_00_u03b1_5948_, lean_object* v_msg_5949_, lean_object* v___y_5950_, lean_object* v___y_5951_, lean_object* v___y_5952_, lean_object* v___y_5953_, lean_object* v___y_5954_, lean_object* v___y_5955_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23___redArg(v_msg_5949_, v___y_5950_, v___y_5951_, v___y_5952_, v___y_5953_, v___y_5954_, v___y_5955_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23___boxed(lean_object* v_00_u03b1_5959_, lean_object* v_msg_5960_, lean_object* v___y_5961_, lean_object* v___y_5962_, lean_object* v___y_5963_, lean_object* v___y_5964_, lean_object* v___y_5965_, lean_object* v___y_5966_, lean_object* v___y_5967_){
_start:
{
lean_object* v_res_5968_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23(v_00_u03b1_5959_, v_msg_5960_, v___y_5961_, v___y_5962_, v___y_5963_, v___y_5964_, v___y_5965_, v___y_5966_);
v_res_5968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5968_, 0, _res.v0);
}
lean_dec(v___y_5966_);
lean_dec_ref(v___y_5965_);
lean_dec(v___y_5964_);
lean_dec_ref(v___y_5963_);
lean_dec(v___y_5962_);
lean_dec_ref(v___y_5961_);
return v_res_5968_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30(lean_object* v_00_u03b2_5969_, lean_object* v_x_5970_, lean_object* v_x_5971_){
_start:
{
uint8_t v___x_5972_; 
v___x_5972_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30___redArg(v_x_5970_, v_x_5971_);
return v___x_5972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30___boxed(lean_object* v_00_u03b2_5973_, lean_object* v_x_5974_, lean_object* v_x_5975_){
_start:
{
uint8_t v_res_5976_; lean_object* v_r_5977_; 
v_res_5976_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30(v_00_u03b2_5973_, v_x_5974_, v_x_5975_);
lean_dec_ref(v_x_5975_);
lean_dec_ref(v_x_5974_);
v_r_5977_ = lean_box(v_res_5976_);
return v_r_5977_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31_spec__41(lean_object* v_00_u03b2_5978_){
_start:
{
lean_object* v___x_5979_; 
v___x_5979_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2);
return v___x_5979_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31___redArg(){
_start:
{
lean_object* v___x_5981_; 
v___x_5981_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2);
return v___x_5981_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31___redArg___boxed(lean_object* v___dummy_5982_){
_start:
{
lean_object* v_res_5983_; 
v_res_5983_ = l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31___redArg();
return v_res_5983_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__31(lean_object* v_00_u03b2_5984_){
_start:
{
lean_object* v___x_5985_; 
v___x_5985_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8___closed__2);
return v___x_5985_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35(lean_object* v_00_u03b2_5986_, lean_object* v_a_5987_, lean_object* v_x_5988_){
_start:
{
lean_object* v___x_5989_; 
v___x_5989_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35___redArg(v_a_5987_, v_x_5988_);
return v___x_5989_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35___boxed(lean_object* v_00_u03b2_5990_, lean_object* v_a_5991_, lean_object* v_x_5992_){
_start:
{
lean_object* v_res_5993_; 
v_res_5993_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__10_spec__35(v_00_u03b2_5990_, v_a_5991_, v_x_5992_);
lean_dec(v_x_5992_);
lean_dec(v_a_5991_);
return v_res_5993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47(lean_object* v_msgData_5994_, lean_object* v_macroStack_5995_, lean_object* v___y_5996_, lean_object* v___y_5997_, lean_object* v___y_5998_, lean_object* v___y_5999_, lean_object* v___y_6000_, lean_object* v___y_6001_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___redArg(v_msgData_5994_, v_macroStack_5995_, v___y_6000_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47___boxed(lean_object* v_msgData_6005_, lean_object* v_macroStack_6006_, lean_object* v___y_6007_, lean_object* v___y_6008_, lean_object* v___y_6009_, lean_object* v___y_6010_, lean_object* v___y_6011_, lean_object* v___y_6012_, lean_object* v___y_6013_){
_start:
{
lean_object* v_res_6014_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__2_spec__13_spec__23_spec__47(v_msgData_6005_, v_macroStack_6006_, v___y_6007_, v___y_6008_, v___y_6009_, v___y_6010_, v___y_6011_, v___y_6012_);
v_res_6014_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6014_, 0, _res.v0);
}
lean_dec(v___y_6012_);
lean_dec_ref(v___y_6011_);
lean_dec(v___y_6010_);
lean_dec_ref(v___y_6009_);
lean_dec(v___y_6008_);
lean_dec_ref(v___y_6007_);
return v_res_6014_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39(lean_object* v_00_u03b2_6015_, lean_object* v_x_6016_, size_t v_x_6017_, lean_object* v_x_6018_){
_start:
{
uint8_t v___x_6019_; 
v___x_6019_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39___redArg(v_x_6016_, v_x_6017_, v_x_6018_);
return v___x_6019_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39___boxed(lean_object* v_00_u03b2_6020_, lean_object* v_x_6021_, lean_object* v_x_6022_, lean_object* v_x_6023_){
_start:
{
size_t v_x_280467__boxed_6024_; uint8_t v_res_6025_; lean_object* v_r_6026_; 
v_x_280467__boxed_6024_ = lean_unbox_usize(v_x_6022_);
lean_dec(v_x_6022_);
v_res_6025_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39(v_00_u03b2_6020_, v_x_6021_, v_x_280467__boxed_6024_, v_x_6023_);
lean_dec_ref(v_x_6023_);
lean_dec_ref(v_x_6021_);
v_r_6026_ = lean_box(v_res_6025_);
return v_r_6026_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46(lean_object* v_00_u03b2_6027_, lean_object* v_keys_6028_, lean_object* v_vals_6029_, lean_object* v_heq_6030_, lean_object* v_k_6031_, uint8_t v_miss_6032_, size_t v_i_6033_){
_start:
{
uint8_t v___x_6034_; 
v___x_6034_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46___redArg(v_keys_6028_, v_k_6031_, v_miss_6032_, v_i_6033_);
return v___x_6034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46___boxed(lean_object* v_00_u03b2_6035_, lean_object* v_keys_6036_, lean_object* v_vals_6037_, lean_object* v_heq_6038_, lean_object* v_k_6039_, lean_object* v_miss_6040_, lean_object* v_i_6041_){
_start:
{
uint8_t v_miss_boxed_6042_; size_t v_i_boxed_6043_; uint8_t v_res_6044_; lean_object* v_r_6045_; 
v_miss_boxed_6042_ = lean_unbox(v_miss_6040_);
v_i_boxed_6043_ = lean_unbox_usize(v_i_6041_);
lean_dec(v_i_6041_);
v_res_6044_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Elab_liftMacroM___at___00Lean_Elab_Do_InferControlInfo_ofElem_spec__0_spec__2_spec__8_spec__30_spec__39_spec__46(v_00_u03b2_6035_, v_keys_6036_, v_vals_6037_, v_heq_6038_, v_k_6039_, v_miss_boxed_6042_, v_i_boxed_6043_);
lean_dec_ref(v_k_6039_);
lean_dec_ref(v_vals_6037_);
lean_dec_ref(v_keys_6036_);
v_r_6045_ = lean_box(v_res_6044_);
return v_r_6045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_inferControlInfoSeq(lean_object* v_doSeq_6046_, lean_object* v_a_6047_, lean_object* v_a_6048_, lean_object* v_a_6049_, lean_object* v_a_6050_, lean_object* v_a_6051_, lean_object* v_a_6052_, lean_object* v_a_6053_){
_start:
{
return l_Lean_Elab_Do_InferControlInfo_ofSeq(v_doSeq_6046_, v_a_6047_, v_a_6048_, v_a_6049_, v_a_6050_, v_a_6051_, v_a_6052_, v_a_6053_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_inferControlInfoSeq___boxed(lean_object* v_doSeq_6057_, lean_object* v_a_6058_, lean_object* v_a_6059_, lean_object* v_a_6060_, lean_object* v_a_6061_, lean_object* v_a_6062_, lean_object* v_a_6063_, lean_object* v_a_6064_, lean_object* v_a_6065_){
_start:
{
lean_object* v_res_6066_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_inferControlInfoSeq(v_doSeq_6057_, v_a_6058_, v_a_6059_, v_a_6060_, v_a_6061_, v_a_6062_, v_a_6063_, v_a_6064_);
v_res_6066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6066_, 0, _res.v0);
}
lean_dec(v_a_6064_);
lean_dec_ref(v_a_6063_);
lean_dec(v_a_6062_);
lean_dec_ref(v_a_6061_);
lean_dec(v_a_6060_);
lean_dec_ref(v_a_6059_);
lean_dec(v_a_6058_);
return v_res_6066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Do_inferControlInfoElem(lean_object* v_doElem_6067_, lean_object* v_a_6068_, lean_object* v_a_6069_, lean_object* v_a_6070_, lean_object* v_a_6071_, lean_object* v_a_6072_, lean_object* v_a_6073_, lean_object* v_a_6074_){
_start:
{
return l_Lean_Elab_Do_InferControlInfo_ofElem(v_doElem_6067_, v_a_6068_, v_a_6069_, v_a_6070_, v_a_6071_, v_a_6072_, v_a_6073_, v_a_6074_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Do_inferControlInfoElem___boxed(lean_object* v_doElem_6078_, lean_object* v_a_6079_, lean_object* v_a_6080_, lean_object* v_a_6081_, lean_object* v_a_6082_, lean_object* v_a_6083_, lean_object* v_a_6084_, lean_object* v_a_6085_, lean_object* v_a_6086_){
_start:
{
lean_object* v_res_6087_; 
{
struct lean_results_1 _res = l_Lean_Elab_Do_inferControlInfoElem(v_doElem_6078_, v_a_6079_, v_a_6080_, v_a_6081_, v_a_6082_, v_a_6083_, v_a_6084_, v_a_6085_);
v_res_6087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6087_, 0, _res.v0);
}
lean_dec(v_a_6085_);
lean_dec_ref(v_a_6084_);
lean_dec(v_a_6083_);
lean_dec_ref(v_a_6082_);
lean_dec(v_a_6081_);
lean_dec_ref(v_a_6080_);
lean_dec(v_a_6079_);
return v_res_6087_;
}
}
lean_object* runtime_initialize_Lean_Elab_Term(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Do_ForwardSyntax(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_PtrSet(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Do_PatternVar(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Do_NestedActions(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Do_InferControlInfo(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Do_ForwardSyntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_PtrSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Do_PatternVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Do_NestedActions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Elab_Do_instInhabitedControlInfo_default = _init_l_Lean_Elab_Do_instInhabitedControlInfo_default();
lean_mark_persistent(l_Lean_Elab_Do_instInhabitedControlInfo_default);
l_Lean_Elab_Do_instInhabitedControlInfo = _init_l_Lean_Elab_Do_instInhabitedControlInfo();
lean_mark_persistent(l_Lean_Elab_Do_instInhabitedControlInfo);
l_Lean_Elab_Do_ControlInfo_pure = _init_l_Lean_Elab_Do_ControlInfo_pure();
lean_mark_persistent(l_Lean_Elab_Do_ControlInfo_pure);
l_Lean_Elab_Do_ControlInfo_empty = _init_l_Lean_Elab_Do_ControlInfo_empty();
lean_mark_persistent(l_Lean_Elab_Do_ControlInfo_empty);
l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMapPointed = _init_l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMapPointed();
l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1 = _init_l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1();
lean_mark_persistent(l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_ControlInfoMap_empty_unsafe__1);
l_Lean_Elab_Do_ControlInfoMap_empty = _init_l_Lean_Elab_Do_ControlInfoMap_empty();
lean_mark_persistent(l_Lean_Elab_Do_ControlInfoMap_empty);
res = l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_initFn_00___x40_Lean_Elab_Do_InferControlInfo_3103300835____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Elab_Do_controlInfoElemAttribute = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Elab_Do_controlInfoElemAttribute);
lean_dec_ref(res);
res = l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_docString__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Do_InferControlInfo_0__Lean_Elab_Do_controlInfoElemAttribute___regBuiltin_Lean_Elab_Do_controlInfoElemAttribute_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Do(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Do_InferControlInfo(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Term(uint8_t builtin);
lean_object* initialize_Lean_Elab_Do_ForwardSyntax(uint8_t builtin);
lean_object* initialize_Lean_Util_PtrSet(uint8_t builtin);
lean_object* initialize_Lean_Parser_Do(uint8_t builtin);
lean_object* initialize_Lean_Elab_Do_PatternVar(uint8_t builtin);
lean_object* initialize_Lean_Elab_Do_NestedActions(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Do_InferControlInfo(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Do_ForwardSyntax(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_PtrSet(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Do_PatternVar(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Do_NestedActions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Do_InferControlInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Do_InferControlInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Do_InferControlInfo(builtin);
}
#ifdef __cplusplus
}
#endif
