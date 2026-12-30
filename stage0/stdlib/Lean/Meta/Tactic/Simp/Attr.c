// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.Attr
// Imports: public import Lean.Meta.Tactic.Simp.Simproc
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
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_ScopedEnvExtension_addCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_Lean_instBEqConstantKind_beq(uint8_t, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkSimpExt(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_isSimproc___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_isBuiltinSimproc___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
struct lean_results_1 l_Lean_Meta_isSimpTheoremFromConstGuardedBy(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_simpAttrNameToSimprocAttrName(lean_object*);
struct lean_results_1 l_Lean_Attribute_add(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Environment_findAsync_x3f(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_getAttrParamOptPrio(lean_object*, lean_object*, lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* l_Lean_getOriginalConstKind_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_ignoreEquations(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getEqnsFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_addSimpTheorem(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_unfoldEvenWithEqns___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instInhabitedSimpTheorems_default;
struct lean_results_1 l_Lean_Attribute_erase(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Meta_SimpTheorems_eraseCore(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Origin_key(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_Meta_Origin_converse(lean_object*);
uint8_t l_Lean_Meta_SimpTheorems_isLemma(lean_object*, lean_object*);
uint8_t l_Lean_Meta_SimpTheorems_isDeclToUnfold(lean_object*, lean_object*);
lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerAutomationAttr(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerBuiltinAttribute(lean_object*);
extern lean_object* l_Lean_Meta_simpExtensionMapRef;
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SimpExtension_getTheorems___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getSimpCongrTheorems___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_mkContext___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_addDeclToUnfold_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_addDeclToUnfold_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0;
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__1;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__3;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__4;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__6;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_addDeclToUnfold_spec__1(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_addDeclToUnfold_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_addDeclToUnfold___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_addDeclToUnfold___closed__0 = (const lean_object*)&l_Lean_Meta_addDeclToUnfold___closed__0_value;
static const lean_string_object l_Lean_Meta_addDeclToUnfold___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 23, .m_data = "Invalid `←` modifier: `"};
static const lean_object* l_Lean_Meta_addDeclToUnfold___closed__1 = (const lean_object*)&l_Lean_Meta_addDeclToUnfold___closed__1_value;
static lean_once_cell_t l_Lean_Meta_addDeclToUnfold___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_addDeclToUnfold___closed__2;
static const lean_string_object l_Lean_Meta_addDeclToUnfold___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "` is a declaration name to be unfolded"};
static const lean_object* l_Lean_Meta_addDeclToUnfold___closed__3 = (const lean_object*)&l_Lean_Meta_addDeclToUnfold___closed__3_value;
static lean_once_cell_t l_Lean_Meta_addDeclToUnfold___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_addDeclToUnfold___closed__4;
static const lean_string_object l_Lean_Meta_addDeclToUnfold___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 119, .m_capacity = 119, .m_length = 118, .m_data = "The simplifier will automatically unfold definitions marked with the `[simp]` attribute, but it will not \"refold\" them"};
static const lean_object* l_Lean_Meta_addDeclToUnfold___closed__5 = (const lean_object*)&l_Lean_Meta_addDeclToUnfold___closed__5_value;
static lean_once_cell_t l_Lean_Meta_addDeclToUnfold___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_addDeclToUnfold___closed__6;
static lean_once_cell_t l_Lean_Meta_addDeclToUnfold___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_addDeclToUnfold___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_addDeclToUnfold(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_addDeclToUnfold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2(lean_object*);
static const lean_string_object l_Lean_Meta_mkSimpAttr___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__0 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__0_value;
static const lean_string_object l_Lean_Meta_mkSimpAttr___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__1 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__1_value;
static const lean_string_object l_Lean_Meta_mkSimpAttr___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__2 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__2_value;
static const lean_string_object l_Lean_Meta_mkSimpAttr___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__3 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__4 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__4_value;
static const lean_array_object l_Lean_Meta_mkSimpAttr___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__5 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__5_value;
static const lean_string_object l_Lean_Meta_mkSimpAttr___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__6 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__6_value;
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__7_value_aux_2),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__6_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__7 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__7_value;
static const lean_string_object l_Lean_Meta_mkSimpAttr___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__8 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__8_value;
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__8_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__9 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__9_value;
static const lean_string_object l_Lean_Meta_mkSimpAttr___auto__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__10 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__10_value;
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__11_value_aux_1),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__11_value_aux_2),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__10_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__11 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__11_value;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__12;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__13;
static const lean_string_object l_Lean_Meta_mkSimpAttr___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__14 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__14_value;
static const lean_string_object l_Lean_Meta_mkSimpAttr___auto__1___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "declName"};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__15 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__15_value;
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__16_value_aux_0),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__16_value_aux_1),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___auto__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__16_value_aux_2),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__15_value),LEAN_SCALAR_PTR_LITERAL(113, 211, 58, 33, 138, 196, 138, 106)}};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__16 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__16_value;
static const lean_string_object l_Lean_Meta_mkSimpAttr___auto__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "decl_name%"};
static const lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__17 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__17_value;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__18;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__19;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__20;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__21;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__22;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__23;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__24;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__25;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__26;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__27;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___auto__1___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___auto__1___closed__28;
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___auto__1;
static const lean_array_object l_Lean_Meta_mkSimpAttr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkSimpAttr___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__4;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__5 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__5_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__6;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__7 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__7_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__8;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__9 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__9_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__10;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__11 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__11_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__12;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__13 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__13_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__14;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__15 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__15_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__16;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__17 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__17_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__18;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__19 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__19_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__20;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__21 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__21_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__22;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__23 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__23_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__24;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__25 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__25_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__26;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_mkSimpAttr___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l_Lean_Meta_mkSimpAttr___lam__1___closed__1;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__1___closed__2;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__1___closed__3;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__1___closed__4;
static const lean_array_object l_Lean_Meta_mkSimpAttr___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkSimpAttr___lam__1___closed__5 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___lam__1___closed__5_value;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__1___closed__6;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__1___closed__7;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__1___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__1___closed__8;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__1___closed__9;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__1___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSimpAttr___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getAsyncConstInfo___at___00Lean_Meta_mkSimpAttr_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___at___00Lean_Meta_mkSimpAttr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkSimpAttr___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Cannot add `simp` attribute to `"};
static const lean_object* l_Lean_Meta_mkSimpAttr___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___lam__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__2___closed__1;
static const lean_string_object l_Lean_Meta_mkSimpAttr___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`: It is not a proposition nor a definition (to unfold)"};
static const lean_object* l_Lean_Meta_mkSimpAttr___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__2___closed__3;
static const lean_string_object l_Lean_Meta_mkSimpAttr___lam__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 165, .m_capacity = 165, .m_length = 164, .m_data = "The `[simp]` attribute can be added to lemmas that should be automatically used by the simplifier and to definitions that the simplifier should automatically unfold"};
static const lean_object* l_Lean_Meta_mkSimpAttr___lam__2___closed__4 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___lam__2___closed__4_value;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__2___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__2___closed__5;
static lean_once_cell_t l_Lean_Meta_mkSimpAttr___lam__2___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSimpAttr___lam__2___closed__6;
static const lean_string_object l_Lean_Meta_mkSimpAttr___lam__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "simpPost"};
static const lean_object* l_Lean_Meta_mkSimpAttr___lam__2___closed__7 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___lam__2___closed__7_value;
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___lam__2___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___lam__2___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___lam__2___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___lam__2___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___lam__2___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_mkSimpAttr___lam__2___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSimpAttr___lam__2___closed__8_value_aux_2),((lean_object*)&l_Lean_Meta_mkSimpAttr___lam__2___closed__7_value),LEAN_SCALAR_PTR_LITERAL(38, 218, 35, 149, 208, 200, 230, 161)}};
static const lean_object* l_Lean_Meta_mkSimpAttr___lam__2___closed__8 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___lam__2___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSimpAttr___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__12(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__12___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__11(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "` does not have the `[simp]` attribute"};
static const lean_object* l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___closed__0 = (const lean_object*)&l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___closed__0_value;
static lean_once_cell_t l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSimpAttr___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_mkSimpAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_mkSimpAttr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_mkSimpAttr___closed__0 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___closed__0_value;
static const lean_closure_object l_Lean_Meta_mkSimpAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_mkSimpAttr___lam__1___boxed, .m_arity = 7, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))} };
static const lean_object* l_Lean_Meta_mkSimpAttr___closed__1 = (const lean_object*)&l_Lean_Meta_mkSimpAttr___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSimpAttr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_registerSimpAttr___auto__1;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_registerSimpAttr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_registerSimpAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(195, 61, 75, 186, 44, 210, 52, 194)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "simplification theorem"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "simpExtension"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(145, 178, 50, 159, 106, 143, 71, 136)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpExtension;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "seval"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(203, 151, 253, 192, 151, 99, 156, 151)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "symbolic evaluator theorem"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "sevalSimpExtension"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSimpAttr___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(177, 7, 7, 85, 34, 153, 50, 86)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_sevalSimpExtension;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getSimpTheorems___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getSimpTheorems___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getSimpTheorems(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getSimpTheorems___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getSEvalTheorems___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getSEvalTheorems___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getSEvalTheorems(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getSEvalTheorems___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Simp_Context_mkDefault___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 32, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(100000) << 1) | 1)),((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 1, 1, 1, 0, 1),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 1, 1, 0, 0),LEAN_SCALAR_PTR_LITERAL(0, 1, 1, 1, 1, 1, 1, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Simp_Context_mkDefault___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_Context_mkDefault___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Context_mkDefault___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Context_mkDefault___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Context_mkDefault(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Context_mkDefault___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Meta_addDeclToUnfold_spec__0(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_1_))
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_val_6_; lean_object* v_val_7_; uint8_t v___x_8_; uint8_t v___x_9_; uint8_t v___x_10_; 
v_val_6_ = lean_ctor_get(v_x_1_, 0);
v_val_7_ = lean_ctor_get(v_x_2_, 0);
v___x_8_ = lean_unbox(v_val_6_);
v___x_9_ = lean_unbox(v_val_7_);
v___x_10_ = l_Lean_instBEqConstantKind_beq(v___x_8_, v___x_9_);
return v___x_10_;
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
else
{
if (!lean_is_scalar(v_x_2_))
{
uint8_t v___x_4_; 
v___x_4_ = 0;
return v___x_4_;
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 1;
return v___x_3_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Meta_addDeclToUnfold_spec__0___boxed(lean_object* v_x_11_, lean_object* v_x_12_){
_start:
{
uint8_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = l_instBEqOption_beq___at___00Lean_Meta_addDeclToUnfold_spec__0(v_x_11_, v_x_12_);
lean_dec(v_x_12_);
lean_dec(v_x_11_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3_spec__5(lean_object* v_msgData_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_){
_start:
{
lean_object* v___x_21_; lean_object* v_env_22_; uint8_t v___x_23_; lean_object* v_env_24_; lean_object* v___x_25_; lean_object* v_toCold_26_; lean_object* v_mctx_27_; lean_object* v_lctx_28_; lean_object* v_options_29_; lean_object* v___x_30_; lean_object* v___x_31_; uint8_t v_tag_32_; 
v___x_21_ = lean_st_ref_get(v___y_19_);
v_env_22_ = lean_ctor_get(v___x_21_, 0);
lean_inc_ref(v_env_22_);
lean_dec(v___x_21_);
v___x_23_ = 0;
v_env_24_ = l_Lean_Environment_setRecordingDeps(v_env_22_, v___x_23_);
v___x_25_ = lean_st_ref_get(v___y_17_);
v_toCold_26_ = lean_ctor_get(v___y_18_, 0);
v_mctx_27_ = lean_ctor_get(v___x_25_, 0);
lean_inc_ref(v_mctx_27_);
lean_dec(v___x_25_);
v_lctx_28_ = lean_ctor_get(v___y_16_, 2);
v_options_29_ = lean_ctor_get(v_toCold_26_, 2);
lean_inc_ref(v_options_29_);
lean_inc_ref(v_lctx_28_);
v___x_30_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_30_, 0, v_env_24_);
lean_ctor_set(v___x_30_, 1, v_mctx_27_);
lean_ctor_set(v___x_30_, 2, v_lctx_28_);
lean_ctor_set(v___x_30_, 3, v_options_29_);
v___x_31_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_31_, 0, v___x_30_);
lean_ctor_set(v___x_31_, 1, v_msgData_15_);
v_tag_32_ = 0;
struct lean_results_1 _res = {v___x_31_, v_tag_32_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3_spec__5___boxed(lean_object* v_msgData_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_){
_start:
{
lean_object* v_res_39_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3_spec__5(v_msgData_33_, v___y_34_, v___y_35_, v___y_36_, v___y_37_);
v_res_39_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_39_, 0, _res.v0);
}
lean_dec(v___y_37_);
lean_dec_ref(v___y_36_);
lean_dec(v___y_35_);
lean_dec_ref(v___y_34_);
return v_res_39_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___redArg(lean_object* v_msg_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_){
_start:
{
lean_object* v_ref_46_; lean_object* v___y_47_; uint8_t v___y_48_; lean_object* v___x_49_; uint8_t v_tag_50_; 
v_ref_46_ = lean_ctor_get(v___y_43_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3_spec__5(v_msg_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_);
v___y_47_ = _res.v0;
v___y_48_ = _res.v1;
}
lean_inc(v_ref_46_);
v___x_49_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_49_, 0, v_ref_46_);
lean_ctor_set(v___x_49_, 1, v___y_47_);
v_tag_50_ = 1;
struct lean_results_1 _res = {v___x_49_, v_tag_50_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___redArg___boxed(lean_object* v_msg_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_){
_start:
{
lean_object* v_res_57_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___redArg(v_msg_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_);
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
return v_res_57_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_58_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0);
v___x_60_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_60_, 0, v___x_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg(){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__1, &l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__1_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__1);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___boxed(lean_object* v___dummy_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg();
return v_res_64_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0);
v___x_66_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_66_, 0, v___x_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg(){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg___closed__0);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg___boxed(lean_object* v___dummy_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg();
return v_res_70_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_71_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0);
v___x_72_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_72_, 0, v___x_71_);
return v___x_72_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_73_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0);
v___x_74_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_74_, 0, v___x_73_);
lean_ctor_set(v___x_74_, 1, v___x_73_);
return v___x_74_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2(void){
_start:
{
lean_object* v___x_75_; 
v___x_75_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3___redArg();
return v___x_75_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0);
v___x_77_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_ctor_set(v___x_77_, 1, v___x_76_);
return v___x_77_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__4(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_78_ = lean_unsigned_to_nat(0u);
v___x_79_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0);
v___x_80_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
lean_ctor_set(v___x_80_, 1, v___x_79_);
lean_ctor_set(v___x_80_, 2, v___x_78_);
return v___x_80_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg();
return v___x_81_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_82_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5);
v___x_83_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_83_, 0, v___x_82_);
lean_ctor_set(v___x_83_, 1, v___x_82_);
return v___x_83_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__7(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_84_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5);
v___x_85_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__6, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__6_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__6);
v___x_86_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__4, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__4);
v___x_87_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__3, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__3);
v___x_88_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__0);
v___x_89_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2);
v___x_90_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
lean_ctor_set(v___x_90_, 1, v___x_88_);
lean_ctor_set(v___x_90_, 2, v___x_87_);
lean_ctor_set(v___x_90_, 3, v___x_88_);
lean_ctor_set(v___x_90_, 4, v___x_88_);
lean_ctor_set(v___x_90_, 5, v___x_88_);
lean_ctor_set(v___x_90_, 6, v___x_86_);
lean_ctor_set(v___x_90_, 7, v___x_85_);
lean_ctor_set(v___x_90_, 8, v___x_84_);
return v___x_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg(lean_object* v_ext_91_, lean_object* v_b_92_, uint8_t v_kind_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v_toCold_98_; lean_object* v_currNamespace_99_; lean_object* v___x_100_; lean_object* v_env_101_; lean_object* v_nextMacroScope_102_; lean_object* v_ngen_103_; lean_object* v_auxDeclNGen_104_; lean_object* v_traceState_105_; lean_object* v_recordedDeps_106_; lean_object* v_messages_107_; lean_object* v_infoState_108_; lean_object* v_snapshotTasks_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_136_; 
v_toCold_98_ = lean_ctor_get(v___y_95_, 0);
v_currNamespace_99_ = lean_ctor_get(v_toCold_98_, 4);
v___x_100_ = lean_st_ref_take(v___y_96_);
v_env_101_ = lean_ctor_get(v___x_100_, 0);
v_nextMacroScope_102_ = lean_ctor_get(v___x_100_, 1);
v_ngen_103_ = lean_ctor_get(v___x_100_, 2);
v_auxDeclNGen_104_ = lean_ctor_get(v___x_100_, 3);
v_traceState_105_ = lean_ctor_get(v___x_100_, 4);
v_recordedDeps_106_ = lean_ctor_get(v___x_100_, 6);
v_messages_107_ = lean_ctor_get(v___x_100_, 7);
v_infoState_108_ = lean_ctor_get(v___x_100_, 8);
v_snapshotTasks_109_ = lean_ctor_get(v___x_100_, 9);
v_isSharedCheck_136_ = !lean_is_exclusive(v___x_100_);
if (v_isSharedCheck_136_ == 0)
{
lean_object* v_unused_137_; 
v_unused_137_ = lean_ctor_get(v___x_100_, 5);
lean_dec(v_unused_137_);
v___x_111_ = v___x_100_;
v_isShared_112_ = v_isSharedCheck_136_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_snapshotTasks_109_);
lean_inc(v_infoState_108_);
lean_inc(v_messages_107_);
lean_inc(v_recordedDeps_106_);
lean_inc(v_traceState_105_);
lean_inc(v_auxDeclNGen_104_);
lean_inc(v_ngen_103_);
lean_inc(v_nextMacroScope_102_);
lean_inc(v_env_101_);
lean_dec(v___x_100_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_136_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_116_; 
lean_inc(v_currNamespace_99_);
v___x_113_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_101_, v_ext_91_, v_b_92_, v_kind_93_, v_currNamespace_99_);
v___x_114_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__1);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 5, v___x_114_);
lean_ctor_set(v___x_111_, 0, v___x_113_);
v___x_116_ = v___x_111_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_135_; 
v_reuseFailAlloc_135_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_135_, 0, v___x_113_);
lean_ctor_set(v_reuseFailAlloc_135_, 1, v_nextMacroScope_102_);
lean_ctor_set(v_reuseFailAlloc_135_, 2, v_ngen_103_);
lean_ctor_set(v_reuseFailAlloc_135_, 3, v_auxDeclNGen_104_);
lean_ctor_set(v_reuseFailAlloc_135_, 4, v_traceState_105_);
lean_ctor_set(v_reuseFailAlloc_135_, 5, v___x_114_);
lean_ctor_set(v_reuseFailAlloc_135_, 6, v_recordedDeps_106_);
lean_ctor_set(v_reuseFailAlloc_135_, 7, v_messages_107_);
lean_ctor_set(v_reuseFailAlloc_135_, 8, v_infoState_108_);
lean_ctor_set(v_reuseFailAlloc_135_, 9, v_snapshotTasks_109_);
v___x_116_ = v_reuseFailAlloc_135_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v_mctx_119_; lean_object* v_zetaDeltaFVarIds_120_; lean_object* v_postponed_121_; lean_object* v_diag_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_133_; 
v___x_117_ = lean_st_ref_put(v___y_96_, v___x_116_);
v___x_118_ = lean_st_ref_take(v___y_94_);
v_mctx_119_ = lean_ctor_get(v___x_118_, 0);
v_zetaDeltaFVarIds_120_ = lean_ctor_get(v___x_118_, 2);
v_postponed_121_ = lean_ctor_get(v___x_118_, 3);
v_diag_122_ = lean_ctor_get(v___x_118_, 4);
v_isSharedCheck_133_ = !lean_is_exclusive(v___x_118_);
if (v_isSharedCheck_133_ == 0)
{
lean_object* v_unused_134_; 
v_unused_134_ = lean_ctor_get(v___x_118_, 1);
lean_dec(v_unused_134_);
v___x_124_ = v___x_118_;
v_isShared_125_ = v_isSharedCheck_133_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_diag_122_);
lean_inc(v_postponed_121_);
lean_inc(v_zetaDeltaFVarIds_120_);
lean_inc(v_mctx_119_);
lean_dec(v___x_118_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_133_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_126_ = lean_box(0);
v___x_127_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__7, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__7_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__7);
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 1, v___x_127_);
v___x_129_ = v___x_124_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_132_; 
v_reuseFailAlloc_132_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_132_, 0, v_mctx_119_);
lean_ctor_set(v_reuseFailAlloc_132_, 1, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_132_, 2, v_zetaDeltaFVarIds_120_);
lean_ctor_set(v_reuseFailAlloc_132_, 3, v_postponed_121_);
lean_ctor_set(v_reuseFailAlloc_132_, 4, v_diag_122_);
v___x_129_ = v_reuseFailAlloc_132_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_130_; uint8_t v_tag_131_; 
v___x_130_ = lean_st_ref_put(v___y_94_, v___x_129_);
v_tag_131_ = 0;
struct lean_results_1 _res = {v___x_126_, v_tag_131_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___boxed(lean_object* v_ext_138_, lean_object* v_b_139_, lean_object* v_kind_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
uint8_t v_kind_boxed_145_; lean_object* v_res_146_; 
v_kind_boxed_145_ = lean_unbox(v_kind_140_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg(v_ext_138_, v_b_139_, v_kind_boxed_145_, v___y_141_, v___y_142_, v___y_143_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec(v___y_141_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_addDeclToUnfold_spec__1(lean_object* v_ext_147_, uint8_t v_post_148_, uint8_t v_a_149_, uint8_t v_attrKind_150_, lean_object* v_prio_151_, lean_object* v_as_152_, size_t v_sz_153_, size_t v_i_154_, lean_object* v_b_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
uint8_t v___x_161_; 
v___x_161_ = lean_usize_dec_lt(v_i_154_, v_sz_153_);
if (v___x_161_ == 0)
{
uint8_t v_tag_162_; 
lean_dec(v_prio_151_);
lean_dec_ref(v_ext_147_);
v_tag_162_ = 0;
struct lean_results_1 _res = {v_b_155_, v_tag_162_};
return _res;
}
else
{
lean_object* v___x_163_; lean_object* v_a_164_; lean_object* v___y_165_; uint8_t v___y_166_; 
v___x_163_ = lean_box(0);
v_a_164_ = lean_array_uget_borrowed(v_as_152_, v_i_154_);
lean_inc(v_prio_151_);
lean_inc(v_a_164_);
lean_inc_ref(v_ext_147_);
{
struct lean_results_1 _res = l_Lean_Meta_addSimpTheorem(v_ext_147_, v_a_164_, v_post_148_, v_a_149_, v_attrKind_150_, v_prio_151_, v___y_156_, v___y_157_, v___y_158_, v___y_159_);
v___y_165_ = _res.v0;
v___y_166_ = _res.v1;
}
if (v___y_166_ == 0)
{
size_t v___x_167_; size_t v___x_168_; 
lean_dec(v___y_165_);
v___x_167_ = ((size_t)1ULL);
v___x_168_ = lean_usize_add(v_i_154_, v___x_167_);
v_i_154_ = v___x_168_;
v_b_155_ = v___x_163_;
goto _start;
}
else
{
lean_dec(v_prio_151_);
lean_dec_ref(v_ext_147_);
struct lean_results_1 _res = {v___y_165_, v___y_166_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_addDeclToUnfold_spec__1___boxed(lean_object* v_ext_171_, lean_object* v_post_172_, lean_object* v_a_173_, lean_object* v_attrKind_174_, lean_object* v_prio_175_, lean_object* v_as_176_, lean_object* v_sz_177_, lean_object* v_i_178_, lean_object* v_b_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_){
_start:
{
uint8_t v_post_boxed_185_; uint8_t v_a_3334__boxed_186_; uint8_t v_attrKind_boxed_187_; size_t v_sz_boxed_188_; size_t v_i_boxed_189_; lean_object* v_res_190_; 
v_post_boxed_185_ = lean_unbox(v_post_172_);
v_a_3334__boxed_186_ = lean_unbox(v_a_173_);
v_attrKind_boxed_187_ = lean_unbox(v_attrKind_174_);
v_sz_boxed_188_ = lean_unbox_usize(v_sz_177_);
lean_dec(v_sz_177_);
v_i_boxed_189_ = lean_unbox_usize(v_i_178_);
lean_dec(v_i_178_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_addDeclToUnfold_spec__1(v_ext_171_, v_post_boxed_185_, v_a_3334__boxed_186_, v_attrKind_boxed_187_, v_prio_175_, v_as_176_, v_sz_boxed_188_, v_i_boxed_189_, v_b_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_);
v_res_190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_190_, 0, _res.v0);
}
lean_dec(v___y_183_);
lean_dec_ref(v___y_182_);
lean_dec(v___y_181_);
lean_dec_ref(v___y_180_);
lean_dec_ref(v_as_176_);
return v_res_190_;
}
}
static lean_object* _init_l_Lean_Meta_addDeclToUnfold___closed__2(void){
_start:
{
lean_object* v___x_195_; lean_object* v___x_196_; 
v___x_195_ = ((lean_object*)(l_Lean_Meta_addDeclToUnfold___closed__1));
v___x_196_ = l_Lean_stringToMessageData(v___x_195_);
return v___x_196_;
}
}
static lean_object* _init_l_Lean_Meta_addDeclToUnfold___closed__4(void){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_198_ = ((lean_object*)(l_Lean_Meta_addDeclToUnfold___closed__3));
v___x_199_ = l_Lean_stringToMessageData(v___x_198_);
return v___x_199_;
}
}
static lean_object* _init_l_Lean_Meta_addDeclToUnfold___closed__6(void){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_201_ = ((lean_object*)(l_Lean_Meta_addDeclToUnfold___closed__5));
v___x_202_ = l_Lean_stringToMessageData(v___x_201_);
return v___x_202_;
}
}
static lean_object* _init_l_Lean_Meta_addDeclToUnfold___closed__7(void){
_start:
{
lean_object* v___x_203_; lean_object* v___x_204_; 
v___x_203_ = lean_obj_once(&l_Lean_Meta_addDeclToUnfold___closed__6, &l_Lean_Meta_addDeclToUnfold___closed__6_once, _init_l_Lean_Meta_addDeclToUnfold___closed__6);
v___x_204_ = l_Lean_MessageData_note(v___x_203_);
return v___x_204_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_addDeclToUnfold(lean_object* v_ext_205_, lean_object* v_declName_206_, uint8_t v_post_207_, uint8_t v_inv_208_, lean_object* v_prio_209_, uint8_t v_attrKind_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_){
_start:
{
lean_object* v___x_216_; lean_object* v_env_217_; lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v___x_220_; lean_object* v___y_222_; lean_object* v___y_223_; lean_object* v___y_224_; lean_object* v___y_225_; 
v___x_216_ = lean_st_ref_get(v_a_214_);
v_env_217_ = lean_ctor_get(v___x_216_, 0);
lean_inc_ref(v_env_217_);
lean_dec(v___x_216_);
lean_inc(v_declName_206_);
v___x_218_ = l_Lean_getOriginalConstKind_x3f(v_env_217_, v_declName_206_);
v___x_219_ = ((lean_object*)(l_Lean_Meta_addDeclToUnfold___closed__0));
v___x_220_ = l_instBEqOption_beq___at___00Lean_Meta_addDeclToUnfold_spec__0(v___x_218_, v___x_219_);
lean_dec(v___x_218_);
if (v___x_220_ == 0)
{
uint8_t v_tag_269_; lean_object* v___x_270_; 
lean_dec(v_prio_209_);
lean_dec(v_declName_206_);
lean_dec_ref(v_ext_205_);
v_tag_269_ = 0;
v___x_270_ = lean_box(v___x_220_);
struct lean_results_1 _res = {v___x_270_, v_tag_269_};
return _res;
}
else
{
if (v_inv_208_ == 0)
{
v___y_222_ = v_a_211_;
v___y_223_ = v_a_212_;
v___y_224_ = v_a_213_;
v___y_225_ = v_a_214_;
goto v___jp_221_;
}
else
{
lean_object* v___x_271_; uint8_t v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___y_279_; uint8_t v___y_280_; uint8_t v_tag_281_; 
lean_dec(v_prio_209_);
lean_dec_ref(v_ext_205_);
v___x_271_ = lean_obj_once(&l_Lean_Meta_addDeclToUnfold___closed__2, &l_Lean_Meta_addDeclToUnfold___closed__2_once, _init_l_Lean_Meta_addDeclToUnfold___closed__2);
v___x_272_ = 0;
v___x_273_ = l_Lean_MessageData_ofConstName(v_declName_206_, v___x_272_);
v___x_274_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_274_, 0, v___x_271_);
lean_ctor_set(v___x_274_, 1, v___x_273_);
v___x_275_ = lean_obj_once(&l_Lean_Meta_addDeclToUnfold___closed__4, &l_Lean_Meta_addDeclToUnfold___closed__4_once, _init_l_Lean_Meta_addDeclToUnfold___closed__4);
v___x_276_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_276_, 0, v___x_274_);
lean_ctor_set(v___x_276_, 1, v___x_275_);
v___x_277_ = lean_obj_once(&l_Lean_Meta_addDeclToUnfold___closed__7, &l_Lean_Meta_addDeclToUnfold___closed__7_once, _init_l_Lean_Meta_addDeclToUnfold___closed__7);
v___x_278_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_278_, 0, v___x_276_);
lean_ctor_set(v___x_278_, 1, v___x_277_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___redArg(v___x_278_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
v___y_279_ = _res.v0;
v___y_280_ = _res.v1;
}
v_tag_281_ = 1;
struct lean_results_1 _res = {v___y_279_, v_tag_281_};
return _res;
}
}
v___jp_221_:
{
lean_object* v___y_226_; uint8_t v___y_227_; 
lean_inc(v_declName_206_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_ignoreEquations(v_declName_206_, v___y_224_, v___y_225_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
if (v___y_227_ == 0)
{
uint8_t v___x_228_; 
v___x_228_ = lean_unbox(v___y_226_);
if (v___x_228_ == 0)
{
lean_object* v___y_229_; uint8_t v___y_230_; 
lean_inc(v_declName_206_);
{
struct lean_results_1 _res = l_Lean_Meta_getEqnsFor_x3f(v_declName_206_, v___y_222_, v___y_223_, v___y_224_, v___y_225_);
v___y_229_ = _res.v0;
v___y_230_ = _res.v1;
}
if (v___y_230_ == 0)
{
if (lean_obj_tag(v___y_229_) == 1)
{
lean_object* v_val_231_; lean_object* v___x_233_; uint8_t v_isShared_234_; uint8_t v_isSharedCheck_257_; 
v_val_231_ = lean_ctor_get(v___y_229_, 0);
v_isSharedCheck_257_ = !lean_is_exclusive(v___y_229_);
if (v_isSharedCheck_257_ == 0)
{
v___x_233_ = v___y_229_;
v_isShared_234_ = v_isSharedCheck_257_;
goto v_resetjp_232_;
}
else
{
lean_inc(v_val_231_);
lean_dec(v___y_229_);
v___x_233_ = lean_box(0);
v_isShared_234_ = v_isSharedCheck_257_;
goto v_resetjp_232_;
}
v_resetjp_232_:
{
lean_object* v___x_235_; size_t v_sz_236_; size_t v___x_237_; uint8_t v___x_238_; lean_object* v___y_239_; uint8_t v___y_240_; 
v___x_235_ = lean_box(0);
v_sz_236_ = lean_array_size(v_val_231_);
v___x_237_ = ((size_t)0ULL);
v___x_238_ = lean_unbox(v___y_226_);
lean_dec(v___y_226_);
lean_inc_ref(v_ext_205_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_addDeclToUnfold_spec__1(v_ext_205_, v_post_207_, v___x_238_, v_attrKind_210_, v_prio_209_, v_val_231_, v_sz_236_, v___x_237_, v___x_235_, v___y_222_, v___y_223_, v___y_224_, v___y_225_);
v___y_239_ = _res.v0;
v___y_240_ = _res.v1;
}
if (v___y_240_ == 0)
{
lean_object* v___x_241_; lean_object* v___y_242_; uint8_t v___y_243_; lean_object* v___y_244_; uint8_t v___y_245_; 
lean_dec(v___y_239_);
lean_inc_n(v_declName_206_, 2);
v___x_241_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_241_, 0, v_declName_206_);
lean_ctor_set(v___x_241_, 1, v_val_231_);
lean_inc_ref(v_ext_205_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg(v_ext_205_, v___x_241_, v_attrKind_210_, v___y_223_, v___y_224_, v___y_225_);
v___y_242_ = _res.v0;
v___y_243_ = _res.v1;
}
lean_dec(v___y_242_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_unfoldEvenWithEqns___redArg(v_declName_206_, v___y_225_);
v___y_244_ = _res.v0;
v___y_245_ = _res.v1;
}
if (v___y_245_ == 0)
{
uint8_t v___x_246_; 
v___x_246_ = lean_unbox(v___y_244_);
lean_dec(v___y_244_);
if (v___x_246_ == 0)
{
uint8_t v_tag_247_; lean_object* v___x_248_; 
lean_del_object(v___x_233_);
lean_dec(v_declName_206_);
lean_dec_ref(v_ext_205_);
v_tag_247_ = 0;
v___x_248_ = lean_box(v___x_220_);
struct lean_results_1 _res = {v___x_248_, v_tag_247_};
return _res;
}
else
{
lean_object* v___x_250_; 
if (v_isShared_234_ == 0)
{
lean_ctor_set(v___x_233_, 0, v_declName_206_);
v___x_250_ = v___x_233_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_declName_206_);
v___x_250_ = v_reuseFailAlloc_255_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
lean_object* v___y_251_; uint8_t v___y_252_; uint8_t v_tag_253_; lean_object* v___x_254_; 
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg(v_ext_205_, v___x_250_, v_attrKind_210_, v___y_223_, v___y_224_, v___y_225_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
lean_dec(v___y_251_);
v_tag_253_ = 0;
v___x_254_ = lean_box(v___x_220_);
struct lean_results_1 _res = {v___x_254_, v_tag_253_};
return _res;
}
}
}
else
{
lean_del_object(v___x_233_);
lean_dec(v_declName_206_);
lean_dec_ref(v_ext_205_);
struct lean_results_1 _res = {v___y_244_, v___y_245_};
return _res;
}
}
else
{
uint8_t v_tag_256_; 
lean_del_object(v___x_233_);
lean_dec(v_val_231_);
lean_dec(v_declName_206_);
lean_dec_ref(v_ext_205_);
v_tag_256_ = 1;
struct lean_results_1 _res = {v___y_239_, v_tag_256_};
return _res;
}
}
}
else
{
lean_object* v___x_258_; lean_object* v___y_259_; uint8_t v___y_260_; uint8_t v_tag_261_; lean_object* v___x_262_; 
lean_dec(v___y_229_);
lean_dec(v___y_226_);
lean_dec(v_prio_209_);
v___x_258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_258_, 0, v_declName_206_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg(v_ext_205_, v___x_258_, v_attrKind_210_, v___y_223_, v___y_224_, v___y_225_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
lean_dec(v___y_259_);
v_tag_261_ = 0;
v___x_262_ = lean_box(v___x_220_);
struct lean_results_1 _res = {v___x_262_, v_tag_261_};
return _res;
}
}
else
{
uint8_t v_tag_263_; 
lean_dec(v___y_226_);
lean_dec(v_prio_209_);
lean_dec(v_declName_206_);
lean_dec_ref(v_ext_205_);
v_tag_263_ = 1;
struct lean_results_1 _res = {v___y_229_, v_tag_263_};
return _res;
}
}
else
{
lean_object* v___x_264_; lean_object* v___y_265_; uint8_t v___y_266_; uint8_t v_tag_267_; lean_object* v___x_268_; 
lean_dec(v___y_226_);
lean_dec(v_prio_209_);
v___x_264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_264_, 0, v_declName_206_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg(v_ext_205_, v___x_264_, v_attrKind_210_, v___y_223_, v___y_224_, v___y_225_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
lean_dec(v___y_265_);
v_tag_267_ = 0;
v___x_268_ = lean_box(v___x_220_);
struct lean_results_1 _res = {v___x_268_, v_tag_267_};
return _res;
}
}
else
{
lean_dec(v_prio_209_);
lean_dec(v_declName_206_);
lean_dec_ref(v_ext_205_);
struct lean_results_1 _res = {v___y_226_, v___y_227_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_addDeclToUnfold___boxed(lean_object* v_ext_282_, lean_object* v_declName_283_, lean_object* v_post_284_, lean_object* v_inv_285_, lean_object* v_prio_286_, lean_object* v_attrKind_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_){
_start:
{
uint8_t v_post_boxed_293_; uint8_t v_inv_boxed_294_; uint8_t v_attrKind_boxed_295_; lean_object* v_res_296_; 
v_post_boxed_293_ = lean_unbox(v_post_284_);
v_inv_boxed_294_ = lean_unbox(v_inv_285_);
v_attrKind_boxed_295_ = lean_unbox(v_attrKind_287_);
{
struct lean_results_1 _res = l_Lean_Meta_addDeclToUnfold(v_ext_282_, v_declName_283_, v_post_boxed_293_, v_inv_boxed_294_, v_prio_286_, v_attrKind_boxed_295_, v_a_288_, v_a_289_, v_a_290_, v_a_291_);
v_res_296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_296_, 0, _res.v0);
}
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3(lean_object* v_00_u03b2_297_){
_start:
{
lean_object* v___x_298_; 
v___x_298_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5);
return v___x_298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2(lean_object* v_00_u03b1_299_, lean_object* v_00_u03b2_300_, lean_object* v_00_u03c3_301_, lean_object* v_ext_302_, lean_object* v_b_303_, uint8_t v_kind_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
return l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg(v_ext_302_, v_b_303_, v_kind_304_, v___y_306_, v___y_307_, v___y_308_);
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___boxed(lean_object* v_00_u03b1_312_, lean_object* v_00_u03b2_313_, lean_object* v_00_u03c3_314_, lean_object* v_ext_315_, lean_object* v_b_316_, lean_object* v_kind_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
uint8_t v_kind_boxed_323_; lean_object* v_res_324_; 
v_kind_boxed_323_ = lean_unbox(v_kind_317_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2(v_00_u03b1_312_, v_00_u03b2_313_, v_00_u03c3_314_, v_ext_315_, v_b_316_, v_kind_boxed_323_, v___y_318_, v___y_319_, v___y_320_, v___y_321_);
v_res_324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_324_, 0, _res.v0);
}
lean_dec(v___y_321_);
lean_dec_ref(v___y_320_);
lean_dec(v___y_319_);
lean_dec_ref(v___y_318_);
return v_res_324_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3(lean_object* v_00_u03b1_325_, lean_object* v_msg_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___redArg(v_msg_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___boxed(lean_object* v_00_u03b1_334_, lean_object* v_msg_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
lean_object* v_res_341_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3(v_00_u03b1_334_, v_msg_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_);
v_res_341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_341_, 0, _res.v0);
}
lean_dec(v___y_339_);
lean_dec_ref(v___y_338_);
lean_dec(v___y_337_);
lean_dec_ref(v___y_336_);
return v_res_341_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2_spec__3(lean_object* v_00_u03b2_342_){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2);
return v___x_343_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2___redArg(){
_start:
{
lean_object* v___x_345_; 
v___x_345_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2___redArg___boxed(lean_object* v___dummy_346_){
_start:
{
lean_object* v_res_347_; 
v_res_347_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2___redArg();
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__2(lean_object* v_00_u03b2_348_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2);
return v___x_349_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__12(void){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_376_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__10));
v___x_377_ = l_Lean_mkAtom(v___x_376_);
return v___x_377_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__13(void){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_378_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__12, &l_Lean_Meta_mkSimpAttr___auto__1___closed__12_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__12);
v___x_379_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__5));
v___x_380_ = lean_array_push(v___x_379_, v___x_378_);
return v___x_380_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__18(void){
_start:
{
lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_389_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__17));
v___x_390_ = l_Lean_mkAtom(v___x_389_);
return v___x_390_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__19(void){
_start:
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_391_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__18, &l_Lean_Meta_mkSimpAttr___auto__1___closed__18_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__18);
v___x_392_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__5));
v___x_393_ = lean_array_push(v___x_392_, v___x_391_);
return v___x_393_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__20(void){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_394_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__19, &l_Lean_Meta_mkSimpAttr___auto__1___closed__19_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__19);
v___x_395_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__16));
v___x_396_ = lean_box(2);
v___x_397_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
lean_ctor_set(v___x_397_, 1, v___x_395_);
lean_ctor_set(v___x_397_, 2, v___x_394_);
return v___x_397_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__21(void){
_start:
{
lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_398_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__20, &l_Lean_Meta_mkSimpAttr___auto__1___closed__20_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__20);
v___x_399_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__13, &l_Lean_Meta_mkSimpAttr___auto__1___closed__13_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__13);
v___x_400_ = lean_array_push(v___x_399_, v___x_398_);
return v___x_400_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__22(void){
_start:
{
lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_401_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__21, &l_Lean_Meta_mkSimpAttr___auto__1___closed__21_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__21);
v___x_402_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__11));
v___x_403_ = lean_box(2);
v___x_404_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_404_, 0, v___x_403_);
lean_ctor_set(v___x_404_, 1, v___x_402_);
lean_ctor_set(v___x_404_, 2, v___x_401_);
return v___x_404_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__23(void){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_405_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__22, &l_Lean_Meta_mkSimpAttr___auto__1___closed__22_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__22);
v___x_406_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__5));
v___x_407_ = lean_array_push(v___x_406_, v___x_405_);
return v___x_407_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__24(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_408_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__23, &l_Lean_Meta_mkSimpAttr___auto__1___closed__23_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__23);
v___x_409_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__9));
v___x_410_ = lean_box(2);
v___x_411_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_411_, 0, v___x_410_);
lean_ctor_set(v___x_411_, 1, v___x_409_);
lean_ctor_set(v___x_411_, 2, v___x_408_);
return v___x_411_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__25(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_412_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__24, &l_Lean_Meta_mkSimpAttr___auto__1___closed__24_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__24);
v___x_413_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__5));
v___x_414_ = lean_array_push(v___x_413_, v___x_412_);
return v___x_414_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__26(void){
_start:
{
lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_415_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__25, &l_Lean_Meta_mkSimpAttr___auto__1___closed__25_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__25);
v___x_416_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__7));
v___x_417_ = lean_box(2);
v___x_418_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_418_, 0, v___x_417_);
lean_ctor_set(v___x_418_, 1, v___x_416_);
lean_ctor_set(v___x_418_, 2, v___x_415_);
return v___x_418_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__27(void){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_419_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__26, &l_Lean_Meta_mkSimpAttr___auto__1___closed__26_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__26);
v___x_420_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__5));
v___x_421_ = lean_array_push(v___x_420_, v___x_419_);
return v___x_421_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__28(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_422_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__27, &l_Lean_Meta_mkSimpAttr___auto__1___closed__27_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__27);
v___x_423_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__4));
v___x_424_ = lean_box(2);
v___x_425_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
lean_ctor_set(v___x_425_, 1, v___x_423_);
lean_ctor_set(v___x_425_, 2, v___x_422_);
return v___x_425_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___auto__1(void){
_start:
{
lean_object* v___x_426_; 
v___x_426_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__28, &l_Lean_Meta_mkSimpAttr___auto__1___closed__28_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__28);
return v___x_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__0(lean_object* v_stx_429_){
_start:
{
lean_object* v___x_430_; 
v___x_430_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___lam__0___closed__0));
return v___x_430_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__0___boxed(lean_object* v_stx_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Lean_Meta_mkSimpAttr___lam__0(v_stx_431_);
lean_dec(v_stx_431_);
return v_res_432_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8___redArg(lean_object* v_ref_433_, lean_object* v_msg_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v_toCold_440_; lean_object* v_currRecDepth_441_; lean_object* v_ref_442_; uint16_t v_optionFlags_443_; uint8_t v_suppressElabErrors_444_; uint8_t v_checkDeprecated_445_; uint8_t v_isRecordingDeps_446_; lean_object* v_ref_447_; lean_object* v___x_448_; lean_object* v___y_449_; uint8_t v___y_450_; 
v_toCold_440_ = lean_ctor_get(v___y_437_, 0);
v_currRecDepth_441_ = lean_ctor_get(v___y_437_, 1);
v_ref_442_ = lean_ctor_get(v___y_437_, 2);
v_optionFlags_443_ = lean_ctor_get_uint16(v___y_437_, sizeof(void*)*3);
v_suppressElabErrors_444_ = lean_ctor_get_uint8(v___y_437_, sizeof(void*)*3 + 2);
v_checkDeprecated_445_ = lean_ctor_get_uint8(v___y_437_, sizeof(void*)*3 + 3);
v_isRecordingDeps_446_ = lean_ctor_get_uint8(v___y_437_, sizeof(void*)*3 + 4);
v_ref_447_ = l_Lean_replaceRef(v_ref_433_, v_ref_442_);
lean_inc(v_currRecDepth_441_);
lean_inc_ref(v_toCold_440_);
v___x_448_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_448_, 0, v_toCold_440_);
lean_ctor_set(v___x_448_, 1, v_currRecDepth_441_);
lean_ctor_set(v___x_448_, 2, v_ref_447_);
lean_ctor_set_uint16(v___x_448_, sizeof(void*)*3, v_optionFlags_443_);
lean_ctor_set_uint8(v___x_448_, sizeof(void*)*3 + 2, v_suppressElabErrors_444_);
lean_ctor_set_uint8(v___x_448_, sizeof(void*)*3 + 3, v_checkDeprecated_445_);
lean_ctor_set_uint8(v___x_448_, sizeof(void*)*3 + 4, v_isRecordingDeps_446_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___redArg(v_msg_434_, v___y_435_, v___y_436_, v___x_448_, v___y_438_);
v___y_449_ = _res.v0;
v___y_450_ = _res.v1;
}
lean_dec_ref_known(v___x_448_, 3);
struct lean_results_1 _res = {v___y_449_, v___y_450_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8___redArg___boxed(lean_object* v_ref_451_, lean_object* v_msg_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_){
_start:
{
lean_object* v_res_458_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8___redArg(v_ref_451_, v_msg_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_);
v_res_458_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_458_, 0, _res.v0);
}
lean_dec(v___y_456_);
lean_dec_ref(v___y_455_);
lean_dec(v___y_454_);
lean_dec_ref(v___y_453_);
lean_dec(v_ref_451_);
return v_res_458_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__0(void){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0);
v___x_460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
return v___x_460_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__1(void){
_start:
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_461_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__0);
v___x_462_ = lean_unsigned_to_nat(0u);
v___x_463_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_463_, 0, v___x_462_);
lean_ctor_set(v___x_463_, 1, v___x_462_);
lean_ctor_set(v___x_463_, 2, v___x_462_);
lean_ctor_set(v___x_463_, 3, v___x_462_);
lean_ctor_set(v___x_463_, 4, v___x_461_);
lean_ctor_set(v___x_463_, 5, v___x_461_);
lean_ctor_set(v___x_463_, 6, v___x_461_);
lean_ctor_set(v___x_463_, 7, v___x_461_);
lean_ctor_set(v___x_463_, 8, v___x_461_);
lean_ctor_set(v___x_463_, 9, v___x_461_);
lean_ctor_set(v___x_463_, 10, v___x_461_);
return v___x_463_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__2(void){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_464_ = lean_unsigned_to_nat(32u);
v___x_465_ = lean_mk_empty_array_with_capacity(v___x_464_);
v___x_466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_466_, 0, v___x_465_);
return v___x_466_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3(void){
_start:
{
size_t v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_467_ = ((size_t)5ULL);
v___x_468_ = lean_unsigned_to_nat(0u);
v___x_469_ = lean_unsigned_to_nat(32u);
v___x_470_ = lean_mk_empty_array_with_capacity(v___x_469_);
v___x_471_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__2);
v___x_472_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_472_, 0, v___x_471_);
lean_ctor_set(v___x_472_, 1, v___x_470_);
lean_ctor_set(v___x_472_, 2, v___x_468_);
lean_ctor_set(v___x_472_, 3, v___x_468_);
lean_ctor_set_usize(v___x_472_, 4, v___x_467_);
return v___x_472_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__4(void){
_start:
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_473_ = lean_box(1);
v___x_474_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3);
v___x_475_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__0);
v___x_476_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_476_, 0, v___x_475_);
lean_ctor_set(v___x_476_, 1, v___x_474_);
lean_ctor_set(v___x_476_, 2, v___x_473_);
return v___x_476_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__6(void){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_478_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__5));
v___x_479_ = l_Lean_stringToMessageData(v___x_478_);
return v___x_479_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__8(void){
_start:
{
lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_481_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__7));
v___x_482_ = l_Lean_stringToMessageData(v___x_481_);
return v___x_482_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__10(void){
_start:
{
lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_484_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__9));
v___x_485_ = l_Lean_stringToMessageData(v___x_484_);
return v___x_485_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__12(void){
_start:
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__11));
v___x_488_ = l_Lean_stringToMessageData(v___x_487_);
return v___x_488_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__14(void){
_start:
{
lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_490_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__13));
v___x_491_ = l_Lean_stringToMessageData(v___x_490_);
return v___x_491_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__16(void){
_start:
{
lean_object* v___x_493_; lean_object* v___x_494_; 
v___x_493_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__15));
v___x_494_ = l_Lean_stringToMessageData(v___x_493_);
return v___x_494_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__18(void){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; 
v___x_496_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__17));
v___x_497_ = l_Lean_stringToMessageData(v___x_496_);
return v___x_497_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__20(void){
_start:
{
lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_499_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__19));
v___x_500_ = l_Lean_stringToMessageData(v___x_499_);
return v___x_500_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__22(void){
_start:
{
lean_object* v___x_502_; lean_object* v___x_503_; 
v___x_502_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__21));
v___x_503_ = l_Lean_stringToMessageData(v___x_502_);
return v___x_503_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__24(void){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__23));
v___x_506_ = l_Lean_stringToMessageData(v___x_505_);
return v___x_506_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__26(void){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; 
v___x_508_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__25));
v___x_509_ = l_Lean_stringToMessageData(v___x_508_);
return v___x_509_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg(lean_object* v_msg_510_, lean_object* v_declHint_511_, lean_object* v___y_512_){
_start:
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v_env_516_; uint8_t v___x_517_; 
v___x_514_ = lean_box(0);
v___x_515_ = lean_st_ref_get(v___y_512_);
v_env_516_ = lean_ctor_get(v___x_515_, 0);
lean_inc_ref(v_env_516_);
lean_dec(v___x_515_);
v___x_517_ = l_Lean_Name_isAnonymous(v_declHint_511_);
if (v___x_517_ == 0)
{
uint8_t v_isExporting_518_; 
v_isExporting_518_ = lean_ctor_get_uint8(v_env_516_, sizeof(void*)*13);
if (v_isExporting_518_ == 0)
{
uint8_t v_tag_519_; 
lean_dec_ref(v_env_516_);
lean_dec(v_declHint_511_);
v_tag_519_ = 0;
struct lean_results_1 _res = {v_msg_510_, v_tag_519_};
return _res;
}
else
{
lean_object* v___x_520_; uint8_t v___x_521_; 
lean_inc_ref(v_env_516_);
v___x_520_ = l_Lean_Environment_setExporting(v_env_516_, v___x_517_);
v___x_521_ = l_Lean_Environment_contains(v___x_520_, v_declHint_511_, v_isExporting_518_);
if (v___x_521_ == 0)
{
uint8_t v_tag_522_; 
lean_dec_ref(v___x_520_);
lean_dec_ref(v_env_516_);
lean_dec(v_declHint_511_);
v_tag_522_ = 0;
struct lean_results_1 _res = {v_msg_510_, v_tag_522_};
return _res;
}
else
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v_c_528_; lean_object* v___x_529_; 
v___x_523_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__1);
v___x_524_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__4);
v___x_525_ = l_Lean_Options_empty;
lean_inc_ref(v___x_520_);
v___x_526_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_526_, 0, v___x_520_);
lean_ctor_set(v___x_526_, 1, v___x_523_);
lean_ctor_set(v___x_526_, 2, v___x_524_);
lean_ctor_set(v___x_526_, 3, v___x_525_);
lean_inc(v_declHint_511_);
v___x_527_ = l_Lean_MessageData_ofConstName(v_declHint_511_, v___x_517_);
v_c_528_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_528_, 0, v___x_526_);
lean_ctor_set(v_c_528_, 1, v___x_527_);
v___x_529_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_520_, v_declHint_511_);
lean_dec_ref(v___x_520_);
if (!lean_is_scalar(v___x_529_))
{
lean_object* v_val_537_; lean_object* v___x_538_; lean_object* v_modules_539_; lean_object* v_moduleNames_540_; lean_object* v_mod_541_; uint8_t v___x_554_; 
v_val_537_ = lean_ctor_get(v___x_529_, 0);
lean_inc(v_val_537_);
lean_dec_ref_known(v___x_529_, 1);
v___x_538_ = l_Lean_Environment_header(v_env_516_);
lean_dec_ref(v_env_516_);
v_modules_539_ = lean_ctor_get(v___x_538_, 3);
lean_inc_ref(v_modules_539_);
v_moduleNames_540_ = lean_ctor_get(v___x_538_, 4);
lean_inc_ref(v_moduleNames_540_);
lean_dec_ref(v___x_538_);
v_mod_541_ = lean_array_get(v___x_514_, v_moduleNames_540_, v_val_537_);
lean_dec_ref(v_moduleNames_540_);
v___x_554_ = l_Lean_isPrivateName(v_declHint_511_);
lean_dec(v_declHint_511_);
if (v___x_554_ == 0)
{
lean_object* v___x_555_; uint8_t v___x_556_; 
v___x_555_ = lean_array_get_size(v_modules_539_);
v___x_556_ = lean_nat_dec_lt(v_val_537_, v___x_555_);
if (v___x_556_ == 0)
{
lean_dec_ref(v_modules_539_);
lean_dec(v_val_537_);
goto v___jp_542_;
}
else
{
lean_object* v___x_557_; lean_object* v_toImport_558_; uint8_t v_isExported_559_; 
v___x_557_ = lean_array_fget(v_modules_539_, v_val_537_);
lean_dec(v_val_537_);
lean_dec_ref(v_modules_539_);
v_toImport_558_ = lean_ctor_get(v___x_557_, 0);
lean_inc_ref(v_toImport_558_);
lean_dec(v___x_557_);
v_isExported_559_ = lean_ctor_get_uint8(v_toImport_558_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_558_);
if (v_isExported_559_ == 0)
{
goto v___jp_542_;
}
else
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; uint8_t v_tag_573_; 
v___x_560_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__16, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__16_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__16);
v___x_561_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_561_, 0, v___x_560_);
lean_ctor_set(v___x_561_, 1, v_c_528_);
v___x_562_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__18, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__18_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__18);
v___x_563_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_563_, 0, v___x_561_);
lean_ctor_set(v___x_563_, 1, v___x_562_);
v___x_564_ = l_Lean_MessageData_ofName(v_mod_541_);
lean_inc_ref(v___x_564_);
v___x_565_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_565_, 0, v___x_563_);
lean_ctor_set(v___x_565_, 1, v___x_564_);
v___x_566_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__20, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__20_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__20);
v___x_567_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_567_, 0, v___x_565_);
lean_ctor_set(v___x_567_, 1, v___x_566_);
v___x_568_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
lean_ctor_set(v___x_568_, 1, v___x_564_);
v___x_569_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__22, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__22_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__22);
v___x_570_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_570_, 0, v___x_568_);
lean_ctor_set(v___x_570_, 1, v___x_569_);
v___x_571_ = l_Lean_MessageData_note(v___x_570_);
v___x_572_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_572_, 0, v_msg_510_);
lean_ctor_set(v___x_572_, 1, v___x_571_);
v_tag_573_ = 0;
struct lean_results_1 _res = {v___x_572_, v_tag_573_};
return _res;
}
}
}
else
{
lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; uint8_t v_tag_584_; 
lean_dec_ref(v_modules_539_);
lean_dec(v_val_537_);
v___x_574_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__6);
v___x_575_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_575_, 0, v___x_574_);
lean_ctor_set(v___x_575_, 1, v_c_528_);
v___x_576_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__24, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__24_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__24);
v___x_577_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_577_, 0, v___x_575_);
lean_ctor_set(v___x_577_, 1, v___x_576_);
v___x_578_ = l_Lean_MessageData_ofName(v_mod_541_);
v___x_579_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_579_, 0, v___x_577_);
lean_ctor_set(v___x_579_, 1, v___x_578_);
v___x_580_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__26, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__26_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__26);
v___x_581_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_581_, 0, v___x_579_);
lean_ctor_set(v___x_581_, 1, v___x_580_);
v___x_582_ = l_Lean_MessageData_note(v___x_581_);
v___x_583_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_583_, 0, v_msg_510_);
lean_ctor_set(v___x_583_, 1, v___x_582_);
v_tag_584_ = 0;
struct lean_results_1 _res = {v___x_583_, v_tag_584_};
return _res;
}
v___jp_542_:
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; uint8_t v_tag_553_; 
v___x_543_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__10, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__10_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__10);
v___x_544_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_544_, 0, v___x_543_);
lean_ctor_set(v___x_544_, 1, v_c_528_);
v___x_545_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__12, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__12_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__12);
v___x_546_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_546_, 0, v___x_544_);
lean_ctor_set(v___x_546_, 1, v___x_545_);
v___x_547_ = l_Lean_MessageData_ofName(v_mod_541_);
v___x_548_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_548_, 0, v___x_546_);
lean_ctor_set(v___x_548_, 1, v___x_547_);
v___x_549_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__14, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__14_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__14);
v___x_550_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_550_, 0, v___x_548_);
lean_ctor_set(v___x_550_, 1, v___x_549_);
v___x_551_ = l_Lean_MessageData_note(v___x_550_);
v___x_552_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_552_, 0, v_msg_510_);
lean_ctor_set(v___x_552_, 1, v___x_551_);
v_tag_553_ = 0;
struct lean_results_1 _res = {v___x_552_, v_tag_553_};
return _res;
}
}
else
{
lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; uint8_t v_tag_536_; 
lean_dec_ref(v_env_516_);
lean_dec(v_declHint_511_);
v___x_530_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__6, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__6_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__6);
v___x_531_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_531_, 0, v___x_530_);
lean_ctor_set(v___x_531_, 1, v_c_528_);
v___x_532_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__8, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__8_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__8);
v___x_533_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_533_, 0, v___x_531_);
lean_ctor_set(v___x_533_, 1, v___x_532_);
v___x_534_ = l_Lean_MessageData_note(v___x_533_);
v___x_535_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_535_, 0, v_msg_510_);
lean_ctor_set(v___x_535_, 1, v___x_534_);
v_tag_536_ = 0;
struct lean_results_1 _res = {v___x_535_, v_tag_536_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_585_; 
lean_dec_ref(v_env_516_);
lean_dec(v_declHint_511_);
v_tag_585_ = 0;
struct lean_results_1 _res = {v_msg_510_, v_tag_585_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___boxed(lean_object* v_msg_586_, lean_object* v_declHint_587_, lean_object* v___y_588_, lean_object* v___y_589_){
_start:
{
lean_object* v_res_590_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg(v_msg_586_, v_declHint_587_, v___y_588_);
v_res_590_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_590_, 0, _res.v0);
}
lean_dec(v___y_588_);
return v_res_590_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7(lean_object* v_msg_591_, lean_object* v_declHint_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_){
_start:
{
lean_object* v___y_598_; uint8_t v___y_599_; lean_object* v___x_600_; lean_object* v___x_601_; uint8_t v_tag_602_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg(v_msg_591_, v_declHint_592_, v___y_596_);
v___y_598_ = _res.v0;
v___y_599_ = _res.v1;
}
v___x_600_ = l_Lean_unknownIdentifierMessageTag;
v___x_601_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_601_, 0, v___x_600_);
lean_ctor_set(v___x_601_, 1, v___y_598_);
v_tag_602_ = 0;
struct lean_results_1 _res = {v___x_601_, v_tag_602_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7___boxed(lean_object* v_msg_603_, lean_object* v_declHint_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_){
_start:
{
lean_object* v_res_610_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7(v_msg_603_, v_declHint_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_);
v_res_610_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_610_, 0, _res.v0);
}
lean_dec(v___y_608_);
lean_dec_ref(v___y_607_);
lean_dec(v___y_606_);
lean_dec_ref(v___y_605_);
return v_res_610_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_ref_611_, lean_object* v_msg_612_, lean_object* v_declHint_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
lean_object* v___y_619_; uint8_t v___y_620_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7(v_msg_612_, v_declHint_613_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_619_ = _res.v0;
v___y_620_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8___redArg(v_ref_611_, v___y_619_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_ref_623_, lean_object* v_msg_624_, lean_object* v_declHint_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_){
_start:
{
lean_object* v_res_631_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_623_, v_msg_624_, v_declHint_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_);
v_res_631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_631_, 0, _res.v0);
}
lean_dec(v___y_629_);
lean_dec_ref(v___y_628_);
lean_dec(v___y_627_);
lean_dec_ref(v___y_626_);
lean_dec(v_ref_623_);
return v_res_631_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; 
v___x_633_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_634_ = l_Lean_stringToMessageData(v___x_633_);
return v___x_634_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_636_; lean_object* v___x_637_; 
v___x_636_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__2));
v___x_637_ = l_Lean_stringToMessageData(v___x_636_);
return v___x_637_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_638_, lean_object* v_constName_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
lean_object* v___x_645_; uint8_t v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_645_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_646_ = 0;
lean_inc(v_constName_639_);
v___x_647_ = l_Lean_MessageData_ofConstName(v_constName_639_, v___x_646_);
v___x_648_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_648_, 0, v___x_645_);
lean_ctor_set(v___x_648_, 1, v___x_647_);
v___x_649_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__3);
v___x_650_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_650_, 0, v___x_648_);
lean_ctor_set(v___x_650_, 1, v___x_649_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_638_, v___x_650_, v_constName_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_653_, lean_object* v_constName_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_){
_start:
{
lean_object* v_res_660_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg(v_ref_653_, v_constName_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
v_res_660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_660_, 0, _res.v0);
}
lean_dec(v___y_658_);
lean_dec_ref(v___y_657_);
lean_dec(v___y_656_);
lean_dec_ref(v___y_655_);
lean_dec(v_ref_653_);
return v_res_660_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0___redArg(lean_object* v_constName_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_){
_start:
{
lean_object* v_ref_667_; 
v_ref_667_ = lean_ctor_get(v___y_664_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg(v_ref_667_, v_constName_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0___redArg___boxed(lean_object* v_constName_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0___redArg(v_constName_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
lean_dec(v___y_674_);
lean_dec_ref(v___y_673_);
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
return v_res_676_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0(lean_object* v_constName_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
lean_object* v___x_683_; lean_object* v_env_684_; uint8_t v___x_685_; lean_object* v___x_686_; 
v___x_683_ = lean_st_ref_get(v___y_681_);
v_env_684_ = lean_ctor_get(v___x_683_, 0);
lean_inc_ref(v_env_684_);
lean_dec(v___x_683_);
v___x_685_ = 0;
v___x_686_ = l_Lean_Environment_find_x3f(v_env_684_, v_constName_677_, v___x_685_);
lean_dec_ref(v_env_684_);
if (!lean_is_scalar(v___x_686_))
{
lean_object* v_val_689_; uint8_t v_tag_690_; 
lean_dec(v_constName_677_);
v_val_689_ = lean_ctor_get(v___x_686_, 0);
lean_inc(v_val_689_);
lean_dec_ref_known(v___x_686_, 1);
v_tag_690_ = 0;
struct lean_results_1 _res = {v_val_689_, v_tag_690_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0___redArg(v_constName_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0___boxed(lean_object* v_constName_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_){
_start:
{
lean_object* v_res_697_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0(v_constName_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_);
v_res_697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_697_, 0, _res.v0);
}
lean_dec(v___y_695_);
lean_dec_ref(v___y_694_);
lean_dec(v___y_693_);
lean_dec_ref(v___y_692_);
return v_res_697_;
}
}
static uint64_t _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__1(void){
_start:
{
lean_object* v___x_704_; uint64_t v___x_705_; 
v___x_704_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___lam__1___closed__0));
v___x_705_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_704_);
return v___x_705_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__2(void){
_start:
{
uint64_t v___x_706_; lean_object* v___x_707_; lean_object* v___x_708_; 
v___x_706_ = lean_uint64_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__1, &l_Lean_Meta_mkSimpAttr___lam__1___closed__1_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__1);
v___x_707_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___lam__1___closed__0));
v___x_708_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_708_, 0, v___x_707_);
lean_ctor_set_uint64(v___x_708_, sizeof(void*)*1, v___x_706_);
return v___x_708_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__3(void){
_start:
{
lean_object* v___x_709_; lean_object* v___x_710_; 
v___x_709_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2_spec__3___redArg___closed__0);
v___x_710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_710_, 0, v___x_709_);
return v___x_710_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__4(void){
_start:
{
lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_711_ = lean_box(1);
v___x_712_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3);
v___x_713_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__3, &l_Lean_Meta_mkSimpAttr___lam__1___closed__3_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__3);
v___x_714_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_714_, 0, v___x_713_);
lean_ctor_set(v___x_714_, 1, v___x_712_);
lean_ctor_set(v___x_714_, 2, v___x_711_);
return v___x_714_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__6(void){
_start:
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; 
v___x_717_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__3, &l_Lean_Meta_mkSimpAttr___lam__1___closed__3_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__3);
v___x_718_ = lean_unsigned_to_nat(0u);
v___x_719_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_719_, 0, v___x_718_);
lean_ctor_set(v___x_719_, 1, v___x_718_);
lean_ctor_set(v___x_719_, 2, v___x_718_);
lean_ctor_set(v___x_719_, 3, v___x_718_);
lean_ctor_set(v___x_719_, 4, v___x_717_);
lean_ctor_set(v___x_719_, 5, v___x_717_);
lean_ctor_set(v___x_719_, 6, v___x_717_);
lean_ctor_set(v___x_719_, 7, v___x_717_);
lean_ctor_set(v___x_719_, 8, v___x_717_);
lean_ctor_set(v___x_719_, 9, v___x_717_);
lean_ctor_set(v___x_719_, 10, v___x_717_);
return v___x_719_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__7(void){
_start:
{
lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_720_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__3, &l_Lean_Meta_mkSimpAttr___lam__1___closed__3_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__3);
v___x_721_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_721_, 0, v___x_720_);
lean_ctor_set(v___x_721_, 1, v___x_720_);
return v___x_721_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__8(void){
_start:
{
lean_object* v___x_722_; lean_object* v___x_723_; lean_object* v___x_724_; 
v___x_722_ = lean_unsigned_to_nat(0u);
v___x_723_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__3, &l_Lean_Meta_mkSimpAttr___lam__1___closed__3_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__3);
v___x_724_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_724_, 0, v___x_723_);
lean_ctor_set(v___x_724_, 1, v___x_723_);
lean_ctor_set(v___x_724_, 2, v___x_722_);
return v___x_724_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__9(void){
_start:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_725_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__5);
v___x_726_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__6, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__6_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__6);
v___x_727_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__8, &l_Lean_Meta_mkSimpAttr___lam__1___closed__8_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__8);
v___x_728_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__7, &l_Lean_Meta_mkSimpAttr___lam__1___closed__7_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__7);
v___x_729_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__3, &l_Lean_Meta_mkSimpAttr___lam__1___closed__3_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__3);
v___x_730_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__2);
v___x_731_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_731_, 0, v___x_730_);
lean_ctor_set(v___x_731_, 1, v___x_729_);
lean_ctor_set(v___x_731_, 2, v___x_728_);
lean_ctor_set(v___x_731_, 3, v___x_729_);
lean_ctor_set(v___x_731_, 4, v___x_729_);
lean_ctor_set(v___x_731_, 5, v___x_729_);
lean_ctor_set(v___x_731_, 6, v___x_727_);
lean_ctor_set(v___x_731_, 7, v___x_726_);
lean_ctor_set(v___x_731_, 8, v___x_725_);
return v___x_731_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__10(void){
_start:
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__3, &l_Lean_Meta_mkSimpAttr___lam__1___closed__3_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__3);
v___x_733_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_733_, 0, v___x_732_);
lean_ctor_set(v___x_733_, 1, v___x_732_);
lean_ctor_set(v___x_733_, 2, v___x_732_);
lean_ctor_set(v___x_733_, 3, v___x_732_);
lean_ctor_set(v___x_733_, 4, v___x_732_);
return v___x_733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSimpAttr___lam__1(lean_object* v___x_734_, lean_object* v_p_735_, lean_object* v_declName_736_, lean_object* v_stx_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
uint8_t v___x_741_; uint8_t v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; uint8_t v_a_756_; lean_object* v___y_761_; lean_object* v___y_764_; uint8_t v___y_765_; 
v___x_741_ = 0;
v___x_742_ = 1;
v___x_743_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__2, &l_Lean_Meta_mkSimpAttr___lam__1___closed__2_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__2);
v___x_744_ = lean_unsigned_to_nat(0u);
v___x_745_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3);
v___x_746_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__4, &l_Lean_Meta_mkSimpAttr___lam__1___closed__4_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__4);
v___x_747_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___lam__1___closed__5));
v___x_748_ = lean_box(0);
lean_inc(v___x_734_);
v___x_749_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_749_, 0, v___x_743_);
lean_ctor_set(v___x_749_, 1, v___x_734_);
lean_ctor_set(v___x_749_, 2, v___x_746_);
lean_ctor_set(v___x_749_, 3, v___x_747_);
lean_ctor_set(v___x_749_, 4, v___x_748_);
lean_ctor_set(v___x_749_, 5, v___x_744_);
lean_ctor_set(v___x_749_, 6, v___x_748_);
lean_ctor_set_uint8(v___x_749_, sizeof(void*)*7, v___x_741_);
lean_ctor_set_uint8(v___x_749_, sizeof(void*)*7 + 1, v___x_741_);
lean_ctor_set_uint8(v___x_749_, sizeof(void*)*7 + 2, v___x_741_);
lean_ctor_set_uint8(v___x_749_, sizeof(void*)*7 + 3, v___x_742_);
v___x_750_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__6, &l_Lean_Meta_mkSimpAttr___lam__1___closed__6_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__6);
v___x_751_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__9, &l_Lean_Meta_mkSimpAttr___lam__1___closed__9_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__9);
v___x_752_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__10, &l_Lean_Meta_mkSimpAttr___lam__1___closed__10_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__10);
v___x_753_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_753_, 0, v___x_750_);
lean_ctor_set(v___x_753_, 1, v___x_751_);
lean_ctor_set(v___x_753_, 2, v___x_734_);
lean_ctor_set(v___x_753_, 3, v___x_745_);
lean_ctor_set(v___x_753_, 4, v___x_752_);
v___x_754_ = lean_st_mk_ref(v___x_753_);
lean_inc(v_declName_736_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_isSimproc___redArg(v_declName_736_, v___y_739_);
v___y_764_ = _res.v0;
v___y_765_ = _res.v1;
}
if (v___y_765_ == 0)
{
uint8_t v___x_766_; 
v___x_766_ = lean_unbox(v___y_764_);
lean_dec(v___y_764_);
if (v___x_766_ == 0)
{
lean_object* v___y_767_; uint8_t v___y_768_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_isBuiltinSimproc___redArg(v_declName_736_, v___y_739_);
v___y_767_ = _res.v0;
v___y_768_ = _res.v1;
}
if (v___y_768_ == 0)
{
uint8_t v___x_769_; 
v___x_769_ = lean_unbox(v___y_767_);
if (v___x_769_ == 0)
{
lean_object* v___y_770_; uint8_t v___y_771_; 
lean_inc(v_declName_736_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0(v_declName_736_, v___x_749_, v___x_754_, v___y_738_, v___y_739_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
if (v___y_771_ == 0)
{
lean_object* v___x_772_; lean_object* v___y_773_; uint8_t v___y_774_; 
v___x_772_ = l_Lean_ConstantInfo_type(v___y_770_);
lean_dec(v___y_770_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_772_, v___x_749_, v___x_754_, v___y_738_, v___y_739_);
v___y_773_ = _res.v0;
v___y_774_ = _res.v1;
}
if (v___y_774_ == 0)
{
uint8_t v___x_775_; 
v___x_775_ = lean_unbox(v___y_773_);
if (v___x_775_ == 0)
{
lean_object* v___x_776_; uint8_t v___x_777_; 
lean_dec(v___y_773_);
lean_dec(v___y_767_);
lean_dec_ref_known(v___x_749_, 7);
v___x_776_ = lean_apply_1(v_p_735_, v_declName_736_);
v___x_777_ = lean_unbox(v___x_776_);
v_a_756_ = v___x_777_;
goto v___jp_755_;
}
else
{
lean_object* v___x_778_; lean_object* v___x_779_; uint8_t v___x_780_; 
v___x_778_ = lean_unsigned_to_nat(2u);
v___x_779_ = l_Lean_Syntax_getArg(v_stx_737_, v___x_778_);
v___x_780_ = l_Lean_Syntax_isNone(v___x_779_);
lean_dec(v___x_779_);
if (v___x_780_ == 0)
{
uint8_t v___x_781_; lean_object* v___x_782_; 
lean_dec(v___y_767_);
v___x_781_ = lean_unbox(v___y_773_);
lean_dec(v___y_773_);
{
struct lean_results_1 _res = l_Lean_Meta_isSimpTheoremFromConstGuardedBy(v_p_735_, v_declName_736_, v___x_781_, v___x_749_, v___x_754_, v___y_738_, v___y_739_);
v___x_782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_782_, 0, _res.v0);
}
lean_dec_ref_known(v___x_749_, 7);
v___y_761_ = v___x_782_;
goto v___jp_760_;
}
else
{
uint8_t v___x_783_; lean_object* v___x_784_; 
lean_dec(v___y_773_);
v___x_783_ = lean_unbox(v___y_767_);
lean_dec(v___y_767_);
{
struct lean_results_1 _res = l_Lean_Meta_isSimpTheoremFromConstGuardedBy(v_p_735_, v_declName_736_, v___x_783_, v___x_749_, v___x_754_, v___y_738_, v___y_739_);
v___x_784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_784_, 0, _res.v0);
}
lean_dec_ref_known(v___x_749_, 7);
v___y_761_ = v___x_784_;
goto v___jp_760_;
}
}
}
else
{
lean_dec(v___y_767_);
lean_dec(v___x_754_);
lean_dec_ref_known(v___x_749_, 7);
lean_dec(v_declName_736_);
lean_dec_ref(v_p_735_);
struct lean_results_1 _res = {v___y_773_, v___y_774_};
return _res;
}
}
else
{
uint8_t v_tag_785_; 
lean_dec(v___y_767_);
lean_dec(v___x_754_);
lean_dec_ref_known(v___x_749_, 7);
lean_dec(v_declName_736_);
lean_dec_ref(v_p_735_);
v_tag_785_ = 1;
struct lean_results_1 _res = {v___y_770_, v_tag_785_};
return _res;
}
}
else
{
lean_dec(v___y_767_);
lean_dec_ref_known(v___x_749_, 7);
lean_dec(v_declName_736_);
lean_dec_ref(v_p_735_);
v_a_756_ = v___x_741_;
goto v___jp_755_;
}
}
else
{
lean_dec(v___x_754_);
lean_dec_ref_known(v___x_749_, 7);
lean_dec(v_declName_736_);
lean_dec_ref(v_p_735_);
struct lean_results_1 _res = {v___y_767_, v___y_768_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_749_, 7);
lean_dec(v_declName_736_);
lean_dec_ref(v_p_735_);
v_a_756_ = v___x_741_;
goto v___jp_755_;
}
}
else
{
lean_dec(v___x_754_);
lean_dec_ref_known(v___x_749_, 7);
lean_dec(v_declName_736_);
lean_dec_ref(v_p_735_);
struct lean_results_1 _res = {v___y_764_, v___y_765_};
return _res;
}
v___jp_755_:
{
lean_object* v___x_757_; uint8_t v_tag_758_; lean_object* v___x_759_; 
v___x_757_ = lean_st_ref_get(v___x_754_);
lean_dec(v___x_754_);
lean_dec(v___x_757_);
v_tag_758_ = 0;
v___x_759_ = lean_box(v_a_756_);
struct lean_results_1 _res = {v___x_759_, v_tag_758_};
return _res;
}
v___jp_760_:
{
if (lean_ptr_tag(v___y_761_) == 0)
{
lean_object* v_a_762_; uint8_t v___x_763_; 
v_a_762_ = lean_ctor_get(v___y_761_, 0);
lean_inc(v_a_762_);
lean_dec_ref_known(v___y_761_, 1);
v___x_763_ = lean_unbox(v_a_762_);
lean_dec(v_a_762_);
v_a_756_ = v___x_763_;
goto v___jp_755_;
}
else
{
lean_dec(v___x_754_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_761_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_761_);
lean_dec_ref(v___y_761_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__1___boxed(lean_object* v___x_786_, lean_object* v_p_787_, lean_object* v_declName_788_, lean_object* v_stx_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_){
_start:
{
lean_object* v_res_793_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkSimpAttr___lam__1(v___x_786_, v_p_787_, v_declName_788_, v_stx_789_, v___y_790_, v___y_791_);
v_res_793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_793_, 0, _res.v0);
}
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
lean_dec(v_stx_789_);
return v_res_793_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getAsyncConstInfo___at___00Lean_Meta_mkSimpAttr_spec__1(lean_object* v_constName_794_, uint8_t v_skipRealize_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_){
_start:
{
lean_object* v___x_801_; lean_object* v_env_802_; lean_object* v___x_803_; 
v___x_801_ = lean_st_ref_get(v___y_799_);
v_env_802_ = lean_ctor_get(v___x_801_, 0);
lean_inc_ref(v_env_802_);
lean_dec(v___x_801_);
v___x_803_ = l_Lean_Environment_findAsync_x3f(v_env_802_, v_constName_794_, v_skipRealize_795_);
lean_dec_ref(v_env_802_);
if (!lean_is_scalar(v___x_803_))
{
lean_object* v_val_806_; uint8_t v_tag_807_; 
lean_dec(v_constName_794_);
v_val_806_ = lean_ctor_get(v___x_803_, 0);
lean_inc(v_val_806_);
lean_dec_ref_known(v___x_803_, 1);
v_tag_807_ = 0;
struct lean_results_1 _res = {v_val_806_, v_tag_807_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0___redArg(v_constName_794_, v___y_796_, v___y_797_, v___y_798_, v___y_799_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getAsyncConstInfo___at___00Lean_Meta_mkSimpAttr_spec__1___boxed(lean_object* v_constName_808_, lean_object* v_skipRealize_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_){
_start:
{
uint8_t v_skipRealize_boxed_815_; lean_object* v_res_816_; 
v_skipRealize_boxed_815_ = lean_unbox(v_skipRealize_809_);
{
struct lean_results_1 _res = l_Lean_getAsyncConstInfo___at___00Lean_Meta_mkSimpAttr_spec__1(v_constName_808_, v_skipRealize_boxed_815_, v___y_810_, v___y_811_, v___y_812_, v___y_813_);
v_res_816_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_816_, 0, _res.v0);
}
lean_dec(v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
return v_res_816_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__2___closed__1(void){
_start:
{
lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_818_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___lam__2___closed__0));
v___x_819_ = l_Lean_stringToMessageData(v___x_818_);
return v___x_819_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__2___closed__3(void){
_start:
{
lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_821_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___lam__2___closed__2));
v___x_822_ = l_Lean_stringToMessageData(v___x_821_);
return v___x_822_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__2___closed__5(void){
_start:
{
lean_object* v___x_824_; lean_object* v___x_825_; 
v___x_824_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___lam__2___closed__4));
v___x_825_ = l_Lean_stringToMessageData(v___x_824_);
return v___x_825_;
}
}
static lean_object* _init_l_Lean_Meta_mkSimpAttr___lam__2___closed__6(void){
_start:
{
lean_object* v___x_826_; lean_object* v___x_827_; 
v___x_826_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__2___closed__5, &l_Lean_Meta_mkSimpAttr___lam__2___closed__5_once, _init_l_Lean_Meta_mkSimpAttr___lam__2___closed__5);
v___x_827_ = l_Lean_MessageData_note(v___x_826_);
return v___x_827_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSimpAttr___lam__2(lean_object* v_attrName_834_, lean_object* v___x_835_, lean_object* v_ext_836_, lean_object* v_declName_837_, lean_object* v_stx_838_, uint8_t v_attrKind_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
lean_object* v___y_847_; uint8_t v___y_848_; 
lean_inc(v_declName_837_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_isSimproc___redArg(v_declName_837_, v___y_841_);
v___y_847_ = _res.v0;
v___y_848_ = _res.v1;
}
if (v___y_848_ == 0)
{
uint8_t v___x_849_; 
v___x_849_ = lean_unbox(v___y_847_);
lean_dec(v___y_847_);
if (v___x_849_ == 0)
{
lean_object* v___y_850_; uint8_t v___y_851_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_isBuiltinSimproc___redArg(v_declName_837_, v___y_841_);
v___y_850_ = _res.v0;
v___y_851_ = _res.v1;
}
if (v___y_851_ == 0)
{
uint8_t v___x_852_; 
v___x_852_ = lean_unbox(v___y_850_);
if (v___x_852_ == 0)
{
uint8_t v___x_853_; uint8_t v___x_854_; uint8_t v___x_855_; uint8_t v___x_856_; lean_object* v___x_857_; uint8_t v___x_858_; uint8_t v___x_859_; uint8_t v___x_860_; uint8_t v___x_861_; uint8_t v___x_862_; uint8_t v___x_863_; uint8_t v___x_864_; uint64_t v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; uint8_t v___x_873_; uint8_t v___x_874_; uint8_t v___x_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___y_886_; uint8_t v___x_887_; lean_object* v___y_888_; uint8_t v___y_889_; 
lean_dec(v_attrName_834_);
v___x_853_ = 1;
v___x_854_ = 1;
v___x_855_ = 0;
v___x_856_ = 2;
v___x_857_ = lean_alloc_ctor(0, 0, 21);
v___x_858_ = lean_unbox(v___y_850_);
lean_ctor_set_uint8(v___x_857_, 0, v___x_858_);
v___x_859_ = lean_unbox(v___y_850_);
lean_ctor_set_uint8(v___x_857_, 1, v___x_859_);
v___x_860_ = lean_unbox(v___y_850_);
lean_ctor_set_uint8(v___x_857_, 2, v___x_860_);
v___x_861_ = lean_unbox(v___y_850_);
lean_ctor_set_uint8(v___x_857_, 3, v___x_861_);
v___x_862_ = lean_unbox(v___y_850_);
lean_ctor_set_uint8(v___x_857_, 4, v___x_862_);
lean_ctor_set_uint8(v___x_857_, 5, v___x_853_);
lean_ctor_set_uint8(v___x_857_, 6, v___x_853_);
v___x_863_ = lean_unbox(v___y_850_);
lean_ctor_set_uint8(v___x_857_, 7, v___x_863_);
lean_ctor_set_uint8(v___x_857_, 8, v___x_853_);
lean_ctor_set_uint8(v___x_857_, 9, v___x_854_);
lean_ctor_set_uint8(v___x_857_, 10, v___x_855_);
lean_ctor_set_uint8(v___x_857_, 11, v___x_853_);
lean_ctor_set_uint8(v___x_857_, 12, v___x_853_);
lean_ctor_set_uint8(v___x_857_, 13, v___x_853_);
lean_ctor_set_uint8(v___x_857_, 14, v___x_856_);
lean_ctor_set_uint8(v___x_857_, 15, v___x_853_);
lean_ctor_set_uint8(v___x_857_, 16, v___x_853_);
lean_ctor_set_uint8(v___x_857_, 17, v___x_853_);
lean_ctor_set_uint8(v___x_857_, 18, v___x_853_);
v___x_864_ = lean_unbox(v___y_850_);
lean_ctor_set_uint8(v___x_857_, 19, v___x_864_);
lean_ctor_set_uint8(v___x_857_, 20, v___x_853_);
v___x_865_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_857_);
v___x_866_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_866_, 0, v___x_857_);
lean_ctor_set_uint64(v___x_866_, sizeof(void*)*1, v___x_865_);
v___x_867_ = lean_unsigned_to_nat(0u);
v___x_868_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__3);
v___x_869_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__4, &l_Lean_Meta_mkSimpAttr___lam__1___closed__4_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__4);
v___x_870_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___lam__1___closed__5));
v___x_871_ = lean_box(0);
lean_inc(v___x_835_);
v___x_872_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_872_, 0, v___x_866_);
lean_ctor_set(v___x_872_, 1, v___x_835_);
lean_ctor_set(v___x_872_, 2, v___x_869_);
lean_ctor_set(v___x_872_, 3, v___x_870_);
lean_ctor_set(v___x_872_, 4, v___x_871_);
lean_ctor_set(v___x_872_, 5, v___x_867_);
lean_ctor_set(v___x_872_, 6, v___x_871_);
v___x_873_ = lean_unbox(v___y_850_);
lean_ctor_set_uint8(v___x_872_, sizeof(void*)*7, v___x_873_);
v___x_874_ = lean_unbox(v___y_850_);
lean_ctor_set_uint8(v___x_872_, sizeof(void*)*7 + 1, v___x_874_);
v___x_875_ = lean_unbox(v___y_850_);
lean_ctor_set_uint8(v___x_872_, sizeof(void*)*7 + 2, v___x_875_);
lean_ctor_set_uint8(v___x_872_, sizeof(void*)*7 + 3, v___x_853_);
v___x_876_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__6, &l_Lean_Meta_mkSimpAttr___lam__1___closed__6_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__6);
v___x_877_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__9, &l_Lean_Meta_mkSimpAttr___lam__1___closed__9_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__9);
v___x_878_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__1___closed__10, &l_Lean_Meta_mkSimpAttr___lam__1___closed__10_once, _init_l_Lean_Meta_mkSimpAttr___lam__1___closed__10);
v___x_879_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_879_, 0, v___x_876_);
lean_ctor_set(v___x_879_, 1, v___x_877_);
lean_ctor_set(v___x_879_, 2, v___x_835_);
lean_ctor_set(v___x_879_, 3, v___x_868_);
lean_ctor_set(v___x_879_, 4, v___x_878_);
v___x_880_ = lean_box(0);
v___x_881_ = lean_st_mk_ref(v___x_879_);
v___x_887_ = lean_unbox(v___y_850_);
lean_inc(v_declName_837_);
{
struct lean_results_1 _res = l_Lean_getAsyncConstInfo___at___00Lean_Meta_mkSimpAttr_spec__1(v_declName_837_, v___x_887_, v___x_872_, v___x_881_, v___y_840_, v___y_841_);
v___y_888_ = _res.v0;
v___y_889_ = _res.v1;
}
if (v___y_889_ == 0)
{
uint8_t v___y_891_; uint8_t v___y_892_; uint8_t v___y_920_; lean_object* v___x_925_; lean_object* v___x_926_; uint8_t v___x_927_; 
v___x_925_ = lean_unsigned_to_nat(1u);
v___x_926_ = l_Lean_Syntax_getArg(v_stx_838_, v___x_925_);
v___x_927_ = l_Lean_Syntax_isNone(v___x_926_);
if (v___x_927_ == 0)
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; uint8_t v___x_931_; 
v___x_928_ = l_Lean_Syntax_getArg(v___x_926_, v___x_867_);
lean_dec(v___x_926_);
v___x_929_ = l_Lean_Syntax_getKind(v___x_928_);
v___x_930_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___lam__2___closed__8));
v___x_931_ = lean_name_eq(v___x_929_, v___x_930_);
lean_dec(v___x_929_);
v___y_920_ = v___x_931_;
goto v___jp_919_;
}
else
{
lean_dec(v___x_926_);
v___y_920_ = v___x_853_;
goto v___jp_919_;
}
v___jp_890_:
{
lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___y_895_; uint8_t v___y_896_; 
v___x_893_ = lean_unsigned_to_nat(3u);
v___x_894_ = l_Lean_Syntax_getArg(v_stx_838_, v___x_893_);
lean_dec(v_stx_838_);
{
struct lean_results_1 _res = l_Lean_getAttrParamOptPrio(v___x_894_, v___y_840_, v___y_841_);
v___y_895_ = _res.v0;
v___y_896_ = _res.v1;
}
if (v___y_896_ == 0)
{
lean_object* v_sig_897_; lean_object* v___x_898_; lean_object* v_type_899_; lean_object* v___y_900_; uint8_t v___y_901_; 
v_sig_897_ = lean_ctor_get(v___y_888_, 1);
lean_inc_ref(v_sig_897_);
lean_dec(v___y_888_);
v___x_898_ = lean_task_get_own(v_sig_897_);
v_type_899_ = lean_ctor_get(v___x_898_, 2);
lean_inc_ref(v_type_899_);
lean_dec(v___x_898_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_899_, v___x_872_, v___x_881_, v___y_840_, v___y_841_);
v___y_900_ = _res.v0;
v___y_901_ = _res.v1;
}
if (v___y_901_ == 0)
{
uint8_t v___x_902_; 
v___x_902_ = lean_unbox(v___y_900_);
lean_dec(v___y_900_);
if (v___x_902_ == 0)
{
lean_object* v___y_903_; uint8_t v___y_904_; 
lean_inc(v_declName_837_);
{
struct lean_results_1 _res = l_Lean_Meta_addDeclToUnfold(v_ext_836_, v_declName_837_, v___y_891_, v___y_892_, v___y_895_, v_attrKind_839_, v___x_872_, v___x_881_, v___y_840_, v___y_841_);
v___y_903_ = _res.v0;
v___y_904_ = _res.v1;
}
if (v___y_904_ == 0)
{
uint8_t v___x_905_; 
v___x_905_ = lean_unbox(v___y_903_);
lean_dec(v___y_903_);
if (v___x_905_ == 0)
{
lean_object* v___x_906_; uint8_t v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; 
v___x_906_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__2___closed__1, &l_Lean_Meta_mkSimpAttr___lam__2___closed__1_once, _init_l_Lean_Meta_mkSimpAttr___lam__2___closed__1);
v___x_907_ = lean_unbox(v___y_850_);
lean_dec(v___y_850_);
v___x_908_ = l_Lean_MessageData_ofConstName(v_declName_837_, v___x_907_);
v___x_909_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_909_, 0, v___x_906_);
lean_ctor_set(v___x_909_, 1, v___x_908_);
v___x_910_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__2___closed__3, &l_Lean_Meta_mkSimpAttr___lam__2___closed__3_once, _init_l_Lean_Meta_mkSimpAttr___lam__2___closed__3);
v___x_911_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_911_, 0, v___x_909_);
lean_ctor_set(v___x_911_, 1, v___x_910_);
v___x_912_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___lam__2___closed__6, &l_Lean_Meta_mkSimpAttr___lam__2___closed__6_once, _init_l_Lean_Meta_mkSimpAttr___lam__2___closed__6);
v___x_913_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_913_, 0, v___x_911_);
lean_ctor_set(v___x_913_, 1, v___x_912_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_addDeclToUnfold_spec__3___redArg(v___x_913_, v___x_872_, v___x_881_, v___y_840_, v___y_841_);
v___x_914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_914_, 0, _res.v0);
}
lean_dec_ref_known(v___x_872_, 7);
v___y_886_ = v___x_914_;
goto v___jp_885_;
}
else
{
lean_dec_ref_known(v___x_872_, 7);
lean_dec(v___y_850_);
lean_dec(v_declName_837_);
goto v___jp_882_;
}
}
else
{
uint8_t v_tag_915_; 
lean_dec(v___x_881_);
lean_dec_ref_known(v___x_872_, 7);
lean_dec(v___y_850_);
lean_dec(v_declName_837_);
v_tag_915_ = 1;
struct lean_results_1 _res = {v___y_903_, v_tag_915_};
return _res;
}
}
else
{
lean_object* v___x_916_; 
lean_dec(v___y_850_);
{
struct lean_results_1 _res = l_Lean_Meta_addSimpTheorem(v_ext_836_, v_declName_837_, v___y_891_, v___y_892_, v_attrKind_839_, v___y_895_, v___x_872_, v___x_881_, v___y_840_, v___y_841_);
v___x_916_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_916_, 0, _res.v0);
}
lean_dec_ref_known(v___x_872_, 7);
v___y_886_ = v___x_916_;
goto v___jp_885_;
}
}
else
{
uint8_t v_tag_917_; 
lean_dec(v___y_895_);
lean_dec(v___x_881_);
lean_dec_ref_known(v___x_872_, 7);
lean_dec(v___y_850_);
lean_dec(v_declName_837_);
lean_dec_ref(v_ext_836_);
v_tag_917_ = 1;
struct lean_results_1 _res = {v___y_900_, v_tag_917_};
return _res;
}
}
else
{
uint8_t v_tag_918_; 
lean_dec(v___y_888_);
lean_dec(v___x_881_);
lean_dec_ref_known(v___x_872_, 7);
lean_dec(v___y_850_);
lean_dec(v_declName_837_);
lean_dec_ref(v_ext_836_);
v_tag_918_ = 1;
struct lean_results_1 _res = {v___y_895_, v_tag_918_};
return _res;
}
}
v___jp_919_:
{
lean_object* v___x_921_; lean_object* v___x_922_; uint8_t v___x_923_; 
v___x_921_ = lean_unsigned_to_nat(2u);
v___x_922_ = l_Lean_Syntax_getArg(v_stx_838_, v___x_921_);
v___x_923_ = l_Lean_Syntax_isNone(v___x_922_);
lean_dec(v___x_922_);
if (v___x_923_ == 0)
{
v___y_891_ = v___y_920_;
v___y_892_ = v___x_853_;
goto v___jp_890_;
}
else
{
uint8_t v___x_924_; 
v___x_924_ = lean_unbox(v___y_850_);
v___y_891_ = v___y_920_;
v___y_892_ = v___x_924_;
goto v___jp_890_;
}
}
}
else
{
uint8_t v_tag_932_; 
lean_dec(v___x_881_);
lean_dec_ref_known(v___x_872_, 7);
lean_dec(v___y_850_);
lean_dec(v_stx_838_);
lean_dec(v_declName_837_);
lean_dec_ref(v_ext_836_);
v_tag_932_ = 1;
struct lean_results_1 _res = {v___y_888_, v_tag_932_};
return _res;
}
v___jp_882_:
{
lean_object* v___x_883_; uint8_t v_tag_884_; 
v___x_883_ = lean_st_ref_get(v___x_881_);
lean_dec(v___x_881_);
lean_dec(v___x_883_);
v_tag_884_ = 0;
struct lean_results_1 _res = {v___x_880_, v_tag_884_};
return _res;
}
v___jp_885_:
{
if (lean_ptr_tag(v___y_886_) == 0)
{
lean_dec_ref_known(v___y_886_, 1);
goto v___jp_882_;
}
else
{
lean_dec(v___x_881_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_886_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_886_);
lean_dec_ref(v___y_886_);
return _res;
}
}
}
else
{
lean_dec(v___y_850_);
lean_dec_ref(v_ext_836_);
lean_dec(v___x_835_);
goto v___jp_843_;
}
}
else
{
uint8_t v_tag_933_; 
lean_dec(v_stx_838_);
lean_dec(v_declName_837_);
lean_dec_ref(v_ext_836_);
lean_dec(v___x_835_);
lean_dec(v_attrName_834_);
v_tag_933_ = 1;
struct lean_results_1 _res = {v___y_850_, v_tag_933_};
return _res;
}
}
else
{
lean_dec_ref(v_ext_836_);
lean_dec(v___x_835_);
goto v___jp_843_;
}
}
else
{
uint8_t v_tag_934_; 
lean_dec(v_stx_838_);
lean_dec(v_declName_837_);
lean_dec_ref(v_ext_836_);
lean_dec(v___x_835_);
lean_dec(v_attrName_834_);
v_tag_934_ = 1;
struct lean_results_1 _res = {v___y_847_, v_tag_934_};
return _res;
}
v___jp_843_:
{
lean_object* v___x_844_; 
v___x_844_ = l_Lean_Meta_Simp_simpAttrNameToSimprocAttrName(v_attrName_834_);
return l_Lean_Attribute_add(v_declName_837_, v___x_844_, v_stx_838_, v_attrKind_839_, v___y_840_, v___y_841_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__2___boxed(lean_object* v_attrName_935_, lean_object* v___x_936_, lean_object* v_ext_937_, lean_object* v_declName_938_, lean_object* v_stx_939_, lean_object* v_attrKind_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_){
_start:
{
uint8_t v_attrKind_boxed_944_; lean_object* v_res_945_; 
v_attrKind_boxed_944_ = lean_unbox(v_attrKind_940_);
{
struct lean_results_1 _res = l_Lean_Meta_mkSimpAttr___lam__2(v_attrName_935_, v___x_936_, v_ext_937_, v_declName_938_, v_stx_939_, v_attrKind_boxed_944_, v___y_941_, v___y_942_);
v_res_945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_945_, 0, _res.v0);
}
lean_dec(v___y_942_);
lean_dec_ref(v___y_941_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__3(lean_object* v_a_946_, lean_object* v_x_947_){
_start:
{
lean_inc_ref(v_a_946_);
return v_a_946_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__3___boxed(lean_object* v_a_948_, lean_object* v_x_949_){
_start:
{
lean_object* v_res_950_; 
v_res_950_ = l_Lean_Meta_mkSimpAttr___lam__3(v_a_948_, v_x_949_);
lean_dec_ref(v_x_949_);
lean_dec_ref(v_a_948_);
return v_res_950_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10___redArg(lean_object* v_keys_951_, lean_object* v_k_952_, uint8_t v_miss_953_, size_t v_i_954_){
_start:
{
size_t v___x_955_; uint8_t v___x_956_; 
v___x_955_ = lean_array_size(v_keys_951_);
v___x_956_ = lean_usize_dec_lt(v_i_954_, v___x_955_);
if (v___x_956_ == 0)
{
return v_miss_953_;
}
else
{
lean_object* v_key_957_; uint8_t v___x_958_; 
v_key_957_ = lean_array_uget_borrowed(v_keys_951_, v_i_954_);
v___x_958_ = lean_name_eq(v_k_952_, v_key_957_);
if (v___x_958_ == 0)
{
size_t v___x_959_; size_t v___x_960_; 
v___x_959_ = ((size_t)1ULL);
v___x_960_ = lean_usize_add(v_i_954_, v___x_959_);
v_i_954_ = v___x_960_;
goto _start;
}
else
{
return v___x_958_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10___redArg___boxed(lean_object* v_keys_962_, lean_object* v_k_963_, lean_object* v_miss_964_, lean_object* v_i_965_){
_start:
{
uint8_t v_miss_boxed_966_; size_t v_i_boxed_967_; uint8_t v_res_968_; lean_object* v_r_969_; 
v_miss_boxed_966_ = lean_unbox(v_miss_964_);
v_i_boxed_967_ = lean_unbox_usize(v_i_965_);
lean_dec(v_i_965_);
v_res_968_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10___redArg(v_keys_962_, v_k_963_, v_miss_boxed_966_, v_i_boxed_967_);
lean_dec(v_k_963_);
lean_dec_ref(v_keys_962_);
v_r_969_ = lean_box(v_res_968_);
return v_r_969_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7___redArg(lean_object* v_x_970_, size_t v_x_971_, lean_object* v_x_972_){
_start:
{
if (lean_ptr_tag(v_x_970_) == 0)
{
lean_object* v_es_973_; lean_object* v___x_974_; size_t v___x_975_; size_t v___x_976_; lean_object* v_j_977_; lean_object* v___x_978_; 
v_es_973_ = lean_ctor_get(v_x_970_, 0);
v___x_974_ = lean_box(2);
v___x_975_ = ((size_t)31ULL);
v___x_976_ = lean_usize_land(v_x_971_, v___x_975_);
v_j_977_ = lean_usize_to_nat(v___x_976_);
v___x_978_ = lean_array_get_borrowed(v___x_974_, v_es_973_, v_j_977_);
lean_dec(v_j_977_);
switch(lean_obj_tag(v___x_978_))
{
case 0:
{
lean_object* v_key_979_; uint8_t v___x_980_; 
v_key_979_ = lean_ctor_get(v___x_978_, 0);
v___x_980_ = lean_name_eq(v_x_972_, v_key_979_);
return v___x_980_;
}
case 1:
{
lean_object* v_node_981_; size_t v___x_982_; size_t v___x_983_; 
v_node_981_ = lean_ctor_get(v___x_978_, 0);
v___x_982_ = ((size_t)5ULL);
v___x_983_ = lean_usize_shift_right(v_x_971_, v___x_982_);
v_x_970_ = v_node_981_;
v_x_971_ = v___x_983_;
goto _start;
}
case 2:
{
uint8_t v___x_985_; 
v___x_985_ = 0;
return v___x_985_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_986_; uint8_t v___x_987_; size_t v_i_988_; uint8_t v___x_989_; 
v_ks_986_ = lean_ctor_get(v_x_970_, 0);
v___x_987_ = 0;
v_i_988_ = ((size_t)0ULL);
v___x_989_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10___redArg(v_ks_986_, v_x_972_, v___x_987_, v_i_988_);
return v___x_989_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_x_990_, lean_object* v_x_991_, lean_object* v_x_992_){
_start:
{
size_t v_x_9438__boxed_993_; uint8_t v_res_994_; lean_object* v_r_995_; 
v_x_9438__boxed_993_ = lean_unbox_usize(v_x_991_);
lean_dec(v_x_991_);
v_res_994_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7___redArg(v_x_990_, v_x_9438__boxed_993_, v_x_992_);
lean_dec(v_x_992_);
lean_dec_ref(v_x_990_);
v_r_995_ = lean_box(v_res_994_);
return v_r_995_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4___redArg(lean_object* v_x_996_, lean_object* v_x_997_){
_start:
{
uint64_t v___y_999_; 
if (lean_obj_tag(v_x_997_) == 0)
{
uint64_t v___x_1002_; 
v___x_1002_ = 1723ULL;
v___y_999_ = v___x_1002_;
goto v___jp_998_;
}
else
{
uint64_t v_hash_1003_; 
v_hash_1003_ = lean_ctor_get_uint64(v_x_997_, sizeof(void*)*2);
v___y_999_ = v_hash_1003_;
goto v___jp_998_;
}
v___jp_998_:
{
size_t v___x_1000_; uint8_t v___x_1001_; 
v___x_1000_ = lean_uint64_to_usize(v___y_999_);
v___x_1001_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7___redArg(v_x_996_, v___x_1000_, v_x_997_);
return v___x_1001_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4___redArg___boxed(lean_object* v_x_1004_, lean_object* v_x_1005_){
_start:
{
uint8_t v_res_1006_; lean_object* v_r_1007_; 
v_res_1006_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4___redArg(v_x_1004_, v_x_1005_);
lean_dec(v_x_1005_);
lean_dec_ref(v_x_1004_);
v_r_1007_ = lean_box(v_res_1006_);
return v_r_1007_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__12(lean_object* v_opts_1008_, lean_object* v_opt_1009_){
_start:
{
lean_object* v_name_1010_; lean_object* v_defValue_1011_; lean_object* v_map_1012_; lean_object* v___x_1013_; 
v_name_1010_ = lean_ctor_get(v_opt_1009_, 0);
v_defValue_1011_ = lean_ctor_get(v_opt_1009_, 1);
v_map_1012_ = lean_ctor_get(v_opts_1008_, 0);
v___x_1013_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1012_, v_name_1010_);
if (!lean_is_scalar(v___x_1013_))
{
lean_object* v_val_1015_; 
v_val_1015_ = lean_ctor_get(v___x_1013_, 0);
lean_inc(v_val_1015_);
lean_dec_ref_known(v___x_1013_, 1);
if (lean_obj_tag(v_val_1015_) == 1)
{
uint8_t v_v_1016_; 
v_v_1016_ = lean_ctor_get_uint8(v_val_1015_, 0);
lean_dec_ref_known(v_val_1015_, 0);
return v_v_1016_;
}
else
{
uint8_t v___x_1017_; 
lean_dec(v_val_1015_);
v___x_1017_ = lean_unbox(v_defValue_1011_);
return v___x_1017_;
}
}
else
{
uint8_t v___x_1014_; 
v___x_1014_ = lean_unbox(v_defValue_1011_);
return v___x_1014_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__12___boxed(lean_object* v_opts_1018_, lean_object* v_opt_1019_){
_start:
{
uint8_t v_res_1020_; lean_object* v_r_1021_; 
v_res_1020_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__12(v_opts_1018_, v_opt_1019_);
lean_dec_ref(v_opt_1019_);
lean_dec_ref(v_opts_1018_);
v_r_1021_ = lean_box(v_res_1020_);
return v_r_1021_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__11(lean_object* v_msgData_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
lean_object* v___x_1026_; lean_object* v_toCold_1027_; lean_object* v_env_1028_; lean_object* v_options_1029_; uint8_t v___x_1030_; lean_object* v_env_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; uint8_t v_tag_1038_; 
v___x_1026_ = lean_st_ref_get(v___y_1024_);
v_toCold_1027_ = lean_ctor_get(v___y_1023_, 0);
v_env_1028_ = lean_ctor_get(v___x_1026_, 0);
lean_inc_ref(v_env_1028_);
lean_dec(v___x_1026_);
v_options_1029_ = lean_ctor_get(v_toCold_1027_, 2);
v___x_1030_ = 0;
v_env_1031_ = l_Lean_Environment_setRecordingDeps(v_env_1028_, v___x_1030_);
v___x_1032_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__1);
v___x_1033_ = lean_unsigned_to_nat(32u);
v___x_1034_ = lean_mk_empty_array_with_capacity(v___x_1033_);
lean_dec_ref(v___x_1034_);
v___x_1035_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg___closed__4);
lean_inc_ref(v_options_1029_);
v___x_1036_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1036_, 0, v_env_1031_);
lean_ctor_set(v___x_1036_, 1, v___x_1032_);
lean_ctor_set(v___x_1036_, 2, v___x_1035_);
lean_ctor_set(v___x_1036_, 3, v_options_1029_);
v___x_1037_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1037_, 0, v___x_1036_);
lean_ctor_set(v___x_1037_, 1, v_msgData_1022_);
v_tag_1038_ = 0;
struct lean_results_1 _res = {v___x_1037_, v_tag_1038_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__11___boxed(lean_object* v_msgData_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_){
_start:
{
lean_object* v_res_1043_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__11(v_msgData_1039_, v___y_1040_, v___y_1041_);
v_res_1043_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1043_, 0, _res.v0);
}
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
return v_res_1043_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0(uint8_t v_suppressElabErrors_1051_, lean_object* v_x_1052_){
_start:
{
if (lean_obj_tag(v_x_1052_) == 1)
{
lean_object* v_pre_1053_; 
v_pre_1053_ = lean_ctor_get(v_x_1052_, 0);
switch(lean_obj_tag(v_pre_1053_))
{
case 1:
{
lean_object* v_pre_1054_; 
v_pre_1054_ = lean_ctor_get(v_pre_1053_, 0);
switch(lean_obj_tag(v_pre_1054_))
{
case 0:
{
lean_object* v_str_1055_; lean_object* v_str_1056_; lean_object* v___x_1057_; uint8_t v___x_1058_; 
v_str_1055_ = lean_ctor_get(v_x_1052_, 1);
v_str_1056_ = lean_ctor_get(v_pre_1053_, 1);
v___x_1057_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__0));
v___x_1058_ = lean_string_dec_eq(v_str_1056_, v___x_1057_);
if (v___x_1058_ == 0)
{
lean_object* v___x_1059_; uint8_t v___x_1060_; 
v___x_1059_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___auto__1___closed__2));
v___x_1060_ = lean_string_dec_eq(v_str_1056_, v___x_1059_);
if (v___x_1060_ == 0)
{
return v___x_1060_;
}
else
{
lean_object* v___x_1061_; uint8_t v___x_1062_; 
v___x_1061_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__1));
v___x_1062_ = lean_string_dec_eq(v_str_1055_, v___x_1061_);
if (v___x_1062_ == 0)
{
return v___x_1062_;
}
else
{
return v_suppressElabErrors_1051_;
}
}
}
else
{
lean_object* v___x_1063_; uint8_t v___x_1064_; 
v___x_1063_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__2));
v___x_1064_ = lean_string_dec_eq(v_str_1055_, v___x_1063_);
if (v___x_1064_ == 0)
{
return v___x_1064_;
}
else
{
return v_suppressElabErrors_1051_;
}
}
}
case 1:
{
lean_object* v_pre_1065_; 
v_pre_1065_ = lean_ctor_get(v_pre_1054_, 0);
if (lean_obj_tag(v_pre_1065_) == 0)
{
lean_object* v_str_1066_; lean_object* v_str_1067_; lean_object* v_str_1068_; lean_object* v___x_1069_; uint8_t v___x_1070_; 
v_str_1066_ = lean_ctor_get(v_x_1052_, 1);
v_str_1067_ = lean_ctor_get(v_pre_1053_, 1);
v_str_1068_ = lean_ctor_get(v_pre_1054_, 1);
v___x_1069_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__3));
v___x_1070_ = lean_string_dec_eq(v_str_1068_, v___x_1069_);
if (v___x_1070_ == 0)
{
return v___x_1070_;
}
else
{
lean_object* v___x_1071_; uint8_t v___x_1072_; 
v___x_1071_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__4));
v___x_1072_ = lean_string_dec_eq(v_str_1067_, v___x_1071_);
if (v___x_1072_ == 0)
{
return v___x_1072_;
}
else
{
lean_object* v___x_1073_; uint8_t v___x_1074_; 
v___x_1073_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__5));
v___x_1074_ = lean_string_dec_eq(v_str_1066_, v___x_1073_);
if (v___x_1074_ == 0)
{
return v___x_1074_;
}
else
{
return v_suppressElabErrors_1051_;
}
}
}
}
else
{
uint8_t v___x_1075_; 
v___x_1075_ = 0;
return v___x_1075_;
}
}
default: 
{
uint8_t v___x_1076_; 
v___x_1076_ = 0;
return v___x_1076_;
}
}
}
case 0:
{
lean_object* v_str_1077_; lean_object* v___x_1078_; uint8_t v___x_1079_; 
v_str_1077_ = lean_ctor_get(v_x_1052_, 1);
v___x_1078_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___closed__6));
v___x_1079_ = lean_string_dec_eq(v_str_1077_, v___x_1078_);
if (v___x_1079_ == 0)
{
return v___x_1079_;
}
else
{
return v_suppressElabErrors_1051_;
}
}
default: 
{
uint8_t v___x_1080_; 
v___x_1080_ = 0;
return v___x_1080_;
}
}
}
else
{
uint8_t v___x_1081_; 
v___x_1081_ = 0;
return v___x_1081_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___boxed(lean_object* v_suppressElabErrors_1082_, lean_object* v_x_1083_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1084_; uint8_t v_res_1085_; lean_object* v_r_1086_; 
v_suppressElabErrors_boxed_1084_ = lean_unbox(v_suppressElabErrors_1082_);
v_res_1085_ = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0(v_suppressElabErrors_boxed_1084_, v_x_1083_);
lean_dec(v_x_1083_);
v_r_1086_ = lean_box(v_res_1085_);
return v_r_1086_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7(lean_object* v_ref_1088_, lean_object* v_msgData_1089_, uint8_t v_severity_1090_, uint8_t v_isSilent_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_){
_start:
{
uint8_t v___y_1096_; lean_object* v___y_1097_; lean_object* v___y_1098_; lean_object* v___y_1099_; lean_object* v___y_1100_; uint8_t v___y_1101_; lean_object* v___y_1102_; lean_object* v_toCold_1103_; lean_object* v___y_1104_; lean_object* v___y_1133_; lean_object* v___y_1134_; uint8_t v___y_1135_; lean_object* v___y_1136_; uint8_t v___y_1137_; uint8_t v___y_1138_; lean_object* v___y_1139_; lean_object* v___y_1140_; lean_object* v___y_1154_; uint8_t v___y_1155_; lean_object* v___y_1156_; uint8_t v___y_1157_; uint8_t v___y_1158_; lean_object* v___y_1159_; lean_object* v___y_1160_; uint8_t v___y_1164_; uint8_t v___y_1165_; uint8_t v___x_1175_; uint8_t v___y_1177_; uint8_t v___x_1183_; 
v___x_1175_ = 2;
v___x_1183_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1090_, v___x_1175_);
if (v___x_1183_ == 0)
{
v___y_1177_ = v___x_1183_;
goto v___jp_1176_;
}
else
{
uint8_t v___x_1184_; 
lean_inc_ref(v_msgData_1089_);
v___x_1184_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1089_);
if (v___x_1184_ == 0)
{
v___y_1177_ = v___x_1184_;
goto v___jp_1176_;
}
else
{
lean_object* v___x_1185_; uint8_t v_tag_1186_; 
lean_dec_ref(v_msgData_1089_);
v___x_1185_ = lean_box(0);
v_tag_1186_ = 0;
struct lean_results_1 _res = {v___x_1185_, v_tag_1186_};
return _res;
}
}
v___jp_1095_:
{
lean_object* v_currNamespace_1105_; lean_object* v_openDecls_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v_env_1111_; lean_object* v_nextMacroScope_1112_; lean_object* v_ngen_1113_; lean_object* v_auxDeclNGen_1114_; lean_object* v_traceState_1115_; lean_object* v_cache_1116_; lean_object* v_recordedDeps_1117_; lean_object* v_messages_1118_; lean_object* v_infoState_1119_; lean_object* v_snapshotTasks_1120_; lean_object* v___x_1122_; uint8_t v_isShared_1123_; uint8_t v_isSharedCheck_1131_; 
v_currNamespace_1105_ = lean_ctor_get(v_toCold_1103_, 4);
v_openDecls_1106_ = lean_ctor_get(v_toCold_1103_, 5);
lean_inc(v_openDecls_1106_);
lean_inc(v_currNamespace_1105_);
v___x_1107_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1107_, 0, v_currNamespace_1105_);
lean_ctor_set(v___x_1107_, 1, v_openDecls_1106_);
v___x_1108_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1107_);
lean_ctor_set(v___x_1108_, 1, v___y_1099_);
lean_inc_ref(v___y_1100_);
lean_inc_ref(v___y_1097_);
v___x_1109_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1109_, 0, v___y_1097_);
lean_ctor_set(v___x_1109_, 1, v___y_1098_);
lean_ctor_set(v___x_1109_, 2, v___y_1102_);
lean_ctor_set(v___x_1109_, 3, v___y_1100_);
lean_ctor_set(v___x_1109_, 4, v___x_1108_);
lean_ctor_set_uint8(v___x_1109_, sizeof(void*)*5, v___y_1096_);
lean_ctor_set_uint8(v___x_1109_, sizeof(void*)*5 + 1, v___y_1101_);
lean_ctor_set_uint8(v___x_1109_, sizeof(void*)*5 + 2, v_isSilent_1091_);
v___x_1110_ = lean_st_ref_take(v___y_1104_);
v_env_1111_ = lean_ctor_get(v___x_1110_, 0);
v_nextMacroScope_1112_ = lean_ctor_get(v___x_1110_, 1);
v_ngen_1113_ = lean_ctor_get(v___x_1110_, 2);
v_auxDeclNGen_1114_ = lean_ctor_get(v___x_1110_, 3);
v_traceState_1115_ = lean_ctor_get(v___x_1110_, 4);
v_cache_1116_ = lean_ctor_get(v___x_1110_, 5);
v_recordedDeps_1117_ = lean_ctor_get(v___x_1110_, 6);
v_messages_1118_ = lean_ctor_get(v___x_1110_, 7);
v_infoState_1119_ = lean_ctor_get(v___x_1110_, 8);
v_snapshotTasks_1120_ = lean_ctor_get(v___x_1110_, 9);
v_isSharedCheck_1131_ = !lean_is_exclusive(v___x_1110_);
if (v_isSharedCheck_1131_ == 0)
{
v___x_1122_ = v___x_1110_;
v_isShared_1123_ = v_isSharedCheck_1131_;
goto v_resetjp_1121_;
}
else
{
lean_inc(v_snapshotTasks_1120_);
lean_inc(v_infoState_1119_);
lean_inc(v_messages_1118_);
lean_inc(v_recordedDeps_1117_);
lean_inc(v_cache_1116_);
lean_inc(v_traceState_1115_);
lean_inc(v_auxDeclNGen_1114_);
lean_inc(v_ngen_1113_);
lean_inc(v_nextMacroScope_1112_);
lean_inc(v_env_1111_);
lean_dec(v___x_1110_);
v___x_1122_ = lean_box(0);
v_isShared_1123_ = v_isSharedCheck_1131_;
goto v_resetjp_1121_;
}
v_resetjp_1121_:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1127_; 
v___x_1124_ = lean_box(0);
v___x_1125_ = l_Lean_MessageLog_add(v___x_1109_, v_messages_1118_);
if (v_isShared_1123_ == 0)
{
lean_ctor_set(v___x_1122_, 7, v___x_1125_);
v___x_1127_ = v___x_1122_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v_env_1111_);
lean_ctor_set(v_reuseFailAlloc_1130_, 1, v_nextMacroScope_1112_);
lean_ctor_set(v_reuseFailAlloc_1130_, 2, v_ngen_1113_);
lean_ctor_set(v_reuseFailAlloc_1130_, 3, v_auxDeclNGen_1114_);
lean_ctor_set(v_reuseFailAlloc_1130_, 4, v_traceState_1115_);
lean_ctor_set(v_reuseFailAlloc_1130_, 5, v_cache_1116_);
lean_ctor_set(v_reuseFailAlloc_1130_, 6, v_recordedDeps_1117_);
lean_ctor_set(v_reuseFailAlloc_1130_, 7, v___x_1125_);
lean_ctor_set(v_reuseFailAlloc_1130_, 8, v_infoState_1119_);
lean_ctor_set(v_reuseFailAlloc_1130_, 9, v_snapshotTasks_1120_);
v___x_1127_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
lean_object* v___x_1128_; uint8_t v_tag_1129_; 
v___x_1128_ = lean_st_ref_put(v___y_1104_, v___x_1127_);
v_tag_1129_ = 0;
struct lean_results_1 _res = {v___x_1124_, v_tag_1129_};
return _res;
}
}
}
v___jp_1132_:
{
lean_object* v_fileName_1141_; lean_object* v_fileMap_1142_; lean_object* v___x_1143_; lean_object* v___y_1144_; uint8_t v___y_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; 
v_fileName_1141_ = lean_ctor_get(v___y_1139_, 0);
v_fileMap_1142_ = lean_ctor_get(v___y_1139_, 1);
v___x_1143_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1089_);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__11(v___x_1143_, v___y_1092_, v___y_1093_);
v___y_1144_ = _res.v0;
v___y_1145_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1142_, 2);
v___x_1146_ = l_Lean_FileMap_toPosition(v_fileMap_1142_, v___y_1136_);
lean_dec(v___y_1136_);
v___x_1147_ = l_Lean_FileMap_toPosition(v_fileMap_1142_, v___y_1140_);
lean_dec(v___y_1140_);
v___x_1148_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1148_, 0, v___x_1147_);
v___x_1149_ = ((lean_object*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___closed__0));
if (v___y_1138_ == 0)
{
lean_dec_ref(v___y_1133_);
v___y_1096_ = v___y_1135_;
v___y_1097_ = v_fileName_1141_;
v___y_1098_ = v___x_1146_;
v___y_1099_ = v___y_1144_;
v___y_1100_ = v___x_1149_;
v___y_1101_ = v___y_1137_;
v___y_1102_ = v___x_1148_;
v_toCold_1103_ = v___y_1134_;
v___y_1104_ = v___y_1093_;
goto v___jp_1095_;
}
else
{
uint8_t v___x_1150_; 
lean_inc(v___y_1144_);
v___x_1150_ = l_Lean_MessageData_hasTag(v___y_1133_, v___y_1144_);
if (v___x_1150_ == 0)
{
lean_object* v___x_1151_; uint8_t v_tag_1152_; 
lean_dec_ref_known(v___x_1148_, 1);
lean_dec_ref(v___x_1146_);
lean_dec(v___y_1144_);
v___x_1151_ = lean_box(0);
v_tag_1152_ = 0;
struct lean_results_1 _res = {v___x_1151_, v_tag_1152_};
return _res;
}
else
{
v___y_1096_ = v___y_1135_;
v___y_1097_ = v_fileName_1141_;
v___y_1098_ = v___x_1146_;
v___y_1099_ = v___y_1144_;
v___y_1100_ = v___x_1149_;
v___y_1101_ = v___y_1137_;
v___y_1102_ = v___x_1148_;
v_toCold_1103_ = v___y_1134_;
v___y_1104_ = v___y_1093_;
goto v___jp_1095_;
}
}
}
v___jp_1153_:
{
lean_object* v___x_1161_; 
v___x_1161_ = l_Lean_Syntax_getTailPos_x3f(v___y_1159_, v___y_1157_);
lean_dec(v___y_1159_);
if (!lean_is_scalar(v___x_1161_))
{
lean_object* v_val_1162_; 
v_val_1162_ = lean_ctor_get(v___x_1161_, 0);
lean_inc(v_val_1162_);
lean_dec_ref_known(v___x_1161_, 1);
v___y_1133_ = v___y_1154_;
v___y_1134_ = v___y_1156_;
v___y_1135_ = v___y_1157_;
v___y_1136_ = v___y_1160_;
v___y_1137_ = v___y_1158_;
v___y_1138_ = v___y_1155_;
v___y_1139_ = v___y_1156_;
v___y_1140_ = v_val_1162_;
goto v___jp_1132_;
}
else
{
lean_inc(v___y_1160_);
v___y_1133_ = v___y_1154_;
v___y_1134_ = v___y_1156_;
v___y_1135_ = v___y_1157_;
v___y_1136_ = v___y_1160_;
v___y_1137_ = v___y_1158_;
v___y_1138_ = v___y_1155_;
v___y_1139_ = v___y_1156_;
v___y_1140_ = v___y_1160_;
goto v___jp_1132_;
}
}
v___jp_1163_:
{
lean_object* v_toCold_1166_; lean_object* v_ref_1167_; uint8_t v_suppressElabErrors_1168_; lean_object* v___x_1169_; lean_object* v___f_1170_; lean_object* v_ref_1171_; lean_object* v___x_1172_; 
v_toCold_1166_ = lean_ctor_get(v___y_1092_, 0);
v_ref_1167_ = lean_ctor_get(v___y_1092_, 2);
v_suppressElabErrors_1168_ = lean_ctor_get_uint8(v___y_1092_, sizeof(void*)*3 + 2);
v___x_1169_ = lean_box(v_suppressElabErrors_1168_);
v___f_1170_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1170_, 0, v___x_1169_);
v_ref_1171_ = l_Lean_replaceRef(v_ref_1088_, v_ref_1167_);
v___x_1172_ = l_Lean_Syntax_getPos_x3f(v_ref_1171_, v___y_1164_);
if (!lean_is_scalar(v___x_1172_))
{
lean_object* v_val_1174_; 
v_val_1174_ = lean_ctor_get(v___x_1172_, 0);
lean_inc(v_val_1174_);
lean_dec_ref_known(v___x_1172_, 1);
v___y_1154_ = v___f_1170_;
v___y_1155_ = v_suppressElabErrors_1168_;
v___y_1156_ = v_toCold_1166_;
v___y_1157_ = v___y_1164_;
v___y_1158_ = v___y_1165_;
v___y_1159_ = v_ref_1171_;
v___y_1160_ = v_val_1174_;
goto v___jp_1153_;
}
else
{
lean_object* v___x_1173_; 
v___x_1173_ = lean_unsigned_to_nat(0u);
v___y_1154_ = v___f_1170_;
v___y_1155_ = v_suppressElabErrors_1168_;
v___y_1156_ = v_toCold_1166_;
v___y_1157_ = v___y_1164_;
v___y_1158_ = v___y_1165_;
v___y_1159_ = v_ref_1171_;
v___y_1160_ = v___x_1173_;
goto v___jp_1153_;
}
}
v___jp_1176_:
{
uint8_t v___x_1178_; uint8_t v___x_1179_; 
v___x_1178_ = 1;
v___x_1179_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1090_, v___x_1178_);
if (v___x_1179_ == 0)
{
v___y_1164_ = v___y_1177_;
v___y_1165_ = v_severity_1090_;
goto v___jp_1163_;
}
else
{
lean_object* v___x_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v___x_1180_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1092_);
v___x_1181_ = l_Lean_warningAsError;
v___x_1182_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7_spec__12(v___x_1180_, v___x_1181_);
lean_dec_ref(v___x_1180_);
if (v___x_1182_ == 0)
{
v___y_1164_ = v___y_1177_;
v___y_1165_ = v_severity_1090_;
goto v___jp_1163_;
}
else
{
v___y_1164_ = v___y_1177_;
v___y_1165_ = v___x_1175_;
goto v___jp_1163_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7___boxed(lean_object* v_ref_1187_, lean_object* v_msgData_1188_, lean_object* v_severity_1189_, lean_object* v_isSilent_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_){
_start:
{
uint8_t v_severity_boxed_1194_; uint8_t v_isSilent_boxed_1195_; lean_object* v_res_1196_; 
v_severity_boxed_1194_ = lean_unbox(v_severity_1189_);
v_isSilent_boxed_1195_ = lean_unbox(v_isSilent_1190_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7(v_ref_1187_, v_msgData_1188_, v_severity_boxed_1194_, v_isSilent_boxed_1195_, v___y_1191_, v___y_1192_);
v_res_1196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1196_, 0, _res.v0);
}
lean_dec(v___y_1192_);
lean_dec_ref(v___y_1191_);
lean_dec(v_ref_1187_);
return v_res_1196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5(lean_object* v_msgData_1197_, uint8_t v_severity_1198_, uint8_t v_isSilent_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_){
_start:
{
lean_object* v_ref_1203_; 
v_ref_1203_ = lean_ctor_get(v___y_1200_, 2);
return l_Lean_logAt___at___00Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5_spec__7(v_ref_1203_, v_msgData_1197_, v_severity_1198_, v_isSilent_1199_, v___y_1200_, v___y_1201_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5___boxed(lean_object* v_msgData_1206_, lean_object* v_severity_1207_, lean_object* v_isSilent_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_){
_start:
{
uint8_t v_severity_boxed_1212_; uint8_t v_isSilent_boxed_1213_; lean_object* v_res_1214_; 
v_severity_boxed_1212_ = lean_unbox(v_severity_1207_);
v_isSilent_boxed_1213_ = lean_unbox(v_isSilent_1208_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5(v_msgData_1206_, v_severity_boxed_1212_, v_isSilent_boxed_1213_, v___y_1209_, v___y_1210_);
v_res_1214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1214_, 0, _res.v0);
}
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1209_);
return v_res_1214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3(lean_object* v_msgData_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
uint8_t v___x_1219_; uint8_t v___x_1220_; 
v___x_1219_ = 1;
v___x_1220_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3_spec__5(v_msgData_1215_, v___x_1219_, v___x_1220_, v___y_1216_, v___y_1217_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3___boxed(lean_object* v_msgData_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_){
_start:
{
lean_object* v_res_1227_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3(v_msgData_1223_, v___y_1224_, v___y_1225_);
v_res_1227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1227_, 0, _res.v0);
}
lean_dec(v___y_1225_);
lean_dec_ref(v___y_1224_);
return v_res_1227_;
}
}
static lean_object* _init_l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___closed__1(void){
_start:
{
lean_object* v___x_1229_; lean_object* v___x_1230_; 
v___x_1229_ = ((lean_object*)(l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___closed__0));
v___x_1230_ = l_Lean_stringToMessageData(v___x_1229_);
return v___x_1230_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2(lean_object* v_d_1231_, lean_object* v_thmId_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_){
_start:
{
uint8_t v___x_1256_; 
v___x_1256_ = l_Lean_Meta_SimpTheorems_isLemma(v_d_1231_, v_thmId_1232_);
if (v___x_1256_ == 0)
{
if (lean_ptr_tag(v_thmId_1232_) == 0)
{
lean_object* v_declName_1257_; uint8_t v___x_1258_; 
v_declName_1257_ = lean_ctor_get(v_thmId_1232_, 0);
v___x_1258_ = l_Lean_Meta_SimpTheorems_isDeclToUnfold(v_d_1231_, v_declName_1257_);
if (v___x_1258_ == 0)
{
lean_object* v_toUnfoldThms_1259_; uint8_t v___x_1260_; 
v_toUnfoldThms_1259_ = lean_ctor_get(v_d_1231_, 5);
v___x_1260_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4___redArg(v_toUnfoldThms_1259_, v_declName_1257_);
if (v___x_1260_ == 0)
{
goto v___jp_1250_;
}
else
{
goto v___jp_1236_;
}
}
else
{
goto v___jp_1236_;
}
}
else
{
goto v___jp_1250_;
}
}
else
{
goto v___jp_1236_;
}
v___jp_1236_:
{
lean_object* v___x_1237_; uint8_t v_tag_1238_; 
v___x_1237_ = l_Lean_Meta_SimpTheorems_eraseCore(v_d_1231_, v_thmId_1232_);
v_tag_1238_ = 0;
struct lean_results_1 _res = {v___x_1237_, v_tag_1238_};
return _res;
}
v___jp_1239_:
{
lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; lean_object* v___y_1246_; uint8_t v___y_1247_; 
v___x_1240_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg___closed__3);
v___x_1241_ = l_Lean_Meta_Origin_key(v_thmId_1232_);
lean_dec_ref(v_thmId_1232_);
v___x_1242_ = l_Lean_MessageData_ofName(v___x_1241_);
v___x_1243_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1243_, 0, v___x_1240_);
lean_ctor_set(v___x_1243_, 1, v___x_1242_);
v___x_1244_ = lean_obj_once(&l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___closed__1, &l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___closed__1_once, _init_l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___closed__1);
v___x_1245_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1245_, 0, v___x_1243_);
lean_ctor_set(v___x_1245_, 1, v___x_1244_);
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__3(v___x_1245_, v___y_1233_, v___y_1234_);
v___y_1246_ = _res.v0;
v___y_1247_ = _res.v1;
}
if (v___y_1247_ == 0)
{
uint8_t v_tag_1248_; 
lean_dec(v___y_1246_);
v_tag_1248_ = 0;
struct lean_results_1 _res = {v_d_1231_, v_tag_1248_};
return _res;
}
else
{
uint8_t v_tag_1249_; 
lean_dec_ref(v_d_1231_);
v_tag_1249_ = 1;
struct lean_results_1 _res = {v___y_1246_, v_tag_1249_};
return _res;
}
}
v___jp_1250_:
{
lean_object* v___x_1251_; 
lean_inc_ref(v_thmId_1232_);
v___x_1251_ = l_Lean_Meta_Origin_converse(v_thmId_1232_);
if (lean_obj_tag(v___x_1251_) == 1)
{
lean_object* v_val_1252_; uint8_t v___x_1253_; 
v_val_1252_ = lean_ctor_get(v___x_1251_, 0);
lean_inc(v_val_1252_);
lean_dec_ref_known(v___x_1251_, 1);
v___x_1253_ = l_Lean_Meta_SimpTheorems_isLemma(v_d_1231_, v_val_1252_);
if (v___x_1253_ == 0)
{
lean_dec(v_val_1252_);
goto v___jp_1239_;
}
else
{
lean_object* v___x_1254_; uint8_t v_tag_1255_; 
lean_dec_ref(v_thmId_1232_);
v___x_1254_ = l_Lean_Meta_SimpTheorems_eraseCore(v_d_1231_, v_val_1252_);
v_tag_1255_ = 0;
struct lean_results_1 _res = {v___x_1254_, v_tag_1255_};
return _res;
}
}
else
{
lean_dec(v___x_1251_);
goto v___jp_1239_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2___boxed(lean_object* v_d_1261_, lean_object* v_thmId_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_){
_start:
{
lean_object* v_res_1266_; 
{
struct lean_results_1 _res = l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2(v_d_1261_, v_thmId_1262_, v___y_1263_, v___y_1264_);
v_res_1266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1266_, 0, _res.v0);
}
lean_dec(v___y_1264_);
lean_dec_ref(v___y_1263_);
return v_res_1266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSimpAttr___lam__4(lean_object* v_attrName_1267_, lean_object* v_ext_1268_, lean_object* v___x_1269_, lean_object* v_declName_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_){
_start:
{
lean_object* v___y_1278_; uint8_t v___y_1279_; 
lean_inc(v_declName_1270_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_isSimproc___redArg(v_declName_1270_, v___y_1272_);
v___y_1278_ = _res.v0;
v___y_1279_ = _res.v1;
}
if (v___y_1279_ == 0)
{
uint8_t v___x_1280_; 
v___x_1280_ = lean_unbox(v___y_1278_);
lean_dec(v___y_1278_);
if (v___x_1280_ == 0)
{
lean_object* v___y_1281_; uint8_t v___y_1282_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_isBuiltinSimproc___redArg(v_declName_1270_, v___y_1272_);
v___y_1281_ = _res.v0;
v___y_1282_ = _res.v1;
}
if (v___y_1282_ == 0)
{
uint8_t v___x_1283_; 
v___x_1283_ = lean_unbox(v___y_1281_);
if (v___x_1283_ == 0)
{
uint8_t v___x_1284_; lean_object* v___x_1285_; lean_object* v_ext_1286_; lean_object* v_toEnvExtension_1287_; lean_object* v_env_1288_; lean_object* v_asyncMode_1289_; uint8_t v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; uint8_t v___x_1293_; lean_object* v___y_1294_; uint8_t v___y_1295_; 
lean_dec(v_attrName_1267_);
v___x_1284_ = 1;
v___x_1285_ = lean_st_ref_get(v___y_1272_);
v_ext_1286_ = lean_ctor_get(v_ext_1268_, 1);
v_toEnvExtension_1287_ = lean_ctor_get(v_ext_1286_, 0);
v_env_1288_ = lean_ctor_get(v___x_1285_, 0);
lean_inc_ref(v_env_1288_);
lean_dec(v___x_1285_);
v_asyncMode_1289_ = lean_ctor_get(v_toEnvExtension_1287_, 2);
v___x_1290_ = lean_unbox(v___y_1281_);
v___x_1291_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_1269_, v_ext_1268_, v_env_1288_, v_asyncMode_1289_, v___x_1290_);
lean_dec_ref(v_env_1288_);
v___x_1292_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v___x_1292_, 0, v_declName_1270_);
lean_ctor_set_uint8(v___x_1292_, sizeof(void*)*1, v___x_1284_);
v___x_1293_ = lean_unbox(v___y_1281_);
lean_dec(v___y_1281_);
lean_ctor_set_uint8(v___x_1292_, sizeof(void*)*1 + 1, v___x_1293_);
{
struct lean_results_1 _res = l_Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2(v___x_1291_, v___x_1292_, v___y_1271_, v___y_1272_);
v___y_1294_ = _res.v0;
v___y_1295_ = _res.v1;
}
if (v___y_1295_ == 0)
{
lean_object* v___f_1296_; lean_object* v___x_1297_; lean_object* v_env_1298_; lean_object* v_nextMacroScope_1299_; lean_object* v_ngen_1300_; lean_object* v_auxDeclNGen_1301_; lean_object* v_traceState_1302_; lean_object* v_recordedDeps_1303_; lean_object* v_messages_1304_; lean_object* v_infoState_1305_; lean_object* v_snapshotTasks_1306_; lean_object* v___x_1308_; uint8_t v_isShared_1309_; uint8_t v_isSharedCheck_1318_; 
v___f_1296_ = lean_alloc_closure((void*)(l_Lean_Meta_mkSimpAttr___lam__3___boxed), 2, 1);
lean_closure_set(v___f_1296_, 0, v___y_1294_);
v___x_1297_ = lean_st_ref_take(v___y_1272_);
v_env_1298_ = lean_ctor_get(v___x_1297_, 0);
v_nextMacroScope_1299_ = lean_ctor_get(v___x_1297_, 1);
v_ngen_1300_ = lean_ctor_get(v___x_1297_, 2);
v_auxDeclNGen_1301_ = lean_ctor_get(v___x_1297_, 3);
v_traceState_1302_ = lean_ctor_get(v___x_1297_, 4);
v_recordedDeps_1303_ = lean_ctor_get(v___x_1297_, 6);
v_messages_1304_ = lean_ctor_get(v___x_1297_, 7);
v_infoState_1305_ = lean_ctor_get(v___x_1297_, 8);
v_snapshotTasks_1306_ = lean_ctor_get(v___x_1297_, 9);
v_isSharedCheck_1318_ = !lean_is_exclusive(v___x_1297_);
if (v_isSharedCheck_1318_ == 0)
{
lean_object* v_unused_1319_; 
v_unused_1319_ = lean_ctor_get(v___x_1297_, 5);
lean_dec(v_unused_1319_);
v___x_1308_ = v___x_1297_;
v_isShared_1309_ = v_isSharedCheck_1318_;
goto v_resetjp_1307_;
}
else
{
lean_inc(v_snapshotTasks_1306_);
lean_inc(v_infoState_1305_);
lean_inc(v_messages_1304_);
lean_inc(v_recordedDeps_1303_);
lean_inc(v_traceState_1302_);
lean_inc(v_auxDeclNGen_1301_);
lean_inc(v_ngen_1300_);
lean_inc(v_nextMacroScope_1299_);
lean_inc(v_env_1298_);
lean_dec(v___x_1297_);
v___x_1308_ = lean_box(0);
v_isShared_1309_ = v_isSharedCheck_1318_;
goto v_resetjp_1307_;
}
v_resetjp_1307_:
{
lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1312_; lean_object* v___x_1314_; 
v___x_1310_ = lean_box(0);
v___x_1311_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v_ext_1268_, v_env_1298_, v___f_1296_);
v___x_1312_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_addDeclToUnfold_spec__2___redArg___closed__1);
if (v_isShared_1309_ == 0)
{
lean_ctor_set(v___x_1308_, 5, v___x_1312_);
lean_ctor_set(v___x_1308_, 0, v___x_1311_);
v___x_1314_ = v___x_1308_;
goto v_reusejp_1313_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v___x_1311_);
lean_ctor_set(v_reuseFailAlloc_1317_, 1, v_nextMacroScope_1299_);
lean_ctor_set(v_reuseFailAlloc_1317_, 2, v_ngen_1300_);
lean_ctor_set(v_reuseFailAlloc_1317_, 3, v_auxDeclNGen_1301_);
lean_ctor_set(v_reuseFailAlloc_1317_, 4, v_traceState_1302_);
lean_ctor_set(v_reuseFailAlloc_1317_, 5, v___x_1312_);
lean_ctor_set(v_reuseFailAlloc_1317_, 6, v_recordedDeps_1303_);
lean_ctor_set(v_reuseFailAlloc_1317_, 7, v_messages_1304_);
lean_ctor_set(v_reuseFailAlloc_1317_, 8, v_infoState_1305_);
lean_ctor_set(v_reuseFailAlloc_1317_, 9, v_snapshotTasks_1306_);
v___x_1314_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1313_;
}
v_reusejp_1313_:
{
lean_object* v___x_1315_; uint8_t v_tag_1316_; 
v___x_1315_ = lean_st_ref_put(v___y_1272_, v___x_1314_);
v_tag_1316_ = 0;
struct lean_results_1 _res = {v___x_1310_, v_tag_1316_};
return _res;
}
}
}
else
{
uint8_t v_tag_1320_; 
lean_dec_ref(v_ext_1268_);
v_tag_1320_ = 1;
struct lean_results_1 _res = {v___y_1294_, v_tag_1320_};
return _res;
}
}
else
{
lean_dec(v___y_1281_);
lean_dec_ref(v_ext_1268_);
goto v___jp_1274_;
}
}
else
{
uint8_t v_tag_1321_; 
lean_dec(v_declName_1270_);
lean_dec_ref(v_ext_1268_);
lean_dec(v_attrName_1267_);
v_tag_1321_ = 1;
struct lean_results_1 _res = {v___y_1281_, v_tag_1321_};
return _res;
}
}
else
{
lean_dec_ref(v_ext_1268_);
goto v___jp_1274_;
}
}
else
{
uint8_t v_tag_1322_; 
lean_dec(v_declName_1270_);
lean_dec_ref(v_ext_1268_);
lean_dec(v_attrName_1267_);
v_tag_1322_ = 1;
struct lean_results_1 _res = {v___y_1278_, v_tag_1322_};
return _res;
}
v___jp_1274_:
{
lean_object* v___x_1275_; 
v___x_1275_ = l_Lean_Meta_Simp_simpAttrNameToSimprocAttrName(v_attrName_1267_);
return l_Lean_Attribute_erase(v_declName_1270_, v___x_1275_, v___y_1271_, v___y_1272_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___lam__4___boxed(lean_object* v_attrName_1323_, lean_object* v_ext_1324_, lean_object* v___x_1325_, lean_object* v_declName_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_){
_start:
{
lean_object* v_res_1330_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkSimpAttr___lam__4(v_attrName_1323_, v_ext_1324_, v___x_1325_, v_declName_1326_, v___y_1327_, v___y_1328_);
v_res_1330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1330_, 0, _res.v0);
}
lean_dec(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec_ref(v___x_1325_);
return v_res_1330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSimpAttr(lean_object* v_attrName_1334_, lean_object* v_attrDescr_1335_, lean_object* v_ext_1336_, lean_object* v_ref_1337_){
_start:
{
lean_object* v___f_1339_; lean_object* v___x_1340_; lean_object* v___f_1341_; lean_object* v___f_1342_; lean_object* v___x_1343_; lean_object* v___f_1344_; lean_object* v___y_1345_; uint8_t v___y_1346_; 
v___f_1339_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___closed__0));
v___x_1340_ = lean_box(1);
v___f_1341_ = ((lean_object*)(l_Lean_Meta_mkSimpAttr___closed__1));
lean_inc_ref(v_ext_1336_);
lean_inc_n(v_attrName_1334_, 3);
v___f_1342_ = lean_alloc_closure((void*)(l_Lean_Meta_mkSimpAttr___lam__2___boxed), 9, 3);
lean_closure_set(v___f_1342_, 0, v_attrName_1334_);
lean_closure_set(v___f_1342_, 1, v___x_1340_);
lean_closure_set(v___f_1342_, 2, v_ext_1336_);
v___x_1343_ = l_Lean_Meta_instInhabitedSimpTheorems_default;
v___f_1344_ = lean_alloc_closure((void*)(l_Lean_Meta_mkSimpAttr___lam__4___boxed), 7, 3);
lean_closure_set(v___f_1344_, 0, v_attrName_1334_);
lean_closure_set(v___f_1344_, 1, v_ext_1336_);
lean_closure_set(v___f_1344_, 2, v___x_1343_);
{
struct lean_results_1 _res = l_Lean_registerAutomationAttr(v_attrName_1334_, v___f_1341_);
v___y_1345_ = _res.v0;
v___y_1346_ = _res.v1;
}
if (v___y_1346_ == 0)
{
uint8_t v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; 
lean_dec(v___y_1345_);
v___x_1347_ = 1;
v___x_1348_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1348_, 0, v_ref_1337_);
lean_ctor_set(v___x_1348_, 1, v_attrName_1334_);
lean_ctor_set(v___x_1348_, 2, v_attrDescr_1335_);
lean_ctor_set_uint8(v___x_1348_, sizeof(void*)*3, v___x_1347_);
v___x_1349_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1349_, 0, v___x_1348_);
lean_ctor_set(v___x_1349_, 1, v___f_1342_);
lean_ctor_set(v___x_1349_, 2, v___f_1344_);
lean_ctor_set(v___x_1349_, 3, v___f_1339_);
return l_Lean_registerBuiltinAttribute(v___x_1349_);
}
else
{
lean_dec_ref(v___f_1344_);
lean_dec_ref(v___f_1342_);
lean_dec(v_ref_1337_);
lean_dec_ref(v_attrDescr_1335_);
lean_dec(v_attrName_1334_);
struct lean_results_1 _res = {v___y_1345_, v___y_1346_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSimpAttr___boxed(lean_object* v_attrName_1352_, lean_object* v_attrDescr_1353_, lean_object* v_ext_1354_, lean_object* v_ref_1355_, lean_object* v_a_1356_){
_start:
{
lean_object* v_res_1357_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkSimpAttr(v_attrName_1352_, v_attrDescr_1353_, v_ext_1354_, v_ref_1355_);
v_res_1357_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1357_, 0, _res.v0);
}
return v_res_1357_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0(lean_object* v_00_u03b1_1358_, lean_object* v_constName_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0___redArg(v_constName_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1367_, lean_object* v_constName_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
lean_object* v_res_1374_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0(v_00_u03b1_1367_, v_constName_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_);
v_res_1374_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1374_, 0, _res.v0);
}
lean_dec(v___y_1372_);
lean_dec_ref(v___y_1371_);
lean_dec(v___y_1370_);
lean_dec_ref(v___y_1369_);
return v_res_1374_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4(lean_object* v_00_u03b2_1375_, lean_object* v_x_1376_, lean_object* v_x_1377_){
_start:
{
uint8_t v___x_1378_; 
v___x_1378_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4___redArg(v_x_1376_, v_x_1377_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4___boxed(lean_object* v_00_u03b2_1379_, lean_object* v_x_1380_, lean_object* v_x_1381_){
_start:
{
uint8_t v_res_1382_; lean_object* v_r_1383_; 
v_res_1382_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4(v_00_u03b2_1379_, v_x_1380_, v_x_1381_);
lean_dec(v_x_1381_);
lean_dec_ref(v_x_1380_);
v_r_1383_ = lean_box(v_res_1382_);
return v_r_1383_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1384_, lean_object* v_ref_1385_, lean_object* v_constName_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___redArg(v_ref_1385_, v_constName_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1394_, lean_object* v_ref_1395_, lean_object* v_constName_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_, lean_object* v___y_1400_, lean_object* v___y_1401_){
_start:
{
lean_object* v_res_1402_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1(v_00_u03b1_1394_, v_ref_1395_, v_constName_1396_, v___y_1397_, v___y_1398_, v___y_1399_, v___y_1400_);
v_res_1402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1402_, 0, _res.v0);
}
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec(v_ref_1395_);
return v_res_1402_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_1403_, lean_object* v_x_1404_, size_t v_x_1405_, lean_object* v_x_1406_){
_start:
{
uint8_t v___x_1407_; 
v___x_1407_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7___redArg(v_x_1404_, v_x_1405_, v_x_1406_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b2_1408_, lean_object* v_x_1409_, lean_object* v_x_1410_, lean_object* v_x_1411_){
_start:
{
size_t v_x_10127__boxed_1412_; uint8_t v_res_1413_; lean_object* v_r_1414_; 
v_x_10127__boxed_1412_ = lean_unbox_usize(v_x_1410_);
lean_dec(v_x_1410_);
v_res_1413_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7(v_00_u03b2_1408_, v_x_1409_, v_x_10127__boxed_1412_, v_x_1411_);
lean_dec(v_x_1411_);
lean_dec_ref(v_x_1409_);
v_r_1414_ = lean_box(v_res_1413_);
return v_r_1414_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_1415_, lean_object* v_ref_1416_, lean_object* v_msg_1417_, lean_object* v_declHint_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_1416_, v_msg_1417_, v_declHint_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_1426_, lean_object* v_ref_1427_, lean_object* v_msg_1428_, lean_object* v_declHint_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
lean_object* v_res_1435_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4(v_00_u03b1_1426_, v_ref_1427_, v_msg_1428_, v_declHint_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_);
v_res_1435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1435_, 0, _res.v0);
}
lean_dec(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v___y_1431_);
lean_dec_ref(v___y_1430_);
lean_dec(v_ref_1427_);
return v_res_1435_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10(lean_object* v_00_u03b2_1436_, lean_object* v_keys_1437_, lean_object* v_vals_1438_, lean_object* v_heq_1439_, lean_object* v_k_1440_, uint8_t v_miss_1441_, size_t v_i_1442_){
_start:
{
uint8_t v___x_1443_; 
v___x_1443_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10___redArg(v_keys_1437_, v_k_1440_, v_miss_1441_, v_i_1442_);
return v___x_1443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10___boxed(lean_object* v_00_u03b2_1444_, lean_object* v_keys_1445_, lean_object* v_vals_1446_, lean_object* v_heq_1447_, lean_object* v_k_1448_, lean_object* v_miss_1449_, lean_object* v_i_1450_){
_start:
{
uint8_t v_miss_boxed_1451_; size_t v_i_boxed_1452_; uint8_t v_res_1453_; lean_object* v_r_1454_; 
v_miss_boxed_1451_ = lean_unbox(v_miss_1449_);
v_i_boxed_1452_ = lean_unbox_usize(v_i_1450_);
lean_dec(v_i_1450_);
v_res_1453_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_SimpTheorems_erase___at___00Lean_Meta_mkSimpAttr_spec__2_spec__4_spec__7_spec__10(v_00_u03b2_1444_, v_keys_1445_, v_vals_1446_, v_heq_1447_, v_k_1448_, v_miss_boxed_1451_, v_i_boxed_1452_);
lean_dec(v_k_1448_);
lean_dec_ref(v_vals_1446_);
lean_dec_ref(v_keys_1445_);
v_r_1454_ = lean_box(v_res_1453_);
return v_r_1454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10(lean_object* v_msg_1455_, lean_object* v_declHint_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___redArg(v_msg_1455_, v_declHint_1456_, v___y_1460_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10___boxed(lean_object* v_msg_1464_, lean_object* v_declHint_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v_res_1471_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__7_spec__10(v_msg_1464_, v_declHint_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
v_res_1471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1471_, 0, _res.v0);
}
lean_dec(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec_ref(v___y_1466_);
return v_res_1471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8(lean_object* v_00_u03b1_1472_, lean_object* v_ref_1473_, lean_object* v_msg_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8___redArg(v_ref_1473_, v_msg_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8___boxed(lean_object* v_00_u03b1_1482_, lean_object* v_ref_1483_, lean_object* v_msg_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_){
_start:
{
lean_object* v_res_1490_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_Meta_mkSimpAttr_spec__0_spec__0_spec__1_spec__4_spec__8(v_00_u03b1_1482_, v_ref_1483_, v_msg_1484_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_);
v_res_1490_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1490_, 0, _res.v0);
}
lean_dec(v___y_1488_);
lean_dec_ref(v___y_1487_);
lean_dec(v___y_1486_);
lean_dec_ref(v___y_1485_);
lean_dec(v_ref_1483_);
return v_res_1490_;
}
}
static lean_object* _init_l_Lean_Meta_registerSimpAttr___auto__1(void){
_start:
{
lean_object* v___x_1491_; 
v___x_1491_ = lean_obj_once(&l_Lean_Meta_mkSimpAttr___auto__1___closed__28, &l_Lean_Meta_mkSimpAttr___auto__1___closed__28_once, _init_l_Lean_Meta_mkSimpAttr___auto__1___closed__28);
return v___x_1491_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__2___redArg(lean_object* v_a_1492_, lean_object* v_b_1493_, lean_object* v_x_1494_){
_start:
{
if (!lean_is_scalar(v_x_1494_))
{
lean_object* v_key_1495_; lean_object* v_value_1496_; lean_object* v_tail_1497_; lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1509_; 
v_key_1495_ = lean_ctor_get(v_x_1494_, 0);
v_value_1496_ = lean_ctor_get(v_x_1494_, 1);
v_tail_1497_ = lean_ctor_get(v_x_1494_, 2);
v_isSharedCheck_1509_ = !lean_is_exclusive(v_x_1494_);
if (v_isSharedCheck_1509_ == 0)
{
v___x_1499_ = v_x_1494_;
v_isShared_1500_ = v_isSharedCheck_1509_;
goto v_resetjp_1498_;
}
else
{
lean_inc(v_tail_1497_);
lean_inc(v_value_1496_);
lean_inc(v_key_1495_);
lean_dec(v_x_1494_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1509_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
uint8_t v___x_1501_; 
v___x_1501_ = lean_name_eq(v_key_1495_, v_a_1492_);
if (v___x_1501_ == 0)
{
lean_object* v___x_1502_; lean_object* v___x_1504_; 
v___x_1502_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__2___redArg(v_a_1492_, v_b_1493_, v_tail_1497_);
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 2, v___x_1502_);
v___x_1504_ = v___x_1499_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_key_1495_);
lean_ctor_set(v_reuseFailAlloc_1505_, 1, v_value_1496_);
lean_ctor_set(v_reuseFailAlloc_1505_, 2, v___x_1502_);
v___x_1504_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
return v___x_1504_;
}
}
else
{
lean_object* v___x_1507_; 
lean_dec(v_value_1496_);
lean_dec(v_key_1495_);
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 1, v_b_1493_);
lean_ctor_set(v___x_1499_, 0, v_a_1492_);
v___x_1507_ = v___x_1499_;
goto v_reusejp_1506_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v_a_1492_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_b_1493_);
lean_ctor_set(v_reuseFailAlloc_1508_, 2, v_tail_1497_);
v___x_1507_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1506_;
}
v_reusejp_1506_:
{
return v___x_1507_;
}
}
}
}
else
{
lean_dec(v_b_1493_);
lean_dec(v_a_1492_);
return v_x_1494_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_1510_, lean_object* v_x_1511_){
_start:
{
if (!lean_is_scalar(v_x_1511_))
{
lean_object* v_key_1512_; lean_object* v_value_1513_; lean_object* v_tail_1514_; lean_object* v___x_1516_; uint8_t v_isShared_1517_; uint8_t v_isSharedCheck_1540_; 
v_key_1512_ = lean_ctor_get(v_x_1511_, 0);
v_value_1513_ = lean_ctor_get(v_x_1511_, 1);
v_tail_1514_ = lean_ctor_get(v_x_1511_, 2);
v_isSharedCheck_1540_ = !lean_is_exclusive(v_x_1511_);
if (v_isSharedCheck_1540_ == 0)
{
v___x_1516_ = v_x_1511_;
v_isShared_1517_ = v_isSharedCheck_1540_;
goto v_resetjp_1515_;
}
else
{
lean_inc(v_tail_1514_);
lean_inc(v_value_1513_);
lean_inc(v_key_1512_);
lean_dec(v_x_1511_);
v___x_1516_ = lean_box(0);
v_isShared_1517_ = v_isSharedCheck_1540_;
goto v_resetjp_1515_;
}
v_resetjp_1515_:
{
lean_object* v___x_1518_; uint64_t v___y_1520_; 
v___x_1518_ = lean_array_get_size(v_x_1510_);
if (lean_obj_tag(v_key_1512_) == 0)
{
uint64_t v___x_1538_; 
v___x_1538_ = 1723ULL;
v___y_1520_ = v___x_1538_;
goto v___jp_1519_;
}
else
{
uint64_t v_hash_1539_; 
v_hash_1539_ = lean_ctor_get_uint64(v_key_1512_, sizeof(void*)*2);
v___y_1520_ = v_hash_1539_;
goto v___jp_1519_;
}
v___jp_1519_:
{
uint64_t v___x_1521_; uint64_t v___x_1522_; uint64_t v_fold_1523_; uint64_t v___x_1524_; uint64_t v___x_1525_; uint64_t v___x_1526_; size_t v___x_1527_; size_t v___x_1528_; size_t v___x_1529_; size_t v___x_1530_; size_t v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1534_; 
v___x_1521_ = 32ULL;
v___x_1522_ = lean_uint64_shift_right(v___y_1520_, v___x_1521_);
v_fold_1523_ = lean_uint64_xor(v___y_1520_, v___x_1522_);
v___x_1524_ = 16ULL;
v___x_1525_ = lean_uint64_shift_right(v_fold_1523_, v___x_1524_);
v___x_1526_ = lean_uint64_xor(v_fold_1523_, v___x_1525_);
v___x_1527_ = lean_uint64_to_usize(v___x_1526_);
v___x_1528_ = lean_usize_of_nat(v___x_1518_);
v___x_1529_ = ((size_t)1ULL);
v___x_1530_ = lean_usize_sub(v___x_1528_, v___x_1529_);
v___x_1531_ = lean_usize_land(v___x_1527_, v___x_1530_);
v___x_1532_ = lean_array_uget_borrowed(v_x_1510_, v___x_1531_);
lean_inc(v___x_1532_);
if (v_isShared_1517_ == 0)
{
lean_ctor_set(v___x_1516_, 2, v___x_1532_);
v___x_1534_ = v___x_1516_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1537_; 
v_reuseFailAlloc_1537_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1537_, 0, v_key_1512_);
lean_ctor_set(v_reuseFailAlloc_1537_, 1, v_value_1513_);
lean_ctor_set(v_reuseFailAlloc_1537_, 2, v___x_1532_);
v___x_1534_ = v_reuseFailAlloc_1537_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
lean_object* v___x_1535_; 
v___x_1535_ = lean_array_uset(v_x_1510_, v___x_1531_, v___x_1534_);
v_x_1510_ = v___x_1535_;
v_x_1511_ = v_tail_1514_;
goto _start;
}
}
}
}
else
{
return v_x_1510_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2___redArg(lean_object* v_i_1541_, lean_object* v_source_1542_, lean_object* v_target_1543_){
_start:
{
lean_object* v___x_1544_; uint8_t v___x_1545_; 
v___x_1544_ = lean_array_get_size(v_source_1542_);
v___x_1545_ = lean_nat_dec_lt(v_i_1541_, v___x_1544_);
if (v___x_1545_ == 0)
{
lean_dec_ref(v_source_1542_);
lean_dec(v_i_1541_);
return v_target_1543_;
}
else
{
lean_object* v_xs_1546_; lean_object* v_es_1547_; lean_object* v___x_1548_; lean_object* v_source_1549_; lean_object* v_target_1550_; lean_object* v___x_1551_; lean_object* v___x_1552_; 
v_xs_1546_ = lean_ensure_exclusive_array(v_source_1542_);
v_es_1547_ = lean_array_fget_borrowed(v_xs_1546_, v_i_1541_);
v___x_1548_ = lean_box(0);
v_source_1549_ = lean_array_fset_exclusive_no_dec(v_xs_1546_, v_i_1541_, v___x_1548_);
v_target_1550_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2_spec__3___redArg(v_target_1543_, v_es_1547_);
v___x_1551_ = lean_unsigned_to_nat(1u);
v___x_1552_ = lean_nat_add(v_i_1541_, v___x_1551_);
lean_dec(v_i_1541_);
v_i_1541_ = v___x_1552_;
v_source_1542_ = v_source_1549_;
v_target_1543_ = v_target_1550_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1___redArg(lean_object* v_data_1554_){
_start:
{
lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v_nbuckets_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; 
v___x_1555_ = lean_array_get_size(v_data_1554_);
v___x_1556_ = lean_unsigned_to_nat(2u);
v_nbuckets_1557_ = lean_nat_mul(v___x_1555_, v___x_1556_);
v___x_1558_ = lean_unsigned_to_nat(0u);
v___x_1559_ = lean_box(0);
v___x_1560_ = lean_mk_array(v_nbuckets_1557_, v___x_1559_);
v___x_1561_ = lean_array_propagate_mark(v_data_1554_, v___x_1560_);
v___x_1562_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2___redArg(v___x_1558_, v_data_1554_, v___x_1561_);
return v___x_1562_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0___redArg(lean_object* v_a_1563_, lean_object* v_x_1564_){
_start:
{
if (!lean_is_scalar(v_x_1564_))
{
lean_object* v_key_1566_; lean_object* v_tail_1567_; uint8_t v___x_1568_; 
v_key_1566_ = lean_ctor_get(v_x_1564_, 0);
v_tail_1567_ = lean_ctor_get(v_x_1564_, 2);
v___x_1568_ = lean_name_eq(v_key_1566_, v_a_1563_);
if (v___x_1568_ == 0)
{
v_x_1564_ = v_tail_1567_;
goto _start;
}
else
{
return v___x_1568_;
}
}
else
{
uint8_t v___x_1565_; 
v___x_1565_ = 0;
return v___x_1565_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0___redArg___boxed(lean_object* v_a_1570_, lean_object* v_x_1571_){
_start:
{
uint8_t v_res_1572_; lean_object* v_r_1573_; 
v_res_1572_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0___redArg(v_a_1570_, v_x_1571_);
lean_dec(v_x_1571_);
lean_dec(v_a_1570_);
v_r_1573_ = lean_box(v_res_1572_);
return v_r_1573_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0___redArg(lean_object* v_m_1574_, lean_object* v_a_1575_, lean_object* v_b_1576_){
_start:
{
lean_object* v_size_1577_; lean_object* v_buckets_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1624_; 
v_size_1577_ = lean_ctor_get(v_m_1574_, 0);
v_buckets_1578_ = lean_ctor_get(v_m_1574_, 1);
v_isSharedCheck_1624_ = !lean_is_exclusive(v_m_1574_);
if (v_isSharedCheck_1624_ == 0)
{
v___x_1580_ = v_m_1574_;
v_isShared_1581_ = v_isSharedCheck_1624_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_buckets_1578_);
lean_inc(v_size_1577_);
lean_dec(v_m_1574_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1624_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1582_; uint64_t v___y_1584_; 
v___x_1582_ = lean_array_get_size(v_buckets_1578_);
if (lean_obj_tag(v_a_1575_) == 0)
{
uint64_t v___x_1622_; 
v___x_1622_ = 1723ULL;
v___y_1584_ = v___x_1622_;
goto v___jp_1583_;
}
else
{
uint64_t v_hash_1623_; 
v_hash_1623_ = lean_ctor_get_uint64(v_a_1575_, sizeof(void*)*2);
v___y_1584_ = v_hash_1623_;
goto v___jp_1583_;
}
v___jp_1583_:
{
uint64_t v___x_1585_; uint64_t v___x_1586_; uint64_t v_fold_1587_; uint64_t v___x_1588_; uint64_t v___x_1589_; uint64_t v___x_1590_; size_t v___x_1591_; size_t v___x_1592_; size_t v___x_1593_; size_t v___x_1594_; size_t v___x_1595_; lean_object* v_bkt_1596_; uint8_t v___x_1597_; 
v___x_1585_ = 32ULL;
v___x_1586_ = lean_uint64_shift_right(v___y_1584_, v___x_1585_);
v_fold_1587_ = lean_uint64_xor(v___y_1584_, v___x_1586_);
v___x_1588_ = 16ULL;
v___x_1589_ = lean_uint64_shift_right(v_fold_1587_, v___x_1588_);
v___x_1590_ = lean_uint64_xor(v_fold_1587_, v___x_1589_);
v___x_1591_ = lean_uint64_to_usize(v___x_1590_);
v___x_1592_ = lean_usize_of_nat(v___x_1582_);
v___x_1593_ = ((size_t)1ULL);
v___x_1594_ = lean_usize_sub(v___x_1592_, v___x_1593_);
v___x_1595_ = lean_usize_land(v___x_1591_, v___x_1594_);
v_bkt_1596_ = lean_array_uget_borrowed(v_buckets_1578_, v___x_1595_);
v___x_1597_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0___redArg(v_a_1575_, v_bkt_1596_);
if (v___x_1597_ == 0)
{
lean_object* v___x_1598_; lean_object* v_size_x27_1599_; lean_object* v___x_1600_; lean_object* v_buckets_x27_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; uint8_t v___x_1607_; 
v___x_1598_ = lean_unsigned_to_nat(1u);
v_size_x27_1599_ = lean_nat_add(v_size_1577_, v___x_1598_);
lean_dec(v_size_1577_);
lean_inc(v_bkt_1596_);
v___x_1600_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1600_, 0, v_a_1575_);
lean_ctor_set(v___x_1600_, 1, v_b_1576_);
lean_ctor_set(v___x_1600_, 2, v_bkt_1596_);
v_buckets_x27_1601_ = lean_array_uset(v_buckets_1578_, v___x_1595_, v___x_1600_);
v___x_1602_ = lean_unsigned_to_nat(4u);
v___x_1603_ = lean_nat_mul(v_size_x27_1599_, v___x_1602_);
v___x_1604_ = lean_unsigned_to_nat(3u);
v___x_1605_ = lean_nat_div(v___x_1603_, v___x_1604_);
lean_dec(v___x_1603_);
v___x_1606_ = lean_array_get_size(v_buckets_x27_1601_);
v___x_1607_ = lean_nat_dec_le(v___x_1605_, v___x_1606_);
lean_dec(v___x_1605_);
if (v___x_1607_ == 0)
{
lean_object* v_val_1608_; lean_object* v___x_1610_; 
v_val_1608_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1___redArg(v_buckets_x27_1601_);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 1, v_val_1608_);
lean_ctor_set(v___x_1580_, 0, v_size_x27_1599_);
v___x_1610_ = v___x_1580_;
goto v_reusejp_1609_;
}
else
{
lean_object* v_reuseFailAlloc_1611_; 
v_reuseFailAlloc_1611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1611_, 0, v_size_x27_1599_);
lean_ctor_set(v_reuseFailAlloc_1611_, 1, v_val_1608_);
v___x_1610_ = v_reuseFailAlloc_1611_;
goto v_reusejp_1609_;
}
v_reusejp_1609_:
{
return v___x_1610_;
}
}
else
{
lean_object* v___x_1613_; 
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 1, v_buckets_x27_1601_);
lean_ctor_set(v___x_1580_, 0, v_size_x27_1599_);
v___x_1613_ = v___x_1580_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v_size_x27_1599_);
lean_ctor_set(v_reuseFailAlloc_1614_, 1, v_buckets_x27_1601_);
v___x_1613_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
return v___x_1613_;
}
}
}
else
{
lean_object* v___x_1615_; lean_object* v_buckets_x27_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1620_; 
lean_inc(v_bkt_1596_);
v___x_1615_ = lean_box(0);
v_buckets_x27_1616_ = lean_array_uset(v_buckets_1578_, v___x_1595_, v___x_1615_);
v___x_1617_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__2___redArg(v_a_1575_, v_b_1576_, v_bkt_1596_);
v___x_1618_ = lean_array_uset(v_buckets_x27_1616_, v___x_1595_, v___x_1617_);
if (v_isShared_1581_ == 0)
{
lean_ctor_set(v___x_1580_, 1, v___x_1618_);
v___x_1620_ = v___x_1580_;
goto v_reusejp_1619_;
}
else
{
lean_object* v_reuseFailAlloc_1621_; 
v_reuseFailAlloc_1621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1621_, 0, v_size_1577_);
lean_ctor_set(v_reuseFailAlloc_1621_, 1, v___x_1618_);
v___x_1620_ = v_reuseFailAlloc_1621_;
goto v_reusejp_1619_;
}
v_reusejp_1619_:
{
return v___x_1620_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_registerSimpAttr(lean_object* v_attrName_1625_, lean_object* v_attrDescr_1626_, lean_object* v_ref_1627_){
_start:
{
lean_object* v___y_1629_; uint8_t v___y_1630_; 
lean_inc(v_ref_1627_);
{
struct lean_results_1 _res = l_Lean_Meta_mkSimpExt(v_ref_1627_);
v___y_1629_ = _res.v0;
v___y_1630_ = _res.v1;
}
if (v___y_1630_ == 0)
{
lean_object* v___y_1631_; uint8_t v___y_1632_; 
lean_inc(v___y_1629_);
lean_inc(v_attrName_1625_);
{
struct lean_results_1 _res = l_Lean_Meta_mkSimpAttr(v_attrName_1625_, v_attrDescr_1626_, v___y_1629_, v_ref_1627_);
v___y_1631_ = _res.v0;
v___y_1632_ = _res.v1;
}
if (v___y_1632_ == 0)
{
lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; uint8_t v_tag_1637_; 
lean_dec(v___y_1631_);
v___x_1633_ = l_Lean_Meta_simpExtensionMapRef;
v___x_1634_ = lean_st_ref_take(v___x_1633_);
lean_inc(v___y_1629_);
v___x_1635_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0___redArg(v___x_1634_, v_attrName_1625_, v___y_1629_);
v___x_1636_ = lean_st_ref_put(v___x_1633_, v___x_1635_);
v_tag_1637_ = 0;
struct lean_results_1 _res = {v___y_1629_, v_tag_1637_};
return _res;
}
else
{
uint8_t v_tag_1638_; 
lean_dec(v___y_1629_);
lean_dec(v_attrName_1625_);
v_tag_1638_ = 1;
struct lean_results_1 _res = {v___y_1631_, v_tag_1638_};
return _res;
}
}
else
{
lean_dec(v_ref_1627_);
lean_dec_ref(v_attrDescr_1626_);
lean_dec(v_attrName_1625_);
struct lean_results_1 _res = {v___y_1629_, v___y_1630_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_registerSimpAttr___boxed(lean_object* v_attrName_1639_, lean_object* v_attrDescr_1640_, lean_object* v_ref_1641_, lean_object* v_a_1642_){
_start:
{
lean_object* v_res_1643_; 
{
struct lean_results_1 _res = l_Lean_Meta_registerSimpAttr(v_attrName_1639_, v_attrDescr_1640_, v_ref_1641_);
v_res_1643_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1643_, 0, _res.v0);
}
return v_res_1643_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0(lean_object* v_00_u03b2_1644_, lean_object* v_m_1645_, lean_object* v_a_1646_, lean_object* v_b_1647_){
_start:
{
lean_object* v___x_1648_; 
v___x_1648_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0___redArg(v_m_1645_, v_a_1646_, v_b_1647_);
return v___x_1648_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0(lean_object* v_00_u03b2_1649_, lean_object* v_a_1650_, lean_object* v_x_1651_){
_start:
{
uint8_t v___x_1652_; 
v___x_1652_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0___redArg(v_a_1650_, v_x_1651_);
return v___x_1652_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1653_, lean_object* v_a_1654_, lean_object* v_x_1655_){
_start:
{
uint8_t v_res_1656_; lean_object* v_r_1657_; 
v_res_1656_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__0(v_00_u03b2_1653_, v_a_1654_, v_x_1655_);
lean_dec(v_x_1655_);
lean_dec(v_a_1654_);
v_r_1657_ = lean_box(v_res_1656_);
return v_r_1657_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1(lean_object* v_00_u03b2_1658_, lean_object* v_data_1659_){
_start:
{
lean_object* v___x_1660_; 
v___x_1660_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1___redArg(v_data_1659_);
return v___x_1660_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__2(lean_object* v_00_u03b2_1661_, lean_object* v_a_1662_, lean_object* v_b_1663_, lean_object* v_x_1664_){
_start:
{
lean_object* v___x_1665_; 
v___x_1665_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__2___redArg(v_a_1662_, v_b_1663_, v_x_1664_);
return v___x_1665_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1666_, lean_object* v_i_1667_, lean_object* v_source_1668_, lean_object* v_target_1669_){
_start:
{
lean_object* v___x_1670_; 
v___x_1670_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2___redArg(v_i_1667_, v_source_1668_, v_target_1669_);
return v___x_1670_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_1671_, lean_object* v_x_1672_, lean_object* v_x_1673_){
_start:
{
lean_object* v___x_1674_; 
v___x_1674_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_registerSimpAttr_spec__0_spec__1_spec__2_spec__3___redArg(v_x_1672_, v_x_1673_);
return v___x_1674_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; 
v___x_1686_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_));
v___x_1687_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_));
v___x_1688_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_));
return l_Lean_Meta_registerSimpAttr(v___x_1686_, v___x_1687_, v___x_1688_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2____boxed(lean_object* v_a_1691_){
_start:
{
lean_object* v_res_1692_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2_();
v_res_1692_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1692_, 0, _res.v0);
}
return v_res_1692_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
v___x_1703_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_));
v___x_1704_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_));
v___x_1705_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_));
return l_Lean_Meta_registerSimpAttr(v___x_1703_, v___x_1704_, v___x_1705_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2____boxed(lean_object* v_a_1708_){
_start:
{
lean_object* v_res_1709_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2_();
v_res_1709_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1709_, 0, _res.v0);
}
return v_res_1709_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getSimpTheorems___redArg(lean_object* v_a_1710_){
_start:
{
lean_object* v___x_1712_; 
v___x_1712_ = l_Lean_Meta_simpExtension;
return l_Lean_Meta_SimpExtension_getTheorems___redArg(v___x_1712_, v_a_1710_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getSimpTheorems___redArg___boxed(lean_object* v_a_1715_, lean_object* v_a_1716_){
_start:
{
lean_object* v_res_1717_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSimpTheorems___redArg(v_a_1715_);
v_res_1717_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1717_, 0, _res.v0);
}
lean_dec(v_a_1715_);
return v_res_1717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getSimpTheorems(lean_object* v_a_1718_, lean_object* v_a_1719_){
_start:
{
return l_Lean_Meta_getSimpTheorems___redArg(v_a_1719_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getSimpTheorems___boxed(lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_){
_start:
{
lean_object* v_res_1726_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSimpTheorems(v_a_1723_, v_a_1724_);
v_res_1726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1726_, 0, _res.v0);
}
lean_dec(v_a_1724_);
lean_dec_ref(v_a_1723_);
return v_res_1726_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getSEvalTheorems___redArg(lean_object* v_a_1727_){
_start:
{
lean_object* v___x_1729_; 
v___x_1729_ = l_Lean_Meta_sevalSimpExtension;
return l_Lean_Meta_SimpExtension_getTheorems___redArg(v___x_1729_, v_a_1727_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getSEvalTheorems___redArg___boxed(lean_object* v_a_1732_, lean_object* v_a_1733_){
_start:
{
lean_object* v_res_1734_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSEvalTheorems___redArg(v_a_1732_);
v_res_1734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1734_, 0, _res.v0);
}
lean_dec(v_a_1732_);
return v_res_1734_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getSEvalTheorems(lean_object* v_a_1735_, lean_object* v_a_1736_){
_start:
{
return l_Lean_Meta_getSEvalTheorems___redArg(v_a_1736_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getSEvalTheorems___boxed(lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_){
_start:
{
lean_object* v_res_1743_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSEvalTheorems(v_a_1740_, v_a_1741_);
v_res_1743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1743_, 0, _res.v0);
}
lean_dec(v_a_1741_);
lean_dec_ref(v_a_1740_);
return v_res_1743_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Context_mkDefault___redArg(lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_){
_start:
{
lean_object* v___y_1755_; uint8_t v___y_1756_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSimpTheorems___redArg(v_a_1753_);
v___y_1755_ = _res.v0;
v___y_1756_ = _res.v1;
}
if (v___y_1756_ == 0)
{
lean_object* v___y_1757_; uint8_t v___y_1758_; 
{
struct lean_results_1 _res = l_Lean_Meta_getSimpCongrTheorems___redArg(v_a_1753_);
v___y_1757_ = _res.v0;
v___y_1758_ = _res.v1;
}
if (v___y_1758_ == 0)
{
lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; 
v___x_1759_ = ((lean_object*)(l_Lean_Meta_Simp_Context_mkDefault___redArg___closed__0));
v___x_1760_ = lean_unsigned_to_nat(1u);
v___x_1761_ = lean_mk_empty_array_with_capacity(v___x_1760_);
v___x_1762_ = lean_array_push(v___x_1761_, v___y_1755_);
v___x_1763_ = l_Lean_Options_empty;
return l_Lean_Meta_Simp_mkContext___redArg(v___x_1759_, v___x_1762_, v___y_1757_, v___x_1763_, v_a_1751_, v_a_1752_, v_a_1753_);
}
else
{
uint8_t v_tag_1766_; 
lean_dec(v___y_1755_);
v_tag_1766_ = 1;
struct lean_results_1 _res = {v___y_1757_, v_tag_1766_};
return _res;
}
}
else
{
uint8_t v_tag_1767_; 
v_tag_1767_ = 1;
struct lean_results_1 _res = {v___y_1755_, v_tag_1767_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Context_mkDefault___redArg___boxed(lean_object* v_a_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_){
_start:
{
lean_object* v_res_1772_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Context_mkDefault___redArg(v_a_1768_, v_a_1769_, v_a_1770_);
v_res_1772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1772_, 0, _res.v0);
}
lean_dec(v_a_1770_);
lean_dec_ref(v_a_1769_);
lean_dec_ref(v_a_1768_);
return v_res_1772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_Context_mkDefault(lean_object* v_a_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_){
_start:
{
return l_Lean_Meta_Simp_Context_mkDefault___redArg(v_a_1773_, v_a_1775_, v_a_1776_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_Context_mkDefault___boxed(lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_){
_start:
{
lean_object* v_res_1785_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Context_mkDefault(v_a_1780_, v_a_1781_, v_a_1782_, v_a_1783_);
v_res_1785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1785_, 0, _res.v0);
}
lean_dec(v_a_1783_);
lean_dec_ref(v_a_1782_);
lean_dec(v_a_1781_);
lean_dec_ref(v_a_1780_);
return v_res_1785_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Simproc(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Attr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_3725168437____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_simpExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_simpExtension);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_Attr_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_Attr_1436443379____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_sevalSimpExtension = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_sevalSimpExtension);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_Attr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l_Lean_Meta_mkSimpAttr___auto__1 = _init_l_Lean_Meta_mkSimpAttr___auto__1();
lean_mark_persistent(l_Lean_Meta_mkSimpAttr___auto__1);
l_Lean_Meta_registerSimpAttr___auto__1 = _init_l_Lean_Meta_registerSimpAttr___auto__1();
lean_mark_persistent(l_Lean_Meta_registerSimpAttr___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_Simproc(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_Attr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_Attr(builtin);
}
#ifdef __cplusplus
}
#endif
