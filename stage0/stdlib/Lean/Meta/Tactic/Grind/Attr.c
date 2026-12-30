// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Attr
// Imports: public import Lean.Meta.Tactic.Grind.Injective public import Lean.Meta.Tactic.Grind.Cases public import Lean.Meta.Tactic.Grind.ExtAttr public import Lean.Meta.Tactic.Simp.Attr public import Lean.Meta.Tactic.Grind.Homo public import Lean.Meta.Sym.DSimp.Rewrite import Lean.Meta.Sym.Simp.Attr import Lean.ExtraModUses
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
lean_object* l_Std_HashMap_instInhabited___redArg();
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Environment_header(lean_object*);
extern lean_object* l_Lean_instInhabitedEffectiveImport_default;
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_isCasesAttrCandidate(lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_instInhabitedExtensionState_default;
lean_object* l_Lean_ScopedEnvExtension_getState___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Theorems_contains___redArg(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Theorems_eraseDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_ScopedEnvExtension_modifyState___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_maxView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_minView___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_throwNotMarkedWithGrindAttribute___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_ExtTheorems_eraseDecl(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_ensureNotBuiltinCases(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_CasesTypes_eraseDecl(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGlobalSymbolPriorities___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Extension_addEMatchAttr(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkExtension(lean_object*);
uint64_t l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_mkSimpExt(lean_object*);
struct lean_results_1 l_Lean_Meta_addDeclToUnfold(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_getReducibilityStatusCore(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkTheoremsFromDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_Meta_Sym_Simp_Theorems_insert(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_DSimp_Decls_addEntry(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerSimpleScopedEnvExtension___redArg(lean_object*);
lean_object* l_Lean_ScopedEnvExtension_addCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_DSimp_Decls_mkEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_Syntax_isNatLit_x3f(lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_validateCasesAttr(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isCasesAttrPredicateCandidate_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isCasesAttrCandidate_x3f(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isInductivePredicate_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Extension_addEMatchAttrAndSuggest(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_validateExtAttr(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_addSymbolPriorityAttr(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Extension_addInjectiveAttr(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkSimpTheoremFromConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkTheoremFromDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Origin_key(lean_object*);
uint8_t l_Lean_instBEqAttributeKind_beq(uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_Grind_addHomoAttr(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_addHomoPredAttr(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_indirectModUseExt;
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint8_t l_Lean_isMarkedMeta(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerBuiltinAttribute(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Meta_Grind_Theorems_find___redArg(lean_object*, lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_note(lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_wasOriginallyTheorem(lean_object*, lean_object*);
uint8_t l_Lean_ConstantInfo_isCtor(lean_object*);
uint8_t l_Lean_ConstantInfo_isAxiom(lean_object*);
struct lean_results_1 l_Lean_Meta_getEqnsFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
struct lean_results_1 l_Lean_Meta_isSimpTheoremFromConstGuardedBy(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerAutomationAttr(lean_object*, lean_object*);
lean_object* lean_name_append_after(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Sym_Simp_instInhabitedTheorem_default;
lean_object* l_Lean_mkAtom(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Meta_Grind_CasesTypes_isSplit(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "normExt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(160, 56, 216, 97, 9, 85, 52, 211)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(1, 117, 24, 11, 244, 218, 170, 88)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_normExt;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "norm"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sym"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(55, 82, 242, 154, 5, 26, 236, 5)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(106, 98, 249, 2, 230, 183, 10, 208)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__6_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__6_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__6_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__7_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__6_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__7_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__7_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__9_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__7_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__9_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__9_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__10_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__9_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(53, 20, 57, 191, 103, 250, 161, 8)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__10_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__10_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Attr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__12_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__10_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(109, 254, 122, 13, 209, 4, 96, 59)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__12_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__12_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__13_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__12_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(88, 171, 221, 227, 25, 133, 195, 21)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__13_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__13_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__14_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__13_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(209, 72, 241, 93, 31, 88, 24, 156)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__14_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__14_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__15_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__14_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(177, 99, 64, 101, 196, 242, 78, 191)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__15_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__15_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__16_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__15_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(79, 102, 233, 244, 63, 110, 171, 66)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__16_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__16_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__17_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__17_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__17_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__18_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__16_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__17_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(206, 38, 22, 238, 56, 195, 101, 225)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__18_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__18_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__19_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__19_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__19_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__20_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__18_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__19_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(207, 32, 197, 231, 9, 105, 134, 78)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__20_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__20_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__21_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__20_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(226, 8, 248, 216, 120, 97, 211, 252)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__21_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__21_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__22_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__21_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(246, 115, 203, 254, 31, 135, 121, 67)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__22_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__22_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__22_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(11, 182, 250, 113, 105, 31, 65, 165)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__24_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(157, 202, 156, 167, 66, 153, 39, 151)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__24_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__24_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__24_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(165, 187, 236, 120, 172, 89, 32, 25)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__26_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)(((size_t)(448808965) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(24, 160, 99, 55, 202, 33, 244, 33)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__26_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__26_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__26_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(223, 159, 216, 39, 51, 61, 141, 72)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__29_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__29_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__29_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__30_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__29_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(231, 73, 198, 215, 12, 41, 81, 204)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__30_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__30_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__31_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__30_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(146, 108, 201, 9, 220, 24, 56, 112)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__31_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__31_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2____boxed(lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__1;
static lean_once_cell_t l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__2;
static lean_once_cell_t l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__3;
static lean_once_cell_t l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__4;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instInhabitedNormSymTheorems;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_pre_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_pre_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_post_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_post_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_dsimp_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_dsimp_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_instInhabitedNormSymEntry_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instInhabitedNormSymEntry_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instInhabitedNormSymEntry_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instInhabitedNormSymEntry;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymTheorems_addEntry(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_NormSymEntry_declName_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed(lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "normSymExt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(160, 56, 216, 97, 9, 85, 52, 211)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(235, 33, 18, 12, 138, 185, 216, 45)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value;
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_NormSymTheorems_addEntry, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_normSymExt;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "skipping `"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__4;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`: "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__6;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "`, not a global declaration"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__3;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__4;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__6;
static lean_once_cell_t l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormTheorem_spec__2(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormTheorem_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addNormTheorem(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNormTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1___redArg(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_addNormSymDeclToUnfold___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "skipping unfold `"};
static const lean_object* l_Lean_Meta_Grind_addNormSymDeclToUnfold___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_addNormSymDeclToUnfold___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_addNormSymDeclToUnfold___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_addNormSymDeclToUnfold___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addNormSymDeclToUnfold(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNormSymDeclToUnfold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addNormDeclToUnfold(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNormDeclToUnfold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ematch_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ematch_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_cases_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_cases_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_intro_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_intro_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_infer_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_infer_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ext_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ext_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_symbol_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_symbol_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_inj_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_inj_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_funCC_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_funCC_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_norm_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_norm_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_unfold_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_unfold_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_homo_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_homo_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_homoPred_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_homoPred_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__0;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__1;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__2;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3;
static lean_once_cell_t l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindMod"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 252, 83, 80, 136, 168, 19, 119)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "unexpected `grind` theorem kind: `"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_getAttrKindCore___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__4;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_getAttrKindCore___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__6;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "grindEq"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__8_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__7_value),LEAN_SCALAR_PTR_LITERAL(179, 34, 219, 24, 240, 38, 65, 204)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindDef"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__10_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__9_value),LEAN_SCALAR_PTR_LITERAL(66, 218, 12, 28, 39, 29, 4, 77)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__10_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindFwd"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__12_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__12_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__11_value),LEAN_SCALAR_PTR_LITERAL(121, 161, 177, 116, 112, 162, 92, 47)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__12_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindBwd"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__14_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__14_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__14_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__14_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__13_value),LEAN_SCALAR_PTR_LITERAL(114, 163, 57, 243, 160, 41, 114, 23)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__14_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindEqRhs"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__15_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__16_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__16_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__15_value),LEAN_SCALAR_PTR_LITERAL(222, 187, 148, 221, 105, 213, 199, 68)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__16_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "grindEqBoth"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__17 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__17_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__18_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__18_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__18_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__17_value),LEAN_SCALAR_PTR_LITERAL(79, 230, 133, 190, 186, 228, 109, 128)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__18_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindEqBwd"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__19_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__20_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__20_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__20_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__20_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__19_value),LEAN_SCALAR_PTR_LITERAL(250, 57, 23, 180, 238, 116, 90, 53)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__20 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__20_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "grindLR"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__21 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__21_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__22_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__22_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__22_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__22_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__21_value),LEAN_SCALAR_PTR_LITERAL(152, 111, 188, 78, 132, 212, 97, 164)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__22 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__22_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "grindRL"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__23 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__23_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__24_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__24_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__24_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__24_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__24_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__23_value),LEAN_SCALAR_PTR_LITERAL(84, 112, 237, 169, 105, 148, 42, 205)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__24 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__24_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindUsr"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__25 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__25_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__26_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__26_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__26_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__26_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__25_value),LEAN_SCALAR_PTR_LITERAL(204, 58, 160, 148, 192, 167, 114, 18)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__26 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__26_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindGen"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__27 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__27_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__28_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__28_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__28_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__28_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__28_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__27_value),LEAN_SCALAR_PTR_LITERAL(186, 203, 120, 147, 97, 215, 208, 134)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__28 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__28_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindCases"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__29 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__29_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__30_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__30_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__30_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__30_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__30_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__29_value),LEAN_SCALAR_PTR_LITERAL(85, 142, 28, 230, 49, 50, 229, 162)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__30 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__30_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "grindCasesEager"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__31 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__31_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__32_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__32_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__32_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__32_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__32_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__32_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__31_value),LEAN_SCALAR_PTR_LITERAL(75, 210, 92, 40, 190, 183, 142, 70)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__32 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__32_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindIntro"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__33 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__33_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__34_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__34_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__34_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__34_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__34_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__34_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__33_value),LEAN_SCALAR_PTR_LITERAL(142, 126, 114, 89, 237, 253, 56, 138)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__34 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__34_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindExt"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__35 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__35_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__36_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__36_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__36_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__36_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__36_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__35_value),LEAN_SCALAR_PTR_LITERAL(147, 193, 153, 166, 243, 149, 163, 253)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__36 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__36_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindInj"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__37 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__37_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__38_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__38_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__38_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__38_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__38_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__38_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__37_value),LEAN_SCALAR_PTR_LITERAL(223, 225, 41, 9, 21, 5, 145, 193)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__38 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__38_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grindFunCC"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__39 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__39_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__40_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__40_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__40_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__40_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__40_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__40_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__39_value),LEAN_SCALAR_PTR_LITERAL(217, 20, 186, 134, 249, 79, 78, 43)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__40 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__40_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "grindNorm"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__41 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__41_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__42_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__42_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__42_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__42_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__42_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__42_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__41_value),LEAN_SCALAR_PTR_LITERAL(166, 126, 146, 239, 104, 253, 29, 148)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__42 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__42_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "grindUnfold"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__43 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__43_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__44_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__44_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__44_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__44_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__44_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__44_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__43_value),LEAN_SCALAR_PTR_LITERAL(214, 181, 37, 92, 122, 232, 164, 219)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__44 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__44_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindHom"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__45 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__45_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__46_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__46_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__46_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__46_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__46_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__46_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__45_value),LEAN_SCALAR_PTR_LITERAL(14, 226, 234, 13, 148, 139, 225, 180)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__46 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__46_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "grindHomFallback"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__47 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__47_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__48_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__48_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__48_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__48_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__48_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__48_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__47_value),LEAN_SCALAR_PTR_LITERAL(140, 210, 151, 50, 71, 98, 251, 189)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__48 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__48_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "grindHomPred"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__49 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__49_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__50_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__50_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__50_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__50_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__50_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__50_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__49_value),LEAN_SCALAR_PTR_LITERAL(1, 153, 163, 64, 153, 27, 218, 140)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__50 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__50_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindSym"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__51 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__51_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__52_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__52_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__52_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__52_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__52_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(7, 175, 252, 195, 22, 42, 161, 63)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__52_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__51_value),LEAN_SCALAR_PTR_LITERAL(104, 204, 11, 169, 55, 109, 254, 23)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__52 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__52_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "priority expected"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__53 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__53_value;
static lean_once_cell_t l_Lean_Meta_Grind_getAttrKindCore___closed__54_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__54;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "simpPost"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__55 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__55_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__56_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__56_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__56_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__56_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__56_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__56_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__55_value),LEAN_SCALAR_PTR_LITERAL(38, 218, 35, 149, 208, 200, 230, 161)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__56 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__56_value;
static const lean_string_object l_Lean_Meta_Grind_getAttrKindCore___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "simpPre"};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__57 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__57_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__58_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__58_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__58_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__58_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__58_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__58_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__57_value),LEAN_SCALAR_PTR_LITERAL(197, 59, 48, 6, 36, 81, 149, 152)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__58 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__58_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(9) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__59 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__59_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__60 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__60_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(6) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__61 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__61_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__62 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__62_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__63 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__63_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__64 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__64_value;
static const lean_ctor_object l_Lean_Meta_Grind_getAttrKindCore___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__64_value)}};
static const lean_object* l_Lean_Meta_Grind_getAttrKindCore___closed__65 = (const lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__65_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getAttrKindCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getAttrKindCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getAttrKindFromOpt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getAttrKindFromOpt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "the modifier `usr` is only relevant in parameters for `grind only`"};
static const lean_object* l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_throwInvalidUsrModifier(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_throwInvalidUsrModifier___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addExtAttr(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addExtAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addFunCCAttr(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addFunCCAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseExtAttr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseExtAttr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseExtAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseCasesAttr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseCasesAttr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseCasesAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseEMatchAttr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseEMatchAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseEMatchAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseInjectiveAttr___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseInjectiveAttr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseInjectiveAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__0 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__0_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__1;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__2 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__2_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__3;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__4 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__4_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__21;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7_spec__9(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6_spec__7(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 140, 85, 215, 241, 69, 7, 118)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__1_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(223, 90, 160, 238, 133, 180, 23, 239)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "exact"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(108, 106, 111, 83, 219, 207, 32, 208)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__9;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "declName"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__12_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__13_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__13_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__11_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__13_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__12_value),LEAN_SCALAR_PTR_LITERAL(113, 211, 58, 33, 138, 196, 138, 106)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "decl_name%"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__14_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__15;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__16;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__17;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__18;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__19;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__20;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__21;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__22;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__23;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__24;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__25;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 24, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 1, 1, 0),LEAN_SCALAR_PTR_LITERAL(1, 1, 0, 1, 1, 1, 2, 1),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 1, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint64_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__7;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__8;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__12;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 115, .m_capacity = 115, .m_length = 114, .m_data = "\?]` is a helper attribute for displaying inferred patterns, if you want to remove the attribute, consider using `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__13_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__14;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "]` instead"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__15_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__16;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 8}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "cannot mark declaration to be unfolded by `grind`"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "invalid `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " intro]`, `"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "` is not an inductive predicate"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__7;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "symbol priorities must be set using the default `[grind]` attribute"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "normalizer must be set using the default `[grind]` attribute"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__12;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "declaration to unfold must be set using the default `[grind]` attribute"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__13_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__14;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "homomorphism rules must be set using the default `[grind]` attribute"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__15_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__16;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "homomorphism predicates must be set using the default `[grind]` attribute"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__17_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__18;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___lam__0(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__0;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__1;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__2;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__3;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "extraModUses"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__4 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__4_value;
static const lean_ctor_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__4_value),LEAN_SCALAR_PTR_LITERAL(27, 95, 70, 98, 97, 66, 56, 109)}};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__5 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__5_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " extra mod use "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__6 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__6_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__7;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " of "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__8 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__8_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__9;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__10;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__11;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "recording "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__12 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__12_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__13;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__14 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__14_value;
static lean_once_cell_t l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__15;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "regular"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__16 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__16_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__17 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__17_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "private"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__18 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__18_value;
static const lean_string_object l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__19 = (const lean_object*)&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__19_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__0;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__1;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__2;
static lean_once_cell_t l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__3;
static const lean_array_object l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__4 = (const lean_object*)&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__4(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "When applied to an equational theorem, `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " =]`, `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " =_]`, or `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = " _=_]`will mark the theorem for use in heuristic instantiations by the `"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 136, .m_capacity = 136, .m_length = 135, .m_data = "` tactic,\n      using respectively the left-hand side, the right-hand side, or both sides of the theorem.When applied to a function, `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 112, .m_capacity = 112, .m_length = 111, .m_data = " =]` automatically annotates the equational theorems associated with that function.When applied to a theorem `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 183, .m_capacity = 183, .m_length = 180, .m_data = " ←]` will instantiate the theorem whenever it encounters the conclusion of the theorem\n      (that is, it will use the theorem for backwards reasoning).When applied to a theorem `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 190, .m_capacity = 190, .m_length = 187, .m_data = " →]` will instantiate the theorem whenever it encounters sufficiently many of the propositional hypotheses\n      (that is, it will use the theorem for forwards reasoning).The attribute `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "]` by itself will effectively try `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 68, .m_data = " ←]` (if the conclusion is sufficient for instantiation) and then `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 165, .m_capacity = 165, .m_length = 162, .m_data = " →]`.The `grind` tactic utilizes annotated theorems to add instances of matching patterns into the local context during proof search.For example, if a theorem `@["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 179, .m_capacity = 179, .m_length = 178, .m_data = " =] theorem foo_idempotent : foo (foo x) = foo x` is annotated,`grind` will add an instance of this theorem to the local context whenever it encounters the pattern `foo (foo x)`."};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "The `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "]` attribute is used to annotate declarations."};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "\?]` attribute is identical to the `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "]` attribute, but displays inferred pattern information."};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 90, .m_capacity = 90, .m_length = 89, .m_data = "!]` attribute is used to annotate declarations, but selecting minimal indexable subterms."};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "!\?]` attribute is identical to the `["};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 58, .m_capacity = 58, .m_length = 57, .m_data = "!]` attribute, but displays inferred pattern information."};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__19_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\?"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "!"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__21_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "!\?"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__22_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_extensionMapRef;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getExtension_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getExtension_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_registerAttr___auto__1;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_registerAttr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_registerAttr___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(160, 56, 216, 97, 9, 85, 52, 211)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2__value_aux_2),((lean_object*)&l_Lean_Meta_Grind_getAttrKindCore___closed__35_value),LEAN_SCALAR_PTR_LITERAL(160, 1, 171, 211, 177, 132, 129, 49)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_grindExt;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lia"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(12, 161, 226, 116, 111, 153, 146, 212)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "liaExt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(160, 56, 216, 97, 9, 85, 52, 211)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(148, 224, 62, 90, 13, 174, 224, 246)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_liaExt;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isGlobalSplit___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isGlobalSplit___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isGlobalSplit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isGlobalSplit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2_));
return l_Lean_Meta_mkSimpExt(v___x_11_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2____boxed(lean_object* v_a_14_){
_start:
{
lean_object* v_res_15_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2_();
v_res_15_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_15_, 0, _res.v0);
}
return v_res_15_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_94_; uint8_t v___x_95_; lean_object* v___x_96_; 
v___x_94_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_));
v___x_95_ = 0;
v___x_96_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__31_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_94_, v___x_95_, v___x_96_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2____boxed(lean_object* v_a_99_){
_start:
{
lean_object* v_res_100_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_();
v_res_100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_100_, 0, _res.v0);
}
return v_res_100_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0(void){
_start:
{
lean_object* v___x_101_; 
v___x_101_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_101_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__1(void){
_start:
{
lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_102_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0);
v___x_103_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_103_, 0, v___x_102_);
return v___x_103_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__2(void){
_start:
{
lean_object* v___x_104_; lean_object* v___x_105_; 
v___x_104_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__1, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__1_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__1);
v___x_105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_105_, 0, v___x_104_);
lean_ctor_set(v___x_105_, 1, v___x_104_);
return v___x_105_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__3(void){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_106_ = l_Lean_NameSet_empty;
v___x_107_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__2, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__2_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__2);
v___x_108_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_108_, 0, v___x_107_);
lean_ctor_set(v___x_108_, 1, v___x_106_);
return v___x_108_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__4(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_109_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__3, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__3_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__3);
v___x_110_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__2, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__2_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__2);
v___x_111_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
lean_ctor_set(v___x_111_, 1, v___x_110_);
lean_ctor_set(v___x_111_, 2, v___x_109_);
return v___x_111_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default(void){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__4, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__4_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__4);
return v___x_112_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems(void){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default;
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_ctorIdx___impl(lean_object* v_x_114_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = lean_obj_tag_nat(v_x_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_ctorIdx___impl___boxed(lean_object* v_x_116_){
_start:
{
lean_object* v_res_117_; 
v_res_117_ = l_Lean_Meta_Grind_NormSymEntry_ctorIdx___impl(v_x_116_);
lean_dec_ref(v_x_116_);
return v_res_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_ctorElim___redArg(lean_object* v_t_118_, lean_object* v_k_119_){
_start:
{
lean_object* v_thm_120_; lean_object* v___x_121_; 
v_thm_120_ = lean_ctor_get(v_t_118_, 0);
lean_inc_ref(v_thm_120_);
lean_dec_ref(v_t_118_);
v___x_121_ = lean_apply_1(v_k_119_, v_thm_120_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_ctorElim(lean_object* v_motive_122_, lean_object* v_ctorIdx_123_, lean_object* v_t_124_, lean_object* v_h_125_, lean_object* v_k_126_){
_start:
{
lean_object* v___x_127_; 
v___x_127_ = l_Lean_Meta_Grind_NormSymEntry_ctorElim___redArg(v_t_124_, v_k_126_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_ctorElim___boxed(lean_object* v_motive_128_, lean_object* v_ctorIdx_129_, lean_object* v_t_130_, lean_object* v_h_131_, lean_object* v_k_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = l_Lean_Meta_Grind_NormSymEntry_ctorElim(v_motive_128_, v_ctorIdx_129_, v_t_130_, v_h_131_, v_k_132_);
lean_dec(v_ctorIdx_129_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_pre_elim___redArg(lean_object* v_t_134_, lean_object* v_pre_135_){
_start:
{
lean_object* v___x_136_; 
v___x_136_ = l_Lean_Meta_Grind_NormSymEntry_ctorElim___redArg(v_t_134_, v_pre_135_);
return v___x_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_pre_elim(lean_object* v_motive_137_, lean_object* v_t_138_, lean_object* v_h_139_, lean_object* v_pre_140_){
_start:
{
lean_object* v___x_141_; 
v___x_141_ = l_Lean_Meta_Grind_NormSymEntry_ctorElim___redArg(v_t_138_, v_pre_140_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_post_elim___redArg(lean_object* v_t_142_, lean_object* v_post_143_){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = l_Lean_Meta_Grind_NormSymEntry_ctorElim___redArg(v_t_142_, v_post_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_post_elim(lean_object* v_motive_145_, lean_object* v_t_146_, lean_object* v_h_147_, lean_object* v_post_148_){
_start:
{
lean_object* v___x_149_; 
v___x_149_ = l_Lean_Meta_Grind_NormSymEntry_ctorElim___redArg(v_t_146_, v_post_148_);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_dsimp_elim___redArg(lean_object* v_t_150_, lean_object* v_dsimp_151_){
_start:
{
lean_object* v___x_152_; 
v___x_152_ = l_Lean_Meta_Grind_NormSymEntry_ctorElim___redArg(v_t_150_, v_dsimp_151_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymEntry_dsimp_elim(lean_object* v_motive_153_, lean_object* v_t_154_, lean_object* v_h_155_, lean_object* v_dsimp_156_){
_start:
{
lean_object* v___x_157_; 
v___x_157_ = l_Lean_Meta_Grind_NormSymEntry_ctorElim___redArg(v_t_154_, v_dsimp_156_);
return v___x_157_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedNormSymEntry_default___closed__0(void){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_158_ = l_Lean_Meta_Sym_Simp_instInhabitedTheorem_default;
v___x_159_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_159_, 0, v___x_158_);
return v___x_159_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedNormSymEntry_default(void){
_start:
{
lean_object* v___x_160_; 
v___x_160_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymEntry_default___closed__0, &l_Lean_Meta_Grind_instInhabitedNormSymEntry_default___closed__0_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymEntry_default___closed__0);
return v___x_160_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedNormSymEntry(void){
_start:
{
lean_object* v___x_161_; 
v___x_161_ = l_Lean_Meta_Grind_instInhabitedNormSymEntry_default;
return v___x_161_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_NormSymTheorems_addEntry(lean_object* v_s_162_, lean_object* v_x_163_){
_start:
{
switch(lean_ptr_tag(v_x_163_))
{
case 0:
{
lean_object* v_thm_164_; lean_object* v_pre_165_; lean_object* v_post_166_; lean_object* v_dsimp_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_175_; 
v_thm_164_ = lean_ctor_get(v_x_163_, 0);
lean_inc_ref(v_thm_164_);
lean_dec_ref_known(v_x_163_, 1);
v_pre_165_ = lean_ctor_get(v_s_162_, 0);
v_post_166_ = lean_ctor_get(v_s_162_, 1);
v_dsimp_167_ = lean_ctor_get(v_s_162_, 2);
v_isSharedCheck_175_ = !lean_is_exclusive(v_s_162_);
if (v_isSharedCheck_175_ == 0)
{
v___x_169_ = v_s_162_;
v_isShared_170_ = v_isSharedCheck_175_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_dsimp_167_);
lean_inc(v_post_166_);
lean_inc(v_pre_165_);
lean_dec(v_s_162_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_175_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
lean_object* v___x_171_; lean_object* v___x_173_; 
v___x_171_ = l_Lean_Meta_Sym_Simp_Theorems_insert(v_pre_165_, v_thm_164_);
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 0, v___x_171_);
v___x_173_ = v___x_169_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v___x_171_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_post_166_);
lean_ctor_set(v_reuseFailAlloc_174_, 2, v_dsimp_167_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
case 1:
{
lean_object* v_thm_176_; lean_object* v_pre_177_; lean_object* v_post_178_; lean_object* v_dsimp_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_187_; 
v_thm_176_ = lean_ctor_get(v_x_163_, 0);
lean_inc_ref(v_thm_176_);
lean_dec_ref_known(v_x_163_, 1);
v_pre_177_ = lean_ctor_get(v_s_162_, 0);
v_post_178_ = lean_ctor_get(v_s_162_, 1);
v_dsimp_179_ = lean_ctor_get(v_s_162_, 2);
v_isSharedCheck_187_ = !lean_is_exclusive(v_s_162_);
if (v_isSharedCheck_187_ == 0)
{
v___x_181_ = v_s_162_;
v_isShared_182_ = v_isSharedCheck_187_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_dsimp_179_);
lean_inc(v_post_178_);
lean_inc(v_pre_177_);
lean_dec(v_s_162_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_187_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_183_ = l_Lean_Meta_Sym_Simp_Theorems_insert(v_post_178_, v_thm_176_);
if (v_isShared_182_ == 0)
{
lean_ctor_set(v___x_181_, 1, v___x_183_);
v___x_185_ = v___x_181_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v_pre_177_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_186_, 2, v_dsimp_179_);
v___x_185_ = v_reuseFailAlloc_186_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
return v___x_185_;
}
}
}
case 2:
{
lean_object* v_entry_188_; lean_object* v_pre_189_; lean_object* v_post_190_; lean_object* v_dsimp_191_; lean_object* v___x_193_; uint8_t v_isShared_194_; uint8_t v_isSharedCheck_199_; 
v_entry_188_ = lean_ctor_get(v_x_163_, 0);
lean_inc_ref(v_entry_188_);
lean_dec_ref_known(v_x_163_, 1);
v_pre_189_ = lean_ctor_get(v_s_162_, 0);
v_post_190_ = lean_ctor_get(v_s_162_, 1);
v_dsimp_191_ = lean_ctor_get(v_s_162_, 2);
v_isSharedCheck_199_ = !lean_is_exclusive(v_s_162_);
if (v_isSharedCheck_199_ == 0)
{
v___x_193_ = v_s_162_;
v_isShared_194_ = v_isSharedCheck_199_;
goto v_resetjp_192_;
}
else
{
lean_inc(v_dsimp_191_);
lean_inc(v_post_190_);
lean_inc(v_pre_189_);
lean_dec(v_s_162_);
v___x_193_ = lean_box(0);
v_isShared_194_ = v_isSharedCheck_199_;
goto v_resetjp_192_;
}
v_resetjp_192_:
{
lean_object* v___x_195_; lean_object* v___x_197_; 
v___x_195_ = l_Lean_Meta_Sym_DSimp_Decls_addEntry(v_dsimp_191_, v_entry_188_);
if (v_isShared_194_ == 0)
{
lean_ctor_set(v___x_193_, 2, v___x_195_);
v___x_197_ = v___x_193_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v_pre_189_);
lean_ctor_set(v_reuseFailAlloc_198_, 1, v_post_190_);
lean_ctor_set(v_reuseFailAlloc_198_, 2, v___x_195_);
v___x_197_ = v_reuseFailAlloc_198_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
return v___x_197_;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_NormSymEntry_declName_x3f(lean_object* v_x_200_){
_start:
{
lean_object* v_thm_202_; 
if (lean_ptr_tag(v_x_200_) == 2)
{
lean_object* v_entry_207_; 
v_entry_207_ = lean_ctor_get(v_x_200_, 0);
lean_inc_ref(v_entry_207_);
lean_dec_ref_known(v_x_200_, 1);
if (lean_ptr_tag(v_entry_207_) == 0)
{
lean_object* v_thm_208_; 
v_thm_208_ = lean_ctor_get(v_entry_207_, 0);
lean_inc_ref(v_thm_208_);
lean_dec_ref_known(v_entry_207_, 1);
v_thm_202_ = v_thm_208_;
goto v___jp_201_;
}
else
{
lean_object* v_declName_209_; lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_216_; 
v_declName_209_ = lean_ctor_get(v_entry_207_, 0);
v_isSharedCheck_216_ = !lean_is_exclusive(v_entry_207_);
if (v_isSharedCheck_216_ == 0)
{
v___x_211_ = v_entry_207_;
v_isShared_212_ = v_isSharedCheck_216_;
goto v_resetjp_210_;
}
else
{
lean_inc(v_declName_209_);
lean_dec(v_entry_207_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_216_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v___x_214_; 
if (v_isShared_212_ == 0)
{
v___x_214_ = v___x_211_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v_declName_209_);
v___x_214_ = v_reuseFailAlloc_215_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
return v___x_214_;
}
}
}
}
else
{
lean_object* v_thm_217_; 
v_thm_217_ = lean_ctor_get(v_x_200_, 0);
lean_inc_ref(v_thm_217_);
lean_dec_ref(v_x_200_);
v_thm_202_ = v_thm_217_;
goto v___jp_201_;
}
v___jp_201_:
{
lean_object* v_expr_203_; 
v_expr_203_ = lean_ctor_get(v_thm_202_, 0);
lean_inc_ref(v_expr_203_);
lean_dec_ref(v_thm_202_);
if (lean_ptr_tag(v_expr_203_) == 4)
{
lean_object* v_declName_204_; lean_object* v___x_205_; 
v_declName_204_ = lean_ctor_get(v_expr_203_, 0);
lean_inc(v_declName_204_);
lean_dec_ref_known(v_expr_203_, 2);
v___x_205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_205_, 0, v_declName_204_);
return v___x_205_;
}
else
{
lean_object* v___x_206_; 
lean_dec_ref(v_expr_203_);
v___x_206_ = lean_box(0);
return v___x_206_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_(lean_object* v_x_218_, lean_object* v_e_219_){
_start:
{
lean_object* v___x_220_; 
lean_inc_ref(v_e_219_);
v___x_220_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_NormSymEntry_declName_x3f(v_e_219_);
if (lean_obj_tag(v___x_220_) == 1)
{
lean_object* v_val_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_235_; 
v_val_221_ = lean_ctor_get(v___x_220_, 0);
v_isSharedCheck_235_ = !lean_is_exclusive(v___x_220_);
if (v_isSharedCheck_235_ == 0)
{
v___x_223_ = v___x_220_;
v_isShared_224_ = v_isSharedCheck_235_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_val_221_);
lean_dec(v___x_220_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_235_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
uint8_t v___x_225_; 
v___x_225_ = l_Lean_isPrivateName(v_val_221_);
lean_dec(v_val_221_);
if (v___x_225_ == 0)
{
lean_object* v___x_227_; 
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 0, v_e_219_);
v___x_227_ = v___x_223_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v_e_219_);
v___x_227_ = v_reuseFailAlloc_229_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_228_; 
lean_inc_ref_n(v___x_227_, 2);
v___x_228_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_228_, 0, v___x_227_);
lean_ctor_set(v___x_228_, 1, v___x_227_);
lean_ctor_set(v___x_228_, 2, v___x_227_);
return v___x_228_;
}
}
else
{
lean_object* v___x_230_; lean_object* v___x_232_; 
v___x_230_ = lean_box(0);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 0, v_e_219_);
v___x_232_ = v___x_223_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v_e_219_);
v___x_232_ = v_reuseFailAlloc_234_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
lean_object* v___x_233_; 
v___x_233_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_233_, 0, v___x_230_);
lean_ctor_set(v___x_233_, 1, v___x_230_);
lean_ctor_set(v___x_233_, 2, v___x_232_);
return v___x_233_;
}
}
}
}
else
{
lean_object* v___x_236_; lean_object* v___x_237_; 
lean_dec(v___x_220_);
v___x_236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_236_, 0, v_e_219_);
lean_inc_ref_n(v___x_236_, 2);
v___x_237_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_237_, 0, v___x_236_);
lean_ctor_set(v___x_237_, 1, v___x_236_);
lean_ctor_set(v___x_237_, 2, v___x_236_);
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed(lean_object* v_x_238_, lean_object* v_e_239_){
_start:
{
lean_object* v_res_240_; 
v_res_240_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_(v_x_238_, v_e_239_);
lean_dec_ref(v_x_238_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_(lean_object* v___y_241_){
_start:
{
lean_inc_ref(v___y_241_);
return v___y_241_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed(lean_object* v___y_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___lam__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_(v___y_242_);
lean_dec_ref(v___y_242_);
return v_res_243_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_253_; uint8_t v___x_254_; lean_object* v___f_255_; lean_object* v___f_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_253_ = lean_box(0);
v___x_254_ = 0;
v___f_255_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_));
v___f_256_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_));
v___x_257_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__4, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__4_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__4);
v___x_258_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_));
v___x_259_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_));
v___x_260_ = lean_alloc_ctor(0, 8, 2);
lean_ctor_set(v___x_260_, 0, v___x_259_);
lean_ctor_set(v___x_260_, 1, v___x_258_);
lean_ctor_set(v___x_260_, 2, v___x_258_);
lean_ctor_set(v___x_260_, 3, v___x_257_);
lean_ctor_set(v___x_260_, 4, v___f_256_);
lean_ctor_set(v___x_260_, 5, v___f_255_);
lean_ctor_set(v___x_260_, 6, v___x_253_);
lean_ctor_set(v___x_260_, 7, v___x_253_);
lean_ctor_set_uint8(v___x_260_, sizeof(void*)*8, v___x_254_);
lean_ctor_set_uint8(v___x_260_, sizeof(void*)*8 + 1, v___x_254_);
return v___x_260_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_262_; 
v___x_262_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_);
return l_Lean_registerSimpleScopedEnvExtension___redArg(v___x_262_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed(lean_object* v_a_265_){
_start:
{
lean_object* v_res_266_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2_();
v_res_266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_266_, 0, _res.v0);
}
return v_res_266_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0(lean_object* v_____r_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_){
_start:
{
lean_object* v___x_275_; uint8_t v_tag_276_; 
v___x_275_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0___closed__0));
v_tag_276_ = 0;
struct lean_results_1 _res = {v___x_275_, v_tag_276_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0___boxed(lean_object* v_____r_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_){
_start:
{
lean_object* v_res_283_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0(v_____r_277_, v___y_278_, v___y_279_, v___y_280_, v___y_281_);
v_res_283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_283_, 0, _res.v0);
}
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
lean_dec(v___y_279_);
lean_dec_ref(v___y_278_);
return v_res_283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0_spec__0(lean_object* v_msgData_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_){
_start:
{
lean_object* v___x_290_; lean_object* v_env_291_; uint8_t v___x_292_; lean_object* v_env_293_; lean_object* v___x_294_; lean_object* v_toCold_295_; lean_object* v_mctx_296_; lean_object* v_lctx_297_; lean_object* v_options_298_; lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v_tag_301_; 
v___x_290_ = lean_st_ref_get(v___y_288_);
v_env_291_ = lean_ctor_get(v___x_290_, 0);
lean_inc_ref(v_env_291_);
lean_dec(v___x_290_);
v___x_292_ = 0;
v_env_293_ = l_Lean_Environment_setRecordingDeps(v_env_291_, v___x_292_);
v___x_294_ = lean_st_ref_get(v___y_286_);
v_toCold_295_ = lean_ctor_get(v___y_287_, 0);
v_mctx_296_ = lean_ctor_get(v___x_294_, 0);
lean_inc_ref(v_mctx_296_);
lean_dec(v___x_294_);
v_lctx_297_ = lean_ctor_get(v___y_285_, 2);
v_options_298_ = lean_ctor_get(v_toCold_295_, 2);
lean_inc_ref(v_options_298_);
lean_inc_ref(v_lctx_297_);
v___x_299_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_299_, 0, v_env_293_);
lean_ctor_set(v___x_299_, 1, v_mctx_296_);
lean_ctor_set(v___x_299_, 2, v_lctx_297_);
lean_ctor_set(v___x_299_, 3, v_options_298_);
v___x_300_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_300_, 0, v___x_299_);
lean_ctor_set(v___x_300_, 1, v_msgData_284_);
v_tag_301_ = 0;
struct lean_results_1 _res = {v___x_300_, v_tag_301_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0_spec__0___boxed(lean_object* v_msgData_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0_spec__0(v_msgData_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
return v_res_308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0(lean_object* v_cls_312_, lean_object* v_msg_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_){
_start:
{
lean_object* v_ref_319_; lean_object* v___y_320_; uint8_t v___y_321_; lean_object* v___x_322_; lean_object* v_traceState_323_; lean_object* v_env_324_; lean_object* v_nextMacroScope_325_; lean_object* v_ngen_326_; lean_object* v_auxDeclNGen_327_; lean_object* v_cache_328_; lean_object* v_recordedDeps_329_; lean_object* v_messages_330_; lean_object* v_infoState_331_; lean_object* v_snapshotTasks_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_360_; 
v_ref_319_ = lean_ctor_get(v___y_316_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0_spec__0(v_msg_313_, v___y_314_, v___y_315_, v___y_316_, v___y_317_);
v___y_320_ = _res.v0;
v___y_321_ = _res.v1;
}
v___x_322_ = lean_st_ref_take(v___y_317_);
v_traceState_323_ = lean_ctor_get(v___x_322_, 4);
v_env_324_ = lean_ctor_get(v___x_322_, 0);
v_nextMacroScope_325_ = lean_ctor_get(v___x_322_, 1);
v_ngen_326_ = lean_ctor_get(v___x_322_, 2);
v_auxDeclNGen_327_ = lean_ctor_get(v___x_322_, 3);
v_cache_328_ = lean_ctor_get(v___x_322_, 5);
v_recordedDeps_329_ = lean_ctor_get(v___x_322_, 6);
v_messages_330_ = lean_ctor_get(v___x_322_, 7);
v_infoState_331_ = lean_ctor_get(v___x_322_, 8);
v_snapshotTasks_332_ = lean_ctor_get(v___x_322_, 9);
v_isSharedCheck_360_ = !lean_is_exclusive(v___x_322_);
if (v_isSharedCheck_360_ == 0)
{
v___x_334_ = v___x_322_;
v_isShared_335_ = v_isSharedCheck_360_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_snapshotTasks_332_);
lean_inc(v_infoState_331_);
lean_inc(v_messages_330_);
lean_inc(v_recordedDeps_329_);
lean_inc(v_cache_328_);
lean_inc(v_traceState_323_);
lean_inc(v_auxDeclNGen_327_);
lean_inc(v_ngen_326_);
lean_inc(v_nextMacroScope_325_);
lean_inc(v_env_324_);
lean_dec(v___x_322_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_360_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
uint64_t v_tid_336_; lean_object* v_traces_337_; lean_object* v___x_339_; uint8_t v_isShared_340_; uint8_t v_isSharedCheck_359_; 
v_tid_336_ = lean_ctor_get_uint64(v_traceState_323_, sizeof(void*)*1);
v_traces_337_ = lean_ctor_get(v_traceState_323_, 0);
v_isSharedCheck_359_ = !lean_is_exclusive(v_traceState_323_);
if (v_isSharedCheck_359_ == 0)
{
v___x_339_ = v_traceState_323_;
v_isShared_340_ = v_isSharedCheck_359_;
goto v_resetjp_338_;
}
else
{
lean_inc(v_traces_337_);
lean_dec(v_traceState_323_);
v___x_339_ = lean_box(0);
v_isShared_340_ = v_isSharedCheck_359_;
goto v_resetjp_338_;
}
v_resetjp_338_:
{
lean_object* v___x_341_; lean_object* v___x_342_; double v___x_343_; uint8_t v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_352_; 
v___x_341_ = lean_box(0);
v___x_342_ = lean_box(0);
v___x_343_ = lean_float_of_bits(0ULL);
v___x_344_ = 0;
v___x_345_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__0));
v___x_346_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_346_, 0, v_cls_312_);
lean_ctor_set(v___x_346_, 1, v___x_342_);
lean_ctor_set(v___x_346_, 2, v___x_345_);
lean_ctor_set_float(v___x_346_, sizeof(void*)*3, v___x_343_);
lean_ctor_set_float(v___x_346_, sizeof(void*)*3 + 8, v___x_343_);
lean_ctor_set_uint8(v___x_346_, sizeof(void*)*3 + 16, v___x_344_);
v___x_347_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__1));
v___x_348_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_348_, 0, v___x_346_);
lean_ctor_set(v___x_348_, 1, v___y_320_);
lean_ctor_set(v___x_348_, 2, v___x_347_);
lean_inc(v_ref_319_);
v___x_349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_349_, 0, v_ref_319_);
lean_ctor_set(v___x_349_, 1, v___x_348_);
v___x_350_ = l_Lean_PersistentArray_push___redArg(v_traces_337_, v___x_349_);
if (v_isShared_340_ == 0)
{
lean_ctor_set(v___x_339_, 0, v___x_350_);
v___x_352_ = v___x_339_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_358_; 
v_reuseFailAlloc_358_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_358_, 0, v___x_350_);
lean_ctor_set_uint64(v_reuseFailAlloc_358_, sizeof(void*)*1, v_tid_336_);
v___x_352_ = v_reuseFailAlloc_358_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
lean_object* v___x_354_; 
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 4, v___x_352_);
v___x_354_ = v___x_334_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_357_; 
v_reuseFailAlloc_357_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_357_, 0, v_env_324_);
lean_ctor_set(v_reuseFailAlloc_357_, 1, v_nextMacroScope_325_);
lean_ctor_set(v_reuseFailAlloc_357_, 2, v_ngen_326_);
lean_ctor_set(v_reuseFailAlloc_357_, 3, v_auxDeclNGen_327_);
lean_ctor_set(v_reuseFailAlloc_357_, 4, v___x_352_);
lean_ctor_set(v_reuseFailAlloc_357_, 5, v_cache_328_);
lean_ctor_set(v_reuseFailAlloc_357_, 6, v_recordedDeps_329_);
lean_ctor_set(v_reuseFailAlloc_357_, 7, v_messages_330_);
lean_ctor_set(v_reuseFailAlloc_357_, 8, v_infoState_331_);
lean_ctor_set(v_reuseFailAlloc_357_, 9, v_snapshotTasks_332_);
v___x_354_ = v_reuseFailAlloc_357_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
lean_object* v___x_355_; uint8_t v_tag_356_; 
v___x_355_ = lean_st_ref_put(v___y_317_, v___x_354_);
v_tag_356_ = 0;
struct lean_results_1 _res = {v___x_341_, v_tag_356_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___boxed(lean_object* v_cls_361_, lean_object* v_msg_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_){
_start:
{
lean_object* v_res_368_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0(v_cls_361_, v_msg_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
v_res_368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_368_, 0, _res.v0);
}
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
return v_res_368_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2(void){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_372_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_));
v___x_373_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__1));
v___x_374_ = l_Lean_Name_append(v___x_373_, v___x_372_);
return v___x_374_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__4(void){
_start:
{
lean_object* v___x_376_; lean_object* v___x_377_; 
v___x_376_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__3));
v___x_377_ = l_Lean_stringToMessageData(v___x_376_);
return v___x_377_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__6(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_379_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__5));
v___x_380_ = l_Lean_stringToMessageData(v___x_379_);
return v___x_380_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__8(void){
_start:
{
lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_382_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__7));
v___x_383_ = l_Lean_stringToMessageData(v___x_382_);
return v___x_383_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f(lean_object* v_thm_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_){
_start:
{
lean_object* v___y_391_; lean_object* v_proof_398_; 
v_proof_398_ = lean_ctor_get(v_thm_384_, 2);
if (lean_ptr_tag(v_proof_398_) == 4)
{
lean_object* v_declName_399_; lean_object* v___y_403_; uint8_t v___y_404_; 
lean_inc_ref(v_proof_398_);
lean_dec_ref(v_thm_384_);
v_declName_399_ = lean_ctor_get(v_proof_398_, 0);
lean_inc_n(v_declName_399_, 2);
lean_dec_ref_known(v_proof_398_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkTheoremFromDecl(v_declName_399_, v_a_385_, v_a_386_, v_a_387_, v_a_388_);
v___y_403_ = _res.v0;
v___y_404_ = _res.v1;
}
if (v___y_404_ == 0)
{
lean_object* v___x_405_; uint8_t v_tag_406_; 
lean_dec(v_declName_399_);
v___x_405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_405_, 0, v___y_403_);
v_tag_406_ = 0;
struct lean_results_1 _res = {v___x_405_, v_tag_406_};
return _res;
}
else
{
uint8_t v___x_407_; 
v___x_407_ = l_Lean_Exception_isInterrupt(v___y_403_);
if (v___x_407_ == 0)
{
uint8_t v___x_408_; 
lean_inc(v___y_403_);
v___x_408_ = l_Lean_Exception_isRuntime(v___y_403_);
if (v___x_408_ == 0)
{
lean_object* v_toCold_409_; lean_object* v_options_410_; uint8_t v_hasTrace_411_; 
v_toCold_409_ = lean_ctor_get(v_a_387_, 0);
v_options_410_ = lean_ctor_get(v_toCold_409_, 2);
v_hasTrace_411_ = lean_ctor_get_uint8(v_options_410_, sizeof(void*)*1);
if (v_hasTrace_411_ == 0)
{
lean_dec(v___y_403_);
lean_dec(v_declName_399_);
goto v___jp_400_;
}
else
{
lean_object* v_inheritedTraceOptions_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; 
v_inheritedTraceOptions_412_ = lean_ctor_get(v_toCold_409_, 11);
v___x_413_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_));
v___x_414_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2);
v___x_415_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_412_, v_options_410_, v___x_414_);
if (v___x_415_ == 0)
{
lean_dec(v___y_403_);
lean_dec(v_declName_399_);
goto v___jp_400_;
}
else
{
lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___y_423_; uint8_t v___y_424_; 
v___x_416_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__4, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__4);
v___x_417_ = l_Lean_MessageData_ofConstName(v_declName_399_, v___x_408_);
v___x_418_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_418_, 0, v___x_416_);
lean_ctor_set(v___x_418_, 1, v___x_417_);
v___x_419_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__6, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__6);
v___x_420_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_420_, 0, v___x_418_);
lean_ctor_set(v___x_420_, 1, v___x_419_);
v___x_421_ = l_Lean_Exception_toMessageData(v___y_403_);
lean_dec(v___y_403_);
v___x_422_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_420_);
lean_ctor_set(v___x_422_, 1, v___x_421_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0(v___x_413_, v___x_422_, v_a_385_, v_a_386_, v_a_387_, v_a_388_);
v___y_423_ = _res.v0;
v___y_424_ = _res.v1;
}
if (v___y_424_ == 0)
{
lean_object* v___x_425_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0(v___y_423_, v_a_385_, v_a_386_, v_a_387_, v_a_388_);
v___x_425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_425_, 0, _res.v0);
}
v___y_391_ = v___x_425_;
goto v___jp_390_;
}
else
{
uint8_t v_tag_426_; 
v_tag_426_ = 1;
struct lean_results_1 _res = {v___y_423_, v_tag_426_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_427_; 
lean_dec(v_declName_399_);
v_tag_427_ = 1;
struct lean_results_1 _res = {v___y_403_, v_tag_427_};
return _res;
}
}
else
{
uint8_t v_tag_428_; 
lean_dec(v_declName_399_);
v_tag_428_ = 1;
struct lean_results_1 _res = {v___y_403_, v_tag_428_};
return _res;
}
}
v___jp_400_:
{
lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_401_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___lam__0(v___x_401_, v_a_385_, v_a_386_, v_a_387_, v_a_388_);
v___x_402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_402_, 0, _res.v0);
}
v___y_391_ = v___x_402_;
goto v___jp_390_;
}
}
else
{
lean_object* v_toCold_429_; lean_object* v_options_430_; uint8_t v_hasTrace_431_; 
v_toCold_429_ = lean_ctor_get(v_a_387_, 0);
v_options_430_ = lean_ctor_get(v_toCold_429_, 2);
v_hasTrace_431_ = lean_ctor_get_uint8(v_options_430_, sizeof(void*)*1);
if (v_hasTrace_431_ == 0)
{
lean_dec_ref(v_thm_384_);
goto v___jp_395_;
}
else
{
lean_object* v_origin_432_; lean_object* v_inheritedTraceOptions_433_; lean_object* v_cls_434_; lean_object* v___x_435_; uint8_t v___x_436_; 
v_origin_432_ = lean_ctor_get(v_thm_384_, 4);
lean_inc_ref(v_origin_432_);
lean_dec_ref(v_thm_384_);
v_inheritedTraceOptions_433_ = lean_ctor_get(v_toCold_429_, 11);
v_cls_434_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_));
v___x_435_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2);
v___x_436_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_433_, v_options_430_, v___x_435_);
if (v___x_436_ == 0)
{
lean_dec_ref(v_origin_432_);
goto v___jp_395_;
}
else
{
lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___y_443_; uint8_t v___y_444_; 
v___x_437_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__4, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__4);
v___x_438_ = l_Lean_Meta_Origin_key(v_origin_432_);
lean_dec_ref(v_origin_432_);
v___x_439_ = l_Lean_MessageData_ofName(v___x_438_);
v___x_440_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_440_, 0, v___x_437_);
lean_ctor_set(v___x_440_, 1, v___x_439_);
v___x_441_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__8, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__8);
v___x_442_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_442_, 0, v___x_440_);
lean_ctor_set(v___x_442_, 1, v___x_441_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0(v_cls_434_, v___x_442_, v_a_385_, v_a_386_, v_a_387_, v_a_388_);
v___y_443_ = _res.v0;
v___y_444_ = _res.v1;
}
if (v___y_444_ == 0)
{
lean_dec(v___y_443_);
goto v___jp_395_;
}
else
{
uint8_t v_tag_445_; 
v_tag_445_ = 1;
struct lean_results_1 _res = {v___y_443_, v_tag_445_};
return _res;
}
}
}
}
v___jp_390_:
{
lean_object* v_a_392_; lean_object* v_a_393_; uint8_t v_tag_394_; 
v_a_392_ = lean_ctor_get(v___y_391_, 0);
lean_inc(v_a_392_);
lean_dec_ref(v___y_391_);
v_a_393_ = lean_ctor_get(v_a_392_, 0);
lean_inc(v_a_393_);
lean_dec(v_a_392_);
v_tag_394_ = 0;
struct lean_results_1 _res = {v_a_393_, v_tag_394_};
return _res;
}
v___jp_395_:
{
lean_object* v___x_396_; uint8_t v_tag_397_; 
v___x_396_ = lean_box(0);
v_tag_397_ = 0;
struct lean_results_1 _res = {v___x_396_, v_tag_397_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___boxed(lean_object* v_thm_446_, lean_object* v_a_447_, lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_){
_start:
{
lean_object* v_res_452_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f(v_thm_446_, v_a_447_, v_a_448_, v_a_449_, v_a_450_);
v_res_452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_452_, 0, _res.v0);
}
lean_dec(v_a_450_);
lean_dec_ref(v_a_449_);
lean_dec(v_a_448_);
lean_dec_ref(v_a_447_);
return v_res_452_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_453_; lean_object* v___x_454_; 
v___x_453_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0);
v___x_454_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_454_, 0, v___x_453_);
return v___x_454_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg(){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg___closed__0);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg___boxed(lean_object* v___dummy_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg();
return v_res_458_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0);
v___x_460_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg(){
_start:
{
lean_object* v___x_462_; 
v___x_462_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg___closed__0);
return v___x_462_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v___dummy_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg();
return v_res_464_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_465_; lean_object* v___x_466_; 
v___x_465_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0);
v___x_466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_466_, 0, v___x_465_);
return v___x_466_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_467_; lean_object* v___x_468_; 
v___x_467_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0);
v___x_468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_468_, 0, v___x_467_);
lean_ctor_set(v___x_468_, 1, v___x_467_);
return v___x_468_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_469_; 
v___x_469_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1___redArg();
return v___x_469_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_470_; lean_object* v___x_471_; 
v___x_470_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0);
v___x_471_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_471_, 0, v___x_470_);
lean_ctor_set(v___x_471_, 1, v___x_470_);
return v___x_471_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_472_ = lean_unsigned_to_nat(0u);
v___x_473_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0);
v___x_474_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
lean_ctor_set(v___x_474_, 1, v___x_473_);
lean_ctor_set(v___x_474_, 2, v___x_472_);
return v___x_474_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_475_; 
v___x_475_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1___redArg();
return v___x_475_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__6(void){
_start:
{
lean_object* v___x_476_; lean_object* v___x_477_; 
v___x_476_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5);
v___x_477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_477_, 0, v___x_476_);
lean_ctor_set(v___x_477_, 1, v___x_476_);
return v___x_477_;
}
}
static lean_object* _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7(void){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
v___x_478_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5);
v___x_479_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__6, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__6_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__6);
v___x_480_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__4, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__4_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__4);
v___x_481_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__3, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__3_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__3);
v___x_482_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__0);
v___x_483_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2);
v___x_484_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_484_, 0, v___x_483_);
lean_ctor_set(v___x_484_, 1, v___x_482_);
lean_ctor_set(v___x_484_, 2, v___x_481_);
lean_ctor_set(v___x_484_, 3, v___x_482_);
lean_ctor_set(v___x_484_, 4, v___x_482_);
lean_ctor_set(v___x_484_, 5, v___x_482_);
lean_ctor_set(v___x_484_, 6, v___x_480_);
lean_ctor_set(v___x_484_, 7, v___x_479_);
lean_ctor_set(v___x_484_, 8, v___x_478_);
return v___x_484_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg(lean_object* v_ext_485_, lean_object* v_b_486_, uint8_t v_kind_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_){
_start:
{
lean_object* v_toCold_492_; lean_object* v_currNamespace_493_; lean_object* v___x_494_; lean_object* v_env_495_; lean_object* v_nextMacroScope_496_; lean_object* v_ngen_497_; lean_object* v_auxDeclNGen_498_; lean_object* v_traceState_499_; lean_object* v_recordedDeps_500_; lean_object* v_messages_501_; lean_object* v_infoState_502_; lean_object* v_snapshotTasks_503_; lean_object* v___x_505_; uint8_t v_isShared_506_; uint8_t v_isSharedCheck_530_; 
v_toCold_492_ = lean_ctor_get(v___y_489_, 0);
v_currNamespace_493_ = lean_ctor_get(v_toCold_492_, 4);
v___x_494_ = lean_st_ref_take(v___y_490_);
v_env_495_ = lean_ctor_get(v___x_494_, 0);
v_nextMacroScope_496_ = lean_ctor_get(v___x_494_, 1);
v_ngen_497_ = lean_ctor_get(v___x_494_, 2);
v_auxDeclNGen_498_ = lean_ctor_get(v___x_494_, 3);
v_traceState_499_ = lean_ctor_get(v___x_494_, 4);
v_recordedDeps_500_ = lean_ctor_get(v___x_494_, 6);
v_messages_501_ = lean_ctor_get(v___x_494_, 7);
v_infoState_502_ = lean_ctor_get(v___x_494_, 8);
v_snapshotTasks_503_ = lean_ctor_get(v___x_494_, 9);
v_isSharedCheck_530_ = !lean_is_exclusive(v___x_494_);
if (v_isSharedCheck_530_ == 0)
{
lean_object* v_unused_531_; 
v_unused_531_ = lean_ctor_get(v___x_494_, 5);
lean_dec(v_unused_531_);
v___x_505_ = v___x_494_;
v_isShared_506_ = v_isSharedCheck_530_;
goto v_resetjp_504_;
}
else
{
lean_inc(v_snapshotTasks_503_);
lean_inc(v_infoState_502_);
lean_inc(v_messages_501_);
lean_inc(v_recordedDeps_500_);
lean_inc(v_traceState_499_);
lean_inc(v_auxDeclNGen_498_);
lean_inc(v_ngen_497_);
lean_inc(v_nextMacroScope_496_);
lean_inc(v_env_495_);
lean_dec(v___x_494_);
v___x_505_ = lean_box(0);
v_isShared_506_ = v_isSharedCheck_530_;
goto v_resetjp_504_;
}
v_resetjp_504_:
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_510_; 
lean_inc(v_currNamespace_493_);
v___x_507_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_495_, v_ext_485_, v_b_486_, v_kind_487_, v_currNamespace_493_);
v___x_508_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1);
if (v_isShared_506_ == 0)
{
lean_ctor_set(v___x_505_, 5, v___x_508_);
lean_ctor_set(v___x_505_, 0, v___x_507_);
v___x_510_ = v___x_505_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v___x_507_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_nextMacroScope_496_);
lean_ctor_set(v_reuseFailAlloc_529_, 2, v_ngen_497_);
lean_ctor_set(v_reuseFailAlloc_529_, 3, v_auxDeclNGen_498_);
lean_ctor_set(v_reuseFailAlloc_529_, 4, v_traceState_499_);
lean_ctor_set(v_reuseFailAlloc_529_, 5, v___x_508_);
lean_ctor_set(v_reuseFailAlloc_529_, 6, v_recordedDeps_500_);
lean_ctor_set(v_reuseFailAlloc_529_, 7, v_messages_501_);
lean_ctor_set(v_reuseFailAlloc_529_, 8, v_infoState_502_);
lean_ctor_set(v_reuseFailAlloc_529_, 9, v_snapshotTasks_503_);
v___x_510_ = v_reuseFailAlloc_529_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v_mctx_513_; lean_object* v_zetaDeltaFVarIds_514_; lean_object* v_postponed_515_; lean_object* v_diag_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_527_; 
v___x_511_ = lean_st_ref_put(v___y_490_, v___x_510_);
v___x_512_ = lean_st_ref_take(v___y_488_);
v_mctx_513_ = lean_ctor_get(v___x_512_, 0);
v_zetaDeltaFVarIds_514_ = lean_ctor_get(v___x_512_, 2);
v_postponed_515_ = lean_ctor_get(v___x_512_, 3);
v_diag_516_ = lean_ctor_get(v___x_512_, 4);
v_isSharedCheck_527_ = !lean_is_exclusive(v___x_512_);
if (v_isSharedCheck_527_ == 0)
{
lean_object* v_unused_528_; 
v_unused_528_ = lean_ctor_get(v___x_512_, 1);
lean_dec(v_unused_528_);
v___x_518_ = v___x_512_;
v_isShared_519_ = v_isSharedCheck_527_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_diag_516_);
lean_inc(v_postponed_515_);
lean_inc(v_zetaDeltaFVarIds_514_);
lean_inc(v_mctx_513_);
lean_dec(v___x_512_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_527_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_523_; 
v___x_520_ = lean_box(0);
v___x_521_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7);
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 1, v___x_521_);
v___x_523_ = v___x_518_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_mctx_513_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v___x_521_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_zetaDeltaFVarIds_514_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v_postponed_515_);
lean_ctor_set(v_reuseFailAlloc_526_, 4, v_diag_516_);
v___x_523_ = v_reuseFailAlloc_526_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
lean_object* v___x_524_; uint8_t v_tag_525_; 
v___x_524_ = lean_st_ref_put(v___y_488_, v___x_523_);
v_tag_525_ = 0;
struct lean_results_1 _res = {v___x_520_, v_tag_525_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___boxed(lean_object* v_ext_532_, lean_object* v_b_533_, lean_object* v_kind_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_){
_start:
{
uint8_t v_kind_boxed_539_; lean_object* v_res_540_; 
v_kind_boxed_539_ = lean_unbox(v_kind_534_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg(v_ext_532_, v_b_533_, v_kind_boxed_539_, v___y_535_, v___y_536_, v___y_537_);
v_res_540_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_540_, 0, _res.v0);
}
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec(v___y_535_);
return v_res_540_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormTheorem_spec__2(uint8_t v_attrKind_541_, uint8_t v_post_542_, lean_object* v_as_543_, size_t v_sz_544_, size_t v_i_545_, lean_object* v_b_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_){
_start:
{
lean_object* v_a_553_; uint8_t v___x_558_; 
v___x_558_ = lean_usize_dec_lt(v_i_545_, v_sz_544_);
if (v___x_558_ == 0)
{
uint8_t v_tag_559_; 
v_tag_559_ = 0;
struct lean_results_1 _res = {v_b_546_, v_tag_559_};
return _res;
}
else
{
lean_object* v___x_560_; lean_object* v_a_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___y_564_; uint8_t v___y_565_; 
v___x_560_ = lean_box(0);
v_a_561_ = lean_array_uget_borrowed(v_as_543_, v_i_545_);
v___x_562_ = l_Lean_Meta_Grind_normExt;
lean_inc(v_a_561_);
v___x_563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_563_, 0, v_a_561_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg(v___x_562_, v___x_563_, v_attrKind_541_, v___y_548_, v___y_549_, v___y_550_);
v___y_564_ = _res.v0;
v___y_565_ = _res.v1;
}
if (v___y_565_ == 0)
{
lean_object* v___y_566_; uint8_t v___y_567_; 
lean_dec(v___y_564_);
lean_inc(v_a_561_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f(v_a_561_, v___y_547_, v___y_548_, v___y_549_, v___y_550_);
v___y_566_ = _res.v0;
v___y_567_ = _res.v1;
}
if (v___y_567_ == 0)
{
if (lean_obj_tag(v___y_566_) == 1)
{
lean_object* v_val_568_; lean_object* v___x_570_; uint8_t v_isShared_571_; uint8_t v_isSharedCheck_586_; 
v_val_568_ = lean_ctor_get(v___y_566_, 0);
v_isSharedCheck_586_ = !lean_is_exclusive(v___y_566_);
if (v_isSharedCheck_586_ == 0)
{
v___x_570_ = v___y_566_;
v_isShared_571_ = v_isSharedCheck_586_;
goto v_resetjp_569_;
}
else
{
lean_inc(v_val_568_);
lean_dec(v___y_566_);
v___x_570_ = lean_box(0);
v_isShared_571_ = v_isSharedCheck_586_;
goto v_resetjp_569_;
}
v_resetjp_569_:
{
lean_object* v___x_572_; lean_object* v___y_574_; 
v___x_572_ = l_Lean_Meta_Grind_normSymExt;
if (v_post_542_ == 0)
{
lean_object* v___x_584_; 
lean_inc(v_val_568_);
v___x_584_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_584_, 0, v_val_568_);
v___y_574_ = v___x_584_;
goto v___jp_573_;
}
else
{
lean_object* v___x_585_; 
lean_inc(v_val_568_);
v___x_585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_585_, 0, v_val_568_);
v___y_574_ = v___x_585_;
goto v___jp_573_;
}
v___jp_573_:
{
lean_object* v___y_575_; uint8_t v___y_576_; 
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg(v___x_572_, v___y_574_, v_attrKind_541_, v___y_548_, v___y_549_, v___y_550_);
v___y_575_ = _res.v0;
v___y_576_ = _res.v1;
}
if (v___y_576_ == 0)
{
lean_dec(v___y_575_);
if (v_post_542_ == 0)
{
lean_del_object(v___x_570_);
lean_dec(v_val_568_);
v_a_553_ = v___x_560_;
goto v___jp_552_;
}
else
{
uint8_t v_rfl_577_; 
v_rfl_577_ = lean_ctor_get_uint8(v_a_561_, sizeof(void*)*5 + 2);
if (v_rfl_577_ == 0)
{
lean_del_object(v___x_570_);
lean_dec(v_val_568_);
v_a_553_ = v___x_560_;
goto v___jp_552_;
}
else
{
lean_object* v___x_579_; 
if (v_isShared_571_ == 0)
{
lean_ctor_set_tag(v___x_570_, 0);
v___x_579_ = v___x_570_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_val_568_);
v___x_579_ = v_reuseFailAlloc_583_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
lean_object* v___x_580_; lean_object* v___y_581_; uint8_t v___y_582_; 
v___x_580_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_580_, 0, v___x_579_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg(v___x_572_, v___x_580_, v_attrKind_541_, v___y_548_, v___y_549_, v___y_550_);
v___y_581_ = _res.v0;
v___y_582_ = _res.v1;
}
if (v___y_582_ == 0)
{
lean_dec(v___y_581_);
v_a_553_ = v___x_560_;
goto v___jp_552_;
}
else
{
struct lean_results_1 _res = {v___y_581_, v___y_582_};
return _res;
}
}
}
}
}
else
{
lean_del_object(v___x_570_);
lean_dec(v_val_568_);
struct lean_results_1 _res = {v___y_575_, v___y_576_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_566_);
v_a_553_ = v___x_560_;
goto v___jp_552_;
}
}
else
{
uint8_t v_tag_587_; 
v_tag_587_ = 1;
struct lean_results_1 _res = {v___y_566_, v_tag_587_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_564_, v___y_565_};
return _res;
}
}
v___jp_552_:
{
size_t v___x_554_; size_t v___x_555_; 
v___x_554_ = ((size_t)1ULL);
v___x_555_ = lean_usize_add(v_i_545_, v___x_554_);
v_i_545_ = v___x_555_;
v_b_546_ = v_a_553_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormTheorem_spec__2___boxed(lean_object* v_attrKind_588_, lean_object* v_post_589_, lean_object* v_as_590_, lean_object* v_sz_591_, lean_object* v_i_592_, lean_object* v_b_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_){
_start:
{
uint8_t v_attrKind_boxed_599_; uint8_t v_post_boxed_600_; size_t v_sz_boxed_601_; size_t v_i_boxed_602_; lean_object* v_res_603_; 
v_attrKind_boxed_599_ = lean_unbox(v_attrKind_588_);
v_post_boxed_600_ = lean_unbox(v_post_589_);
v_sz_boxed_601_ = lean_unbox_usize(v_sz_591_);
lean_dec(v_sz_591_);
v_i_boxed_602_ = lean_unbox_usize(v_i_592_);
lean_dec(v_i_592_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormTheorem_spec__2(v_attrKind_boxed_599_, v_post_boxed_600_, v_as_590_, v_sz_boxed_601_, v_i_boxed_602_, v_b_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_);
v_res_603_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_603_, 0, _res.v0);
}
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec_ref(v_as_590_);
return v_res_603_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg___lam__0(lean_object* v___y_604_, uint8_t v_isExporting_605_, lean_object* v___x_606_, lean_object* v___y_607_, lean_object* v___x_608_, lean_object* v_a_x3f_609_){
_start:
{
lean_object* v___x_611_; lean_object* v_env_612_; lean_object* v_nextMacroScope_613_; lean_object* v_ngen_614_; lean_object* v_auxDeclNGen_615_; lean_object* v_traceState_616_; lean_object* v_recordedDeps_617_; lean_object* v_messages_618_; lean_object* v_infoState_619_; lean_object* v_snapshotTasks_620_; lean_object* v___x_622_; uint8_t v_isShared_623_; uint8_t v_isSharedCheck_645_; 
v___x_611_ = lean_st_ref_take(v___y_604_);
v_env_612_ = lean_ctor_get(v___x_611_, 0);
v_nextMacroScope_613_ = lean_ctor_get(v___x_611_, 1);
v_ngen_614_ = lean_ctor_get(v___x_611_, 2);
v_auxDeclNGen_615_ = lean_ctor_get(v___x_611_, 3);
v_traceState_616_ = lean_ctor_get(v___x_611_, 4);
v_recordedDeps_617_ = lean_ctor_get(v___x_611_, 6);
v_messages_618_ = lean_ctor_get(v___x_611_, 7);
v_infoState_619_ = lean_ctor_get(v___x_611_, 8);
v_snapshotTasks_620_ = lean_ctor_get(v___x_611_, 9);
v_isSharedCheck_645_ = !lean_is_exclusive(v___x_611_);
if (v_isSharedCheck_645_ == 0)
{
lean_object* v_unused_646_; 
v_unused_646_ = lean_ctor_get(v___x_611_, 5);
lean_dec(v_unused_646_);
v___x_622_ = v___x_611_;
v_isShared_623_ = v_isSharedCheck_645_;
goto v_resetjp_621_;
}
else
{
lean_inc(v_snapshotTasks_620_);
lean_inc(v_infoState_619_);
lean_inc(v_messages_618_);
lean_inc(v_recordedDeps_617_);
lean_inc(v_traceState_616_);
lean_inc(v_auxDeclNGen_615_);
lean_inc(v_ngen_614_);
lean_inc(v_nextMacroScope_613_);
lean_inc(v_env_612_);
lean_dec(v___x_611_);
v___x_622_ = lean_box(0);
v_isShared_623_ = v_isSharedCheck_645_;
goto v_resetjp_621_;
}
v_resetjp_621_:
{
lean_object* v___x_624_; lean_object* v___x_626_; 
v___x_624_ = l_Lean_Environment_setExporting(v_env_612_, v_isExporting_605_);
if (v_isShared_623_ == 0)
{
lean_ctor_set(v___x_622_, 5, v___x_606_);
lean_ctor_set(v___x_622_, 0, v___x_624_);
v___x_626_ = v___x_622_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v___x_624_);
lean_ctor_set(v_reuseFailAlloc_644_, 1, v_nextMacroScope_613_);
lean_ctor_set(v_reuseFailAlloc_644_, 2, v_ngen_614_);
lean_ctor_set(v_reuseFailAlloc_644_, 3, v_auxDeclNGen_615_);
lean_ctor_set(v_reuseFailAlloc_644_, 4, v_traceState_616_);
lean_ctor_set(v_reuseFailAlloc_644_, 5, v___x_606_);
lean_ctor_set(v_reuseFailAlloc_644_, 6, v_recordedDeps_617_);
lean_ctor_set(v_reuseFailAlloc_644_, 7, v_messages_618_);
lean_ctor_set(v_reuseFailAlloc_644_, 8, v_infoState_619_);
lean_ctor_set(v_reuseFailAlloc_644_, 9, v_snapshotTasks_620_);
v___x_626_ = v_reuseFailAlloc_644_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v_mctx_629_; lean_object* v_zetaDeltaFVarIds_630_; lean_object* v_postponed_631_; lean_object* v_diag_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_642_; 
v___x_627_ = lean_st_ref_put(v___y_604_, v___x_626_);
v___x_628_ = lean_st_ref_take(v___y_607_);
v_mctx_629_ = lean_ctor_get(v___x_628_, 0);
v_zetaDeltaFVarIds_630_ = lean_ctor_get(v___x_628_, 2);
v_postponed_631_ = lean_ctor_get(v___x_628_, 3);
v_diag_632_ = lean_ctor_get(v___x_628_, 4);
v_isSharedCheck_642_ = !lean_is_exclusive(v___x_628_);
if (v_isSharedCheck_642_ == 0)
{
lean_object* v_unused_643_; 
v_unused_643_ = lean_ctor_get(v___x_628_, 1);
lean_dec(v_unused_643_);
v___x_634_ = v___x_628_;
v_isShared_635_ = v_isSharedCheck_642_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_diag_632_);
lean_inc(v_postponed_631_);
lean_inc(v_zetaDeltaFVarIds_630_);
lean_inc(v_mctx_629_);
lean_dec(v___x_628_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_642_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v___x_636_; lean_object* v___x_638_; 
v___x_636_ = lean_box(0);
if (v_isShared_635_ == 0)
{
lean_ctor_set(v___x_634_, 1, v___x_608_);
v___x_638_ = v___x_634_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_641_; 
v_reuseFailAlloc_641_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_641_, 0, v_mctx_629_);
lean_ctor_set(v_reuseFailAlloc_641_, 1, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_641_, 2, v_zetaDeltaFVarIds_630_);
lean_ctor_set(v_reuseFailAlloc_641_, 3, v_postponed_631_);
lean_ctor_set(v_reuseFailAlloc_641_, 4, v_diag_632_);
v___x_638_ = v_reuseFailAlloc_641_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
lean_object* v___x_639_; uint8_t v_tag_640_; 
v___x_639_ = lean_st_ref_put(v___y_607_, v___x_638_);
v_tag_640_ = 0;
struct lean_results_1 _res = {v___x_636_, v_tag_640_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg___lam__0___boxed(lean_object* v___y_647_, lean_object* v_isExporting_648_, lean_object* v___x_649_, lean_object* v___y_650_, lean_object* v___x_651_, lean_object* v_a_x3f_652_, lean_object* v___y_653_){
_start:
{
uint8_t v_isExporting_boxed_654_; lean_object* v_res_655_; 
v_isExporting_boxed_654_ = lean_unbox(v_isExporting_648_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg___lam__0(v___y_647_, v_isExporting_boxed_654_, v___x_649_, v___y_650_, v___x_651_, v_a_x3f_652_);
v_res_655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_655_, 0, _res.v0);
}
lean_dec(v_a_x3f_652_);
lean_dec(v___y_650_);
lean_dec(v___y_647_);
return v_res_655_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg(lean_object* v_x_656_, uint8_t v_isExporting_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_){
_start:
{
lean_object* v___x_663_; lean_object* v_env_664_; lean_object* v___x_665_; uint8_t v_isModule_666_; 
v___x_663_ = lean_st_ref_get(v___y_661_);
v_env_664_ = lean_ctor_get(v___x_663_, 0);
lean_inc_ref(v_env_664_);
lean_dec(v___x_663_);
v___x_665_ = l_Lean_Environment_header(v_env_664_);
v_isModule_666_ = lean_ctor_get_uint8(v___x_665_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_665_);
if (v_isModule_666_ == 0)
{
lean_object* v___x_667_; 
lean_dec_ref(v_env_664_);
lean_inc(v___y_661_);
lean_inc_ref(v___y_660_);
lean_inc(v___y_659_);
lean_inc_ref(v___y_658_);
v___x_667_ = lean_apply_5(v_x_656_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_667_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_667_);
lean_dec_ref(v___x_667_);
return _res;
}
else
{
uint8_t v_isExporting_668_; 
v_isExporting_668_ = lean_ctor_get_uint8(v_env_664_, sizeof(void*)*13);
lean_dec_ref(v_env_664_);
if (v_isExporting_657_ == 0)
{
if (v_isExporting_668_ == 0)
{
lean_object* v___x_723_; 
lean_inc(v___y_661_);
lean_inc_ref(v___y_660_);
lean_inc(v___y_659_);
lean_inc_ref(v___y_658_);
v___x_723_ = lean_apply_5(v_x_656_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_723_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_723_);
lean_dec_ref(v___x_723_);
return _res;
}
else
{
goto v___jp_669_;
}
}
else
{
if (v_isExporting_668_ == 0)
{
goto v___jp_669_;
}
else
{
lean_object* v___x_724_; 
lean_inc(v___y_661_);
lean_inc_ref(v___y_660_);
lean_inc(v___y_659_);
lean_inc_ref(v___y_658_);
v___x_724_ = lean_apply_5(v_x_656_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_724_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_724_);
lean_dec_ref(v___x_724_);
return _res;
}
}
v___jp_669_:
{
lean_object* v___x_670_; lean_object* v_env_671_; lean_object* v_nextMacroScope_672_; lean_object* v_ngen_673_; lean_object* v_auxDeclNGen_674_; lean_object* v_traceState_675_; lean_object* v_recordedDeps_676_; lean_object* v_messages_677_; lean_object* v_infoState_678_; lean_object* v_snapshotTasks_679_; lean_object* v___x_681_; uint8_t v_isShared_682_; uint8_t v_isSharedCheck_721_; 
v___x_670_ = lean_st_ref_take(v___y_661_);
v_env_671_ = lean_ctor_get(v___x_670_, 0);
v_nextMacroScope_672_ = lean_ctor_get(v___x_670_, 1);
v_ngen_673_ = lean_ctor_get(v___x_670_, 2);
v_auxDeclNGen_674_ = lean_ctor_get(v___x_670_, 3);
v_traceState_675_ = lean_ctor_get(v___x_670_, 4);
v_recordedDeps_676_ = lean_ctor_get(v___x_670_, 6);
v_messages_677_ = lean_ctor_get(v___x_670_, 7);
v_infoState_678_ = lean_ctor_get(v___x_670_, 8);
v_snapshotTasks_679_ = lean_ctor_get(v___x_670_, 9);
v_isSharedCheck_721_ = !lean_is_exclusive(v___x_670_);
if (v_isSharedCheck_721_ == 0)
{
lean_object* v_unused_722_; 
v_unused_722_ = lean_ctor_get(v___x_670_, 5);
lean_dec(v_unused_722_);
v___x_681_ = v___x_670_;
v_isShared_682_ = v_isSharedCheck_721_;
goto v_resetjp_680_;
}
else
{
lean_inc(v_snapshotTasks_679_);
lean_inc(v_infoState_678_);
lean_inc(v_messages_677_);
lean_inc(v_recordedDeps_676_);
lean_inc(v_traceState_675_);
lean_inc(v_auxDeclNGen_674_);
lean_inc(v_ngen_673_);
lean_inc(v_nextMacroScope_672_);
lean_inc(v_env_671_);
lean_dec(v___x_670_);
v___x_681_ = lean_box(0);
v_isShared_682_ = v_isSharedCheck_721_;
goto v_resetjp_680_;
}
v_resetjp_680_:
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_686_; 
v___x_683_ = l_Lean_Environment_setExporting(v_env_671_, v_isExporting_657_);
v___x_684_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1);
if (v_isShared_682_ == 0)
{
lean_ctor_set(v___x_681_, 5, v___x_684_);
lean_ctor_set(v___x_681_, 0, v___x_683_);
v___x_686_ = v___x_681_;
goto v_reusejp_685_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v___x_683_);
lean_ctor_set(v_reuseFailAlloc_720_, 1, v_nextMacroScope_672_);
lean_ctor_set(v_reuseFailAlloc_720_, 2, v_ngen_673_);
lean_ctor_set(v_reuseFailAlloc_720_, 3, v_auxDeclNGen_674_);
lean_ctor_set(v_reuseFailAlloc_720_, 4, v_traceState_675_);
lean_ctor_set(v_reuseFailAlloc_720_, 5, v___x_684_);
lean_ctor_set(v_reuseFailAlloc_720_, 6, v_recordedDeps_676_);
lean_ctor_set(v_reuseFailAlloc_720_, 7, v_messages_677_);
lean_ctor_set(v_reuseFailAlloc_720_, 8, v_infoState_678_);
lean_ctor_set(v_reuseFailAlloc_720_, 9, v_snapshotTasks_679_);
v___x_686_ = v_reuseFailAlloc_720_;
goto v_reusejp_685_;
}
v_reusejp_685_:
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v_mctx_689_; lean_object* v_zetaDeltaFVarIds_690_; lean_object* v_postponed_691_; lean_object* v_diag_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_718_; 
v___x_687_ = lean_st_ref_put(v___y_661_, v___x_686_);
v___x_688_ = lean_st_ref_take(v___y_659_);
v_mctx_689_ = lean_ctor_get(v___x_688_, 0);
v_zetaDeltaFVarIds_690_ = lean_ctor_get(v___x_688_, 2);
v_postponed_691_ = lean_ctor_get(v___x_688_, 3);
v_diag_692_ = lean_ctor_get(v___x_688_, 4);
v_isSharedCheck_718_ = !lean_is_exclusive(v___x_688_);
if (v_isSharedCheck_718_ == 0)
{
lean_object* v_unused_719_; 
v_unused_719_ = lean_ctor_get(v___x_688_, 1);
lean_dec(v_unused_719_);
v___x_694_ = v___x_688_;
v_isShared_695_ = v_isSharedCheck_718_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_diag_692_);
lean_inc(v_postponed_691_);
lean_inc(v_zetaDeltaFVarIds_690_);
lean_inc(v_mctx_689_);
lean_dec(v___x_688_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_718_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
lean_object* v___x_696_; lean_object* v___x_698_; 
v___x_696_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7);
if (v_isShared_695_ == 0)
{
lean_ctor_set(v___x_694_, 1, v___x_696_);
v___x_698_ = v___x_694_;
goto v_reusejp_697_;
}
else
{
lean_object* v_reuseFailAlloc_717_; 
v_reuseFailAlloc_717_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_717_, 0, v_mctx_689_);
lean_ctor_set(v_reuseFailAlloc_717_, 1, v___x_696_);
lean_ctor_set(v_reuseFailAlloc_717_, 2, v_zetaDeltaFVarIds_690_);
lean_ctor_set(v_reuseFailAlloc_717_, 3, v_postponed_691_);
lean_ctor_set(v_reuseFailAlloc_717_, 4, v_diag_692_);
v___x_698_ = v_reuseFailAlloc_717_;
goto v_reusejp_697_;
}
v_reusejp_697_:
{
lean_object* v___x_699_; lean_object* v_r_700_; 
v___x_699_ = lean_st_ref_put(v___y_659_, v___x_698_);
lean_inc(v___y_661_);
lean_inc_ref(v___y_660_);
lean_inc(v___y_659_);
lean_inc_ref(v___y_658_);
v_r_700_ = lean_apply_5(v_x_656_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, lean_box(0));
if (lean_ptr_tag(v_r_700_) == 0)
{
lean_object* v_a_701_; lean_object* v___x_703_; uint8_t v_isShared_704_; uint8_t v_isSharedCheck_711_; 
v_a_701_ = lean_ctor_get(v_r_700_, 0);
v_isSharedCheck_711_ = !lean_is_exclusive(v_r_700_);
if (v_isSharedCheck_711_ == 0)
{
v___x_703_ = v_r_700_;
v_isShared_704_ = v_isSharedCheck_711_;
goto v_resetjp_702_;
}
else
{
lean_inc(v_a_701_);
lean_dec(v_r_700_);
v___x_703_ = lean_box(0);
v_isShared_704_ = v_isSharedCheck_711_;
goto v_resetjp_702_;
}
v_resetjp_702_:
{
lean_object* v___x_706_; 
lean_inc(v_a_701_);
if (v_isShared_704_ == 0)
{
lean_ctor_set_tag(v___x_703_, 1);
v___x_706_ = v___x_703_;
goto v_reusejp_705_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v_a_701_);
v___x_706_ = v_reuseFailAlloc_710_;
goto v_reusejp_705_;
}
v_reusejp_705_:
{
lean_object* v___y_707_; uint8_t v___y_708_; uint8_t v_tag_709_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg___lam__0(v___y_661_, v_isExporting_668_, v___x_684_, v___y_659_, v___x_696_, v___x_706_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
lean_dec_ref(v___x_706_);
lean_dec(v___y_707_);
v_tag_709_ = 0;
struct lean_results_1 _res = {v_a_701_, v_tag_709_};
return _res;
}
}
}
else
{
lean_object* v_a_712_; lean_object* v___x_713_; lean_object* v___y_714_; uint8_t v___y_715_; uint8_t v_tag_716_; 
v_a_712_ = lean_ctor_get(v_r_700_, 0);
lean_inc(v_a_712_);
lean_dec_ref_known(v_r_700_, 1);
v___x_713_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg___lam__0(v___y_661_, v_isExporting_668_, v___x_684_, v___y_659_, v___x_696_, v___x_713_);
v___y_714_ = _res.v0;
v___y_715_ = _res.v1;
}
lean_dec(v___y_714_);
v_tag_716_ = 1;
struct lean_results_1 _res = {v_a_712_, v_tag_716_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg___boxed(lean_object* v_x_725_, lean_object* v_isExporting_726_, lean_object* v___y_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_){
_start:
{
uint8_t v_isExporting_boxed_732_; lean_object* v_res_733_; 
v_isExporting_boxed_732_ = lean_unbox(v_isExporting_726_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg(v_x_725_, v_isExporting_boxed_732_, v___y_727_, v___y_728_, v___y_729_, v___y_730_);
v_res_733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_733_, 0, _res.v0);
}
lean_dec(v___y_730_);
lean_dec_ref(v___y_729_);
lean_dec(v___y_728_);
lean_dec_ref(v___y_727_);
return v_res_733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addNormTheorem(lean_object* v_declName_734_, uint8_t v_post_735_, uint8_t v_inv_736_, uint8_t v_attrKind_737_, lean_object* v_prio_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_){
_start:
{
uint8_t v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v___y_750_; uint8_t v___x_760_; uint8_t v___x_761_; 
v___x_744_ = 1;
v___x_745_ = lean_box(v_post_735_);
v___x_746_ = lean_box(v_inv_736_);
v___x_747_ = lean_box(v___x_744_);
lean_inc(v_declName_734_);
v___x_748_ = lean_alloc_closure((void*)(l_Lean_Meta_mkSimpTheoremFromConst___boxed), 10, 5);
lean_closure_set(v___x_748_, 0, v_declName_734_);
lean_closure_set(v___x_748_, 1, v___x_745_);
lean_closure_set(v___x_748_, 2, v___x_746_);
lean_closure_set(v___x_748_, 3, v_prio_738_);
lean_closure_set(v___x_748_, 4, v___x_747_);
v___x_760_ = 1;
v___x_761_ = l_Lean_instBEqAttributeKind_beq(v_attrKind_737_, v___x_760_);
if (v___x_761_ == 0)
{
uint8_t v___x_762_; 
v___x_762_ = l_Lean_isPrivateName(v_declName_734_);
lean_dec(v_declName_734_);
if (v___x_762_ == 0)
{
v___y_750_ = v___x_744_;
goto v___jp_749_;
}
else
{
v___y_750_ = v___x_761_;
goto v___jp_749_;
}
}
else
{
uint8_t v___x_763_; 
lean_dec(v_declName_734_);
v___x_763_ = 0;
v___y_750_ = v___x_763_;
goto v___jp_749_;
}
v___jp_749_:
{
lean_object* v___y_751_; uint8_t v___y_752_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg(v___x_748_, v___y_750_, v_a_739_, v_a_740_, v_a_741_, v_a_742_);
v___y_751_ = _res.v0;
v___y_752_ = _res.v1;
}
if (v___y_752_ == 0)
{
lean_object* v___x_753_; size_t v_sz_754_; size_t v___x_755_; lean_object* v___y_756_; uint8_t v___y_757_; 
v___x_753_ = lean_box(0);
v_sz_754_ = lean_array_size(v___y_751_);
v___x_755_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormTheorem_spec__2(v_attrKind_737_, v_post_735_, v___y_751_, v_sz_754_, v___x_755_, v___x_753_, v_a_739_, v_a_740_, v_a_741_, v_a_742_);
v___y_756_ = _res.v0;
v___y_757_ = _res.v1;
}
lean_dec(v___y_751_);
if (v___y_757_ == 0)
{
uint8_t v_tag_758_; 
lean_dec(v___y_756_);
v_tag_758_ = 0;
struct lean_results_1 _res = {v___x_753_, v_tag_758_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_756_, v___y_757_};
return _res;
}
}
else
{
uint8_t v_tag_759_; 
v_tag_759_ = 1;
struct lean_results_1 _res = {v___y_751_, v_tag_759_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNormTheorem___boxed(lean_object* v_declName_764_, lean_object* v_post_765_, lean_object* v_inv_766_, lean_object* v_attrKind_767_, lean_object* v_prio_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_){
_start:
{
uint8_t v_post_boxed_774_; uint8_t v_inv_boxed_775_; uint8_t v_attrKind_boxed_776_; lean_object* v_res_777_; 
v_post_boxed_774_ = lean_unbox(v_post_765_);
v_inv_boxed_775_ = lean_unbox(v_inv_766_);
v_attrKind_boxed_776_ = lean_unbox(v_attrKind_767_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNormTheorem(v_declName_764_, v_post_boxed_774_, v_inv_boxed_775_, v_attrKind_boxed_776_, v_prio_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_);
v_res_777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_777_, 0, _res.v0);
}
lean_dec(v_a_772_);
lean_dec_ref(v_a_771_);
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__1(lean_object* v_00_u03b2_778_){
_start:
{
lean_object* v___x_779_; 
v___x_779_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5);
return v___x_779_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0(lean_object* v_00_u03b1_780_, lean_object* v_x_781_, uint8_t v_isExporting_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
return l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg(v_x_781_, v_isExporting_782_, v___y_783_, v___y_784_, v___y_785_, v___y_786_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___boxed(lean_object* v_00_u03b1_790_, lean_object* v_x_791_, lean_object* v_isExporting_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_){
_start:
{
uint8_t v_isExporting_boxed_798_; lean_object* v_res_799_; 
v_isExporting_boxed_798_ = lean_unbox(v_isExporting_792_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0(v_00_u03b1_790_, v_x_791_, v_isExporting_boxed_798_, v___y_793_, v___y_794_, v___y_795_, v___y_796_);
v_res_799_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_799_, 0, _res.v0);
}
lean_dec(v___y_796_);
lean_dec_ref(v___y_795_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
return v_res_799_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1(lean_object* v_00_u03b1_800_, lean_object* v_00_u03b2_801_, lean_object* v_00_u03c3_802_, lean_object* v_ext_803_, lean_object* v_b_804_, uint8_t v_kind_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_){
_start:
{
return l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg(v_ext_803_, v_b_804_, v_kind_805_, v___y_807_, v___y_808_, v___y_809_);
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___boxed(lean_object* v_00_u03b1_813_, lean_object* v_00_u03b2_814_, lean_object* v_00_u03c3_815_, lean_object* v_ext_816_, lean_object* v_b_817_, lean_object* v_kind_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_){
_start:
{
uint8_t v_kind_boxed_824_; lean_object* v_res_825_; 
v_kind_boxed_824_ = lean_unbox(v_kind_818_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1(v_00_u03b1_813_, v_00_u03b2_814_, v_00_u03c3_815_, v_ext_816_, v_b_817_, v_kind_boxed_824_, v___y_819_, v___y_820_, v___y_821_, v___y_822_);
v_res_825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_825_, 0, _res.v0);
}
lean_dec(v___y_822_);
lean_dec_ref(v___y_821_);
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
return v_res_825_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_826_){
_start:
{
lean_object* v___x_827_; 
v___x_827_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_829_; 
v___x_829_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2);
return v___x_829_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_830_){
_start:
{
lean_object* v_res_831_; 
v_res_831_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0___redArg();
return v_res_831_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0_spec__0(lean_object* v_00_u03b2_832_){
_start:
{
lean_object* v___x_833_; 
v___x_833_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2);
return v___x_833_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2___redArg(uint8_t v_attrKind_834_, lean_object* v_as_835_, size_t v_sz_836_, size_t v_i_837_, lean_object* v_b_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_){
_start:
{
uint8_t v___x_843_; 
v___x_843_ = lean_usize_dec_lt(v_i_837_, v_sz_836_);
if (v___x_843_ == 0)
{
uint8_t v_tag_844_; 
v_tag_844_ = 0;
struct lean_results_1 _res = {v_b_838_, v_tag_844_};
return _res;
}
else
{
lean_object* v___x_845_; lean_object* v_a_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___y_849_; uint8_t v___y_850_; 
v___x_845_ = lean_box(0);
v_a_846_ = lean_array_uget_borrowed(v_as_835_, v_i_837_);
v___x_847_ = l_Lean_Meta_Grind_normSymExt;
lean_inc(v_a_846_);
v___x_848_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_848_, 0, v_a_846_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg(v___x_847_, v___x_848_, v_attrKind_834_, v___y_839_, v___y_840_, v___y_841_);
v___y_849_ = _res.v0;
v___y_850_ = _res.v1;
}
if (v___y_850_ == 0)
{
size_t v___x_851_; size_t v___x_852_; 
lean_dec(v___y_849_);
v___x_851_ = ((size_t)1ULL);
v___x_852_ = lean_usize_add(v_i_837_, v___x_851_);
v_i_837_ = v___x_852_;
v_b_838_ = v___x_845_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_849_, v___y_850_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2___redArg___boxed(lean_object* v_attrKind_855_, lean_object* v_as_856_, lean_object* v_sz_857_, lean_object* v_i_858_, lean_object* v_b_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_){
_start:
{
uint8_t v_attrKind_boxed_864_; size_t v_sz_boxed_865_; size_t v_i_boxed_866_; lean_object* v_res_867_; 
v_attrKind_boxed_864_ = lean_unbox(v_attrKind_855_);
v_sz_boxed_865_ = lean_unbox_usize(v_sz_857_);
lean_dec(v_sz_857_);
v_i_boxed_866_ = lean_unbox_usize(v_i_858_);
lean_dec(v_i_858_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2___redArg(v_attrKind_boxed_864_, v_as_856_, v_sz_boxed_865_, v_i_boxed_866_, v_b_859_, v___y_860_, v___y_861_, v___y_862_);
v_res_867_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_867_, 0, _res.v0);
}
lean_dec(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v___y_860_);
lean_dec_ref(v_as_856_);
return v_res_867_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0___redArg(lean_object* v_declName_868_, lean_object* v___y_869_){
_start:
{
lean_object* v___x_871_; lean_object* v_env_872_; uint8_t v___x_873_; uint8_t v_tag_874_; lean_object* v___x_875_; 
v___x_871_ = lean_st_ref_get(v___y_869_);
v_env_872_ = lean_ctor_get(v___x_871_, 0);
lean_inc_ref(v_env_872_);
lean_dec(v___x_871_);
v___x_873_ = l_Lean_getReducibilityStatusCore(v_env_872_, v_declName_868_);
lean_dec_ref(v_env_872_);
v_tag_874_ = 0;
v___x_875_ = lean_box(v___x_873_);
struct lean_results_1 _res = {v___x_875_, v_tag_874_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0___redArg___boxed(lean_object* v_declName_876_, lean_object* v___y_877_, lean_object* v___y_878_){
_start:
{
lean_object* v_res_879_; 
{
struct lean_results_1 _res = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0___redArg(v_declName_876_, v___y_877_);
v_res_879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_879_, 0, _res.v0);
}
lean_dec(v___y_877_);
return v_res_879_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0(lean_object* v_declName_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_){
_start:
{
lean_object* v___y_886_; uint8_t v___y_887_; uint8_t v___x_888_; 
{
struct lean_results_1 _res = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0___redArg(v_declName_880_, v___y_884_);
v___y_886_ = _res.v0;
v___y_887_ = _res.v1;
}
v___x_888_ = lean_unbox(v___y_886_);
lean_dec(v___y_886_);
if (v___x_888_ == 0)
{
uint8_t v___x_889_; uint8_t v_tag_890_; lean_object* v___x_891_; 
v___x_889_ = 1;
v_tag_890_ = 0;
v___x_891_ = lean_box(v___x_889_);
struct lean_results_1 _res = {v___x_891_, v_tag_890_};
return _res;
}
else
{
uint8_t v___x_892_; uint8_t v_tag_893_; lean_object* v___x_894_; 
v___x_892_ = 0;
v_tag_893_ = 0;
v___x_894_ = lean_box(v___x_892_);
struct lean_results_1 _res = {v___x_894_, v_tag_893_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0___boxed(lean_object* v_declName_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_){
_start:
{
lean_object* v_res_901_; 
{
struct lean_results_1 _res = l_Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0(v_declName_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_);
v_res_901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_901_, 0, _res.v0);
}
lean_dec(v___y_899_);
lean_dec_ref(v___y_898_);
lean_dec(v___y_897_);
lean_dec_ref(v___y_896_);
return v_res_901_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1___redArg(uint8_t v_attrKind_902_, lean_object* v_as_903_, size_t v_sz_904_, size_t v_i_905_, lean_object* v_b_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_){
_start:
{
uint8_t v___x_911_; 
v___x_911_ = lean_usize_dec_lt(v_i_905_, v_sz_904_);
if (v___x_911_ == 0)
{
uint8_t v_tag_912_; 
v_tag_912_ = 0;
struct lean_results_1 _res = {v_b_906_, v_tag_912_};
return _res;
}
else
{
lean_object* v___x_913_; lean_object* v_a_914_; lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___y_917_; uint8_t v___y_918_; 
v___x_913_ = lean_box(0);
v_a_914_ = lean_array_uget_borrowed(v_as_903_, v_i_905_);
v___x_915_ = l_Lean_Meta_Grind_normSymExt;
lean_inc(v_a_914_);
v___x_916_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_916_, 0, v_a_914_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg(v___x_915_, v___x_916_, v_attrKind_902_, v___y_907_, v___y_908_, v___y_909_);
v___y_917_ = _res.v0;
v___y_918_ = _res.v1;
}
if (v___y_918_ == 0)
{
size_t v___x_919_; size_t v___x_920_; 
lean_dec(v___y_917_);
v___x_919_ = ((size_t)1ULL);
v___x_920_ = lean_usize_add(v_i_905_, v___x_919_);
v_i_905_ = v___x_920_;
v_b_906_ = v___x_913_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_917_, v___y_918_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1___redArg___boxed(lean_object* v_attrKind_923_, lean_object* v_as_924_, lean_object* v_sz_925_, lean_object* v_i_926_, lean_object* v_b_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_){
_start:
{
uint8_t v_attrKind_boxed_932_; size_t v_sz_boxed_933_; size_t v_i_boxed_934_; lean_object* v_res_935_; 
v_attrKind_boxed_932_ = lean_unbox(v_attrKind_923_);
v_sz_boxed_933_ = lean_unbox_usize(v_sz_925_);
lean_dec(v_sz_925_);
v_i_boxed_934_ = lean_unbox_usize(v_i_926_);
lean_dec(v_i_926_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1___redArg(v_attrKind_boxed_932_, v_as_924_, v_sz_boxed_933_, v_i_boxed_934_, v_b_927_, v___y_928_, v___y_929_, v___y_930_);
v_res_935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_935_, 0, _res.v0);
}
lean_dec(v___y_930_);
lean_dec_ref(v___y_929_);
lean_dec(v___y_928_);
lean_dec_ref(v_as_924_);
return v_res_935_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_addNormSymDeclToUnfold___closed__1(void){
_start:
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = ((lean_object*)(l_Lean_Meta_Grind_addNormSymDeclToUnfold___closed__0));
v___x_938_ = l_Lean_stringToMessageData(v___x_937_);
return v___x_938_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addNormSymDeclToUnfold(lean_object* v_declName_939_, uint8_t v_attrKind_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_){
_start:
{
lean_object* v___y_949_; uint8_t v___y_950_; 
lean_inc(v_declName_939_);
{
struct lean_results_1 _res = l_Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0(v_declName_939_, v_a_941_, v_a_942_, v_a_943_, v_a_944_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
lean_object* v___y_952_; lean_object* v_a_953_; uint8_t v___x_973_; 
v___x_973_ = lean_unbox(v___y_949_);
if (v___x_973_ == 0)
{
lean_object* v___y_974_; uint8_t v___y_975_; 
lean_inc(v_declName_939_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkTheoremsFromDecl(v_declName_939_, v_a_941_, v_a_942_, v_a_943_, v_a_944_);
v___y_974_ = _res.v0;
v___y_975_ = _res.v1;
}
if (v___y_975_ == 0)
{
lean_object* v___x_976_; size_t v_sz_977_; size_t v___x_978_; lean_object* v___x_979_; 
v___x_976_ = lean_box(0);
v_sz_977_ = lean_array_size(v___y_974_);
v___x_978_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1___redArg(v_attrKind_940_, v___y_974_, v_sz_977_, v___x_978_, v___x_976_, v_a_942_, v_a_943_, v_a_944_);
v___x_979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_979_, 0, _res.v0);
}
lean_dec(v___y_974_);
if (lean_ptr_tag(v___x_979_) == 0)
{
lean_object* v___x_981_; uint8_t v_isShared_982_; uint8_t v_isSharedCheck_992_; 
v_isSharedCheck_992_ = !lean_is_exclusive(v___x_979_);
if (v_isSharedCheck_992_ == 0)
{
lean_object* v_unused_993_; 
v_unused_993_ = lean_ctor_get(v___x_979_, 0);
lean_dec(v_unused_993_);
v___x_981_ = v___x_979_;
v_isShared_982_ = v_isSharedCheck_992_;
goto v_resetjp_980_;
}
else
{
lean_dec(v___x_979_);
v___x_981_ = lean_box(0);
v_isShared_982_ = v_isSharedCheck_992_;
goto v_resetjp_980_;
}
v_resetjp_980_:
{
lean_object* v___y_983_; uint8_t v___y_984_; 
lean_inc(v_declName_939_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_Decls_mkEntries(v_declName_939_, v_a_941_, v_a_942_, v_a_943_, v_a_944_);
v___y_983_ = _res.v0;
v___y_984_ = _res.v1;
}
if (v___y_984_ == 0)
{
size_t v_sz_985_; lean_object* v___x_986_; 
lean_del_object(v___x_981_);
v_sz_985_ = lean_array_size(v___y_983_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2___redArg(v_attrKind_940_, v___y_983_, v_sz_985_, v___x_978_, v___x_976_, v_a_942_, v_a_943_, v_a_944_);
v___x_986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_986_, 0, _res.v0);
}
lean_dec(v___y_983_);
if (lean_ptr_tag(v___x_986_) == 0)
{
uint8_t v_tag_987_; 
lean_dec_ref_known(v___x_986_, 1);
lean_dec(v___y_949_);
lean_dec(v_declName_939_);
v_tag_987_ = 0;
struct lean_results_1 _res = {v___x_976_, v_tag_987_};
return _res;
}
else
{
lean_object* v_a_988_; 
v_a_988_ = lean_ctor_get(v___x_986_, 0);
lean_inc(v_a_988_);
v___y_952_ = v___x_986_;
v_a_953_ = v_a_988_;
goto v___jp_951_;
}
}
else
{
lean_object* v___x_990_; 
lean_inc(v___y_983_);
if (v_isShared_982_ == 0)
{
lean_ctor_set_tag(v___x_981_, 1);
lean_ctor_set(v___x_981_, 0, v___y_983_);
v___x_990_ = v___x_981_;
goto v_reusejp_989_;
}
else
{
lean_object* v_reuseFailAlloc_991_; 
v_reuseFailAlloc_991_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_991_, 0, v___y_983_);
v___x_990_ = v_reuseFailAlloc_991_;
goto v_reusejp_989_;
}
v_reusejp_989_:
{
v___y_952_ = v___x_990_;
v_a_953_ = v___y_983_;
goto v___jp_951_;
}
}
}
}
else
{
lean_object* v_a_994_; 
v_a_994_ = lean_ctor_get(v___x_979_, 0);
lean_inc(v_a_994_);
v___y_952_ = v___x_979_;
v_a_953_ = v_a_994_;
goto v___jp_951_;
}
}
else
{
lean_object* v___x_995_; 
lean_inc(v___y_974_);
v___x_995_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_995_, 0, v___y_974_);
v___y_952_ = v___x_995_;
v_a_953_ = v___y_974_;
goto v___jp_951_;
}
}
else
{
lean_object* v___x_996_; uint8_t v_tag_997_; 
lean_dec(v___y_949_);
lean_dec(v_declName_939_);
v___x_996_ = lean_box(0);
v_tag_997_ = 0;
struct lean_results_1 _res = {v___x_996_, v_tag_997_};
return _res;
}
v___jp_951_:
{
uint8_t v___x_954_; 
v___x_954_ = l_Lean_Exception_isInterrupt(v_a_953_);
if (v___x_954_ == 0)
{
uint8_t v___x_955_; 
lean_inc_ref(v_a_953_);
v___x_955_ = l_Lean_Exception_isRuntime(v_a_953_);
if (v___x_955_ == 0)
{
lean_object* v_toCold_956_; lean_object* v_options_957_; uint8_t v_hasTrace_958_; 
lean_dec_ref(v___y_952_);
v_toCold_956_ = lean_ctor_get(v_a_943_, 0);
v_options_957_ = lean_ctor_get(v_toCold_956_, 2);
v_hasTrace_958_ = lean_ctor_get_uint8(v_options_957_, sizeof(void*)*1);
if (v_hasTrace_958_ == 0)
{
lean_dec_ref(v_a_953_);
lean_dec(v___y_949_);
lean_dec(v_declName_939_);
goto v___jp_946_;
}
else
{
lean_object* v_inheritedTraceOptions_959_; lean_object* v___x_960_; lean_object* v___x_961_; uint8_t v___x_962_; 
v_inheritedTraceOptions_959_ = lean_ctor_get(v_toCold_956_, 11);
v___x_960_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2_));
v___x_961_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__2);
v___x_962_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_959_, v_options_957_, v___x_961_);
if (v___x_962_ == 0)
{
lean_dec_ref(v_a_953_);
lean_dec(v___y_949_);
lean_dec(v_declName_939_);
goto v___jp_946_;
}
else
{
lean_object* v___x_963_; uint8_t v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; 
v___x_963_ = lean_obj_once(&l_Lean_Meta_Grind_addNormSymDeclToUnfold___closed__1, &l_Lean_Meta_Grind_addNormSymDeclToUnfold___closed__1_once, _init_l_Lean_Meta_Grind_addNormSymDeclToUnfold___closed__1);
v___x_964_ = lean_unbox(v___y_949_);
lean_dec(v___y_949_);
v___x_965_ = l_Lean_MessageData_ofConstName(v_declName_939_, v___x_964_);
v___x_966_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_966_, 0, v___x_963_);
lean_ctor_set(v___x_966_, 1, v___x_965_);
v___x_967_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__6, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__6);
v___x_968_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_968_, 0, v___x_966_);
lean_ctor_set(v___x_968_, 1, v___x_967_);
v___x_969_ = l_Lean_Exception_toMessageData(v_a_953_);
lean_dec_ref(v_a_953_);
v___x_970_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_970_, 0, v___x_968_);
lean_ctor_set(v___x_970_, 1, v___x_969_);
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0(v___x_960_, v___x_970_, v_a_941_, v_a_942_, v_a_943_, v_a_944_);
}
}
}
else
{
lean_dec_ref(v_a_953_);
lean_dec(v___y_949_);
lean_dec(v_declName_939_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_952_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_952_);
lean_dec_ref(v___y_952_);
return _res;
}
}
else
{
lean_dec_ref(v_a_953_);
lean_dec(v___y_949_);
lean_dec(v_declName_939_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_952_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_952_);
lean_dec_ref(v___y_952_);
return _res;
}
}
}
else
{
uint8_t v_tag_998_; 
lean_dec(v_declName_939_);
v_tag_998_ = 1;
struct lean_results_1 _res = {v___y_949_, v_tag_998_};
return _res;
}
v___jp_946_:
{
lean_object* v___x_947_; uint8_t v_tag_948_; 
v___x_947_ = lean_box(0);
v_tag_948_ = 0;
struct lean_results_1 _res = {v___x_947_, v_tag_948_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNormSymDeclToUnfold___boxed(lean_object* v_declName_999_, lean_object* v_attrKind_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_){
_start:
{
uint8_t v_attrKind_boxed_1006_; lean_object* v_res_1007_; 
v_attrKind_boxed_1006_ = lean_unbox(v_attrKind_1000_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNormSymDeclToUnfold(v_declName_999_, v_attrKind_boxed_1006_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_);
v_res_1007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1007_, 0, _res.v0);
}
lean_dec(v_a_1004_);
lean_dec_ref(v_a_1003_);
lean_dec(v_a_1002_);
lean_dec_ref(v_a_1001_);
return v_res_1007_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0(lean_object* v_declName_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
return l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0___redArg(v_declName_1008_, v___y_1012_);
}
}
LEAN_EXPORT lean_object* l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0___boxed(lean_object* v_declName_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v_res_1022_; 
{
struct lean_results_1 _res = l_Lean_getReducibilityStatus___at___00Lean_isReducible___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__0_spec__0(v_declName_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
lean_dec(v___y_1020_);
lean_dec_ref(v___y_1019_);
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
return v_res_1022_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1(uint8_t v_attrKind_1023_, lean_object* v_as_1024_, size_t v_sz_1025_, size_t v_i_1026_, lean_object* v_b_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1___redArg(v_attrKind_1023_, v_as_1024_, v_sz_1025_, v_i_1026_, v_b_1027_, v___y_1029_, v___y_1030_, v___y_1031_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1___boxed(lean_object* v_attrKind_1035_, lean_object* v_as_1036_, lean_object* v_sz_1037_, lean_object* v_i_1038_, lean_object* v_b_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_){
_start:
{
uint8_t v_attrKind_boxed_1045_; size_t v_sz_boxed_1046_; size_t v_i_boxed_1047_; lean_object* v_res_1048_; 
v_attrKind_boxed_1045_ = lean_unbox(v_attrKind_1035_);
v_sz_boxed_1046_ = lean_unbox_usize(v_sz_1037_);
lean_dec(v_sz_1037_);
v_i_boxed_1047_ = lean_unbox_usize(v_i_1038_);
lean_dec(v_i_1038_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__1(v_attrKind_boxed_1045_, v_as_1036_, v_sz_boxed_1046_, v_i_boxed_1047_, v_b_1039_, v___y_1040_, v___y_1041_, v___y_1042_, v___y_1043_);
v_res_1048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1048_, 0, _res.v0);
}
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec(v___y_1041_);
lean_dec_ref(v___y_1040_);
lean_dec_ref(v_as_1036_);
return v_res_1048_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2(uint8_t v_attrKind_1049_, lean_object* v_as_1050_, size_t v_sz_1051_, size_t v_i_1052_, lean_object* v_b_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2___redArg(v_attrKind_1049_, v_as_1050_, v_sz_1051_, v_i_1052_, v_b_1053_, v___y_1055_, v___y_1056_, v___y_1057_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2___boxed(lean_object* v_attrKind_1061_, lean_object* v_as_1062_, lean_object* v_sz_1063_, lean_object* v_i_1064_, lean_object* v_b_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
uint8_t v_attrKind_boxed_1071_; size_t v_sz_boxed_1072_; size_t v_i_boxed_1073_; lean_object* v_res_1074_; 
v_attrKind_boxed_1071_ = lean_unbox(v_attrKind_1061_);
v_sz_boxed_1072_ = lean_unbox_usize(v_sz_1063_);
lean_dec(v_sz_1063_);
v_i_boxed_1073_ = lean_unbox_usize(v_i_1064_);
lean_dec(v_i_1064_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_addNormSymDeclToUnfold_spec__2(v_attrKind_boxed_1071_, v_as_1062_, v_sz_boxed_1072_, v_i_boxed_1073_, v_b_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v_res_1074_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1074_, 0, _res.v0);
}
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
lean_dec_ref(v_as_1062_);
return v_res_1074_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addNormDeclToUnfold(lean_object* v_declName_1075_, uint8_t v_attrKind_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_){
_start:
{
lean_object* v___x_1082_; uint8_t v___x_1083_; lean_object* v___x_1084_; lean_object* v___y_1085_; uint8_t v___y_1086_; 
v___x_1082_ = l_Lean_Meta_Grind_normExt;
v___x_1083_ = 0;
v___x_1084_ = lean_unsigned_to_nat(1000u);
lean_inc(v_declName_1075_);
{
struct lean_results_1 _res = l_Lean_Meta_addDeclToUnfold(v___x_1082_, v_declName_1075_, v___x_1083_, v___x_1083_, v___x_1084_, v_attrKind_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_);
v___y_1085_ = _res.v0;
v___y_1086_ = _res.v1;
}
if (v___y_1086_ == 0)
{
uint8_t v___x_1087_; 
v___x_1087_ = lean_unbox(v___y_1085_);
if (v___x_1087_ == 0)
{
uint8_t v_tag_1088_; lean_object* v___x_1089_; 
lean_dec(v___y_1085_);
lean_dec(v_declName_1075_);
v_tag_1088_ = 0;
v___x_1089_ = lean_box(v___x_1083_);
struct lean_results_1 _res = {v___x_1089_, v_tag_1088_};
return _res;
}
else
{
lean_object* v___y_1090_; uint8_t v___y_1091_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNormSymDeclToUnfold(v_declName_1075_, v_attrKind_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_);
v___y_1090_ = _res.v0;
v___y_1091_ = _res.v1;
}
if (v___y_1091_ == 0)
{
uint8_t v_tag_1092_; 
lean_dec(v___y_1090_);
v_tag_1092_ = 0;
struct lean_results_1 _res = {v___y_1085_, v_tag_1092_};
return _res;
}
else
{
uint8_t v_tag_1093_; 
lean_dec(v___y_1085_);
v_tag_1093_ = 1;
struct lean_results_1 _res = {v___y_1090_, v_tag_1093_};
return _res;
}
}
}
else
{
lean_dec(v_declName_1075_);
struct lean_results_1 _res = {v___y_1085_, v___y_1086_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNormDeclToUnfold___boxed(lean_object* v_declName_1094_, lean_object* v_attrKind_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_){
_start:
{
uint8_t v_attrKind_boxed_1101_; lean_object* v_res_1102_; 
v_attrKind_boxed_1101_ = lean_unbox(v_attrKind_1095_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNormDeclToUnfold(v_declName_1094_, v_attrKind_boxed_1101_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_);
v_res_1102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1102_, 0, _res.v0);
}
lean_dec(v_a_1099_);
lean_dec_ref(v_a_1098_);
lean_dec(v_a_1097_);
lean_dec_ref(v_a_1096_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ctorIdx___impl(lean_object* v_x_1103_){
_start:
{
lean_object* v___x_1104_; 
v___x_1104_ = lean_obj_tag_nat(v_x_1103_);
return v___x_1104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ctorIdx___impl___boxed(lean_object* v_x_1105_){
_start:
{
lean_object* v_res_1106_; 
v_res_1106_ = l_Lean_Meta_Grind_AttrKind_ctorIdx___impl(v_x_1105_);
lean_dec(v_x_1105_);
return v_res_1106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(lean_object* v_t_1107_, lean_object* v_k_1108_){
_start:
{
switch(lean_obj_tag(v_t_1107_))
{
case 0:
{
lean_object* v_k_1109_; lean_object* v___x_1110_; 
v_k_1109_ = lean_ctor_get(v_t_1107_, 0);
lean_inc(v_k_1109_);
lean_dec_ref_known(v_t_1107_, 1);
v___x_1110_ = lean_apply_1(v_k_1108_, v_k_1109_);
return v___x_1110_;
}
case 1:
{
uint8_t v_eager_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v_eager_1111_ = lean_ctor_get_uint8(v_t_1107_, 0);
lean_dec_ref_known(v_t_1107_, 0);
v___x_1112_ = lean_box(v_eager_1111_);
v___x_1113_ = lean_apply_1(v_k_1108_, v___x_1112_);
return v___x_1113_;
}
case 5:
{
lean_object* v_prio_1114_; lean_object* v___x_1115_; 
v_prio_1114_ = lean_ctor_get(v_t_1107_, 0);
lean_inc(v_prio_1114_);
lean_dec_ref_known(v_t_1107_, 1);
v___x_1115_ = lean_apply_1(v_k_1108_, v_prio_1114_);
return v___x_1115_;
}
case 8:
{
uint8_t v_post_1116_; uint8_t v_inv_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; 
v_post_1116_ = lean_ctor_get_uint8(v_t_1107_, 0);
v_inv_1117_ = lean_ctor_get_uint8(v_t_1107_, 1);
lean_dec_ref_known(v_t_1107_, 0);
v___x_1118_ = lean_box(v_post_1116_);
v___x_1119_ = lean_box(v_inv_1117_);
v___x_1120_ = lean_apply_2(v_k_1108_, v___x_1118_, v___x_1119_);
return v___x_1120_;
}
case 10:
{
uint8_t v_fallback_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v_fallback_1121_ = lean_ctor_get_uint8(v_t_1107_, 0);
lean_dec_ref_known(v_t_1107_, 0);
v___x_1122_ = lean_box(v_fallback_1121_);
v___x_1123_ = lean_apply_1(v_k_1108_, v___x_1122_);
return v___x_1123_;
}
default: 
{
lean_dec(v_t_1107_);
return v_k_1108_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ctorElim(lean_object* v_motive_1124_, lean_object* v_ctorIdx_1125_, lean_object* v_t_1126_, lean_object* v_h_1127_, lean_object* v_k_1128_){
_start:
{
lean_object* v___x_1129_; 
v___x_1129_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1126_, v_k_1128_);
return v___x_1129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ctorElim___boxed(lean_object* v_motive_1130_, lean_object* v_ctorIdx_1131_, lean_object* v_t_1132_, lean_object* v_h_1133_, lean_object* v_k_1134_){
_start:
{
lean_object* v_res_1135_; 
v_res_1135_ = l_Lean_Meta_Grind_AttrKind_ctorElim(v_motive_1130_, v_ctorIdx_1131_, v_t_1132_, v_h_1133_, v_k_1134_);
lean_dec(v_ctorIdx_1131_);
return v_res_1135_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ematch_elim___redArg(lean_object* v_t_1136_, lean_object* v_ematch_1137_){
_start:
{
lean_object* v___x_1138_; 
v___x_1138_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1136_, v_ematch_1137_);
return v___x_1138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ematch_elim(lean_object* v_motive_1139_, lean_object* v_t_1140_, lean_object* v_h_1141_, lean_object* v_ematch_1142_){
_start:
{
lean_object* v___x_1143_; 
v___x_1143_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1140_, v_ematch_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_cases_elim___redArg(lean_object* v_t_1144_, lean_object* v_cases_1145_){
_start:
{
lean_object* v___x_1146_; 
v___x_1146_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1144_, v_cases_1145_);
return v___x_1146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_cases_elim(lean_object* v_motive_1147_, lean_object* v_t_1148_, lean_object* v_h_1149_, lean_object* v_cases_1150_){
_start:
{
lean_object* v___x_1151_; 
v___x_1151_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1148_, v_cases_1150_);
return v___x_1151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_intro_elim___redArg(lean_object* v_t_1152_, lean_object* v_intro_1153_){
_start:
{
lean_object* v___x_1154_; 
v___x_1154_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1152_, v_intro_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_intro_elim(lean_object* v_motive_1155_, lean_object* v_t_1156_, lean_object* v_h_1157_, lean_object* v_intro_1158_){
_start:
{
lean_object* v___x_1159_; 
v___x_1159_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1156_, v_intro_1158_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_infer_elim___redArg(lean_object* v_t_1160_, lean_object* v_infer_1161_){
_start:
{
lean_object* v___x_1162_; 
v___x_1162_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1160_, v_infer_1161_);
return v___x_1162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_infer_elim(lean_object* v_motive_1163_, lean_object* v_t_1164_, lean_object* v_h_1165_, lean_object* v_infer_1166_){
_start:
{
lean_object* v___x_1167_; 
v___x_1167_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1164_, v_infer_1166_);
return v___x_1167_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ext_elim___redArg(lean_object* v_t_1168_, lean_object* v_ext_1169_){
_start:
{
lean_object* v___x_1170_; 
v___x_1170_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1168_, v_ext_1169_);
return v___x_1170_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_ext_elim(lean_object* v_motive_1171_, lean_object* v_t_1172_, lean_object* v_h_1173_, lean_object* v_ext_1174_){
_start:
{
lean_object* v___x_1175_; 
v___x_1175_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1172_, v_ext_1174_);
return v___x_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_symbol_elim___redArg(lean_object* v_t_1176_, lean_object* v_symbol_1177_){
_start:
{
lean_object* v___x_1178_; 
v___x_1178_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1176_, v_symbol_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_symbol_elim(lean_object* v_motive_1179_, lean_object* v_t_1180_, lean_object* v_h_1181_, lean_object* v_symbol_1182_){
_start:
{
lean_object* v___x_1183_; 
v___x_1183_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1180_, v_symbol_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_inj_elim___redArg(lean_object* v_t_1184_, lean_object* v_inj_1185_){
_start:
{
lean_object* v___x_1186_; 
v___x_1186_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1184_, v_inj_1185_);
return v___x_1186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_inj_elim(lean_object* v_motive_1187_, lean_object* v_t_1188_, lean_object* v_h_1189_, lean_object* v_inj_1190_){
_start:
{
lean_object* v___x_1191_; 
v___x_1191_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1188_, v_inj_1190_);
return v___x_1191_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_funCC_elim___redArg(lean_object* v_t_1192_, lean_object* v_funCC_1193_){
_start:
{
lean_object* v___x_1194_; 
v___x_1194_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1192_, v_funCC_1193_);
return v___x_1194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_funCC_elim(lean_object* v_motive_1195_, lean_object* v_t_1196_, lean_object* v_h_1197_, lean_object* v_funCC_1198_){
_start:
{
lean_object* v___x_1199_; 
v___x_1199_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1196_, v_funCC_1198_);
return v___x_1199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_norm_elim___redArg(lean_object* v_t_1200_, lean_object* v_norm_1201_){
_start:
{
lean_object* v___x_1202_; 
v___x_1202_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1200_, v_norm_1201_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_norm_elim(lean_object* v_motive_1203_, lean_object* v_t_1204_, lean_object* v_h_1205_, lean_object* v_norm_1206_){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1204_, v_norm_1206_);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_unfold_elim___redArg(lean_object* v_t_1208_, lean_object* v_unfold_1209_){
_start:
{
lean_object* v___x_1210_; 
v___x_1210_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1208_, v_unfold_1209_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_unfold_elim(lean_object* v_motive_1211_, lean_object* v_t_1212_, lean_object* v_h_1213_, lean_object* v_unfold_1214_){
_start:
{
lean_object* v___x_1215_; 
v___x_1215_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1212_, v_unfold_1214_);
return v___x_1215_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_homo_elim___redArg(lean_object* v_t_1216_, lean_object* v_homo_1217_){
_start:
{
lean_object* v___x_1218_; 
v___x_1218_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1216_, v_homo_1217_);
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_homo_elim(lean_object* v_motive_1219_, lean_object* v_t_1220_, lean_object* v_h_1221_, lean_object* v_homo_1222_){
_start:
{
lean_object* v___x_1223_; 
v___x_1223_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1220_, v_homo_1222_);
return v___x_1223_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_homoPred_elim___redArg(lean_object* v_t_1224_, lean_object* v_homoPred_1225_){
_start:
{
lean_object* v___x_1226_; 
v___x_1226_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1224_, v_homoPred_1225_);
return v___x_1226_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AttrKind_homoPred_elim(lean_object* v_motive_1227_, lean_object* v_t_1228_, lean_object* v_h_1229_, lean_object* v_homoPred_1230_){
_start:
{
lean_object* v___x_1231_; 
v___x_1231_ = l_Lean_Meta_Grind_AttrKind_ctorElim___redArg(v_t_1228_, v_homoPred_1230_);
return v___x_1231_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1232_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0);
v___x_1233_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1233_, 0, v___x_1232_);
return v___x_1233_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; 
v___x_1234_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__0);
v___x_1235_ = lean_unsigned_to_nat(0u);
v___x_1236_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1236_, 0, v___x_1235_);
lean_ctor_set(v___x_1236_, 1, v___x_1235_);
lean_ctor_set(v___x_1236_, 2, v___x_1235_);
lean_ctor_set(v___x_1236_, 3, v___x_1235_);
lean_ctor_set(v___x_1236_, 4, v___x_1234_);
lean_ctor_set(v___x_1236_, 5, v___x_1234_);
lean_ctor_set(v___x_1236_, 6, v___x_1234_);
lean_ctor_set(v___x_1236_, 7, v___x_1234_);
lean_ctor_set(v___x_1236_, 8, v___x_1234_);
lean_ctor_set(v___x_1236_, 9, v___x_1234_);
lean_ctor_set(v___x_1236_, 10, v___x_1234_);
return v___x_1236_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__2(void){
_start:
{
lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; 
v___x_1237_ = lean_unsigned_to_nat(32u);
v___x_1238_ = lean_mk_empty_array_with_capacity(v___x_1237_);
v___x_1239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1239_, 0, v___x_1238_);
return v___x_1239_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3(void){
_start:
{
size_t v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1240_ = ((size_t)5ULL);
v___x_1241_ = lean_unsigned_to_nat(0u);
v___x_1242_ = lean_unsigned_to_nat(32u);
v___x_1243_ = lean_mk_empty_array_with_capacity(v___x_1242_);
v___x_1244_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__2, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__2_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__2);
v___x_1245_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1245_, 0, v___x_1244_);
lean_ctor_set(v___x_1245_, 1, v___x_1243_);
lean_ctor_set(v___x_1245_, 2, v___x_1241_);
lean_ctor_set(v___x_1245_, 3, v___x_1241_);
lean_ctor_set_usize(v___x_1245_, 4, v___x_1240_);
return v___x_1245_;
}
}
static lean_object* _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__4(void){
_start:
{
lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1246_ = lean_box(1);
v___x_1247_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3);
v___x_1248_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__0, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__0_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__0);
v___x_1249_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1249_, 0, v___x_1248_);
lean_ctor_set(v___x_1249_, 1, v___x_1247_);
lean_ctor_set(v___x_1249_, 2, v___x_1246_);
return v___x_1249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0(lean_object* v_msgData_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_){
_start:
{
lean_object* v___x_1254_; lean_object* v_toCold_1255_; lean_object* v_env_1256_; lean_object* v_options_1257_; uint8_t v___x_1258_; lean_object* v_env_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; uint8_t v_tag_1264_; 
v___x_1254_ = lean_st_ref_get(v___y_1252_);
v_toCold_1255_ = lean_ctor_get(v___y_1251_, 0);
v_env_1256_ = lean_ctor_get(v___x_1254_, 0);
lean_inc_ref(v_env_1256_);
lean_dec(v___x_1254_);
v_options_1257_ = lean_ctor_get(v_toCold_1255_, 2);
v___x_1258_ = 0;
v_env_1259_ = l_Lean_Environment_setRecordingDeps(v_env_1256_, v___x_1258_);
v___x_1260_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__1);
v___x_1261_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__4);
lean_inc_ref(v_options_1257_);
v___x_1262_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1262_, 0, v_env_1259_);
lean_ctor_set(v___x_1262_, 1, v___x_1260_);
lean_ctor_set(v___x_1262_, 2, v___x_1261_);
lean_ctor_set(v___x_1262_, 3, v_options_1257_);
v___x_1263_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1263_, 0, v___x_1262_);
lean_ctor_set(v___x_1263_, 1, v_msgData_1250_);
v_tag_1264_ = 0;
struct lean_results_1 _res = {v___x_1263_, v_tag_1264_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___boxed(lean_object* v_msgData_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
lean_object* v_res_1269_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0(v_msgData_1265_, v___y_1266_, v___y_1267_);
v_res_1269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1269_, 0, _res.v0);
}
lean_dec(v___y_1267_);
lean_dec_ref(v___y_1266_);
return v_res_1269_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(lean_object* v_msg_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_){
_start:
{
lean_object* v_ref_1274_; lean_object* v___y_1275_; uint8_t v___y_1276_; lean_object* v___x_1277_; uint8_t v_tag_1278_; 
v_ref_1274_ = lean_ctor_get(v___y_1271_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0(v_msg_1270_, v___y_1271_, v___y_1272_);
v___y_1275_ = _res.v0;
v___y_1276_ = _res.v1;
}
lean_inc(v_ref_1274_);
v___x_1277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1277_, 0, v_ref_1274_);
lean_ctor_set(v___x_1277_, 1, v___y_1275_);
v_tag_1278_ = 1;
struct lean_results_1 _res = {v___x_1277_, v_tag_1278_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg___boxed(lean_object* v_msg_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_){
_start:
{
lean_object* v_res_1283_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v_msg_1279_, v___y_1280_, v___y_1281_);
v_res_1283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1283_, 0, _res.v0);
}
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
return v_res_1283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1___redArg(lean_object* v_ref_1284_, lean_object* v_msg_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_){
_start:
{
lean_object* v_toCold_1289_; lean_object* v_currRecDepth_1290_; lean_object* v_ref_1291_; uint16_t v_optionFlags_1292_; uint8_t v_suppressElabErrors_1293_; uint8_t v_checkDeprecated_1294_; uint8_t v_isRecordingDeps_1295_; lean_object* v_ref_1296_; lean_object* v___x_1297_; lean_object* v___y_1298_; uint8_t v___y_1299_; 
v_toCold_1289_ = lean_ctor_get(v___y_1286_, 0);
v_currRecDepth_1290_ = lean_ctor_get(v___y_1286_, 1);
v_ref_1291_ = lean_ctor_get(v___y_1286_, 2);
v_optionFlags_1292_ = lean_ctor_get_uint16(v___y_1286_, sizeof(void*)*3);
v_suppressElabErrors_1293_ = lean_ctor_get_uint8(v___y_1286_, sizeof(void*)*3 + 2);
v_checkDeprecated_1294_ = lean_ctor_get_uint8(v___y_1286_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1295_ = lean_ctor_get_uint8(v___y_1286_, sizeof(void*)*3 + 4);
v_ref_1296_ = l_Lean_replaceRef(v_ref_1284_, v_ref_1291_);
lean_inc(v_currRecDepth_1290_);
lean_inc_ref(v_toCold_1289_);
v___x_1297_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1297_, 0, v_toCold_1289_);
lean_ctor_set(v___x_1297_, 1, v_currRecDepth_1290_);
lean_ctor_set(v___x_1297_, 2, v_ref_1296_);
lean_ctor_set_uint16(v___x_1297_, sizeof(void*)*3, v_optionFlags_1292_);
lean_ctor_set_uint8(v___x_1297_, sizeof(void*)*3 + 2, v_suppressElabErrors_1293_);
lean_ctor_set_uint8(v___x_1297_, sizeof(void*)*3 + 3, v_checkDeprecated_1294_);
lean_ctor_set_uint8(v___x_1297_, sizeof(void*)*3 + 4, v_isRecordingDeps_1295_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v_msg_1285_, v___x_1297_, v___y_1287_);
v___y_1298_ = _res.v0;
v___y_1299_ = _res.v1;
}
lean_dec_ref_known(v___x_1297_, 3);
struct lean_results_1 _res = {v___y_1298_, v___y_1299_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1___redArg___boxed(lean_object* v_ref_1300_, lean_object* v_msg_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v_res_1305_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1___redArg(v_ref_1300_, v_msg_1301_, v___y_1302_, v___y_1303_);
v_res_1305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1305_, 0, _res.v0);
}
lean_dec(v___y_1303_);
lean_dec_ref(v___y_1302_);
lean_dec(v_ref_1300_);
return v_res_1305_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4(void){
_start:
{
lean_object* v___x_1314_; lean_object* v___x_1315_; 
v___x_1314_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__3));
v___x_1315_ = l_Lean_stringToMessageData(v___x_1314_);
return v___x_1315_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6(void){
_start:
{
lean_object* v___x_1317_; lean_object* v___x_1318_; 
v___x_1317_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__5));
v___x_1318_ = l_Lean_stringToMessageData(v___x_1317_);
return v___x_1318_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_getAttrKindCore___closed__54(void){
_start:
{
lean_object* v___x_1458_; lean_object* v___x_1459_; 
v___x_1458_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__53));
v___x_1459_ = l_Lean_stringToMessageData(v___x_1458_);
return v___x_1459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getAttrKindCore(lean_object* v_stx_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_){
_start:
{
lean_object* v___x_1490_; uint8_t v___x_1491_; 
v___x_1490_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__2));
lean_inc(v_stx_1486_);
v___x_1491_ = l_Lean_Syntax_isOfKind(v_stx_1486_, v___x_1490_);
if (v___x_1491_ == 0)
{
lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1492_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1493_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1494_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1492_);
lean_ctor_set(v___x_1494_, 1, v___x_1493_);
v___x_1495_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1496_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1494_);
lean_ctor_set(v___x_1496_, 1, v___x_1495_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1496_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; uint8_t v___x_1502_; 
v___x_1499_ = lean_unsigned_to_nat(0u);
v___x_1500_ = l_Lean_Syntax_getArg(v_stx_1486_, v___x_1499_);
v___x_1501_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__8));
lean_inc(v___x_1500_);
v___x_1502_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1501_);
if (v___x_1502_ == 0)
{
lean_object* v___x_1503_; uint8_t v___x_1504_; 
v___x_1503_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__10));
lean_inc(v___x_1500_);
v___x_1504_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1503_);
if (v___x_1504_ == 0)
{
lean_object* v___x_1505_; uint8_t v___x_1506_; 
v___x_1505_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__12));
lean_inc(v___x_1500_);
v___x_1506_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1505_);
if (v___x_1506_ == 0)
{
lean_object* v___x_1507_; uint8_t v___x_1508_; 
v___x_1507_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__14));
lean_inc(v___x_1500_);
v___x_1508_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1507_);
if (v___x_1508_ == 0)
{
lean_object* v___x_1509_; uint8_t v___x_1510_; 
v___x_1509_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__16));
lean_inc(v___x_1500_);
v___x_1510_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1509_);
if (v___x_1510_ == 0)
{
lean_object* v___x_1511_; uint8_t v___x_1512_; 
v___x_1511_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__18));
lean_inc(v___x_1500_);
v___x_1512_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1511_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; uint8_t v___x_1514_; 
v___x_1513_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__20));
lean_inc(v___x_1500_);
v___x_1514_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1513_);
if (v___x_1514_ == 0)
{
lean_object* v___x_1515_; uint8_t v___x_1516_; 
v___x_1515_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__22));
lean_inc(v___x_1500_);
v___x_1516_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1515_);
if (v___x_1516_ == 0)
{
lean_object* v___x_1517_; uint8_t v___x_1518_; 
v___x_1517_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__24));
lean_inc(v___x_1500_);
v___x_1518_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1517_);
if (v___x_1518_ == 0)
{
lean_object* v___x_1519_; uint8_t v___x_1520_; 
v___x_1519_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__26));
lean_inc(v___x_1500_);
v___x_1520_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1519_);
if (v___x_1520_ == 0)
{
lean_object* v___x_1521_; uint8_t v___x_1522_; 
v___x_1521_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__28));
lean_inc(v___x_1500_);
v___x_1522_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1521_);
if (v___x_1522_ == 0)
{
lean_object* v___x_1523_; uint8_t v___x_1524_; 
v___x_1523_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__30));
lean_inc(v___x_1500_);
v___x_1524_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1523_);
if (v___x_1524_ == 0)
{
lean_object* v___x_1525_; uint8_t v___x_1526_; 
v___x_1525_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__32));
lean_inc(v___x_1500_);
v___x_1526_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1525_);
if (v___x_1526_ == 0)
{
lean_object* v___x_1527_; uint8_t v___x_1528_; 
v___x_1527_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__34));
lean_inc(v___x_1500_);
v___x_1528_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1527_);
if (v___x_1528_ == 0)
{
lean_object* v___x_1529_; uint8_t v___x_1530_; 
v___x_1529_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__36));
lean_inc(v___x_1500_);
v___x_1530_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1529_);
if (v___x_1530_ == 0)
{
lean_object* v___x_1531_; uint8_t v___x_1532_; 
v___x_1531_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__38));
lean_inc(v___x_1500_);
v___x_1532_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1531_);
if (v___x_1532_ == 0)
{
lean_object* v___x_1533_; uint8_t v___x_1534_; 
v___x_1533_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__40));
lean_inc(v___x_1500_);
v___x_1534_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1533_);
if (v___x_1534_ == 0)
{
lean_object* v___x_1535_; uint8_t v___x_1536_; 
v___x_1535_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__42));
lean_inc(v___x_1500_);
v___x_1536_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1535_);
if (v___x_1536_ == 0)
{
lean_object* v___x_1537_; uint8_t v___x_1538_; 
v___x_1537_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__44));
lean_inc(v___x_1500_);
v___x_1538_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1537_);
if (v___x_1538_ == 0)
{
lean_object* v___x_1539_; uint8_t v___x_1540_; 
v___x_1539_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__46));
lean_inc(v___x_1500_);
v___x_1540_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1539_);
if (v___x_1540_ == 0)
{
lean_object* v___x_1541_; uint8_t v___x_1542_; 
v___x_1541_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__48));
lean_inc(v___x_1500_);
v___x_1542_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1541_);
if (v___x_1542_ == 0)
{
lean_object* v___x_1543_; uint8_t v___x_1544_; 
v___x_1543_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__50));
lean_inc(v___x_1500_);
v___x_1544_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1543_);
if (v___x_1544_ == 0)
{
lean_object* v___x_1545_; uint8_t v___x_1546_; 
v___x_1545_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__52));
lean_inc(v___x_1500_);
v___x_1546_ = l_Lean_Syntax_isOfKind(v___x_1500_, v___x_1545_);
if (v___x_1546_ == 0)
{
lean_object* v___x_1547_; lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; lean_object* v___x_1551_; 
lean_dec(v___x_1500_);
v___x_1547_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1548_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1549_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1549_, 0, v___x_1547_);
lean_ctor_set(v___x_1549_, 1, v___x_1548_);
v___x_1550_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1551_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1549_);
lean_ctor_set(v___x_1551_, 1, v___x_1550_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1551_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; 
lean_dec(v_stx_1486_);
v___x_1554_ = lean_unsigned_to_nat(1u);
v___x_1555_ = l_Lean_Syntax_getArg(v___x_1500_, v___x_1554_);
lean_dec(v___x_1500_);
v___x_1556_ = l_Lean_Syntax_isNatLit_x3f(v___x_1555_);
if (lean_obj_tag(v___x_1556_) == 1)
{
lean_object* v_val_1557_; lean_object* v___x_1559_; uint8_t v_isShared_1560_; uint8_t v_isSharedCheck_1565_; 
lean_dec(v___x_1555_);
v_val_1557_ = lean_ctor_get(v___x_1556_, 0);
v_isSharedCheck_1565_ = !lean_is_exclusive(v___x_1556_);
if (v_isSharedCheck_1565_ == 0)
{
v___x_1559_ = v___x_1556_;
v_isShared_1560_ = v_isSharedCheck_1565_;
goto v_resetjp_1558_;
}
else
{
lean_inc(v_val_1557_);
lean_dec(v___x_1556_);
v___x_1559_ = lean_box(0);
v_isShared_1560_ = v_isSharedCheck_1565_;
goto v_resetjp_1558_;
}
v_resetjp_1558_:
{
lean_object* v___x_1562_; 
if (v_isShared_1560_ == 0)
{
lean_ctor_set_tag(v___x_1559_, 5);
v___x_1562_ = v___x_1559_;
goto v_reusejp_1561_;
}
else
{
lean_object* v_reuseFailAlloc_1564_; 
v_reuseFailAlloc_1564_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1564_, 0, v_val_1557_);
v___x_1562_ = v_reuseFailAlloc_1564_;
goto v_reusejp_1561_;
}
v_reusejp_1561_:
{
uint8_t v_tag_1563_; 
v_tag_1563_ = 0;
struct lean_results_1 _res = {v___x_1562_, v_tag_1563_};
return _res;
}
}
}
else
{
lean_object* v___x_1566_; lean_object* v___y_1567_; uint8_t v___y_1568_; 
lean_dec(v___x_1556_);
v___x_1566_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__54, &l_Lean_Meta_Grind_getAttrKindCore___closed__54_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__54);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1___redArg(v___x_1555_, v___x_1566_, v_a_1487_, v_a_1488_);
v___y_1567_ = _res.v0;
v___y_1568_ = _res.v1;
}
lean_dec(v___x_1555_);
struct lean_results_1 _res = {v___y_1567_, v___y_1568_};
return _res;
}
}
}
else
{
lean_object* v___x_1569_; uint8_t v_tag_1570_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1569_ = lean_box(11);
v_tag_1570_ = 0;
struct lean_results_1 _res = {v___x_1569_, v_tag_1570_};
return _res;
}
}
else
{
lean_object* v___x_1571_; uint8_t v_tag_1572_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1571_ = lean_alloc_ctor(10, 0, 1);
lean_ctor_set_uint8(v___x_1571_, 0, v___x_1491_);
v_tag_1572_ = 0;
struct lean_results_1 _res = {v___x_1571_, v_tag_1572_};
return _res;
}
}
else
{
lean_object* v___x_1573_; uint8_t v_tag_1574_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1573_ = lean_alloc_ctor(10, 0, 1);
lean_ctor_set_uint8(v___x_1573_, 0, v___x_1538_);
v_tag_1574_ = 0;
struct lean_results_1 _res = {v___x_1573_, v_tag_1574_};
return _res;
}
}
else
{
lean_object* v___x_1575_; uint8_t v_tag_1576_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1575_ = lean_box(9);
v_tag_1576_ = 0;
struct lean_results_1 _res = {v___x_1575_, v_tag_1576_};
return _res;
}
}
else
{
lean_object* v___x_1577_; lean_object* v___x_1578_; uint8_t v___x_1579_; 
v___x_1577_ = lean_unsigned_to_nat(1u);
v___x_1578_ = l_Lean_Syntax_getArg(v___x_1500_, v___x_1577_);
lean_inc(v___x_1578_);
v___x_1579_ = l_Lean_Syntax_matchesNull(v___x_1578_, v___x_1499_);
if (v___x_1579_ == 0)
{
uint8_t v___x_1580_; 
lean_inc(v___x_1578_);
v___x_1580_ = l_Lean_Syntax_matchesNull(v___x_1578_, v___x_1577_);
if (v___x_1580_ == 0)
{
lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; 
lean_dec(v___x_1578_);
lean_dec(v___x_1500_);
v___x_1581_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1582_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1583_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1583_, 0, v___x_1581_);
lean_ctor_set(v___x_1583_, 1, v___x_1582_);
v___x_1584_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1585_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1585_, 0, v___x_1583_);
lean_ctor_set(v___x_1585_, 1, v___x_1584_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1585_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1588_; lean_object* v___x_1589_; uint8_t v___x_1590_; 
v___x_1588_ = l_Lean_Syntax_getArg(v___x_1578_, v___x_1499_);
lean_dec(v___x_1578_);
v___x_1589_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__56));
lean_inc(v___x_1588_);
v___x_1590_ = l_Lean_Syntax_isOfKind(v___x_1588_, v___x_1589_);
if (v___x_1590_ == 0)
{
lean_object* v___x_1591_; uint8_t v___x_1592_; 
v___x_1591_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__58));
v___x_1592_ = l_Lean_Syntax_isOfKind(v___x_1588_, v___x_1591_);
if (v___x_1592_ == 0)
{
lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; 
lean_dec(v___x_1500_);
v___x_1593_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1594_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1595_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1595_, 0, v___x_1593_);
lean_ctor_set(v___x_1595_, 1, v___x_1594_);
v___x_1596_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1597_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1597_, 0, v___x_1595_);
lean_ctor_set(v___x_1597_, 1, v___x_1596_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1597_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1600_; lean_object* v___x_1601_; uint8_t v___x_1602_; 
v___x_1600_ = lean_unsigned_to_nat(2u);
v___x_1601_ = l_Lean_Syntax_getArg(v___x_1500_, v___x_1600_);
lean_dec(v___x_1500_);
lean_inc(v___x_1601_);
v___x_1602_ = l_Lean_Syntax_matchesNull(v___x_1601_, v___x_1499_);
if (v___x_1602_ == 0)
{
uint8_t v___x_1603_; 
v___x_1603_ = l_Lean_Syntax_matchesNull(v___x_1601_, v___x_1577_);
if (v___x_1603_ == 0)
{
lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1604_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1605_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1606_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1606_, 0, v___x_1604_);
lean_ctor_set(v___x_1606_, 1, v___x_1605_);
v___x_1607_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1608_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1608_, 0, v___x_1606_);
lean_ctor_set(v___x_1608_, 1, v___x_1607_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1608_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1611_; uint8_t v_tag_1612_; 
lean_dec(v_stx_1486_);
v___x_1611_ = lean_alloc_ctor(8, 0, 2);
lean_ctor_set_uint8(v___x_1611_, 0, v___x_1602_);
lean_ctor_set_uint8(v___x_1611_, 1, v___x_1491_);
v_tag_1612_ = 0;
struct lean_results_1 _res = {v___x_1611_, v_tag_1612_};
return _res;
}
}
else
{
lean_object* v___x_1613_; uint8_t v_tag_1614_; 
lean_dec(v___x_1601_);
lean_dec(v_stx_1486_);
v___x_1613_ = lean_alloc_ctor(8, 0, 2);
lean_ctor_set_uint8(v___x_1613_, 0, v___x_1590_);
lean_ctor_set_uint8(v___x_1613_, 1, v___x_1590_);
v_tag_1614_ = 0;
struct lean_results_1 _res = {v___x_1613_, v_tag_1614_};
return _res;
}
}
}
else
{
lean_object* v___x_1615_; lean_object* v___x_1616_; uint8_t v___x_1617_; 
lean_dec(v___x_1588_);
v___x_1615_ = lean_unsigned_to_nat(2u);
v___x_1616_ = l_Lean_Syntax_getArg(v___x_1500_, v___x_1615_);
lean_dec(v___x_1500_);
lean_inc(v___x_1616_);
v___x_1617_ = l_Lean_Syntax_matchesNull(v___x_1616_, v___x_1499_);
if (v___x_1617_ == 0)
{
uint8_t v___x_1618_; 
v___x_1618_ = l_Lean_Syntax_matchesNull(v___x_1616_, v___x_1577_);
if (v___x_1618_ == 0)
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v___x_1619_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1620_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1621_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1621_, 0, v___x_1619_);
lean_ctor_set(v___x_1621_, 1, v___x_1620_);
v___x_1622_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1623_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1623_, 0, v___x_1621_);
lean_ctor_set(v___x_1623_, 1, v___x_1622_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1623_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1626_; uint8_t v_tag_1627_; 
lean_dec(v_stx_1486_);
v___x_1626_ = lean_alloc_ctor(8, 0, 2);
lean_ctor_set_uint8(v___x_1626_, 0, v___x_1491_);
lean_ctor_set_uint8(v___x_1626_, 1, v___x_1491_);
v_tag_1627_ = 0;
struct lean_results_1 _res = {v___x_1626_, v_tag_1627_};
return _res;
}
}
else
{
lean_object* v___x_1628_; uint8_t v_tag_1629_; 
lean_dec(v___x_1616_);
lean_dec(v_stx_1486_);
v___x_1628_ = lean_alloc_ctor(8, 0, 2);
lean_ctor_set_uint8(v___x_1628_, 0, v___x_1491_);
lean_ctor_set_uint8(v___x_1628_, 1, v___x_1579_);
v_tag_1629_ = 0;
struct lean_results_1 _res = {v___x_1628_, v_tag_1629_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1630_; lean_object* v___x_1631_; uint8_t v___x_1632_; 
lean_dec(v___x_1578_);
v___x_1630_ = lean_unsigned_to_nat(2u);
v___x_1631_ = l_Lean_Syntax_getArg(v___x_1500_, v___x_1630_);
lean_dec(v___x_1500_);
lean_inc(v___x_1631_);
v___x_1632_ = l_Lean_Syntax_matchesNull(v___x_1631_, v___x_1499_);
if (v___x_1632_ == 0)
{
uint8_t v___x_1633_; 
v___x_1633_ = l_Lean_Syntax_matchesNull(v___x_1631_, v___x_1577_);
if (v___x_1633_ == 0)
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1634_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1635_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1636_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1636_, 0, v___x_1634_);
lean_ctor_set(v___x_1636_, 1, v___x_1635_);
v___x_1637_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1638_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1638_, 0, v___x_1636_);
lean_ctor_set(v___x_1638_, 1, v___x_1637_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1638_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1641_; uint8_t v_tag_1642_; 
lean_dec(v_stx_1486_);
v___x_1641_ = lean_alloc_ctor(8, 0, 2);
lean_ctor_set_uint8(v___x_1641_, 0, v___x_1491_);
lean_ctor_set_uint8(v___x_1641_, 1, v___x_1491_);
v_tag_1642_ = 0;
struct lean_results_1 _res = {v___x_1641_, v_tag_1642_};
return _res;
}
}
else
{
lean_object* v___x_1643_; uint8_t v_tag_1644_; 
lean_dec(v___x_1631_);
lean_dec(v_stx_1486_);
v___x_1643_ = lean_alloc_ctor(8, 0, 2);
lean_ctor_set_uint8(v___x_1643_, 0, v___x_1491_);
lean_ctor_set_uint8(v___x_1643_, 1, v___x_1534_);
v_tag_1644_ = 0;
struct lean_results_1 _res = {v___x_1643_, v_tag_1644_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1645_; uint8_t v_tag_1646_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1645_ = lean_box(7);
v_tag_1646_ = 0;
struct lean_results_1 _res = {v___x_1645_, v_tag_1646_};
return _res;
}
}
else
{
lean_object* v___x_1647_; uint8_t v_tag_1648_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1647_ = lean_box(6);
v_tag_1648_ = 0;
struct lean_results_1 _res = {v___x_1647_, v_tag_1648_};
return _res;
}
}
else
{
lean_object* v___x_1649_; uint8_t v_tag_1650_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1649_ = lean_box(4);
v_tag_1650_ = 0;
struct lean_results_1 _res = {v___x_1649_, v_tag_1650_};
return _res;
}
}
else
{
lean_object* v___x_1651_; uint8_t v_tag_1652_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1651_ = lean_box(2);
v_tag_1652_ = 0;
struct lean_results_1 _res = {v___x_1651_, v_tag_1652_};
return _res;
}
}
else
{
lean_object* v___x_1653_; uint8_t v_tag_1654_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1653_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1653_, 0, v___x_1491_);
v_tag_1654_ = 0;
struct lean_results_1 _res = {v___x_1653_, v_tag_1654_};
return _res;
}
}
else
{
lean_object* v___x_1655_; uint8_t v_tag_1656_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1655_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1655_, 0, v___x_1522_);
v_tag_1656_ = 0;
struct lean_results_1 _res = {v___x_1655_, v_tag_1656_};
return _res;
}
}
else
{
lean_object* v___x_1657_; lean_object* v___x_1658_; uint8_t v_tag_1659_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1657_ = lean_alloc_ctor(8, 0, 1);
lean_ctor_set_uint8(v___x_1657_, 0, v___x_1491_);
v___x_1658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1658_, 0, v___x_1657_);
v_tag_1659_ = 0;
struct lean_results_1 _res = {v___x_1658_, v_tag_1659_};
return _res;
}
}
else
{
lean_object* v___x_1660_; uint8_t v_tag_1661_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1660_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__59));
v_tag_1661_ = 0;
struct lean_results_1 _res = {v___x_1660_, v_tag_1661_};
return _res;
}
}
else
{
lean_object* v___x_1662_; uint8_t v_tag_1663_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1662_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__60));
v_tag_1663_ = 0;
struct lean_results_1 _res = {v___x_1662_, v_tag_1663_};
return _res;
}
}
else
{
lean_object* v___x_1664_; uint8_t v_tag_1665_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1664_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__61));
v_tag_1665_ = 0;
struct lean_results_1 _res = {v___x_1664_, v_tag_1665_};
return _res;
}
}
else
{
lean_object* v___x_1666_; uint8_t v_tag_1667_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1666_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__62));
v_tag_1667_ = 0;
struct lean_results_1 _res = {v___x_1666_, v_tag_1667_};
return _res;
}
}
else
{
lean_object* v___x_1668_; lean_object* v___x_1669_; uint8_t v___x_1670_; 
v___x_1668_ = lean_unsigned_to_nat(3u);
v___x_1669_ = l_Lean_Syntax_getArg(v___x_1500_, v___x_1668_);
lean_dec(v___x_1500_);
lean_inc(v___x_1669_);
v___x_1670_ = l_Lean_Syntax_matchesNull(v___x_1669_, v___x_1499_);
if (v___x_1670_ == 0)
{
lean_object* v___x_1671_; uint8_t v___x_1672_; 
v___x_1671_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1669_);
v___x_1672_ = l_Lean_Syntax_matchesNull(v___x_1669_, v___x_1671_);
if (v___x_1672_ == 0)
{
lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; 
lean_dec(v___x_1669_);
v___x_1673_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1674_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1675_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1675_, 0, v___x_1673_);
lean_ctor_set(v___x_1675_, 1, v___x_1674_);
v___x_1676_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1677_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1677_, 0, v___x_1675_);
lean_ctor_set(v___x_1677_, 1, v___x_1676_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1677_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1680_; lean_object* v___x_1681_; uint8_t v___x_1682_; 
v___x_1680_ = l_Lean_Syntax_getArg(v___x_1669_, v___x_1499_);
lean_dec(v___x_1669_);
v___x_1681_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__28));
v___x_1682_ = l_Lean_Syntax_isOfKind(v___x_1680_, v___x_1681_);
if (v___x_1682_ == 0)
{
lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; 
v___x_1683_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1684_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1685_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1685_, 0, v___x_1683_);
lean_ctor_set(v___x_1685_, 1, v___x_1684_);
v___x_1686_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1687_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1685_);
lean_ctor_set(v___x_1687_, 1, v___x_1686_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1687_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1690_; lean_object* v___x_1691_; uint8_t v_tag_1692_; 
lean_dec(v_stx_1486_);
v___x_1690_ = lean_alloc_ctor(2, 0, 1);
lean_ctor_set_uint8(v___x_1690_, 0, v___x_1491_);
v___x_1691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1691_, 0, v___x_1690_);
v_tag_1692_ = 0;
struct lean_results_1 _res = {v___x_1691_, v_tag_1692_};
return _res;
}
}
}
else
{
lean_object* v___x_1693_; lean_object* v___x_1694_; uint8_t v_tag_1695_; 
lean_dec(v___x_1669_);
lean_dec(v_stx_1486_);
v___x_1693_ = lean_alloc_ctor(2, 0, 1);
lean_ctor_set_uint8(v___x_1693_, 0, v___x_1510_);
v___x_1694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1694_, 0, v___x_1693_);
v_tag_1695_ = 0;
struct lean_results_1 _res = {v___x_1694_, v_tag_1695_};
return _res;
}
}
}
else
{
lean_object* v___x_1696_; lean_object* v___x_1697_; uint8_t v___x_1698_; 
v___x_1696_ = lean_unsigned_to_nat(2u);
v___x_1697_ = l_Lean_Syntax_getArg(v___x_1500_, v___x_1696_);
lean_dec(v___x_1500_);
lean_inc(v___x_1697_);
v___x_1698_ = l_Lean_Syntax_matchesNull(v___x_1697_, v___x_1499_);
if (v___x_1698_ == 0)
{
lean_object* v___x_1699_; uint8_t v___x_1700_; 
v___x_1699_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1697_);
v___x_1700_ = l_Lean_Syntax_matchesNull(v___x_1697_, v___x_1699_);
if (v___x_1700_ == 0)
{
lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; 
lean_dec(v___x_1697_);
v___x_1701_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1702_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1703_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1703_, 0, v___x_1701_);
lean_ctor_set(v___x_1703_, 1, v___x_1702_);
v___x_1704_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1705_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1705_, 0, v___x_1703_);
lean_ctor_set(v___x_1705_, 1, v___x_1704_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1705_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1708_; lean_object* v___x_1709_; uint8_t v___x_1710_; 
v___x_1708_ = l_Lean_Syntax_getArg(v___x_1697_, v___x_1499_);
lean_dec(v___x_1697_);
v___x_1709_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__28));
v___x_1710_ = l_Lean_Syntax_isOfKind(v___x_1708_, v___x_1709_);
if (v___x_1710_ == 0)
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1711_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1712_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1713_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1711_);
lean_ctor_set(v___x_1713_, 1, v___x_1712_);
v___x_1714_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1715_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1715_, 0, v___x_1713_);
lean_ctor_set(v___x_1715_, 1, v___x_1714_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1715_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1718_; lean_object* v___x_1719_; uint8_t v_tag_1720_; 
lean_dec(v_stx_1486_);
v___x_1718_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1718_, 0, v___x_1491_);
v___x_1719_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1719_, 0, v___x_1718_);
v_tag_1720_ = 0;
struct lean_results_1 _res = {v___x_1719_, v_tag_1720_};
return _res;
}
}
}
else
{
lean_object* v___x_1721_; lean_object* v___x_1722_; uint8_t v_tag_1723_; 
lean_dec(v___x_1697_);
lean_dec(v_stx_1486_);
v___x_1721_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1721_, 0, v___x_1508_);
v___x_1722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1722_, 0, v___x_1721_);
v_tag_1723_ = 0;
struct lean_results_1 _res = {v___x_1722_, v_tag_1723_};
return _res;
}
}
}
else
{
lean_object* v___x_1724_; lean_object* v___x_1725_; uint8_t v___x_1726_; 
v___x_1724_ = lean_unsigned_to_nat(1u);
v___x_1725_ = l_Lean_Syntax_getArg(v___x_1500_, v___x_1724_);
lean_dec(v___x_1500_);
lean_inc(v___x_1725_);
v___x_1726_ = l_Lean_Syntax_matchesNull(v___x_1725_, v___x_1499_);
if (v___x_1726_ == 0)
{
uint8_t v___x_1727_; 
lean_inc(v___x_1725_);
v___x_1727_ = l_Lean_Syntax_matchesNull(v___x_1725_, v___x_1724_);
if (v___x_1727_ == 0)
{
lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; lean_object* v___x_1731_; lean_object* v___x_1732_; 
lean_dec(v___x_1725_);
v___x_1728_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1729_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1730_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1730_, 0, v___x_1728_);
lean_ctor_set(v___x_1730_, 1, v___x_1729_);
v___x_1731_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1732_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1732_, 0, v___x_1730_);
lean_ctor_set(v___x_1732_, 1, v___x_1731_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1732_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1735_; lean_object* v___x_1736_; uint8_t v___x_1737_; 
v___x_1735_ = l_Lean_Syntax_getArg(v___x_1725_, v___x_1499_);
lean_dec(v___x_1725_);
v___x_1736_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__28));
v___x_1737_ = l_Lean_Syntax_isOfKind(v___x_1735_, v___x_1736_);
if (v___x_1737_ == 0)
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; 
v___x_1738_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1739_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1740_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1738_);
lean_ctor_set(v___x_1740_, 1, v___x_1739_);
v___x_1741_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1742_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1742_, 0, v___x_1740_);
lean_ctor_set(v___x_1742_, 1, v___x_1741_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1742_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1745_; lean_object* v___x_1746_; uint8_t v_tag_1747_; 
lean_dec(v_stx_1486_);
v___x_1745_ = lean_alloc_ctor(5, 0, 1);
lean_ctor_set_uint8(v___x_1745_, 0, v___x_1491_);
v___x_1746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1746_, 0, v___x_1745_);
v_tag_1747_ = 0;
struct lean_results_1 _res = {v___x_1746_, v_tag_1747_};
return _res;
}
}
}
else
{
lean_object* v___x_1748_; lean_object* v___x_1749_; uint8_t v_tag_1750_; 
lean_dec(v___x_1725_);
lean_dec(v_stx_1486_);
v___x_1748_ = lean_alloc_ctor(5, 0, 1);
lean_ctor_set_uint8(v___x_1748_, 0, v___x_1506_);
v___x_1749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1749_, 0, v___x_1748_);
v_tag_1750_ = 0;
struct lean_results_1 _res = {v___x_1749_, v_tag_1750_};
return _res;
}
}
}
else
{
lean_object* v___x_1751_; uint8_t v_tag_1752_; 
lean_dec(v___x_1500_);
lean_dec(v_stx_1486_);
v___x_1751_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__63));
v_tag_1752_ = 0;
struct lean_results_1 _res = {v___x_1751_, v_tag_1752_};
return _res;
}
}
else
{
lean_object* v___x_1753_; lean_object* v___x_1754_; uint8_t v___x_1755_; 
v___x_1753_ = lean_unsigned_to_nat(1u);
v___x_1754_ = l_Lean_Syntax_getArg(v___x_1500_, v___x_1753_);
lean_dec(v___x_1500_);
lean_inc(v___x_1754_);
v___x_1755_ = l_Lean_Syntax_matchesNull(v___x_1754_, v___x_1499_);
if (v___x_1755_ == 0)
{
uint8_t v___x_1756_; 
lean_inc(v___x_1754_);
v___x_1756_ = l_Lean_Syntax_matchesNull(v___x_1754_, v___x_1753_);
if (v___x_1756_ == 0)
{
lean_object* v___x_1757_; lean_object* v___x_1758_; lean_object* v___x_1759_; lean_object* v___x_1760_; lean_object* v___x_1761_; 
lean_dec(v___x_1754_);
v___x_1757_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1758_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1759_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1759_, 0, v___x_1757_);
lean_ctor_set(v___x_1759_, 1, v___x_1758_);
v___x_1760_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1761_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1761_, 0, v___x_1759_);
lean_ctor_set(v___x_1761_, 1, v___x_1760_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1761_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1764_; lean_object* v___x_1765_; uint8_t v___x_1766_; 
v___x_1764_ = l_Lean_Syntax_getArg(v___x_1754_, v___x_1499_);
lean_dec(v___x_1754_);
v___x_1765_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__28));
v___x_1766_ = l_Lean_Syntax_isOfKind(v___x_1764_, v___x_1765_);
if (v___x_1766_ == 0)
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; 
v___x_1767_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1768_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1769_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1767_);
lean_ctor_set(v___x_1769_, 1, v___x_1768_);
v___x_1770_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1771_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1771_, 0, v___x_1769_);
lean_ctor_set(v___x_1771_, 1, v___x_1770_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1771_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1774_; lean_object* v___x_1775_; uint8_t v_tag_1776_; 
lean_dec(v_stx_1486_);
v___x_1774_ = lean_alloc_ctor(8, 0, 1);
lean_ctor_set_uint8(v___x_1774_, 0, v___x_1491_);
v___x_1775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1774_);
v_tag_1776_ = 0;
struct lean_results_1 _res = {v___x_1775_, v_tag_1776_};
return _res;
}
}
}
else
{
lean_object* v___x_1777_; lean_object* v___x_1778_; uint8_t v_tag_1779_; 
lean_dec(v___x_1754_);
lean_dec(v_stx_1486_);
v___x_1777_ = lean_alloc_ctor(8, 0, 1);
lean_ctor_set_uint8(v___x_1777_, 0, v___x_1502_);
v___x_1778_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1778_, 0, v___x_1777_);
v_tag_1779_ = 0;
struct lean_results_1 _res = {v___x_1778_, v_tag_1779_};
return _res;
}
}
}
else
{
lean_object* v___x_1780_; lean_object* v___x_1781_; uint8_t v___x_1782_; 
v___x_1780_ = lean_unsigned_to_nat(1u);
v___x_1781_ = l_Lean_Syntax_getArg(v___x_1500_, v___x_1780_);
lean_dec(v___x_1500_);
lean_inc(v___x_1781_);
v___x_1782_ = l_Lean_Syntax_matchesNull(v___x_1781_, v___x_1499_);
if (v___x_1782_ == 0)
{
uint8_t v___x_1783_; 
lean_inc(v___x_1781_);
v___x_1783_ = l_Lean_Syntax_matchesNull(v___x_1781_, v___x_1780_);
if (v___x_1783_ == 0)
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
lean_dec(v___x_1781_);
v___x_1784_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1785_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1786_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1786_, 0, v___x_1784_);
lean_ctor_set(v___x_1786_, 1, v___x_1785_);
v___x_1787_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1788_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1788_, 0, v___x_1786_);
lean_ctor_set(v___x_1788_, 1, v___x_1787_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1788_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1791_; lean_object* v___x_1792_; uint8_t v___x_1793_; 
v___x_1791_ = l_Lean_Syntax_getArg(v___x_1781_, v___x_1499_);
lean_dec(v___x_1781_);
v___x_1792_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__28));
v___x_1793_ = l_Lean_Syntax_isOfKind(v___x_1791_, v___x_1792_);
if (v___x_1793_ == 0)
{
lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; lean_object* v___x_1797_; lean_object* v___x_1798_; 
v___x_1794_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__4, &l_Lean_Meta_Grind_getAttrKindCore___closed__4_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__4);
v___x_1795_ = l_Lean_MessageData_ofSyntax(v_stx_1486_);
v___x_1796_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1794_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
v___x_1797_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_1798_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1798_, 0, v___x_1796_);
lean_ctor_set(v___x_1798_, 1, v___x_1797_);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1798_, v_a_1487_, v_a_1488_);
}
else
{
lean_object* v___x_1801_; lean_object* v___x_1802_; uint8_t v_tag_1803_; 
lean_dec(v_stx_1486_);
v___x_1801_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_1801_, 0, v___x_1491_);
v___x_1802_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1802_, 0, v___x_1801_);
v_tag_1803_ = 0;
struct lean_results_1 _res = {v___x_1802_, v_tag_1803_};
return _res;
}
}
}
else
{
lean_object* v___x_1804_; uint8_t v_tag_1805_; 
lean_dec(v___x_1781_);
lean_dec(v_stx_1486_);
v___x_1804_ = ((lean_object*)(l_Lean_Meta_Grind_getAttrKindCore___closed__65));
v_tag_1805_ = 0;
struct lean_results_1 _res = {v___x_1804_, v_tag_1805_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getAttrKindCore___boxed(lean_object* v_stx_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_){
_start:
{
lean_object* v_res_1810_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getAttrKindCore(v_stx_1806_, v_a_1807_, v_a_1808_);
v_res_1810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1810_, 0, _res.v0);
}
lean_dec(v_a_1808_);
lean_dec_ref(v_a_1807_);
return v_res_1810_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0(lean_object* v_00_u03b1_1811_, lean_object* v_msg_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v_msg_1812_, v___y_1813_, v___y_1814_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___boxed(lean_object* v_00_u03b1_1818_, lean_object* v_msg_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_){
_start:
{
lean_object* v_res_1823_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0(v_00_u03b1_1818_, v_msg_1819_, v___y_1820_, v___y_1821_);
v_res_1823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1823_, 0, _res.v0);
}
lean_dec(v___y_1821_);
lean_dec_ref(v___y_1820_);
return v_res_1823_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1(lean_object* v_00_u03b1_1824_, lean_object* v_ref_1825_, lean_object* v_msg_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1___redArg(v_ref_1825_, v_msg_1826_, v___y_1827_, v___y_1828_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1___boxed(lean_object* v_00_u03b1_1832_, lean_object* v_ref_1833_, lean_object* v_msg_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_){
_start:
{
lean_object* v_res_1838_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Meta_Grind_getAttrKindCore_spec__1(v_00_u03b1_1832_, v_ref_1833_, v_msg_1834_, v___y_1835_, v___y_1836_);
v_res_1838_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1838_, 0, _res.v0);
}
lean_dec(v___y_1836_);
lean_dec_ref(v___y_1835_);
lean_dec(v_ref_1833_);
return v_res_1838_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getAttrKindFromOpt(lean_object* v_stx_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; uint8_t v___x_1845_; 
v___x_1843_ = lean_unsigned_to_nat(1u);
v___x_1844_ = l_Lean_Syntax_getArg(v_stx_1839_, v___x_1843_);
v___x_1845_ = l_Lean_Syntax_isNone(v___x_1844_);
if (v___x_1845_ == 0)
{
lean_object* v___x_1846_; lean_object* v___x_1847_; 
v___x_1846_ = lean_unsigned_to_nat(0u);
v___x_1847_ = l_Lean_Syntax_getArg(v___x_1844_, v___x_1846_);
lean_dec(v___x_1844_);
return l_Lean_Meta_Grind_getAttrKindCore(v___x_1847_, v_a_1840_, v_a_1841_);
}
else
{
lean_object* v___x_1850_; uint8_t v_tag_1851_; 
lean_dec(v___x_1844_);
v___x_1850_ = lean_box(3);
v_tag_1851_ = 0;
struct lean_results_1 _res = {v___x_1850_, v_tag_1851_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getAttrKindFromOpt___boxed(lean_object* v_stx_1852_, lean_object* v_a_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_){
_start:
{
lean_object* v_res_1856_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getAttrKindFromOpt(v_stx_1852_, v_a_1853_, v_a_1854_);
v_res_1856_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1856_, 0, _res.v0);
}
lean_dec(v_a_1854_);
lean_dec_ref(v_a_1853_);
lean_dec(v_stx_1852_);
return v_res_1856_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___closed__1(void){
_start:
{
lean_object* v___x_1858_; lean_object* v___x_1859_; 
v___x_1858_ = ((lean_object*)(l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___closed__0));
v___x_1859_ = l_Lean_stringToMessageData(v___x_1858_);
return v___x_1859_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg(lean_object* v_a_1860_, lean_object* v_a_1861_){
_start:
{
lean_object* v___x_1863_; 
v___x_1863_ = lean_obj_once(&l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___closed__1, &l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___closed__1_once, _init_l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0___redArg(v___x_1863_, v_a_1860_, v_a_1861_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg___boxed(lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_){
_start:
{
lean_object* v_res_1869_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg(v_a_1866_, v_a_1867_);
v_res_1869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1869_, 0, _res.v0);
}
lean_dec(v_a_1867_);
lean_dec_ref(v_a_1866_);
return v_res_1869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_throwInvalidUsrModifier(lean_object* v_00_u03b1_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_){
_start:
{
return l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg(v_a_1871_, v_a_1872_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_throwInvalidUsrModifier___boxed(lean_object* v_00_u03b1_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
lean_object* v_res_1880_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_throwInvalidUsrModifier(v_00_u03b1_1876_, v_a_1877_, v_a_1878_);
v_res_1880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1880_, 0, _res.v0);
}
lean_dec(v_a_1878_);
lean_dec_ref(v_a_1877_);
return v_res_1880_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___redArg(lean_object* v_ext_1881_, lean_object* v_b_1882_, uint8_t v_kind_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_){
_start:
{
lean_object* v_toCold_1887_; lean_object* v_currNamespace_1888_; lean_object* v___x_1889_; lean_object* v_env_1890_; lean_object* v_nextMacroScope_1891_; lean_object* v_ngen_1892_; lean_object* v_auxDeclNGen_1893_; lean_object* v_traceState_1894_; lean_object* v_recordedDeps_1895_; lean_object* v_messages_1896_; lean_object* v_infoState_1897_; lean_object* v_snapshotTasks_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1910_; 
v_toCold_1887_ = lean_ctor_get(v___y_1884_, 0);
v_currNamespace_1888_ = lean_ctor_get(v_toCold_1887_, 4);
v___x_1889_ = lean_st_ref_take(v___y_1885_);
v_env_1890_ = lean_ctor_get(v___x_1889_, 0);
v_nextMacroScope_1891_ = lean_ctor_get(v___x_1889_, 1);
v_ngen_1892_ = lean_ctor_get(v___x_1889_, 2);
v_auxDeclNGen_1893_ = lean_ctor_get(v___x_1889_, 3);
v_traceState_1894_ = lean_ctor_get(v___x_1889_, 4);
v_recordedDeps_1895_ = lean_ctor_get(v___x_1889_, 6);
v_messages_1896_ = lean_ctor_get(v___x_1889_, 7);
v_infoState_1897_ = lean_ctor_get(v___x_1889_, 8);
v_snapshotTasks_1898_ = lean_ctor_get(v___x_1889_, 9);
v_isSharedCheck_1910_ = !lean_is_exclusive(v___x_1889_);
if (v_isSharedCheck_1910_ == 0)
{
lean_object* v_unused_1911_; 
v_unused_1911_ = lean_ctor_get(v___x_1889_, 5);
lean_dec(v_unused_1911_);
v___x_1900_ = v___x_1889_;
v_isShared_1901_ = v_isSharedCheck_1910_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_snapshotTasks_1898_);
lean_inc(v_infoState_1897_);
lean_inc(v_messages_1896_);
lean_inc(v_recordedDeps_1895_);
lean_inc(v_traceState_1894_);
lean_inc(v_auxDeclNGen_1893_);
lean_inc(v_ngen_1892_);
lean_inc(v_nextMacroScope_1891_);
lean_inc(v_env_1890_);
lean_dec(v___x_1889_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1910_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1906_; 
v___x_1902_ = lean_box(0);
lean_inc(v_currNamespace_1888_);
v___x_1903_ = l_Lean_ScopedEnvExtension_addCore___redArg(v_env_1890_, v_ext_1881_, v_b_1882_, v_kind_1883_, v_currNamespace_1888_);
v___x_1904_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1);
if (v_isShared_1901_ == 0)
{
lean_ctor_set(v___x_1900_, 5, v___x_1904_);
lean_ctor_set(v___x_1900_, 0, v___x_1903_);
v___x_1906_ = v___x_1900_;
goto v_reusejp_1905_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v___x_1903_);
lean_ctor_set(v_reuseFailAlloc_1909_, 1, v_nextMacroScope_1891_);
lean_ctor_set(v_reuseFailAlloc_1909_, 2, v_ngen_1892_);
lean_ctor_set(v_reuseFailAlloc_1909_, 3, v_auxDeclNGen_1893_);
lean_ctor_set(v_reuseFailAlloc_1909_, 4, v_traceState_1894_);
lean_ctor_set(v_reuseFailAlloc_1909_, 5, v___x_1904_);
lean_ctor_set(v_reuseFailAlloc_1909_, 6, v_recordedDeps_1895_);
lean_ctor_set(v_reuseFailAlloc_1909_, 7, v_messages_1896_);
lean_ctor_set(v_reuseFailAlloc_1909_, 8, v_infoState_1897_);
lean_ctor_set(v_reuseFailAlloc_1909_, 9, v_snapshotTasks_1898_);
v___x_1906_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1905_;
}
v_reusejp_1905_:
{
lean_object* v___x_1907_; uint8_t v_tag_1908_; 
v___x_1907_ = lean_st_ref_put(v___y_1885_, v___x_1906_);
v_tag_1908_ = 0;
struct lean_results_1 _res = {v___x_1902_, v_tag_1908_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___redArg___boxed(lean_object* v_ext_1912_, lean_object* v_b_1913_, lean_object* v_kind_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_){
_start:
{
uint8_t v_kind_boxed_1918_; lean_object* v_res_1919_; 
v_kind_boxed_1918_ = lean_unbox(v_kind_1914_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___redArg(v_ext_1912_, v_b_1913_, v_kind_boxed_1918_, v___y_1915_, v___y_1916_);
v_res_1919_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1919_, 0, _res.v0);
}
lean_dec(v___y_1916_);
lean_dec_ref(v___y_1915_);
return v_res_1919_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0(lean_object* v_00_u03b1_1920_, lean_object* v_00_u03b2_1921_, lean_object* v_00_u03c3_1922_, lean_object* v_ext_1923_, lean_object* v_b_1924_, uint8_t v_kind_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_){
_start:
{
return l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___redArg(v_ext_1923_, v_b_1924_, v_kind_1925_, v___y_1926_, v___y_1927_);
}
}
LEAN_EXPORT lean_object* l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___boxed(lean_object* v_00_u03b1_1931_, lean_object* v_00_u03b2_1932_, lean_object* v_00_u03c3_1933_, lean_object* v_ext_1934_, lean_object* v_b_1935_, lean_object* v_kind_1936_, lean_object* v___y_1937_, lean_object* v___y_1938_, lean_object* v___y_1939_){
_start:
{
uint8_t v_kind_boxed_1940_; lean_object* v_res_1941_; 
v_kind_boxed_1940_ = lean_unbox(v_kind_1936_);
{
struct lean_results_1 _res = l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0(v_00_u03b1_1931_, v_00_u03b2_1932_, v_00_u03c3_1933_, v_ext_1934_, v_b_1935_, v_kind_boxed_1940_, v___y_1937_, v___y_1938_);
v_res_1941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1941_, 0, _res.v0);
}
lean_dec(v___y_1938_);
lean_dec_ref(v___y_1937_);
return v_res_1941_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr(lean_object* v_ext_1942_, lean_object* v_declName_1943_, uint8_t v_eager_1944_, uint8_t v_attrKind_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_){
_start:
{
lean_object* v___y_1949_; uint8_t v___y_1950_; 
lean_inc(v_declName_1943_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_validateCasesAttr(v_declName_1943_, v_eager_1944_, v_a_1946_, v_a_1947_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
if (v___y_1950_ == 0)
{
lean_object* v___x_1951_; 
lean_dec(v___y_1949_);
v___x_1951_ = lean_alloc_ctor(2, 1, 1);
lean_ctor_set(v___x_1951_, 0, v_declName_1943_);
lean_ctor_set_uint8(v___x_1951_, sizeof(void*)*1, v_eager_1944_);
return l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___redArg(v_ext_1942_, v___x_1951_, v_attrKind_1945_, v_a_1946_, v_a_1947_);
}
else
{
lean_dec(v_declName_1943_);
lean_dec_ref(v_ext_1942_);
struct lean_results_1 _res = {v___y_1949_, v___y_1950_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr___boxed(lean_object* v_ext_1954_, lean_object* v_declName_1955_, lean_object* v_eager_1956_, lean_object* v_attrKind_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_){
_start:
{
uint8_t v_eager_boxed_1961_; uint8_t v_attrKind_boxed_1962_; lean_object* v_res_1963_; 
v_eager_boxed_1961_ = lean_unbox(v_eager_1956_);
v_attrKind_boxed_1962_ = lean_unbox(v_attrKind_1957_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr(v_ext_1954_, v_declName_1955_, v_eager_boxed_1961_, v_attrKind_boxed_1962_, v_a_1958_, v_a_1959_);
v_res_1963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1963_, 0, _res.v0);
}
lean_dec(v_a_1959_);
lean_dec_ref(v_a_1958_);
return v_res_1963_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addExtAttr(lean_object* v_ext_1964_, lean_object* v_declName_1965_, uint8_t v_attrKind_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_){
_start:
{
lean_object* v___y_1970_; uint8_t v___y_1971_; 
lean_inc(v_declName_1965_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_validateExtAttr(v_declName_1965_, v_a_1967_, v_a_1968_);
v___y_1970_ = _res.v0;
v___y_1971_ = _res.v1;
}
if (v___y_1971_ == 0)
{
lean_object* v___x_1972_; 
lean_dec(v___y_1970_);
v___x_1972_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1972_, 0, v_declName_1965_);
return l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___redArg(v_ext_1964_, v___x_1972_, v_attrKind_1966_, v_a_1967_, v_a_1968_);
}
else
{
lean_dec(v_declName_1965_);
lean_dec_ref(v_ext_1964_);
struct lean_results_1 _res = {v___y_1970_, v___y_1971_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addExtAttr___boxed(lean_object* v_ext_1975_, lean_object* v_declName_1976_, lean_object* v_attrKind_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_){
_start:
{
uint8_t v_attrKind_boxed_1981_; lean_object* v_res_1982_; 
v_attrKind_boxed_1981_ = lean_unbox(v_attrKind_1977_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addExtAttr(v_ext_1975_, v_declName_1976_, v_attrKind_boxed_1981_, v_a_1978_, v_a_1979_);
v_res_1982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1982_, 0, _res.v0);
}
lean_dec(v_a_1979_);
lean_dec_ref(v_a_1978_);
return v_res_1982_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addFunCCAttr(lean_object* v_ext_1983_, lean_object* v_declName_1984_, uint8_t v_attrKind_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_){
_start:
{
lean_object* v___x_1989_; 
v___x_1989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1989_, 0, v_declName_1984_);
return l_Lean_ScopedEnvExtension_add___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr_spec__0___redArg(v_ext_1983_, v___x_1989_, v_attrKind_1985_, v_a_1986_, v_a_1987_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addFunCCAttr___boxed(lean_object* v_ext_1992_, lean_object* v_declName_1993_, lean_object* v_attrKind_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_){
_start:
{
uint8_t v_attrKind_boxed_1998_; lean_object* v_res_1999_; 
v_attrKind_boxed_1998_ = lean_unbox(v_attrKind_1994_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addFunCCAttr(v_ext_1992_, v_declName_1993_, v_attrKind_boxed_1998_, v_a_1995_, v_a_1996_);
v_res_1999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1999_, 0, _res.v0);
}
lean_dec(v_a_1996_);
lean_dec_ref(v_a_1995_);
return v_res_1999_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseExtAttr___lam__0(lean_object* v_a_2000_, lean_object* v_s_2001_){
_start:
{
lean_object* v_casesTypes_2002_; lean_object* v_funCC_2003_; lean_object* v_ematch_2004_; lean_object* v_inj_2005_; lean_object* v___x_2007_; uint8_t v_isShared_2008_; uint8_t v_isSharedCheck_2012_; 
v_casesTypes_2002_ = lean_ctor_get(v_s_2001_, 0);
v_funCC_2003_ = lean_ctor_get(v_s_2001_, 2);
v_ematch_2004_ = lean_ctor_get(v_s_2001_, 3);
v_inj_2005_ = lean_ctor_get(v_s_2001_, 4);
v_isSharedCheck_2012_ = !lean_is_exclusive(v_s_2001_);
if (v_isSharedCheck_2012_ == 0)
{
lean_object* v_unused_2013_; 
v_unused_2013_ = lean_ctor_get(v_s_2001_, 1);
lean_dec(v_unused_2013_);
v___x_2007_ = v_s_2001_;
v_isShared_2008_ = v_isSharedCheck_2012_;
goto v_resetjp_2006_;
}
else
{
lean_inc(v_inj_2005_);
lean_inc(v_ematch_2004_);
lean_inc(v_funCC_2003_);
lean_inc(v_casesTypes_2002_);
lean_dec(v_s_2001_);
v___x_2007_ = lean_box(0);
v_isShared_2008_ = v_isSharedCheck_2012_;
goto v_resetjp_2006_;
}
v_resetjp_2006_:
{
lean_object* v___x_2010_; 
if (v_isShared_2008_ == 0)
{
lean_ctor_set(v___x_2007_, 1, v_a_2000_);
v___x_2010_ = v___x_2007_;
goto v_reusejp_2009_;
}
else
{
lean_object* v_reuseFailAlloc_2011_; 
v_reuseFailAlloc_2011_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2011_, 0, v_casesTypes_2002_);
lean_ctor_set(v_reuseFailAlloc_2011_, 1, v_a_2000_);
lean_ctor_set(v_reuseFailAlloc_2011_, 2, v_funCC_2003_);
lean_ctor_set(v_reuseFailAlloc_2011_, 3, v_ematch_2004_);
lean_ctor_set(v_reuseFailAlloc_2011_, 4, v_inj_2005_);
v___x_2010_ = v_reuseFailAlloc_2011_;
goto v_reusejp_2009_;
}
v_reusejp_2009_:
{
return v___x_2010_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseExtAttr(lean_object* v_ext_2014_, lean_object* v_declName_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_){
_start:
{
lean_object* v___x_2019_; lean_object* v___x_2020_; lean_object* v_ext_2021_; lean_object* v_toEnvExtension_2022_; lean_object* v_env_2023_; lean_object* v_asyncMode_2024_; uint8_t v___x_2025_; lean_object* v___x_2026_; lean_object* v_extThms_2027_; lean_object* v___y_2028_; uint8_t v___y_2029_; 
v___x_2019_ = l_Lean_Meta_Grind_instInhabitedExtensionState_default;
v___x_2020_ = lean_st_ref_get(v_a_2017_);
v_ext_2021_ = lean_ctor_get(v_ext_2014_, 1);
v_toEnvExtension_2022_ = lean_ctor_get(v_ext_2021_, 0);
v_env_2023_ = lean_ctor_get(v___x_2020_, 0);
lean_inc_ref(v_env_2023_);
lean_dec(v___x_2020_);
v_asyncMode_2024_ = lean_ctor_get(v_toEnvExtension_2022_, 2);
v___x_2025_ = 0;
v___x_2026_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2019_, v_ext_2014_, v_env_2023_, v_asyncMode_2024_, v___x_2025_);
lean_dec_ref(v_env_2023_);
v_extThms_2027_ = lean_ctor_get(v___x_2026_, 1);
lean_inc_ref(v_extThms_2027_);
lean_dec(v___x_2026_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ExtTheorems_eraseDecl(v_extThms_2027_, v_declName_2015_, v_a_2016_, v_a_2017_);
v___y_2028_ = _res.v0;
v___y_2029_ = _res.v1;
}
if (v___y_2029_ == 0)
{
lean_object* v___f_2030_; lean_object* v___x_2031_; lean_object* v_env_2032_; lean_object* v_nextMacroScope_2033_; lean_object* v_ngen_2034_; lean_object* v_auxDeclNGen_2035_; lean_object* v_traceState_2036_; lean_object* v_recordedDeps_2037_; lean_object* v_messages_2038_; lean_object* v_infoState_2039_; lean_object* v_snapshotTasks_2040_; lean_object* v___x_2042_; uint8_t v_isShared_2043_; uint8_t v_isSharedCheck_2052_; 
v___f_2030_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseExtAttr___lam__0), 2, 1);
lean_closure_set(v___f_2030_, 0, v___y_2028_);
v___x_2031_ = lean_st_ref_take(v_a_2017_);
v_env_2032_ = lean_ctor_get(v___x_2031_, 0);
v_nextMacroScope_2033_ = lean_ctor_get(v___x_2031_, 1);
v_ngen_2034_ = lean_ctor_get(v___x_2031_, 2);
v_auxDeclNGen_2035_ = lean_ctor_get(v___x_2031_, 3);
v_traceState_2036_ = lean_ctor_get(v___x_2031_, 4);
v_recordedDeps_2037_ = lean_ctor_get(v___x_2031_, 6);
v_messages_2038_ = lean_ctor_get(v___x_2031_, 7);
v_infoState_2039_ = lean_ctor_get(v___x_2031_, 8);
v_snapshotTasks_2040_ = lean_ctor_get(v___x_2031_, 9);
v_isSharedCheck_2052_ = !lean_is_exclusive(v___x_2031_);
if (v_isSharedCheck_2052_ == 0)
{
lean_object* v_unused_2053_; 
v_unused_2053_ = lean_ctor_get(v___x_2031_, 5);
lean_dec(v_unused_2053_);
v___x_2042_ = v___x_2031_;
v_isShared_2043_ = v_isSharedCheck_2052_;
goto v_resetjp_2041_;
}
else
{
lean_inc(v_snapshotTasks_2040_);
lean_inc(v_infoState_2039_);
lean_inc(v_messages_2038_);
lean_inc(v_recordedDeps_2037_);
lean_inc(v_traceState_2036_);
lean_inc(v_auxDeclNGen_2035_);
lean_inc(v_ngen_2034_);
lean_inc(v_nextMacroScope_2033_);
lean_inc(v_env_2032_);
lean_dec(v___x_2031_);
v___x_2042_ = lean_box(0);
v_isShared_2043_ = v_isSharedCheck_2052_;
goto v_resetjp_2041_;
}
v_resetjp_2041_:
{
lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2048_; 
v___x_2044_ = lean_box(0);
v___x_2045_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v_ext_2014_, v_env_2032_, v___f_2030_);
v___x_2046_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1);
if (v_isShared_2043_ == 0)
{
lean_ctor_set(v___x_2042_, 5, v___x_2046_);
lean_ctor_set(v___x_2042_, 0, v___x_2045_);
v___x_2048_ = v___x_2042_;
goto v_reusejp_2047_;
}
else
{
lean_object* v_reuseFailAlloc_2051_; 
v_reuseFailAlloc_2051_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2051_, 0, v___x_2045_);
lean_ctor_set(v_reuseFailAlloc_2051_, 1, v_nextMacroScope_2033_);
lean_ctor_set(v_reuseFailAlloc_2051_, 2, v_ngen_2034_);
lean_ctor_set(v_reuseFailAlloc_2051_, 3, v_auxDeclNGen_2035_);
lean_ctor_set(v_reuseFailAlloc_2051_, 4, v_traceState_2036_);
lean_ctor_set(v_reuseFailAlloc_2051_, 5, v___x_2046_);
lean_ctor_set(v_reuseFailAlloc_2051_, 6, v_recordedDeps_2037_);
lean_ctor_set(v_reuseFailAlloc_2051_, 7, v_messages_2038_);
lean_ctor_set(v_reuseFailAlloc_2051_, 8, v_infoState_2039_);
lean_ctor_set(v_reuseFailAlloc_2051_, 9, v_snapshotTasks_2040_);
v___x_2048_ = v_reuseFailAlloc_2051_;
goto v_reusejp_2047_;
}
v_reusejp_2047_:
{
lean_object* v___x_2049_; uint8_t v_tag_2050_; 
v___x_2049_ = lean_st_ref_put(v_a_2017_, v___x_2048_);
v_tag_2050_ = 0;
struct lean_results_1 _res = {v___x_2044_, v_tag_2050_};
return _res;
}
}
}
else
{
uint8_t v_tag_2054_; 
lean_dec_ref(v_ext_2014_);
v_tag_2054_ = 1;
struct lean_results_1 _res = {v___y_2028_, v_tag_2054_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseExtAttr___boxed(lean_object* v_ext_2055_, lean_object* v_declName_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_, lean_object* v_a_2059_){
_start:
{
lean_object* v_res_2060_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseExtAttr(v_ext_2055_, v_declName_2056_, v_a_2057_, v_a_2058_);
v_res_2060_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2060_, 0, _res.v0);
}
lean_dec(v_a_2058_);
lean_dec_ref(v_a_2057_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseCasesAttr___lam__0(lean_object* v_a_2061_, lean_object* v_s_2062_){
_start:
{
lean_object* v_extThms_2063_; lean_object* v_funCC_2064_; lean_object* v_ematch_2065_; lean_object* v_inj_2066_; lean_object* v___x_2068_; uint8_t v_isShared_2069_; uint8_t v_isSharedCheck_2073_; 
v_extThms_2063_ = lean_ctor_get(v_s_2062_, 1);
v_funCC_2064_ = lean_ctor_get(v_s_2062_, 2);
v_ematch_2065_ = lean_ctor_get(v_s_2062_, 3);
v_inj_2066_ = lean_ctor_get(v_s_2062_, 4);
v_isSharedCheck_2073_ = !lean_is_exclusive(v_s_2062_);
if (v_isSharedCheck_2073_ == 0)
{
lean_object* v_unused_2074_; 
v_unused_2074_ = lean_ctor_get(v_s_2062_, 0);
lean_dec(v_unused_2074_);
v___x_2068_ = v_s_2062_;
v_isShared_2069_ = v_isSharedCheck_2073_;
goto v_resetjp_2067_;
}
else
{
lean_inc(v_inj_2066_);
lean_inc(v_ematch_2065_);
lean_inc(v_funCC_2064_);
lean_inc(v_extThms_2063_);
lean_dec(v_s_2062_);
v___x_2068_ = lean_box(0);
v_isShared_2069_ = v_isSharedCheck_2073_;
goto v_resetjp_2067_;
}
v_resetjp_2067_:
{
lean_object* v___x_2071_; 
if (v_isShared_2069_ == 0)
{
lean_ctor_set(v___x_2068_, 0, v_a_2061_);
v___x_2071_ = v___x_2068_;
goto v_reusejp_2070_;
}
else
{
lean_object* v_reuseFailAlloc_2072_; 
v_reuseFailAlloc_2072_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2072_, 0, v_a_2061_);
lean_ctor_set(v_reuseFailAlloc_2072_, 1, v_extThms_2063_);
lean_ctor_set(v_reuseFailAlloc_2072_, 2, v_funCC_2064_);
lean_ctor_set(v_reuseFailAlloc_2072_, 3, v_ematch_2065_);
lean_ctor_set(v_reuseFailAlloc_2072_, 4, v_inj_2066_);
v___x_2071_ = v_reuseFailAlloc_2072_;
goto v_reusejp_2070_;
}
v_reusejp_2070_:
{
return v___x_2071_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseCasesAttr(lean_object* v_ext_2075_, lean_object* v_declName_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_){
_start:
{
lean_object* v___x_2080_; lean_object* v___y_2081_; uint8_t v___y_2082_; 
v___x_2080_ = l_Lean_Meta_Grind_instInhabitedExtensionState_default;
lean_inc(v_declName_2076_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ensureNotBuiltinCases(v_declName_2076_, v_a_2077_, v_a_2078_);
v___y_2081_ = _res.v0;
v___y_2082_ = _res.v1;
}
if (v___y_2082_ == 0)
{
lean_object* v___x_2083_; lean_object* v_ext_2084_; lean_object* v_toEnvExtension_2085_; lean_object* v_env_2086_; lean_object* v_asyncMode_2087_; uint8_t v___x_2088_; lean_object* v___x_2089_; lean_object* v_casesTypes_2090_; lean_object* v___y_2091_; uint8_t v___y_2092_; 
lean_dec(v___y_2081_);
v___x_2083_ = lean_st_ref_get(v_a_2078_);
v_ext_2084_ = lean_ctor_get(v_ext_2075_, 1);
v_toEnvExtension_2085_ = lean_ctor_get(v_ext_2084_, 0);
v_env_2086_ = lean_ctor_get(v___x_2083_, 0);
lean_inc_ref(v_env_2086_);
lean_dec(v___x_2083_);
v_asyncMode_2087_ = lean_ctor_get(v_toEnvExtension_2085_, 2);
v___x_2088_ = 0;
v___x_2089_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2080_, v_ext_2075_, v_env_2086_, v_asyncMode_2087_, v___x_2088_);
lean_dec_ref(v_env_2086_);
v_casesTypes_2090_ = lean_ctor_get(v___x_2089_, 0);
lean_inc_ref(v_casesTypes_2090_);
lean_dec(v___x_2089_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_CasesTypes_eraseDecl(v_casesTypes_2090_, v_declName_2076_, v_a_2077_, v_a_2078_);
v___y_2091_ = _res.v0;
v___y_2092_ = _res.v1;
}
if (v___y_2092_ == 0)
{
lean_object* v___f_2093_; lean_object* v___x_2094_; lean_object* v_env_2095_; lean_object* v_nextMacroScope_2096_; lean_object* v_ngen_2097_; lean_object* v_auxDeclNGen_2098_; lean_object* v_traceState_2099_; lean_object* v_recordedDeps_2100_; lean_object* v_messages_2101_; lean_object* v_infoState_2102_; lean_object* v_snapshotTasks_2103_; lean_object* v___x_2105_; uint8_t v_isShared_2106_; uint8_t v_isSharedCheck_2115_; 
v___f_2093_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseCasesAttr___lam__0), 2, 1);
lean_closure_set(v___f_2093_, 0, v___y_2091_);
v___x_2094_ = lean_st_ref_take(v_a_2078_);
v_env_2095_ = lean_ctor_get(v___x_2094_, 0);
v_nextMacroScope_2096_ = lean_ctor_get(v___x_2094_, 1);
v_ngen_2097_ = lean_ctor_get(v___x_2094_, 2);
v_auxDeclNGen_2098_ = lean_ctor_get(v___x_2094_, 3);
v_traceState_2099_ = lean_ctor_get(v___x_2094_, 4);
v_recordedDeps_2100_ = lean_ctor_get(v___x_2094_, 6);
v_messages_2101_ = lean_ctor_get(v___x_2094_, 7);
v_infoState_2102_ = lean_ctor_get(v___x_2094_, 8);
v_snapshotTasks_2103_ = lean_ctor_get(v___x_2094_, 9);
v_isSharedCheck_2115_ = !lean_is_exclusive(v___x_2094_);
if (v_isSharedCheck_2115_ == 0)
{
lean_object* v_unused_2116_; 
v_unused_2116_ = lean_ctor_get(v___x_2094_, 5);
lean_dec(v_unused_2116_);
v___x_2105_ = v___x_2094_;
v_isShared_2106_ = v_isSharedCheck_2115_;
goto v_resetjp_2104_;
}
else
{
lean_inc(v_snapshotTasks_2103_);
lean_inc(v_infoState_2102_);
lean_inc(v_messages_2101_);
lean_inc(v_recordedDeps_2100_);
lean_inc(v_traceState_2099_);
lean_inc(v_auxDeclNGen_2098_);
lean_inc(v_ngen_2097_);
lean_inc(v_nextMacroScope_2096_);
lean_inc(v_env_2095_);
lean_dec(v___x_2094_);
v___x_2105_ = lean_box(0);
v_isShared_2106_ = v_isSharedCheck_2115_;
goto v_resetjp_2104_;
}
v_resetjp_2104_:
{
lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2111_; 
v___x_2107_ = lean_box(0);
v___x_2108_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v_ext_2075_, v_env_2095_, v___f_2093_);
v___x_2109_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1);
if (v_isShared_2106_ == 0)
{
lean_ctor_set(v___x_2105_, 5, v___x_2109_);
lean_ctor_set(v___x_2105_, 0, v___x_2108_);
v___x_2111_ = v___x_2105_;
goto v_reusejp_2110_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v___x_2108_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_nextMacroScope_2096_);
lean_ctor_set(v_reuseFailAlloc_2114_, 2, v_ngen_2097_);
lean_ctor_set(v_reuseFailAlloc_2114_, 3, v_auxDeclNGen_2098_);
lean_ctor_set(v_reuseFailAlloc_2114_, 4, v_traceState_2099_);
lean_ctor_set(v_reuseFailAlloc_2114_, 5, v___x_2109_);
lean_ctor_set(v_reuseFailAlloc_2114_, 6, v_recordedDeps_2100_);
lean_ctor_set(v_reuseFailAlloc_2114_, 7, v_messages_2101_);
lean_ctor_set(v_reuseFailAlloc_2114_, 8, v_infoState_2102_);
lean_ctor_set(v_reuseFailAlloc_2114_, 9, v_snapshotTasks_2103_);
v___x_2111_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2110_;
}
v_reusejp_2110_:
{
lean_object* v___x_2112_; uint8_t v_tag_2113_; 
v___x_2112_ = lean_st_ref_put(v_a_2078_, v___x_2111_);
v_tag_2113_ = 0;
struct lean_results_1 _res = {v___x_2107_, v_tag_2113_};
return _res;
}
}
}
else
{
uint8_t v_tag_2117_; 
lean_dec_ref(v_ext_2075_);
v_tag_2117_ = 1;
struct lean_results_1 _res = {v___y_2091_, v_tag_2117_};
return _res;
}
}
else
{
lean_dec(v_declName_2076_);
lean_dec_ref(v_ext_2075_);
struct lean_results_1 _res = {v___y_2081_, v___y_2082_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseCasesAttr___boxed(lean_object* v_ext_2118_, lean_object* v_declName_2119_, lean_object* v_a_2120_, lean_object* v_a_2121_, lean_object* v_a_2122_){
_start:
{
lean_object* v_res_2123_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseCasesAttr(v_ext_2118_, v_declName_2119_, v_a_2120_, v_a_2121_);
v_res_2123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2123_, 0, _res.v0);
}
lean_dec(v_a_2121_);
lean_dec_ref(v_a_2120_);
return v_res_2123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr___lam__0(lean_object* v___x_2124_, lean_object* v_s_2125_){
_start:
{
lean_object* v_casesTypes_2126_; lean_object* v_extThms_2127_; lean_object* v_ematch_2128_; lean_object* v_inj_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2136_; 
v_casesTypes_2126_ = lean_ctor_get(v_s_2125_, 0);
v_extThms_2127_ = lean_ctor_get(v_s_2125_, 1);
v_ematch_2128_ = lean_ctor_get(v_s_2125_, 3);
v_inj_2129_ = lean_ctor_get(v_s_2125_, 4);
v_isSharedCheck_2136_ = !lean_is_exclusive(v_s_2125_);
if (v_isSharedCheck_2136_ == 0)
{
lean_object* v_unused_2137_; 
v_unused_2137_ = lean_ctor_get(v_s_2125_, 2);
lean_dec(v_unused_2137_);
v___x_2131_ = v_s_2125_;
v_isShared_2132_ = v_isSharedCheck_2136_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_inj_2129_);
lean_inc(v_ematch_2128_);
lean_inc(v_extThms_2127_);
lean_inc(v_casesTypes_2126_);
lean_dec(v_s_2125_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2136_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v___x_2134_; 
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 2, v___x_2124_);
v___x_2134_ = v___x_2131_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2135_; 
v_reuseFailAlloc_2135_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2135_, 0, v_casesTypes_2126_);
lean_ctor_set(v_reuseFailAlloc_2135_, 1, v_extThms_2127_);
lean_ctor_set(v_reuseFailAlloc_2135_, 2, v___x_2124_);
lean_ctor_set(v_reuseFailAlloc_2135_, 3, v_ematch_2128_);
lean_ctor_set(v_reuseFailAlloc_2135_, 4, v_inj_2129_);
v___x_2134_ = v_reuseFailAlloc_2135_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
return v___x_2134_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___redArg(lean_object* v_k_2138_, lean_object* v_t_2139_){
_start:
{
if (!lean_is_scalar(v_t_2139_))
{
lean_object* v_k_2140_; lean_object* v_v_2141_; lean_object* v_l_2142_; lean_object* v_r_2143_; lean_object* v___x_2145_; uint8_t v_isShared_2146_; uint8_t v_isSharedCheck_2770_; 
v_k_2140_ = lean_ctor_get(v_t_2139_, 1);
v_v_2141_ = lean_ctor_get(v_t_2139_, 2);
v_l_2142_ = lean_ctor_get(v_t_2139_, 3);
v_r_2143_ = lean_ctor_get(v_t_2139_, 4);
v_isSharedCheck_2770_ = !lean_is_exclusive(v_t_2139_);
if (v_isSharedCheck_2770_ == 0)
{
lean_object* v_unused_2771_; 
v_unused_2771_ = lean_ctor_get(v_t_2139_, 0);
lean_dec(v_unused_2771_);
v___x_2145_ = v_t_2139_;
v_isShared_2146_ = v_isSharedCheck_2770_;
goto v_resetjp_2144_;
}
else
{
lean_inc(v_r_2143_);
lean_inc(v_l_2142_);
lean_inc(v_v_2141_);
lean_inc(v_k_2140_);
lean_dec(v_t_2139_);
v___x_2145_ = lean_box(0);
v_isShared_2146_ = v_isSharedCheck_2770_;
goto v_resetjp_2144_;
}
v_resetjp_2144_:
{
uint8_t v___x_2147_; 
v___x_2147_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_2138_, v_k_2140_);
switch(v___x_2147_)
{
case 0:
{
lean_object* v_impl_2148_; lean_object* v___x_2149_; 
v_impl_2148_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___redArg(v_k_2138_, v_l_2142_);
v___x_2149_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2148_))
{
if (!lean_is_scalar(v_r_2143_))
{
lean_object* v_size_2150_; lean_object* v_size_2151_; lean_object* v_k_2152_; lean_object* v_v_2153_; lean_object* v_l_2154_; lean_object* v_r_2155_; lean_object* v___x_2156_; lean_object* v___x_2157_; uint8_t v___x_2158_; 
v_size_2150_ = lean_ctor_get(v_impl_2148_, 0);
v_size_2151_ = lean_ctor_get(v_r_2143_, 0);
v_k_2152_ = lean_ctor_get(v_r_2143_, 1);
v_v_2153_ = lean_ctor_get(v_r_2143_, 2);
v_l_2154_ = lean_ctor_get(v_r_2143_, 3);
lean_inc(v_l_2154_);
v_r_2155_ = lean_ctor_get(v_r_2143_, 4);
v___x_2156_ = lean_unsigned_to_nat(3u);
v___x_2157_ = lean_nat_mul(v___x_2156_, v_size_2150_);
v___x_2158_ = lean_nat_dec_lt(v___x_2157_, v_size_2151_);
lean_dec(v___x_2157_);
if (v___x_2158_ == 0)
{
lean_object* v___x_2159_; lean_object* v___x_2160_; lean_object* v___x_2162_; 
lean_dec(v_l_2154_);
v___x_2159_ = lean_nat_add(v___x_2149_, v_size_2150_);
v___x_2160_ = lean_nat_add(v___x_2159_, v_size_2151_);
lean_dec(v___x_2159_);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 3, v_impl_2148_);
lean_ctor_set(v___x_2145_, 0, v___x_2160_);
v___x_2162_ = v___x_2145_;
goto v_reusejp_2161_;
}
else
{
lean_object* v_reuseFailAlloc_2163_; 
v_reuseFailAlloc_2163_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2163_, 0, v___x_2160_);
lean_ctor_set(v_reuseFailAlloc_2163_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2163_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2163_, 3, v_impl_2148_);
lean_ctor_set(v_reuseFailAlloc_2163_, 4, v_r_2143_);
v___x_2162_ = v_reuseFailAlloc_2163_;
goto v_reusejp_2161_;
}
v_reusejp_2161_:
{
return v___x_2162_;
}
}
else
{
lean_object* v___x_2165_; uint8_t v_isShared_2166_; uint8_t v_isSharedCheck_2218_; 
lean_inc(v_r_2155_);
lean_inc(v_v_2153_);
lean_inc(v_k_2152_);
lean_inc(v_size_2151_);
v_isSharedCheck_2218_ = !lean_is_exclusive(v_r_2143_);
if (v_isSharedCheck_2218_ == 0)
{
lean_object* v_unused_2219_; lean_object* v_unused_2220_; lean_object* v_unused_2221_; lean_object* v_unused_2222_; lean_object* v_unused_2223_; 
v_unused_2219_ = lean_ctor_get(v_r_2143_, 4);
lean_dec(v_unused_2219_);
v_unused_2220_ = lean_ctor_get(v_r_2143_, 3);
lean_dec(v_unused_2220_);
v_unused_2221_ = lean_ctor_get(v_r_2143_, 2);
lean_dec(v_unused_2221_);
v_unused_2222_ = lean_ctor_get(v_r_2143_, 1);
lean_dec(v_unused_2222_);
v_unused_2223_ = lean_ctor_get(v_r_2143_, 0);
lean_dec(v_unused_2223_);
v___x_2165_ = v_r_2143_;
v_isShared_2166_ = v_isSharedCheck_2218_;
goto v_resetjp_2164_;
}
else
{
lean_dec(v_r_2143_);
v___x_2165_ = lean_box(0);
v_isShared_2166_ = v_isSharedCheck_2218_;
goto v_resetjp_2164_;
}
v_resetjp_2164_:
{
lean_object* v_size_2167_; lean_object* v_k_2168_; lean_object* v_v_2169_; lean_object* v_l_2170_; lean_object* v_r_2171_; lean_object* v_size_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; uint8_t v___x_2175_; 
v_size_2167_ = lean_ctor_get(v_l_2154_, 0);
v_k_2168_ = lean_ctor_get(v_l_2154_, 1);
v_v_2169_ = lean_ctor_get(v_l_2154_, 2);
v_l_2170_ = lean_ctor_get(v_l_2154_, 3);
v_r_2171_ = lean_ctor_get(v_l_2154_, 4);
v_size_2172_ = lean_ctor_get(v_r_2155_, 0);
v___x_2173_ = lean_unsigned_to_nat(2u);
v___x_2174_ = lean_nat_mul(v___x_2173_, v_size_2172_);
v___x_2175_ = lean_nat_dec_lt(v_size_2167_, v___x_2174_);
lean_dec(v___x_2174_);
if (v___x_2175_ == 0)
{
lean_object* v___x_2177_; uint8_t v_isShared_2178_; uint8_t v_isSharedCheck_2203_; 
lean_inc(v_r_2171_);
lean_inc(v_l_2170_);
lean_inc(v_v_2169_);
lean_inc(v_k_2168_);
v_isSharedCheck_2203_ = !lean_is_exclusive(v_l_2154_);
if (v_isSharedCheck_2203_ == 0)
{
lean_object* v_unused_2204_; lean_object* v_unused_2205_; lean_object* v_unused_2206_; lean_object* v_unused_2207_; lean_object* v_unused_2208_; 
v_unused_2204_ = lean_ctor_get(v_l_2154_, 4);
lean_dec(v_unused_2204_);
v_unused_2205_ = lean_ctor_get(v_l_2154_, 3);
lean_dec(v_unused_2205_);
v_unused_2206_ = lean_ctor_get(v_l_2154_, 2);
lean_dec(v_unused_2206_);
v_unused_2207_ = lean_ctor_get(v_l_2154_, 1);
lean_dec(v_unused_2207_);
v_unused_2208_ = lean_ctor_get(v_l_2154_, 0);
lean_dec(v_unused_2208_);
v___x_2177_ = v_l_2154_;
v_isShared_2178_ = v_isSharedCheck_2203_;
goto v_resetjp_2176_;
}
else
{
lean_dec(v_l_2154_);
v___x_2177_ = lean_box(0);
v_isShared_2178_ = v_isSharedCheck_2203_;
goto v_resetjp_2176_;
}
v_resetjp_2176_:
{
lean_object* v___x_2179_; lean_object* v___x_2180_; lean_object* v___y_2182_; lean_object* v___y_2183_; lean_object* v___y_2184_; lean_object* v___y_2193_; 
v___x_2179_ = lean_nat_add(v___x_2149_, v_size_2150_);
v___x_2180_ = lean_nat_add(v___x_2179_, v_size_2151_);
lean_dec(v_size_2151_);
if (!lean_is_scalar(v_l_2170_))
{
lean_object* v_size_2201_; 
v_size_2201_ = lean_ctor_get(v_l_2170_, 0);
lean_inc(v_size_2201_);
v___y_2193_ = v_size_2201_;
goto v___jp_2192_;
}
else
{
lean_object* v___x_2202_; 
v___x_2202_ = lean_unsigned_to_nat(0u);
v___y_2193_ = v___x_2202_;
goto v___jp_2192_;
}
v___jp_2181_:
{
lean_object* v___x_2185_; lean_object* v___x_2187_; 
v___x_2185_ = lean_nat_add(v___y_2182_, v___y_2184_);
lean_dec(v___y_2184_);
lean_dec(v___y_2182_);
if (v_isShared_2178_ == 0)
{
lean_ctor_set(v___x_2177_, 4, v_r_2155_);
lean_ctor_set(v___x_2177_, 3, v_r_2171_);
lean_ctor_set(v___x_2177_, 2, v_v_2153_);
lean_ctor_set(v___x_2177_, 1, v_k_2152_);
lean_ctor_set(v___x_2177_, 0, v___x_2185_);
v___x_2187_ = v___x_2177_;
goto v_reusejp_2186_;
}
else
{
lean_object* v_reuseFailAlloc_2191_; 
v_reuseFailAlloc_2191_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2191_, 0, v___x_2185_);
lean_ctor_set(v_reuseFailAlloc_2191_, 1, v_k_2152_);
lean_ctor_set(v_reuseFailAlloc_2191_, 2, v_v_2153_);
lean_ctor_set(v_reuseFailAlloc_2191_, 3, v_r_2171_);
lean_ctor_set(v_reuseFailAlloc_2191_, 4, v_r_2155_);
v___x_2187_ = v_reuseFailAlloc_2191_;
goto v_reusejp_2186_;
}
v_reusejp_2186_:
{
lean_object* v___x_2189_; 
if (v_isShared_2166_ == 0)
{
lean_ctor_set(v___x_2165_, 4, v___x_2187_);
lean_ctor_set(v___x_2165_, 3, v___y_2183_);
lean_ctor_set(v___x_2165_, 2, v_v_2169_);
lean_ctor_set(v___x_2165_, 1, v_k_2168_);
lean_ctor_set(v___x_2165_, 0, v___x_2180_);
v___x_2189_ = v___x_2165_;
goto v_reusejp_2188_;
}
else
{
lean_object* v_reuseFailAlloc_2190_; 
v_reuseFailAlloc_2190_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2190_, 0, v___x_2180_);
lean_ctor_set(v_reuseFailAlloc_2190_, 1, v_k_2168_);
lean_ctor_set(v_reuseFailAlloc_2190_, 2, v_v_2169_);
lean_ctor_set(v_reuseFailAlloc_2190_, 3, v___y_2183_);
lean_ctor_set(v_reuseFailAlloc_2190_, 4, v___x_2187_);
v___x_2189_ = v_reuseFailAlloc_2190_;
goto v_reusejp_2188_;
}
v_reusejp_2188_:
{
return v___x_2189_;
}
}
}
v___jp_2192_:
{
lean_object* v___x_2194_; lean_object* v___x_2196_; 
v___x_2194_ = lean_nat_add(v___x_2179_, v___y_2193_);
lean_dec(v___y_2193_);
lean_dec(v___x_2179_);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v_l_2170_);
lean_ctor_set(v___x_2145_, 3, v_impl_2148_);
lean_ctor_set(v___x_2145_, 0, v___x_2194_);
v___x_2196_ = v___x_2145_;
goto v_reusejp_2195_;
}
else
{
lean_object* v_reuseFailAlloc_2200_; 
v_reuseFailAlloc_2200_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2200_, 0, v___x_2194_);
lean_ctor_set(v_reuseFailAlloc_2200_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2200_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2200_, 3, v_impl_2148_);
lean_ctor_set(v_reuseFailAlloc_2200_, 4, v_l_2170_);
v___x_2196_ = v_reuseFailAlloc_2200_;
goto v_reusejp_2195_;
}
v_reusejp_2195_:
{
lean_object* v___x_2197_; 
v___x_2197_ = lean_nat_add(v___x_2149_, v_size_2172_);
if (!lean_is_scalar(v_r_2171_))
{
lean_object* v_size_2198_; 
v_size_2198_ = lean_ctor_get(v_r_2171_, 0);
lean_inc(v_size_2198_);
v___y_2182_ = v___x_2197_;
v___y_2183_ = v___x_2196_;
v___y_2184_ = v_size_2198_;
goto v___jp_2181_;
}
else
{
lean_object* v___x_2199_; 
v___x_2199_ = lean_unsigned_to_nat(0u);
v___y_2182_ = v___x_2197_;
v___y_2183_ = v___x_2196_;
v___y_2184_ = v___x_2199_;
goto v___jp_2181_;
}
}
}
}
}
else
{
lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2213_; 
v___x_2209_ = lean_nat_add(v___x_2149_, v_size_2150_);
v___x_2210_ = lean_nat_add(v___x_2209_, v_size_2151_);
lean_dec(v_size_2151_);
v___x_2211_ = lean_nat_add(v___x_2209_, v_size_2167_);
lean_dec(v___x_2209_);
if (v_isShared_2166_ == 0)
{
lean_ctor_set(v___x_2165_, 4, v_l_2154_);
lean_ctor_set(v___x_2165_, 3, v_impl_2148_);
lean_ctor_set(v___x_2165_, 2, v_v_2141_);
lean_ctor_set(v___x_2165_, 1, v_k_2140_);
lean_ctor_set(v___x_2165_, 0, v___x_2211_);
v___x_2213_ = v___x_2165_;
goto v_reusejp_2212_;
}
else
{
lean_object* v_reuseFailAlloc_2217_; 
v_reuseFailAlloc_2217_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2217_, 0, v___x_2211_);
lean_ctor_set(v_reuseFailAlloc_2217_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2217_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2217_, 3, v_impl_2148_);
lean_ctor_set(v_reuseFailAlloc_2217_, 4, v_l_2154_);
v___x_2213_ = v_reuseFailAlloc_2217_;
goto v_reusejp_2212_;
}
v_reusejp_2212_:
{
lean_object* v___x_2215_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v_r_2155_);
lean_ctor_set(v___x_2145_, 3, v___x_2213_);
lean_ctor_set(v___x_2145_, 2, v_v_2153_);
lean_ctor_set(v___x_2145_, 1, v_k_2152_);
lean_ctor_set(v___x_2145_, 0, v___x_2210_);
v___x_2215_ = v___x_2145_;
goto v_reusejp_2214_;
}
else
{
lean_object* v_reuseFailAlloc_2216_; 
v_reuseFailAlloc_2216_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2216_, 0, v___x_2210_);
lean_ctor_set(v_reuseFailAlloc_2216_, 1, v_k_2152_);
lean_ctor_set(v_reuseFailAlloc_2216_, 2, v_v_2153_);
lean_ctor_set(v_reuseFailAlloc_2216_, 3, v___x_2213_);
lean_ctor_set(v_reuseFailAlloc_2216_, 4, v_r_2155_);
v___x_2215_ = v_reuseFailAlloc_2216_;
goto v_reusejp_2214_;
}
v_reusejp_2214_:
{
return v___x_2215_;
}
}
}
}
}
}
else
{
lean_object* v_size_2224_; lean_object* v___x_2225_; lean_object* v___x_2227_; 
v_size_2224_ = lean_ctor_get(v_impl_2148_, 0);
v___x_2225_ = lean_nat_add(v___x_2149_, v_size_2224_);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 3, v_impl_2148_);
lean_ctor_set(v___x_2145_, 0, v___x_2225_);
v___x_2227_ = v___x_2145_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2228_; 
v_reuseFailAlloc_2228_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2228_, 0, v___x_2225_);
lean_ctor_set(v_reuseFailAlloc_2228_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2228_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2228_, 3, v_impl_2148_);
lean_ctor_set(v_reuseFailAlloc_2228_, 4, v_r_2143_);
v___x_2227_ = v_reuseFailAlloc_2228_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
return v___x_2227_;
}
}
}
else
{
if (!lean_is_scalar(v_r_2143_))
{
lean_object* v_l_2229_; 
v_l_2229_ = lean_ctor_get(v_r_2143_, 3);
lean_inc(v_l_2229_);
if (!lean_is_scalar(v_l_2229_))
{
lean_object* v_r_2230_; 
v_r_2230_ = lean_ctor_get(v_r_2143_, 4);
lean_inc(v_r_2230_);
if (!lean_is_scalar(v_r_2230_))
{
lean_object* v_size_2231_; lean_object* v_k_2232_; lean_object* v_v_2233_; lean_object* v___x_2235_; uint8_t v_isShared_2236_; uint8_t v_isSharedCheck_2246_; 
v_size_2231_ = lean_ctor_get(v_r_2143_, 0);
v_k_2232_ = lean_ctor_get(v_r_2143_, 1);
v_v_2233_ = lean_ctor_get(v_r_2143_, 2);
v_isSharedCheck_2246_ = !lean_is_exclusive(v_r_2143_);
if (v_isSharedCheck_2246_ == 0)
{
lean_object* v_unused_2247_; lean_object* v_unused_2248_; 
v_unused_2247_ = lean_ctor_get(v_r_2143_, 4);
lean_dec(v_unused_2247_);
v_unused_2248_ = lean_ctor_get(v_r_2143_, 3);
lean_dec(v_unused_2248_);
v___x_2235_ = v_r_2143_;
v_isShared_2236_ = v_isSharedCheck_2246_;
goto v_resetjp_2234_;
}
else
{
lean_inc(v_v_2233_);
lean_inc(v_k_2232_);
lean_inc(v_size_2231_);
lean_dec(v_r_2143_);
v___x_2235_ = lean_box(0);
v_isShared_2236_ = v_isSharedCheck_2246_;
goto v_resetjp_2234_;
}
v_resetjp_2234_:
{
lean_object* v_size_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2241_; 
v_size_2237_ = lean_ctor_get(v_l_2229_, 0);
v___x_2238_ = lean_nat_add(v___x_2149_, v_size_2231_);
lean_dec(v_size_2231_);
v___x_2239_ = lean_nat_add(v___x_2149_, v_size_2237_);
if (v_isShared_2236_ == 0)
{
lean_ctor_set(v___x_2235_, 4, v_l_2229_);
lean_ctor_set(v___x_2235_, 3, v_impl_2148_);
lean_ctor_set(v___x_2235_, 2, v_v_2141_);
lean_ctor_set(v___x_2235_, 1, v_k_2140_);
lean_ctor_set(v___x_2235_, 0, v___x_2239_);
v___x_2241_ = v___x_2235_;
goto v_reusejp_2240_;
}
else
{
lean_object* v_reuseFailAlloc_2245_; 
v_reuseFailAlloc_2245_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2245_, 0, v___x_2239_);
lean_ctor_set(v_reuseFailAlloc_2245_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2245_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2245_, 3, v_impl_2148_);
lean_ctor_set(v_reuseFailAlloc_2245_, 4, v_l_2229_);
v___x_2241_ = v_reuseFailAlloc_2245_;
goto v_reusejp_2240_;
}
v_reusejp_2240_:
{
lean_object* v___x_2243_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v_r_2230_);
lean_ctor_set(v___x_2145_, 3, v___x_2241_);
lean_ctor_set(v___x_2145_, 2, v_v_2233_);
lean_ctor_set(v___x_2145_, 1, v_k_2232_);
lean_ctor_set(v___x_2145_, 0, v___x_2238_);
v___x_2243_ = v___x_2145_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v___x_2238_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v_k_2232_);
lean_ctor_set(v_reuseFailAlloc_2244_, 2, v_v_2233_);
lean_ctor_set(v_reuseFailAlloc_2244_, 3, v___x_2241_);
lean_ctor_set(v_reuseFailAlloc_2244_, 4, v_r_2230_);
v___x_2243_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
return v___x_2243_;
}
}
}
}
else
{
lean_object* v_k_2249_; lean_object* v_v_2250_; lean_object* v___x_2252_; uint8_t v_isShared_2253_; uint8_t v_isSharedCheck_2273_; 
v_k_2249_ = lean_ctor_get(v_r_2143_, 1);
v_v_2250_ = lean_ctor_get(v_r_2143_, 2);
v_isSharedCheck_2273_ = !lean_is_exclusive(v_r_2143_);
if (v_isSharedCheck_2273_ == 0)
{
lean_object* v_unused_2274_; lean_object* v_unused_2275_; lean_object* v_unused_2276_; 
v_unused_2274_ = lean_ctor_get(v_r_2143_, 4);
lean_dec(v_unused_2274_);
v_unused_2275_ = lean_ctor_get(v_r_2143_, 3);
lean_dec(v_unused_2275_);
v_unused_2276_ = lean_ctor_get(v_r_2143_, 0);
lean_dec(v_unused_2276_);
v___x_2252_ = v_r_2143_;
v_isShared_2253_ = v_isSharedCheck_2273_;
goto v_resetjp_2251_;
}
else
{
lean_inc(v_v_2250_);
lean_inc(v_k_2249_);
lean_dec(v_r_2143_);
v___x_2252_ = lean_box(0);
v_isShared_2253_ = v_isSharedCheck_2273_;
goto v_resetjp_2251_;
}
v_resetjp_2251_:
{
lean_object* v_k_2254_; lean_object* v_v_2255_; lean_object* v___x_2257_; uint8_t v_isShared_2258_; uint8_t v_isSharedCheck_2269_; 
v_k_2254_ = lean_ctor_get(v_l_2229_, 1);
v_v_2255_ = lean_ctor_get(v_l_2229_, 2);
v_isSharedCheck_2269_ = !lean_is_exclusive(v_l_2229_);
if (v_isSharedCheck_2269_ == 0)
{
lean_object* v_unused_2270_; lean_object* v_unused_2271_; lean_object* v_unused_2272_; 
v_unused_2270_ = lean_ctor_get(v_l_2229_, 4);
lean_dec(v_unused_2270_);
v_unused_2271_ = lean_ctor_get(v_l_2229_, 3);
lean_dec(v_unused_2271_);
v_unused_2272_ = lean_ctor_get(v_l_2229_, 0);
lean_dec(v_unused_2272_);
v___x_2257_ = v_l_2229_;
v_isShared_2258_ = v_isSharedCheck_2269_;
goto v_resetjp_2256_;
}
else
{
lean_inc(v_v_2255_);
lean_inc(v_k_2254_);
lean_dec(v_l_2229_);
v___x_2257_ = lean_box(0);
v_isShared_2258_ = v_isSharedCheck_2269_;
goto v_resetjp_2256_;
}
v_resetjp_2256_:
{
lean_object* v___x_2259_; lean_object* v___x_2261_; 
v___x_2259_ = lean_unsigned_to_nat(3u);
if (v_isShared_2258_ == 0)
{
lean_ctor_set(v___x_2257_, 4, v_r_2230_);
lean_ctor_set(v___x_2257_, 3, v_r_2230_);
lean_ctor_set(v___x_2257_, 2, v_v_2141_);
lean_ctor_set(v___x_2257_, 1, v_k_2140_);
lean_ctor_set(v___x_2257_, 0, v___x_2149_);
v___x_2261_ = v___x_2257_;
goto v_reusejp_2260_;
}
else
{
lean_object* v_reuseFailAlloc_2268_; 
v_reuseFailAlloc_2268_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2268_, 0, v___x_2149_);
lean_ctor_set(v_reuseFailAlloc_2268_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2268_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2268_, 3, v_r_2230_);
lean_ctor_set(v_reuseFailAlloc_2268_, 4, v_r_2230_);
v___x_2261_ = v_reuseFailAlloc_2268_;
goto v_reusejp_2260_;
}
v_reusejp_2260_:
{
lean_object* v___x_2263_; 
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 3, v_r_2230_);
lean_ctor_set(v___x_2252_, 0, v___x_2149_);
v___x_2263_ = v___x_2252_;
goto v_reusejp_2262_;
}
else
{
lean_object* v_reuseFailAlloc_2267_; 
v_reuseFailAlloc_2267_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2267_, 0, v___x_2149_);
lean_ctor_set(v_reuseFailAlloc_2267_, 1, v_k_2249_);
lean_ctor_set(v_reuseFailAlloc_2267_, 2, v_v_2250_);
lean_ctor_set(v_reuseFailAlloc_2267_, 3, v_r_2230_);
lean_ctor_set(v_reuseFailAlloc_2267_, 4, v_r_2230_);
v___x_2263_ = v_reuseFailAlloc_2267_;
goto v_reusejp_2262_;
}
v_reusejp_2262_:
{
lean_object* v___x_2265_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v___x_2263_);
lean_ctor_set(v___x_2145_, 3, v___x_2261_);
lean_ctor_set(v___x_2145_, 2, v_v_2255_);
lean_ctor_set(v___x_2145_, 1, v_k_2254_);
lean_ctor_set(v___x_2145_, 0, v___x_2259_);
v___x_2265_ = v___x_2145_;
goto v_reusejp_2264_;
}
else
{
lean_object* v_reuseFailAlloc_2266_; 
v_reuseFailAlloc_2266_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2266_, 0, v___x_2259_);
lean_ctor_set(v_reuseFailAlloc_2266_, 1, v_k_2254_);
lean_ctor_set(v_reuseFailAlloc_2266_, 2, v_v_2255_);
lean_ctor_set(v_reuseFailAlloc_2266_, 3, v___x_2261_);
lean_ctor_set(v_reuseFailAlloc_2266_, 4, v___x_2263_);
v___x_2265_ = v_reuseFailAlloc_2266_;
goto v_reusejp_2264_;
}
v_reusejp_2264_:
{
return v___x_2265_;
}
}
}
}
}
}
}
else
{
lean_object* v_r_2277_; 
v_r_2277_ = lean_ctor_get(v_r_2143_, 4);
lean_inc(v_r_2277_);
if (!lean_is_scalar(v_r_2277_))
{
lean_object* v_k_2278_; lean_object* v_v_2279_; lean_object* v___x_2281_; uint8_t v_isShared_2282_; uint8_t v_isSharedCheck_2290_; 
v_k_2278_ = lean_ctor_get(v_r_2143_, 1);
v_v_2279_ = lean_ctor_get(v_r_2143_, 2);
v_isSharedCheck_2290_ = !lean_is_exclusive(v_r_2143_);
if (v_isSharedCheck_2290_ == 0)
{
lean_object* v_unused_2291_; lean_object* v_unused_2292_; lean_object* v_unused_2293_; 
v_unused_2291_ = lean_ctor_get(v_r_2143_, 4);
lean_dec(v_unused_2291_);
v_unused_2292_ = lean_ctor_get(v_r_2143_, 3);
lean_dec(v_unused_2292_);
v_unused_2293_ = lean_ctor_get(v_r_2143_, 0);
lean_dec(v_unused_2293_);
v___x_2281_ = v_r_2143_;
v_isShared_2282_ = v_isSharedCheck_2290_;
goto v_resetjp_2280_;
}
else
{
lean_inc(v_v_2279_);
lean_inc(v_k_2278_);
lean_dec(v_r_2143_);
v___x_2281_ = lean_box(0);
v_isShared_2282_ = v_isSharedCheck_2290_;
goto v_resetjp_2280_;
}
v_resetjp_2280_:
{
lean_object* v___x_2283_; lean_object* v___x_2285_; 
v___x_2283_ = lean_unsigned_to_nat(3u);
if (v_isShared_2282_ == 0)
{
lean_ctor_set(v___x_2281_, 4, v_l_2229_);
lean_ctor_set(v___x_2281_, 2, v_v_2141_);
lean_ctor_set(v___x_2281_, 1, v_k_2140_);
lean_ctor_set(v___x_2281_, 0, v___x_2149_);
v___x_2285_ = v___x_2281_;
goto v_reusejp_2284_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v___x_2149_);
lean_ctor_set(v_reuseFailAlloc_2289_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2289_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2289_, 3, v_l_2229_);
lean_ctor_set(v_reuseFailAlloc_2289_, 4, v_l_2229_);
v___x_2285_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2284_;
}
v_reusejp_2284_:
{
lean_object* v___x_2287_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v_r_2277_);
lean_ctor_set(v___x_2145_, 3, v___x_2285_);
lean_ctor_set(v___x_2145_, 2, v_v_2279_);
lean_ctor_set(v___x_2145_, 1, v_k_2278_);
lean_ctor_set(v___x_2145_, 0, v___x_2283_);
v___x_2287_ = v___x_2145_;
goto v_reusejp_2286_;
}
else
{
lean_object* v_reuseFailAlloc_2288_; 
v_reuseFailAlloc_2288_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2288_, 0, v___x_2283_);
lean_ctor_set(v_reuseFailAlloc_2288_, 1, v_k_2278_);
lean_ctor_set(v_reuseFailAlloc_2288_, 2, v_v_2279_);
lean_ctor_set(v_reuseFailAlloc_2288_, 3, v___x_2285_);
lean_ctor_set(v_reuseFailAlloc_2288_, 4, v_r_2277_);
v___x_2287_ = v_reuseFailAlloc_2288_;
goto v_reusejp_2286_;
}
v_reusejp_2286_:
{
return v___x_2287_;
}
}
}
}
else
{
lean_object* v_size_2294_; lean_object* v_k_2295_; lean_object* v_v_2296_; lean_object* v___x_2298_; uint8_t v_isShared_2299_; uint8_t v_isSharedCheck_2307_; 
v_size_2294_ = lean_ctor_get(v_r_2143_, 0);
v_k_2295_ = lean_ctor_get(v_r_2143_, 1);
v_v_2296_ = lean_ctor_get(v_r_2143_, 2);
v_isSharedCheck_2307_ = !lean_is_exclusive(v_r_2143_);
if (v_isSharedCheck_2307_ == 0)
{
lean_object* v_unused_2308_; lean_object* v_unused_2309_; 
v_unused_2308_ = lean_ctor_get(v_r_2143_, 4);
lean_dec(v_unused_2308_);
v_unused_2309_ = lean_ctor_get(v_r_2143_, 3);
lean_dec(v_unused_2309_);
v___x_2298_ = v_r_2143_;
v_isShared_2299_ = v_isSharedCheck_2307_;
goto v_resetjp_2297_;
}
else
{
lean_inc(v_v_2296_);
lean_inc(v_k_2295_);
lean_inc(v_size_2294_);
lean_dec(v_r_2143_);
v___x_2298_ = lean_box(0);
v_isShared_2299_ = v_isSharedCheck_2307_;
goto v_resetjp_2297_;
}
v_resetjp_2297_:
{
lean_object* v___x_2301_; 
if (v_isShared_2299_ == 0)
{
lean_ctor_set(v___x_2298_, 3, v_r_2277_);
v___x_2301_ = v___x_2298_;
goto v_reusejp_2300_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v_size_2294_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v_k_2295_);
lean_ctor_set(v_reuseFailAlloc_2306_, 2, v_v_2296_);
lean_ctor_set(v_reuseFailAlloc_2306_, 3, v_r_2277_);
lean_ctor_set(v_reuseFailAlloc_2306_, 4, v_r_2277_);
v___x_2301_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2300_;
}
v_reusejp_2300_:
{
lean_object* v___x_2302_; lean_object* v___x_2304_; 
v___x_2302_ = lean_unsigned_to_nat(2u);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v___x_2301_);
lean_ctor_set(v___x_2145_, 3, v_r_2277_);
lean_ctor_set(v___x_2145_, 0, v___x_2302_);
v___x_2304_ = v___x_2145_;
goto v_reusejp_2303_;
}
else
{
lean_object* v_reuseFailAlloc_2305_; 
v_reuseFailAlloc_2305_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2305_, 0, v___x_2302_);
lean_ctor_set(v_reuseFailAlloc_2305_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2305_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2305_, 3, v_r_2277_);
lean_ctor_set(v_reuseFailAlloc_2305_, 4, v___x_2301_);
v___x_2304_ = v_reuseFailAlloc_2305_;
goto v_reusejp_2303_;
}
v_reusejp_2303_:
{
return v___x_2304_;
}
}
}
}
}
}
else
{
lean_object* v___x_2311_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 3, v_r_2143_);
lean_ctor_set(v___x_2145_, 0, v___x_2149_);
v___x_2311_ = v___x_2145_;
goto v_reusejp_2310_;
}
else
{
lean_object* v_reuseFailAlloc_2312_; 
v_reuseFailAlloc_2312_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2312_, 0, v___x_2149_);
lean_ctor_set(v_reuseFailAlloc_2312_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2312_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2312_, 3, v_r_2143_);
lean_ctor_set(v_reuseFailAlloc_2312_, 4, v_r_2143_);
v___x_2311_ = v_reuseFailAlloc_2312_;
goto v_reusejp_2310_;
}
v_reusejp_2310_:
{
return v___x_2311_;
}
}
}
}
case 1:
{
lean_del_object(v___x_2145_);
lean_dec(v_v_2141_);
lean_dec(v_k_2140_);
if (!lean_is_scalar(v_l_2142_))
{
if (!lean_is_scalar(v_r_2143_))
{
lean_object* v_size_2313_; lean_object* v_k_2314_; lean_object* v_v_2315_; lean_object* v_l_2316_; lean_object* v_r_2317_; lean_object* v_size_2318_; lean_object* v_k_2319_; lean_object* v_v_2320_; lean_object* v_l_2321_; lean_object* v_r_2322_; lean_object* v___x_2323_; uint8_t v___x_2324_; 
v_size_2313_ = lean_ctor_get(v_l_2142_, 0);
v_k_2314_ = lean_ctor_get(v_l_2142_, 1);
v_v_2315_ = lean_ctor_get(v_l_2142_, 2);
v_l_2316_ = lean_ctor_get(v_l_2142_, 3);
v_r_2317_ = lean_ctor_get(v_l_2142_, 4);
lean_inc(v_r_2317_);
v_size_2318_ = lean_ctor_get(v_r_2143_, 0);
v_k_2319_ = lean_ctor_get(v_r_2143_, 1);
v_v_2320_ = lean_ctor_get(v_r_2143_, 2);
v_l_2321_ = lean_ctor_get(v_r_2143_, 3);
lean_inc(v_l_2321_);
v_r_2322_ = lean_ctor_get(v_r_2143_, 4);
v___x_2323_ = lean_unsigned_to_nat(1u);
v___x_2324_ = lean_nat_dec_lt(v_size_2313_, v_size_2318_);
if (v___x_2324_ == 0)
{
lean_object* v___x_2326_; uint8_t v_isShared_2327_; uint8_t v_isSharedCheck_2460_; 
lean_inc(v_l_2316_);
lean_inc(v_v_2315_);
lean_inc(v_k_2314_);
v_isSharedCheck_2460_ = !lean_is_exclusive(v_l_2142_);
if (v_isSharedCheck_2460_ == 0)
{
lean_object* v_unused_2461_; lean_object* v_unused_2462_; lean_object* v_unused_2463_; lean_object* v_unused_2464_; lean_object* v_unused_2465_; 
v_unused_2461_ = lean_ctor_get(v_l_2142_, 4);
lean_dec(v_unused_2461_);
v_unused_2462_ = lean_ctor_get(v_l_2142_, 3);
lean_dec(v_unused_2462_);
v_unused_2463_ = lean_ctor_get(v_l_2142_, 2);
lean_dec(v_unused_2463_);
v_unused_2464_ = lean_ctor_get(v_l_2142_, 1);
lean_dec(v_unused_2464_);
v_unused_2465_ = lean_ctor_get(v_l_2142_, 0);
lean_dec(v_unused_2465_);
v___x_2326_ = v_l_2142_;
v_isShared_2327_ = v_isSharedCheck_2460_;
goto v_resetjp_2325_;
}
else
{
lean_dec(v_l_2142_);
v___x_2326_ = lean_box(0);
v_isShared_2327_ = v_isSharedCheck_2460_;
goto v_resetjp_2325_;
}
v_resetjp_2325_:
{
lean_object* v___x_2328_; lean_object* v_tree_2329_; 
v___x_2328_ = l_Std_DTreeMap_Internal_Impl_maxView___redArg(v_k_2314_, v_v_2315_, v_l_2316_, v_r_2317_);
v_tree_2329_ = lean_ctor_get(v___x_2328_, 2);
if (!lean_is_scalar(v_tree_2329_))
{
lean_object* v_k_2330_; lean_object* v_v_2331_; lean_object* v_size_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; uint8_t v___x_2335_; 
lean_inc_ref(v_tree_2329_);
v_k_2330_ = lean_ctor_get(v___x_2328_, 0);
lean_inc(v_k_2330_);
v_v_2331_ = lean_ctor_get(v___x_2328_, 1);
lean_inc(v_v_2331_);
lean_dec_ref(v___x_2328_);
v_size_2332_ = lean_ctor_get(v_tree_2329_, 0);
v___x_2333_ = lean_unsigned_to_nat(3u);
v___x_2334_ = lean_nat_mul(v___x_2333_, v_size_2332_);
v___x_2335_ = lean_nat_dec_lt(v___x_2334_, v_size_2318_);
lean_dec(v___x_2334_);
if (v___x_2335_ == 0)
{
lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2339_; 
lean_dec(v_l_2321_);
v___x_2336_ = lean_nat_add(v___x_2323_, v_size_2332_);
v___x_2337_ = lean_nat_add(v___x_2336_, v_size_2318_);
lean_dec(v___x_2336_);
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 4, v_r_2143_);
lean_ctor_set(v___x_2326_, 3, v_tree_2329_);
lean_ctor_set(v___x_2326_, 2, v_v_2331_);
lean_ctor_set(v___x_2326_, 1, v_k_2330_);
lean_ctor_set(v___x_2326_, 0, v___x_2337_);
v___x_2339_ = v___x_2326_;
goto v_reusejp_2338_;
}
else
{
lean_object* v_reuseFailAlloc_2340_; 
v_reuseFailAlloc_2340_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2340_, 0, v___x_2337_);
lean_ctor_set(v_reuseFailAlloc_2340_, 1, v_k_2330_);
lean_ctor_set(v_reuseFailAlloc_2340_, 2, v_v_2331_);
lean_ctor_set(v_reuseFailAlloc_2340_, 3, v_tree_2329_);
lean_ctor_set(v_reuseFailAlloc_2340_, 4, v_r_2143_);
v___x_2339_ = v_reuseFailAlloc_2340_;
goto v_reusejp_2338_;
}
v_reusejp_2338_:
{
return v___x_2339_;
}
}
else
{
lean_object* v___x_2342_; uint8_t v_isShared_2343_; uint8_t v_isSharedCheck_2395_; 
lean_inc(v_r_2322_);
lean_inc(v_v_2320_);
lean_inc(v_k_2319_);
lean_inc(v_size_2318_);
v_isSharedCheck_2395_ = !lean_is_exclusive(v_r_2143_);
if (v_isSharedCheck_2395_ == 0)
{
lean_object* v_unused_2396_; lean_object* v_unused_2397_; lean_object* v_unused_2398_; lean_object* v_unused_2399_; lean_object* v_unused_2400_; 
v_unused_2396_ = lean_ctor_get(v_r_2143_, 4);
lean_dec(v_unused_2396_);
v_unused_2397_ = lean_ctor_get(v_r_2143_, 3);
lean_dec(v_unused_2397_);
v_unused_2398_ = lean_ctor_get(v_r_2143_, 2);
lean_dec(v_unused_2398_);
v_unused_2399_ = lean_ctor_get(v_r_2143_, 1);
lean_dec(v_unused_2399_);
v_unused_2400_ = lean_ctor_get(v_r_2143_, 0);
lean_dec(v_unused_2400_);
v___x_2342_ = v_r_2143_;
v_isShared_2343_ = v_isSharedCheck_2395_;
goto v_resetjp_2341_;
}
else
{
lean_dec(v_r_2143_);
v___x_2342_ = lean_box(0);
v_isShared_2343_ = v_isSharedCheck_2395_;
goto v_resetjp_2341_;
}
v_resetjp_2341_:
{
lean_object* v_size_2344_; lean_object* v_k_2345_; lean_object* v_v_2346_; lean_object* v_l_2347_; lean_object* v_r_2348_; lean_object* v_size_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; uint8_t v___x_2352_; 
v_size_2344_ = lean_ctor_get(v_l_2321_, 0);
v_k_2345_ = lean_ctor_get(v_l_2321_, 1);
v_v_2346_ = lean_ctor_get(v_l_2321_, 2);
v_l_2347_ = lean_ctor_get(v_l_2321_, 3);
v_r_2348_ = lean_ctor_get(v_l_2321_, 4);
v_size_2349_ = lean_ctor_get(v_r_2322_, 0);
v___x_2350_ = lean_unsigned_to_nat(2u);
v___x_2351_ = lean_nat_mul(v___x_2350_, v_size_2349_);
v___x_2352_ = lean_nat_dec_lt(v_size_2344_, v___x_2351_);
lean_dec(v___x_2351_);
if (v___x_2352_ == 0)
{
lean_object* v___x_2354_; uint8_t v_isShared_2355_; uint8_t v_isSharedCheck_2380_; 
lean_inc(v_r_2348_);
lean_inc(v_l_2347_);
lean_inc(v_v_2346_);
lean_inc(v_k_2345_);
v_isSharedCheck_2380_ = !lean_is_exclusive(v_l_2321_);
if (v_isSharedCheck_2380_ == 0)
{
lean_object* v_unused_2381_; lean_object* v_unused_2382_; lean_object* v_unused_2383_; lean_object* v_unused_2384_; lean_object* v_unused_2385_; 
v_unused_2381_ = lean_ctor_get(v_l_2321_, 4);
lean_dec(v_unused_2381_);
v_unused_2382_ = lean_ctor_get(v_l_2321_, 3);
lean_dec(v_unused_2382_);
v_unused_2383_ = lean_ctor_get(v_l_2321_, 2);
lean_dec(v_unused_2383_);
v_unused_2384_ = lean_ctor_get(v_l_2321_, 1);
lean_dec(v_unused_2384_);
v_unused_2385_ = lean_ctor_get(v_l_2321_, 0);
lean_dec(v_unused_2385_);
v___x_2354_ = v_l_2321_;
v_isShared_2355_ = v_isSharedCheck_2380_;
goto v_resetjp_2353_;
}
else
{
lean_dec(v_l_2321_);
v___x_2354_ = lean_box(0);
v_isShared_2355_ = v_isSharedCheck_2380_;
goto v_resetjp_2353_;
}
v_resetjp_2353_:
{
lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v___y_2361_; lean_object* v___y_2370_; 
v___x_2356_ = lean_nat_add(v___x_2323_, v_size_2332_);
v___x_2357_ = lean_nat_add(v___x_2356_, v_size_2318_);
lean_dec(v_size_2318_);
if (!lean_is_scalar(v_l_2347_))
{
lean_object* v_size_2378_; 
v_size_2378_ = lean_ctor_get(v_l_2347_, 0);
lean_inc(v_size_2378_);
v___y_2370_ = v_size_2378_;
goto v___jp_2369_;
}
else
{
lean_object* v___x_2379_; 
v___x_2379_ = lean_unsigned_to_nat(0u);
v___y_2370_ = v___x_2379_;
goto v___jp_2369_;
}
v___jp_2358_:
{
lean_object* v___x_2362_; lean_object* v___x_2364_; 
v___x_2362_ = lean_nat_add(v___y_2360_, v___y_2361_);
lean_dec(v___y_2361_);
lean_dec(v___y_2360_);
if (v_isShared_2355_ == 0)
{
lean_ctor_set(v___x_2354_, 4, v_r_2322_);
lean_ctor_set(v___x_2354_, 3, v_r_2348_);
lean_ctor_set(v___x_2354_, 2, v_v_2320_);
lean_ctor_set(v___x_2354_, 1, v_k_2319_);
lean_ctor_set(v___x_2354_, 0, v___x_2362_);
v___x_2364_ = v___x_2354_;
goto v_reusejp_2363_;
}
else
{
lean_object* v_reuseFailAlloc_2368_; 
v_reuseFailAlloc_2368_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2368_, 0, v___x_2362_);
lean_ctor_set(v_reuseFailAlloc_2368_, 1, v_k_2319_);
lean_ctor_set(v_reuseFailAlloc_2368_, 2, v_v_2320_);
lean_ctor_set(v_reuseFailAlloc_2368_, 3, v_r_2348_);
lean_ctor_set(v_reuseFailAlloc_2368_, 4, v_r_2322_);
v___x_2364_ = v_reuseFailAlloc_2368_;
goto v_reusejp_2363_;
}
v_reusejp_2363_:
{
lean_object* v___x_2366_; 
if (v_isShared_2343_ == 0)
{
lean_ctor_set(v___x_2342_, 4, v___x_2364_);
lean_ctor_set(v___x_2342_, 3, v___y_2359_);
lean_ctor_set(v___x_2342_, 2, v_v_2346_);
lean_ctor_set(v___x_2342_, 1, v_k_2345_);
lean_ctor_set(v___x_2342_, 0, v___x_2357_);
v___x_2366_ = v___x_2342_;
goto v_reusejp_2365_;
}
else
{
lean_object* v_reuseFailAlloc_2367_; 
v_reuseFailAlloc_2367_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2367_, 0, v___x_2357_);
lean_ctor_set(v_reuseFailAlloc_2367_, 1, v_k_2345_);
lean_ctor_set(v_reuseFailAlloc_2367_, 2, v_v_2346_);
lean_ctor_set(v_reuseFailAlloc_2367_, 3, v___y_2359_);
lean_ctor_set(v_reuseFailAlloc_2367_, 4, v___x_2364_);
v___x_2366_ = v_reuseFailAlloc_2367_;
goto v_reusejp_2365_;
}
v_reusejp_2365_:
{
return v___x_2366_;
}
}
}
v___jp_2369_:
{
lean_object* v___x_2371_; lean_object* v___x_2373_; 
v___x_2371_ = lean_nat_add(v___x_2356_, v___y_2370_);
lean_dec(v___y_2370_);
lean_dec(v___x_2356_);
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 4, v_l_2347_);
lean_ctor_set(v___x_2326_, 3, v_tree_2329_);
lean_ctor_set(v___x_2326_, 2, v_v_2331_);
lean_ctor_set(v___x_2326_, 1, v_k_2330_);
lean_ctor_set(v___x_2326_, 0, v___x_2371_);
v___x_2373_ = v___x_2326_;
goto v_reusejp_2372_;
}
else
{
lean_object* v_reuseFailAlloc_2377_; 
v_reuseFailAlloc_2377_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2377_, 0, v___x_2371_);
lean_ctor_set(v_reuseFailAlloc_2377_, 1, v_k_2330_);
lean_ctor_set(v_reuseFailAlloc_2377_, 2, v_v_2331_);
lean_ctor_set(v_reuseFailAlloc_2377_, 3, v_tree_2329_);
lean_ctor_set(v_reuseFailAlloc_2377_, 4, v_l_2347_);
v___x_2373_ = v_reuseFailAlloc_2377_;
goto v_reusejp_2372_;
}
v_reusejp_2372_:
{
lean_object* v___x_2374_; 
v___x_2374_ = lean_nat_add(v___x_2323_, v_size_2349_);
if (!lean_is_scalar(v_r_2348_))
{
lean_object* v_size_2375_; 
v_size_2375_ = lean_ctor_get(v_r_2348_, 0);
lean_inc(v_size_2375_);
v___y_2359_ = v___x_2373_;
v___y_2360_ = v___x_2374_;
v___y_2361_ = v_size_2375_;
goto v___jp_2358_;
}
else
{
lean_object* v___x_2376_; 
v___x_2376_ = lean_unsigned_to_nat(0u);
v___y_2359_ = v___x_2373_;
v___y_2360_ = v___x_2374_;
v___y_2361_ = v___x_2376_;
goto v___jp_2358_;
}
}
}
}
}
else
{
lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2390_; 
v___x_2386_ = lean_nat_add(v___x_2323_, v_size_2332_);
v___x_2387_ = lean_nat_add(v___x_2386_, v_size_2318_);
lean_dec(v_size_2318_);
v___x_2388_ = lean_nat_add(v___x_2386_, v_size_2344_);
lean_dec(v___x_2386_);
if (v_isShared_2343_ == 0)
{
lean_ctor_set(v___x_2342_, 4, v_l_2321_);
lean_ctor_set(v___x_2342_, 3, v_tree_2329_);
lean_ctor_set(v___x_2342_, 2, v_v_2331_);
lean_ctor_set(v___x_2342_, 1, v_k_2330_);
lean_ctor_set(v___x_2342_, 0, v___x_2388_);
v___x_2390_ = v___x_2342_;
goto v_reusejp_2389_;
}
else
{
lean_object* v_reuseFailAlloc_2394_; 
v_reuseFailAlloc_2394_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2394_, 0, v___x_2388_);
lean_ctor_set(v_reuseFailAlloc_2394_, 1, v_k_2330_);
lean_ctor_set(v_reuseFailAlloc_2394_, 2, v_v_2331_);
lean_ctor_set(v_reuseFailAlloc_2394_, 3, v_tree_2329_);
lean_ctor_set(v_reuseFailAlloc_2394_, 4, v_l_2321_);
v___x_2390_ = v_reuseFailAlloc_2394_;
goto v_reusejp_2389_;
}
v_reusejp_2389_:
{
lean_object* v___x_2392_; 
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 4, v_r_2322_);
lean_ctor_set(v___x_2326_, 3, v___x_2390_);
lean_ctor_set(v___x_2326_, 2, v_v_2320_);
lean_ctor_set(v___x_2326_, 1, v_k_2319_);
lean_ctor_set(v___x_2326_, 0, v___x_2387_);
v___x_2392_ = v___x_2326_;
goto v_reusejp_2391_;
}
else
{
lean_object* v_reuseFailAlloc_2393_; 
v_reuseFailAlloc_2393_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2393_, 0, v___x_2387_);
lean_ctor_set(v_reuseFailAlloc_2393_, 1, v_k_2319_);
lean_ctor_set(v_reuseFailAlloc_2393_, 2, v_v_2320_);
lean_ctor_set(v_reuseFailAlloc_2393_, 3, v___x_2390_);
lean_ctor_set(v_reuseFailAlloc_2393_, 4, v_r_2322_);
v___x_2392_ = v_reuseFailAlloc_2393_;
goto v_reusejp_2391_;
}
v_reusejp_2391_:
{
return v___x_2392_;
}
}
}
}
}
}
else
{
lean_object* v___x_2402_; uint8_t v_isShared_2403_; uint8_t v_isSharedCheck_2454_; 
lean_inc(v_r_2322_);
lean_inc(v_v_2320_);
lean_inc(v_k_2319_);
lean_inc(v_size_2318_);
v_isSharedCheck_2454_ = !lean_is_exclusive(v_r_2143_);
if (v_isSharedCheck_2454_ == 0)
{
lean_object* v_unused_2455_; lean_object* v_unused_2456_; lean_object* v_unused_2457_; lean_object* v_unused_2458_; lean_object* v_unused_2459_; 
v_unused_2455_ = lean_ctor_get(v_r_2143_, 4);
lean_dec(v_unused_2455_);
v_unused_2456_ = lean_ctor_get(v_r_2143_, 3);
lean_dec(v_unused_2456_);
v_unused_2457_ = lean_ctor_get(v_r_2143_, 2);
lean_dec(v_unused_2457_);
v_unused_2458_ = lean_ctor_get(v_r_2143_, 1);
lean_dec(v_unused_2458_);
v_unused_2459_ = lean_ctor_get(v_r_2143_, 0);
lean_dec(v_unused_2459_);
v___x_2402_ = v_r_2143_;
v_isShared_2403_ = v_isSharedCheck_2454_;
goto v_resetjp_2401_;
}
else
{
lean_dec(v_r_2143_);
v___x_2402_ = lean_box(0);
v_isShared_2403_ = v_isSharedCheck_2454_;
goto v_resetjp_2401_;
}
v_resetjp_2401_:
{
if (!lean_is_scalar(v_l_2321_))
{
if (!lean_is_scalar(v_r_2322_))
{
lean_object* v_k_2404_; lean_object* v_v_2405_; lean_object* v_size_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2410_; 
lean_inc(v_tree_2329_);
v_k_2404_ = lean_ctor_get(v___x_2328_, 0);
lean_inc(v_k_2404_);
v_v_2405_ = lean_ctor_get(v___x_2328_, 1);
lean_inc(v_v_2405_);
lean_dec_ref(v___x_2328_);
v_size_2406_ = lean_ctor_get(v_l_2321_, 0);
v___x_2407_ = lean_nat_add(v___x_2323_, v_size_2318_);
lean_dec(v_size_2318_);
v___x_2408_ = lean_nat_add(v___x_2323_, v_size_2406_);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v_l_2321_);
lean_ctor_set(v___x_2402_, 3, v_tree_2329_);
lean_ctor_set(v___x_2402_, 2, v_v_2405_);
lean_ctor_set(v___x_2402_, 1, v_k_2404_);
lean_ctor_set(v___x_2402_, 0, v___x_2408_);
v___x_2410_ = v___x_2402_;
goto v_reusejp_2409_;
}
else
{
lean_object* v_reuseFailAlloc_2414_; 
v_reuseFailAlloc_2414_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2414_, 0, v___x_2408_);
lean_ctor_set(v_reuseFailAlloc_2414_, 1, v_k_2404_);
lean_ctor_set(v_reuseFailAlloc_2414_, 2, v_v_2405_);
lean_ctor_set(v_reuseFailAlloc_2414_, 3, v_tree_2329_);
lean_ctor_set(v_reuseFailAlloc_2414_, 4, v_l_2321_);
v___x_2410_ = v_reuseFailAlloc_2414_;
goto v_reusejp_2409_;
}
v_reusejp_2409_:
{
lean_object* v___x_2412_; 
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 4, v_r_2322_);
lean_ctor_set(v___x_2326_, 3, v___x_2410_);
lean_ctor_set(v___x_2326_, 2, v_v_2320_);
lean_ctor_set(v___x_2326_, 1, v_k_2319_);
lean_ctor_set(v___x_2326_, 0, v___x_2407_);
v___x_2412_ = v___x_2326_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2413_; 
v_reuseFailAlloc_2413_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2413_, 0, v___x_2407_);
lean_ctor_set(v_reuseFailAlloc_2413_, 1, v_k_2319_);
lean_ctor_set(v_reuseFailAlloc_2413_, 2, v_v_2320_);
lean_ctor_set(v_reuseFailAlloc_2413_, 3, v___x_2410_);
lean_ctor_set(v_reuseFailAlloc_2413_, 4, v_r_2322_);
v___x_2412_ = v_reuseFailAlloc_2413_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
return v___x_2412_;
}
}
}
else
{
lean_object* v_k_2415_; lean_object* v_v_2416_; lean_object* v_k_2417_; lean_object* v_v_2418_; lean_object* v___x_2420_; uint8_t v_isShared_2421_; uint8_t v_isSharedCheck_2432_; 
lean_dec(v_size_2318_);
v_k_2415_ = lean_ctor_get(v___x_2328_, 0);
lean_inc(v_k_2415_);
v_v_2416_ = lean_ctor_get(v___x_2328_, 1);
lean_inc(v_v_2416_);
lean_dec_ref(v___x_2328_);
v_k_2417_ = lean_ctor_get(v_l_2321_, 1);
v_v_2418_ = lean_ctor_get(v_l_2321_, 2);
v_isSharedCheck_2432_ = !lean_is_exclusive(v_l_2321_);
if (v_isSharedCheck_2432_ == 0)
{
lean_object* v_unused_2433_; lean_object* v_unused_2434_; lean_object* v_unused_2435_; 
v_unused_2433_ = lean_ctor_get(v_l_2321_, 4);
lean_dec(v_unused_2433_);
v_unused_2434_ = lean_ctor_get(v_l_2321_, 3);
lean_dec(v_unused_2434_);
v_unused_2435_ = lean_ctor_get(v_l_2321_, 0);
lean_dec(v_unused_2435_);
v___x_2420_ = v_l_2321_;
v_isShared_2421_ = v_isSharedCheck_2432_;
goto v_resetjp_2419_;
}
else
{
lean_inc(v_v_2418_);
lean_inc(v_k_2417_);
lean_dec(v_l_2321_);
v___x_2420_ = lean_box(0);
v_isShared_2421_ = v_isSharedCheck_2432_;
goto v_resetjp_2419_;
}
v_resetjp_2419_:
{
lean_object* v___x_2422_; lean_object* v___x_2424_; 
v___x_2422_ = lean_unsigned_to_nat(3u);
if (v_isShared_2421_ == 0)
{
lean_ctor_set(v___x_2420_, 4, v_r_2322_);
lean_ctor_set(v___x_2420_, 3, v_r_2322_);
lean_ctor_set(v___x_2420_, 2, v_v_2416_);
lean_ctor_set(v___x_2420_, 1, v_k_2415_);
lean_ctor_set(v___x_2420_, 0, v___x_2323_);
v___x_2424_ = v___x_2420_;
goto v_reusejp_2423_;
}
else
{
lean_object* v_reuseFailAlloc_2431_; 
v_reuseFailAlloc_2431_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2431_, 0, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2431_, 1, v_k_2415_);
lean_ctor_set(v_reuseFailAlloc_2431_, 2, v_v_2416_);
lean_ctor_set(v_reuseFailAlloc_2431_, 3, v_r_2322_);
lean_ctor_set(v_reuseFailAlloc_2431_, 4, v_r_2322_);
v___x_2424_ = v_reuseFailAlloc_2431_;
goto v_reusejp_2423_;
}
v_reusejp_2423_:
{
lean_object* v___x_2426_; 
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 3, v_r_2322_);
lean_ctor_set(v___x_2402_, 0, v___x_2323_);
v___x_2426_ = v___x_2402_;
goto v_reusejp_2425_;
}
else
{
lean_object* v_reuseFailAlloc_2430_; 
v_reuseFailAlloc_2430_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2430_, 0, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2430_, 1, v_k_2319_);
lean_ctor_set(v_reuseFailAlloc_2430_, 2, v_v_2320_);
lean_ctor_set(v_reuseFailAlloc_2430_, 3, v_r_2322_);
lean_ctor_set(v_reuseFailAlloc_2430_, 4, v_r_2322_);
v___x_2426_ = v_reuseFailAlloc_2430_;
goto v_reusejp_2425_;
}
v_reusejp_2425_:
{
lean_object* v___x_2428_; 
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 4, v___x_2426_);
lean_ctor_set(v___x_2326_, 3, v___x_2424_);
lean_ctor_set(v___x_2326_, 2, v_v_2418_);
lean_ctor_set(v___x_2326_, 1, v_k_2417_);
lean_ctor_set(v___x_2326_, 0, v___x_2422_);
v___x_2428_ = v___x_2326_;
goto v_reusejp_2427_;
}
else
{
lean_object* v_reuseFailAlloc_2429_; 
v_reuseFailAlloc_2429_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2429_, 0, v___x_2422_);
lean_ctor_set(v_reuseFailAlloc_2429_, 1, v_k_2417_);
lean_ctor_set(v_reuseFailAlloc_2429_, 2, v_v_2418_);
lean_ctor_set(v_reuseFailAlloc_2429_, 3, v___x_2424_);
lean_ctor_set(v_reuseFailAlloc_2429_, 4, v___x_2426_);
v___x_2428_ = v_reuseFailAlloc_2429_;
goto v_reusejp_2427_;
}
v_reusejp_2427_:
{
return v___x_2428_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2322_))
{
lean_object* v_k_2436_; lean_object* v_v_2437_; lean_object* v___x_2438_; lean_object* v___x_2440_; 
lean_dec(v_size_2318_);
v_k_2436_ = lean_ctor_get(v___x_2328_, 0);
lean_inc(v_k_2436_);
v_v_2437_ = lean_ctor_get(v___x_2328_, 1);
lean_inc(v_v_2437_);
lean_dec_ref(v___x_2328_);
v___x_2438_ = lean_unsigned_to_nat(3u);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 4, v_l_2321_);
lean_ctor_set(v___x_2402_, 2, v_v_2437_);
lean_ctor_set(v___x_2402_, 1, v_k_2436_);
lean_ctor_set(v___x_2402_, 0, v___x_2323_);
v___x_2440_ = v___x_2402_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2444_; 
v_reuseFailAlloc_2444_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2444_, 0, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2444_, 1, v_k_2436_);
lean_ctor_set(v_reuseFailAlloc_2444_, 2, v_v_2437_);
lean_ctor_set(v_reuseFailAlloc_2444_, 3, v_l_2321_);
lean_ctor_set(v_reuseFailAlloc_2444_, 4, v_l_2321_);
v___x_2440_ = v_reuseFailAlloc_2444_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
lean_object* v___x_2442_; 
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 4, v_r_2322_);
lean_ctor_set(v___x_2326_, 3, v___x_2440_);
lean_ctor_set(v___x_2326_, 2, v_v_2320_);
lean_ctor_set(v___x_2326_, 1, v_k_2319_);
lean_ctor_set(v___x_2326_, 0, v___x_2438_);
v___x_2442_ = v___x_2326_;
goto v_reusejp_2441_;
}
else
{
lean_object* v_reuseFailAlloc_2443_; 
v_reuseFailAlloc_2443_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2443_, 0, v___x_2438_);
lean_ctor_set(v_reuseFailAlloc_2443_, 1, v_k_2319_);
lean_ctor_set(v_reuseFailAlloc_2443_, 2, v_v_2320_);
lean_ctor_set(v_reuseFailAlloc_2443_, 3, v___x_2440_);
lean_ctor_set(v_reuseFailAlloc_2443_, 4, v_r_2322_);
v___x_2442_ = v_reuseFailAlloc_2443_;
goto v_reusejp_2441_;
}
v_reusejp_2441_:
{
return v___x_2442_;
}
}
}
else
{
lean_object* v_k_2445_; lean_object* v_v_2446_; lean_object* v___x_2448_; 
v_k_2445_ = lean_ctor_get(v___x_2328_, 0);
lean_inc(v_k_2445_);
v_v_2446_ = lean_ctor_get(v___x_2328_, 1);
lean_inc(v_v_2446_);
lean_dec_ref(v___x_2328_);
if (v_isShared_2403_ == 0)
{
lean_ctor_set(v___x_2402_, 3, v_r_2322_);
v___x_2448_ = v___x_2402_;
goto v_reusejp_2447_;
}
else
{
lean_object* v_reuseFailAlloc_2453_; 
v_reuseFailAlloc_2453_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2453_, 0, v_size_2318_);
lean_ctor_set(v_reuseFailAlloc_2453_, 1, v_k_2319_);
lean_ctor_set(v_reuseFailAlloc_2453_, 2, v_v_2320_);
lean_ctor_set(v_reuseFailAlloc_2453_, 3, v_r_2322_);
lean_ctor_set(v_reuseFailAlloc_2453_, 4, v_r_2322_);
v___x_2448_ = v_reuseFailAlloc_2453_;
goto v_reusejp_2447_;
}
v_reusejp_2447_:
{
lean_object* v___x_2449_; lean_object* v___x_2451_; 
v___x_2449_ = lean_unsigned_to_nat(2u);
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 4, v___x_2448_);
lean_ctor_set(v___x_2326_, 3, v_r_2322_);
lean_ctor_set(v___x_2326_, 2, v_v_2446_);
lean_ctor_set(v___x_2326_, 1, v_k_2445_);
lean_ctor_set(v___x_2326_, 0, v___x_2449_);
v___x_2451_ = v___x_2326_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2452_; 
v_reuseFailAlloc_2452_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2452_, 0, v___x_2449_);
lean_ctor_set(v_reuseFailAlloc_2452_, 1, v_k_2445_);
lean_ctor_set(v_reuseFailAlloc_2452_, 2, v_v_2446_);
lean_ctor_set(v_reuseFailAlloc_2452_, 3, v_r_2322_);
lean_ctor_set(v_reuseFailAlloc_2452_, 4, v___x_2448_);
v___x_2451_ = v_reuseFailAlloc_2452_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
return v___x_2451_;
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
lean_object* v___x_2467_; uint8_t v_isShared_2468_; uint8_t v_isSharedCheck_2609_; 
lean_inc(v_r_2322_);
lean_inc(v_v_2320_);
lean_inc(v_k_2319_);
v_isSharedCheck_2609_ = !lean_is_exclusive(v_r_2143_);
if (v_isSharedCheck_2609_ == 0)
{
lean_object* v_unused_2610_; lean_object* v_unused_2611_; lean_object* v_unused_2612_; lean_object* v_unused_2613_; lean_object* v_unused_2614_; 
v_unused_2610_ = lean_ctor_get(v_r_2143_, 4);
lean_dec(v_unused_2610_);
v_unused_2611_ = lean_ctor_get(v_r_2143_, 3);
lean_dec(v_unused_2611_);
v_unused_2612_ = lean_ctor_get(v_r_2143_, 2);
lean_dec(v_unused_2612_);
v_unused_2613_ = lean_ctor_get(v_r_2143_, 1);
lean_dec(v_unused_2613_);
v_unused_2614_ = lean_ctor_get(v_r_2143_, 0);
lean_dec(v_unused_2614_);
v___x_2467_ = v_r_2143_;
v_isShared_2468_ = v_isSharedCheck_2609_;
goto v_resetjp_2466_;
}
else
{
lean_dec(v_r_2143_);
v___x_2467_ = lean_box(0);
v_isShared_2468_ = v_isSharedCheck_2609_;
goto v_resetjp_2466_;
}
v_resetjp_2466_:
{
lean_object* v___x_2469_; lean_object* v_tree_2470_; 
v___x_2469_ = l_Std_DTreeMap_Internal_Impl_minView___redArg(v_k_2319_, v_v_2320_, v_l_2321_, v_r_2322_);
v_tree_2470_ = lean_ctor_get(v___x_2469_, 2);
if (!lean_is_scalar(v_tree_2470_))
{
lean_object* v_k_2471_; lean_object* v_v_2472_; lean_object* v_size_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; uint8_t v___x_2476_; 
lean_inc_ref(v_tree_2470_);
v_k_2471_ = lean_ctor_get(v___x_2469_, 0);
lean_inc(v_k_2471_);
v_v_2472_ = lean_ctor_get(v___x_2469_, 1);
lean_inc(v_v_2472_);
lean_dec_ref(v___x_2469_);
v_size_2473_ = lean_ctor_get(v_tree_2470_, 0);
v___x_2474_ = lean_unsigned_to_nat(3u);
v___x_2475_ = lean_nat_mul(v___x_2474_, v_size_2473_);
v___x_2476_ = lean_nat_dec_lt(v___x_2475_, v_size_2313_);
lean_dec(v___x_2475_);
if (v___x_2476_ == 0)
{
lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2480_; 
lean_dec(v_r_2317_);
v___x_2477_ = lean_nat_add(v___x_2323_, v_size_2313_);
v___x_2478_ = lean_nat_add(v___x_2477_, v_size_2473_);
lean_dec(v___x_2477_);
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 4, v_tree_2470_);
lean_ctor_set(v___x_2467_, 3, v_l_2142_);
lean_ctor_set(v___x_2467_, 2, v_v_2472_);
lean_ctor_set(v___x_2467_, 1, v_k_2471_);
lean_ctor_set(v___x_2467_, 0, v___x_2478_);
v___x_2480_ = v___x_2467_;
goto v_reusejp_2479_;
}
else
{
lean_object* v_reuseFailAlloc_2481_; 
v_reuseFailAlloc_2481_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2481_, 0, v___x_2478_);
lean_ctor_set(v_reuseFailAlloc_2481_, 1, v_k_2471_);
lean_ctor_set(v_reuseFailAlloc_2481_, 2, v_v_2472_);
lean_ctor_set(v_reuseFailAlloc_2481_, 3, v_l_2142_);
lean_ctor_set(v_reuseFailAlloc_2481_, 4, v_tree_2470_);
v___x_2480_ = v_reuseFailAlloc_2481_;
goto v_reusejp_2479_;
}
v_reusejp_2479_:
{
return v___x_2480_;
}
}
else
{
lean_object* v___x_2483_; uint8_t v_isShared_2484_; uint8_t v_isSharedCheck_2538_; 
lean_inc(v_l_2316_);
lean_inc(v_v_2315_);
lean_inc(v_k_2314_);
lean_inc(v_size_2313_);
v_isSharedCheck_2538_ = !lean_is_exclusive(v_l_2142_);
if (v_isSharedCheck_2538_ == 0)
{
lean_object* v_unused_2539_; lean_object* v_unused_2540_; lean_object* v_unused_2541_; lean_object* v_unused_2542_; lean_object* v_unused_2543_; 
v_unused_2539_ = lean_ctor_get(v_l_2142_, 4);
lean_dec(v_unused_2539_);
v_unused_2540_ = lean_ctor_get(v_l_2142_, 3);
lean_dec(v_unused_2540_);
v_unused_2541_ = lean_ctor_get(v_l_2142_, 2);
lean_dec(v_unused_2541_);
v_unused_2542_ = lean_ctor_get(v_l_2142_, 1);
lean_dec(v_unused_2542_);
v_unused_2543_ = lean_ctor_get(v_l_2142_, 0);
lean_dec(v_unused_2543_);
v___x_2483_ = v_l_2142_;
v_isShared_2484_ = v_isSharedCheck_2538_;
goto v_resetjp_2482_;
}
else
{
lean_dec(v_l_2142_);
v___x_2483_ = lean_box(0);
v_isShared_2484_ = v_isSharedCheck_2538_;
goto v_resetjp_2482_;
}
v_resetjp_2482_:
{
lean_object* v_size_2485_; lean_object* v_size_2486_; lean_object* v_k_2487_; lean_object* v_v_2488_; lean_object* v_l_2489_; lean_object* v_r_2490_; lean_object* v___x_2491_; lean_object* v___x_2492_; uint8_t v___x_2493_; 
v_size_2485_ = lean_ctor_get(v_l_2316_, 0);
v_size_2486_ = lean_ctor_get(v_r_2317_, 0);
v_k_2487_ = lean_ctor_get(v_r_2317_, 1);
v_v_2488_ = lean_ctor_get(v_r_2317_, 2);
v_l_2489_ = lean_ctor_get(v_r_2317_, 3);
v_r_2490_ = lean_ctor_get(v_r_2317_, 4);
v___x_2491_ = lean_unsigned_to_nat(2u);
v___x_2492_ = lean_nat_mul(v___x_2491_, v_size_2485_);
v___x_2493_ = lean_nat_dec_lt(v_size_2486_, v___x_2492_);
lean_dec(v___x_2492_);
if (v___x_2493_ == 0)
{
lean_object* v___x_2495_; uint8_t v_isShared_2496_; uint8_t v_isSharedCheck_2522_; 
lean_inc(v_r_2490_);
lean_inc(v_l_2489_);
lean_inc(v_v_2488_);
lean_inc(v_k_2487_);
v_isSharedCheck_2522_ = !lean_is_exclusive(v_r_2317_);
if (v_isSharedCheck_2522_ == 0)
{
lean_object* v_unused_2523_; lean_object* v_unused_2524_; lean_object* v_unused_2525_; lean_object* v_unused_2526_; lean_object* v_unused_2527_; 
v_unused_2523_ = lean_ctor_get(v_r_2317_, 4);
lean_dec(v_unused_2523_);
v_unused_2524_ = lean_ctor_get(v_r_2317_, 3);
lean_dec(v_unused_2524_);
v_unused_2525_ = lean_ctor_get(v_r_2317_, 2);
lean_dec(v_unused_2525_);
v_unused_2526_ = lean_ctor_get(v_r_2317_, 1);
lean_dec(v_unused_2526_);
v_unused_2527_ = lean_ctor_get(v_r_2317_, 0);
lean_dec(v_unused_2527_);
v___x_2495_ = v_r_2317_;
v_isShared_2496_ = v_isSharedCheck_2522_;
goto v_resetjp_2494_;
}
else
{
lean_dec(v_r_2317_);
v___x_2495_ = lean_box(0);
v_isShared_2496_ = v_isSharedCheck_2522_;
goto v_resetjp_2494_;
}
v_resetjp_2494_:
{
lean_object* v___x_2497_; lean_object* v___x_2498_; lean_object* v___y_2500_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v___x_2510_; lean_object* v___y_2512_; 
v___x_2497_ = lean_nat_add(v___x_2323_, v_size_2313_);
lean_dec(v_size_2313_);
v___x_2498_ = lean_nat_add(v___x_2497_, v_size_2473_);
lean_dec(v___x_2497_);
v___x_2510_ = lean_nat_add(v___x_2323_, v_size_2485_);
if (!lean_is_scalar(v_l_2489_))
{
lean_object* v_size_2520_; 
v_size_2520_ = lean_ctor_get(v_l_2489_, 0);
lean_inc(v_size_2520_);
v___y_2512_ = v_size_2520_;
goto v___jp_2511_;
}
else
{
lean_object* v___x_2521_; 
v___x_2521_ = lean_unsigned_to_nat(0u);
v___y_2512_ = v___x_2521_;
goto v___jp_2511_;
}
v___jp_2499_:
{
lean_object* v___x_2503_; lean_object* v___x_2505_; 
v___x_2503_ = lean_nat_add(v___y_2501_, v___y_2502_);
lean_dec(v___y_2502_);
lean_dec(v___y_2501_);
if (v_isShared_2496_ == 0)
{
lean_ctor_set(v___x_2495_, 4, v_tree_2470_);
lean_ctor_set(v___x_2495_, 3, v_r_2490_);
lean_ctor_set(v___x_2495_, 2, v_v_2472_);
lean_ctor_set(v___x_2495_, 1, v_k_2471_);
lean_ctor_set(v___x_2495_, 0, v___x_2503_);
v___x_2505_ = v___x_2495_;
goto v_reusejp_2504_;
}
else
{
lean_object* v_reuseFailAlloc_2509_; 
v_reuseFailAlloc_2509_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2509_, 0, v___x_2503_);
lean_ctor_set(v_reuseFailAlloc_2509_, 1, v_k_2471_);
lean_ctor_set(v_reuseFailAlloc_2509_, 2, v_v_2472_);
lean_ctor_set(v_reuseFailAlloc_2509_, 3, v_r_2490_);
lean_ctor_set(v_reuseFailAlloc_2509_, 4, v_tree_2470_);
v___x_2505_ = v_reuseFailAlloc_2509_;
goto v_reusejp_2504_;
}
v_reusejp_2504_:
{
lean_object* v___x_2507_; 
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 4, v___x_2505_);
lean_ctor_set(v___x_2467_, 3, v___y_2500_);
lean_ctor_set(v___x_2467_, 2, v_v_2488_);
lean_ctor_set(v___x_2467_, 1, v_k_2487_);
lean_ctor_set(v___x_2467_, 0, v___x_2498_);
v___x_2507_ = v___x_2467_;
goto v_reusejp_2506_;
}
else
{
lean_object* v_reuseFailAlloc_2508_; 
v_reuseFailAlloc_2508_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2508_, 0, v___x_2498_);
lean_ctor_set(v_reuseFailAlloc_2508_, 1, v_k_2487_);
lean_ctor_set(v_reuseFailAlloc_2508_, 2, v_v_2488_);
lean_ctor_set(v_reuseFailAlloc_2508_, 3, v___y_2500_);
lean_ctor_set(v_reuseFailAlloc_2508_, 4, v___x_2505_);
v___x_2507_ = v_reuseFailAlloc_2508_;
goto v_reusejp_2506_;
}
v_reusejp_2506_:
{
return v___x_2507_;
}
}
}
v___jp_2511_:
{
lean_object* v___x_2513_; lean_object* v___x_2515_; 
v___x_2513_ = lean_nat_add(v___x_2510_, v___y_2512_);
lean_dec(v___y_2512_);
lean_dec(v___x_2510_);
if (v_isShared_2484_ == 0)
{
lean_ctor_set(v___x_2483_, 4, v_l_2489_);
lean_ctor_set(v___x_2483_, 0, v___x_2513_);
v___x_2515_ = v___x_2483_;
goto v_reusejp_2514_;
}
else
{
lean_object* v_reuseFailAlloc_2519_; 
v_reuseFailAlloc_2519_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2519_, 0, v___x_2513_);
lean_ctor_set(v_reuseFailAlloc_2519_, 1, v_k_2314_);
lean_ctor_set(v_reuseFailAlloc_2519_, 2, v_v_2315_);
lean_ctor_set(v_reuseFailAlloc_2519_, 3, v_l_2316_);
lean_ctor_set(v_reuseFailAlloc_2519_, 4, v_l_2489_);
v___x_2515_ = v_reuseFailAlloc_2519_;
goto v_reusejp_2514_;
}
v_reusejp_2514_:
{
lean_object* v___x_2516_; 
v___x_2516_ = lean_nat_add(v___x_2323_, v_size_2473_);
if (!lean_is_scalar(v_r_2490_))
{
lean_object* v_size_2517_; 
v_size_2517_ = lean_ctor_get(v_r_2490_, 0);
lean_inc(v_size_2517_);
v___y_2500_ = v___x_2515_;
v___y_2501_ = v___x_2516_;
v___y_2502_ = v_size_2517_;
goto v___jp_2499_;
}
else
{
lean_object* v___x_2518_; 
v___x_2518_ = lean_unsigned_to_nat(0u);
v___y_2500_ = v___x_2515_;
v___y_2501_ = v___x_2516_;
v___y_2502_ = v___x_2518_;
goto v___jp_2499_;
}
}
}
}
}
else
{
lean_object* v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2533_; 
v___x_2528_ = lean_nat_add(v___x_2323_, v_size_2313_);
lean_dec(v_size_2313_);
v___x_2529_ = lean_nat_add(v___x_2528_, v_size_2473_);
lean_dec(v___x_2528_);
v___x_2530_ = lean_nat_add(v___x_2323_, v_size_2473_);
v___x_2531_ = lean_nat_add(v___x_2530_, v_size_2486_);
lean_dec(v___x_2530_);
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 4, v_tree_2470_);
lean_ctor_set(v___x_2467_, 3, v_r_2317_);
lean_ctor_set(v___x_2467_, 2, v_v_2472_);
lean_ctor_set(v___x_2467_, 1, v_k_2471_);
lean_ctor_set(v___x_2467_, 0, v___x_2531_);
v___x_2533_ = v___x_2467_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v___x_2531_);
lean_ctor_set(v_reuseFailAlloc_2537_, 1, v_k_2471_);
lean_ctor_set(v_reuseFailAlloc_2537_, 2, v_v_2472_);
lean_ctor_set(v_reuseFailAlloc_2537_, 3, v_r_2317_);
lean_ctor_set(v_reuseFailAlloc_2537_, 4, v_tree_2470_);
v___x_2533_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
lean_object* v___x_2535_; 
if (v_isShared_2484_ == 0)
{
lean_ctor_set(v___x_2483_, 4, v___x_2533_);
lean_ctor_set(v___x_2483_, 0, v___x_2529_);
v___x_2535_ = v___x_2483_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v___x_2529_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v_k_2314_);
lean_ctor_set(v_reuseFailAlloc_2536_, 2, v_v_2315_);
lean_ctor_set(v_reuseFailAlloc_2536_, 3, v_l_2316_);
lean_ctor_set(v_reuseFailAlloc_2536_, 4, v___x_2533_);
v___x_2535_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
return v___x_2535_;
}
}
}
}
}
}
else
{
if (!lean_is_scalar(v_l_2316_))
{
lean_object* v___x_2545_; uint8_t v_isShared_2546_; uint8_t v_isSharedCheck_2567_; 
lean_inc_ref(v_l_2316_);
lean_inc(v_v_2315_);
lean_inc(v_k_2314_);
lean_inc(v_size_2313_);
v_isSharedCheck_2567_ = !lean_is_exclusive(v_l_2142_);
if (v_isSharedCheck_2567_ == 0)
{
lean_object* v_unused_2568_; lean_object* v_unused_2569_; lean_object* v_unused_2570_; lean_object* v_unused_2571_; lean_object* v_unused_2572_; 
v_unused_2568_ = lean_ctor_get(v_l_2142_, 4);
lean_dec(v_unused_2568_);
v_unused_2569_ = lean_ctor_get(v_l_2142_, 3);
lean_dec(v_unused_2569_);
v_unused_2570_ = lean_ctor_get(v_l_2142_, 2);
lean_dec(v_unused_2570_);
v_unused_2571_ = lean_ctor_get(v_l_2142_, 1);
lean_dec(v_unused_2571_);
v_unused_2572_ = lean_ctor_get(v_l_2142_, 0);
lean_dec(v_unused_2572_);
v___x_2545_ = v_l_2142_;
v_isShared_2546_ = v_isSharedCheck_2567_;
goto v_resetjp_2544_;
}
else
{
lean_dec(v_l_2142_);
v___x_2545_ = lean_box(0);
v_isShared_2546_ = v_isSharedCheck_2567_;
goto v_resetjp_2544_;
}
v_resetjp_2544_:
{
if (!lean_is_scalar(v_r_2317_))
{
lean_object* v_k_2547_; lean_object* v_v_2548_; lean_object* v_size_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2553_; 
lean_inc(v_tree_2470_);
v_k_2547_ = lean_ctor_get(v___x_2469_, 0);
lean_inc(v_k_2547_);
v_v_2548_ = lean_ctor_get(v___x_2469_, 1);
lean_inc(v_v_2548_);
lean_dec_ref(v___x_2469_);
v_size_2549_ = lean_ctor_get(v_r_2317_, 0);
v___x_2550_ = lean_nat_add(v___x_2323_, v_size_2313_);
lean_dec(v_size_2313_);
v___x_2551_ = lean_nat_add(v___x_2323_, v_size_2549_);
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 4, v_tree_2470_);
lean_ctor_set(v___x_2467_, 3, v_r_2317_);
lean_ctor_set(v___x_2467_, 2, v_v_2548_);
lean_ctor_set(v___x_2467_, 1, v_k_2547_);
lean_ctor_set(v___x_2467_, 0, v___x_2551_);
v___x_2553_ = v___x_2467_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2557_; 
v_reuseFailAlloc_2557_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2557_, 0, v___x_2551_);
lean_ctor_set(v_reuseFailAlloc_2557_, 1, v_k_2547_);
lean_ctor_set(v_reuseFailAlloc_2557_, 2, v_v_2548_);
lean_ctor_set(v_reuseFailAlloc_2557_, 3, v_r_2317_);
lean_ctor_set(v_reuseFailAlloc_2557_, 4, v_tree_2470_);
v___x_2553_ = v_reuseFailAlloc_2557_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
lean_object* v___x_2555_; 
if (v_isShared_2546_ == 0)
{
lean_ctor_set(v___x_2545_, 4, v___x_2553_);
lean_ctor_set(v___x_2545_, 0, v___x_2550_);
v___x_2555_ = v___x_2545_;
goto v_reusejp_2554_;
}
else
{
lean_object* v_reuseFailAlloc_2556_; 
v_reuseFailAlloc_2556_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2556_, 0, v___x_2550_);
lean_ctor_set(v_reuseFailAlloc_2556_, 1, v_k_2314_);
lean_ctor_set(v_reuseFailAlloc_2556_, 2, v_v_2315_);
lean_ctor_set(v_reuseFailAlloc_2556_, 3, v_l_2316_);
lean_ctor_set(v_reuseFailAlloc_2556_, 4, v___x_2553_);
v___x_2555_ = v_reuseFailAlloc_2556_;
goto v_reusejp_2554_;
}
v_reusejp_2554_:
{
return v___x_2555_;
}
}
}
else
{
lean_object* v_k_2558_; lean_object* v_v_2559_; lean_object* v___x_2560_; lean_object* v___x_2562_; 
lean_dec(v_size_2313_);
v_k_2558_ = lean_ctor_get(v___x_2469_, 0);
lean_inc(v_k_2558_);
v_v_2559_ = lean_ctor_get(v___x_2469_, 1);
lean_inc(v_v_2559_);
lean_dec_ref(v___x_2469_);
v___x_2560_ = lean_unsigned_to_nat(3u);
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 4, v_r_2317_);
lean_ctor_set(v___x_2467_, 3, v_r_2317_);
lean_ctor_set(v___x_2467_, 2, v_v_2559_);
lean_ctor_set(v___x_2467_, 1, v_k_2558_);
lean_ctor_set(v___x_2467_, 0, v___x_2323_);
v___x_2562_ = v___x_2467_;
goto v_reusejp_2561_;
}
else
{
lean_object* v_reuseFailAlloc_2566_; 
v_reuseFailAlloc_2566_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2566_, 0, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2566_, 1, v_k_2558_);
lean_ctor_set(v_reuseFailAlloc_2566_, 2, v_v_2559_);
lean_ctor_set(v_reuseFailAlloc_2566_, 3, v_r_2317_);
lean_ctor_set(v_reuseFailAlloc_2566_, 4, v_r_2317_);
v___x_2562_ = v_reuseFailAlloc_2566_;
goto v_reusejp_2561_;
}
v_reusejp_2561_:
{
lean_object* v___x_2564_; 
if (v_isShared_2546_ == 0)
{
lean_ctor_set(v___x_2545_, 4, v___x_2562_);
lean_ctor_set(v___x_2545_, 0, v___x_2560_);
v___x_2564_ = v___x_2545_;
goto v_reusejp_2563_;
}
else
{
lean_object* v_reuseFailAlloc_2565_; 
v_reuseFailAlloc_2565_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2565_, 0, v___x_2560_);
lean_ctor_set(v_reuseFailAlloc_2565_, 1, v_k_2314_);
lean_ctor_set(v_reuseFailAlloc_2565_, 2, v_v_2315_);
lean_ctor_set(v_reuseFailAlloc_2565_, 3, v_l_2316_);
lean_ctor_set(v_reuseFailAlloc_2565_, 4, v___x_2562_);
v___x_2564_ = v_reuseFailAlloc_2565_;
goto v_reusejp_2563_;
}
v_reusejp_2563_:
{
return v___x_2564_;
}
}
}
}
}
else
{
if (!lean_is_scalar(v_r_2317_))
{
lean_object* v___x_2574_; uint8_t v_isShared_2575_; uint8_t v_isSharedCheck_2597_; 
lean_inc(v_l_2316_);
lean_inc(v_v_2315_);
lean_inc(v_k_2314_);
v_isSharedCheck_2597_ = !lean_is_exclusive(v_l_2142_);
if (v_isSharedCheck_2597_ == 0)
{
lean_object* v_unused_2598_; lean_object* v_unused_2599_; lean_object* v_unused_2600_; lean_object* v_unused_2601_; lean_object* v_unused_2602_; 
v_unused_2598_ = lean_ctor_get(v_l_2142_, 4);
lean_dec(v_unused_2598_);
v_unused_2599_ = lean_ctor_get(v_l_2142_, 3);
lean_dec(v_unused_2599_);
v_unused_2600_ = lean_ctor_get(v_l_2142_, 2);
lean_dec(v_unused_2600_);
v_unused_2601_ = lean_ctor_get(v_l_2142_, 1);
lean_dec(v_unused_2601_);
v_unused_2602_ = lean_ctor_get(v_l_2142_, 0);
lean_dec(v_unused_2602_);
v___x_2574_ = v_l_2142_;
v_isShared_2575_ = v_isSharedCheck_2597_;
goto v_resetjp_2573_;
}
else
{
lean_dec(v_l_2142_);
v___x_2574_ = lean_box(0);
v_isShared_2575_ = v_isSharedCheck_2597_;
goto v_resetjp_2573_;
}
v_resetjp_2573_:
{
lean_object* v_k_2576_; lean_object* v_v_2577_; lean_object* v_k_2578_; lean_object* v_v_2579_; lean_object* v___x_2581_; uint8_t v_isShared_2582_; uint8_t v_isSharedCheck_2593_; 
v_k_2576_ = lean_ctor_get(v___x_2469_, 0);
lean_inc(v_k_2576_);
v_v_2577_ = lean_ctor_get(v___x_2469_, 1);
lean_inc(v_v_2577_);
lean_dec_ref(v___x_2469_);
v_k_2578_ = lean_ctor_get(v_r_2317_, 1);
v_v_2579_ = lean_ctor_get(v_r_2317_, 2);
v_isSharedCheck_2593_ = !lean_is_exclusive(v_r_2317_);
if (v_isSharedCheck_2593_ == 0)
{
lean_object* v_unused_2594_; lean_object* v_unused_2595_; lean_object* v_unused_2596_; 
v_unused_2594_ = lean_ctor_get(v_r_2317_, 4);
lean_dec(v_unused_2594_);
v_unused_2595_ = lean_ctor_get(v_r_2317_, 3);
lean_dec(v_unused_2595_);
v_unused_2596_ = lean_ctor_get(v_r_2317_, 0);
lean_dec(v_unused_2596_);
v___x_2581_ = v_r_2317_;
v_isShared_2582_ = v_isSharedCheck_2593_;
goto v_resetjp_2580_;
}
else
{
lean_inc(v_v_2579_);
lean_inc(v_k_2578_);
lean_dec(v_r_2317_);
v___x_2581_ = lean_box(0);
v_isShared_2582_ = v_isSharedCheck_2593_;
goto v_resetjp_2580_;
}
v_resetjp_2580_:
{
lean_object* v___x_2583_; lean_object* v___x_2585_; 
v___x_2583_ = lean_unsigned_to_nat(3u);
if (v_isShared_2582_ == 0)
{
lean_ctor_set(v___x_2581_, 4, v_l_2316_);
lean_ctor_set(v___x_2581_, 3, v_l_2316_);
lean_ctor_set(v___x_2581_, 2, v_v_2315_);
lean_ctor_set(v___x_2581_, 1, v_k_2314_);
lean_ctor_set(v___x_2581_, 0, v___x_2323_);
v___x_2585_ = v___x_2581_;
goto v_reusejp_2584_;
}
else
{
lean_object* v_reuseFailAlloc_2592_; 
v_reuseFailAlloc_2592_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2592_, 0, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2592_, 1, v_k_2314_);
lean_ctor_set(v_reuseFailAlloc_2592_, 2, v_v_2315_);
lean_ctor_set(v_reuseFailAlloc_2592_, 3, v_l_2316_);
lean_ctor_set(v_reuseFailAlloc_2592_, 4, v_l_2316_);
v___x_2585_ = v_reuseFailAlloc_2592_;
goto v_reusejp_2584_;
}
v_reusejp_2584_:
{
lean_object* v___x_2587_; 
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 4, v_l_2316_);
lean_ctor_set(v___x_2467_, 3, v_l_2316_);
lean_ctor_set(v___x_2467_, 2, v_v_2577_);
lean_ctor_set(v___x_2467_, 1, v_k_2576_);
lean_ctor_set(v___x_2467_, 0, v___x_2323_);
v___x_2587_ = v___x_2467_;
goto v_reusejp_2586_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v___x_2323_);
lean_ctor_set(v_reuseFailAlloc_2591_, 1, v_k_2576_);
lean_ctor_set(v_reuseFailAlloc_2591_, 2, v_v_2577_);
lean_ctor_set(v_reuseFailAlloc_2591_, 3, v_l_2316_);
lean_ctor_set(v_reuseFailAlloc_2591_, 4, v_l_2316_);
v___x_2587_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2586_;
}
v_reusejp_2586_:
{
lean_object* v___x_2589_; 
if (v_isShared_2575_ == 0)
{
lean_ctor_set(v___x_2574_, 4, v___x_2587_);
lean_ctor_set(v___x_2574_, 3, v___x_2585_);
lean_ctor_set(v___x_2574_, 2, v_v_2579_);
lean_ctor_set(v___x_2574_, 1, v_k_2578_);
lean_ctor_set(v___x_2574_, 0, v___x_2583_);
v___x_2589_ = v___x_2574_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2590_; 
v_reuseFailAlloc_2590_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2590_, 0, v___x_2583_);
lean_ctor_set(v_reuseFailAlloc_2590_, 1, v_k_2578_);
lean_ctor_set(v_reuseFailAlloc_2590_, 2, v_v_2579_);
lean_ctor_set(v_reuseFailAlloc_2590_, 3, v___x_2585_);
lean_ctor_set(v_reuseFailAlloc_2590_, 4, v___x_2587_);
v___x_2589_ = v_reuseFailAlloc_2590_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
return v___x_2589_;
}
}
}
}
}
}
else
{
lean_object* v_k_2603_; lean_object* v_v_2604_; lean_object* v___x_2605_; lean_object* v___x_2607_; 
v_k_2603_ = lean_ctor_get(v___x_2469_, 0);
lean_inc(v_k_2603_);
v_v_2604_ = lean_ctor_get(v___x_2469_, 1);
lean_inc(v_v_2604_);
lean_dec_ref(v___x_2469_);
v___x_2605_ = lean_unsigned_to_nat(2u);
if (v_isShared_2468_ == 0)
{
lean_ctor_set(v___x_2467_, 4, v_r_2317_);
lean_ctor_set(v___x_2467_, 3, v_l_2142_);
lean_ctor_set(v___x_2467_, 2, v_v_2604_);
lean_ctor_set(v___x_2467_, 1, v_k_2603_);
lean_ctor_set(v___x_2467_, 0, v___x_2605_);
v___x_2607_ = v___x_2467_;
goto v_reusejp_2606_;
}
else
{
lean_object* v_reuseFailAlloc_2608_; 
v_reuseFailAlloc_2608_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2608_, 0, v___x_2605_);
lean_ctor_set(v_reuseFailAlloc_2608_, 1, v_k_2603_);
lean_ctor_set(v_reuseFailAlloc_2608_, 2, v_v_2604_);
lean_ctor_set(v_reuseFailAlloc_2608_, 3, v_l_2142_);
lean_ctor_set(v_reuseFailAlloc_2608_, 4, v_r_2317_);
v___x_2607_ = v_reuseFailAlloc_2608_;
goto v_reusejp_2606_;
}
v_reusejp_2606_:
{
return v___x_2607_;
}
}
}
}
}
}
}
else
{
return v_l_2142_;
}
}
else
{
return v_r_2143_;
}
}
case 2:
{
lean_object* v_impl_2615_; lean_object* v___x_2616_; 
v_impl_2615_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___redArg(v_k_2138_, v_r_2143_);
v___x_2616_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_impl_2615_))
{
if (!lean_is_scalar(v_l_2142_))
{
lean_object* v_size_2617_; lean_object* v_size_2618_; lean_object* v_k_2619_; lean_object* v_v_2620_; lean_object* v_l_2621_; lean_object* v_r_2622_; lean_object* v___x_2623_; lean_object* v___x_2624_; uint8_t v___x_2625_; 
v_size_2617_ = lean_ctor_get(v_impl_2615_, 0);
v_size_2618_ = lean_ctor_get(v_l_2142_, 0);
v_k_2619_ = lean_ctor_get(v_l_2142_, 1);
v_v_2620_ = lean_ctor_get(v_l_2142_, 2);
v_l_2621_ = lean_ctor_get(v_l_2142_, 3);
v_r_2622_ = lean_ctor_get(v_l_2142_, 4);
lean_inc(v_r_2622_);
v___x_2623_ = lean_unsigned_to_nat(3u);
v___x_2624_ = lean_nat_mul(v___x_2623_, v_size_2617_);
v___x_2625_ = lean_nat_dec_lt(v___x_2624_, v_size_2618_);
lean_dec(v___x_2624_);
if (v___x_2625_ == 0)
{
lean_object* v___x_2626_; lean_object* v___x_2627_; lean_object* v___x_2629_; 
lean_dec(v_r_2622_);
v___x_2626_ = lean_nat_add(v___x_2616_, v_size_2618_);
v___x_2627_ = lean_nat_add(v___x_2626_, v_size_2617_);
lean_dec(v___x_2626_);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v_impl_2615_);
lean_ctor_set(v___x_2145_, 0, v___x_2627_);
v___x_2629_ = v___x_2145_;
goto v_reusejp_2628_;
}
else
{
lean_object* v_reuseFailAlloc_2630_; 
v_reuseFailAlloc_2630_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2630_, 0, v___x_2627_);
lean_ctor_set(v_reuseFailAlloc_2630_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2630_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2630_, 3, v_l_2142_);
lean_ctor_set(v_reuseFailAlloc_2630_, 4, v_impl_2615_);
v___x_2629_ = v_reuseFailAlloc_2630_;
goto v_reusejp_2628_;
}
v_reusejp_2628_:
{
return v___x_2629_;
}
}
else
{
lean_object* v___x_2632_; uint8_t v_isShared_2633_; uint8_t v_isSharedCheck_2687_; 
lean_inc(v_l_2621_);
lean_inc(v_v_2620_);
lean_inc(v_k_2619_);
lean_inc(v_size_2618_);
v_isSharedCheck_2687_ = !lean_is_exclusive(v_l_2142_);
if (v_isSharedCheck_2687_ == 0)
{
lean_object* v_unused_2688_; lean_object* v_unused_2689_; lean_object* v_unused_2690_; lean_object* v_unused_2691_; lean_object* v_unused_2692_; 
v_unused_2688_ = lean_ctor_get(v_l_2142_, 4);
lean_dec(v_unused_2688_);
v_unused_2689_ = lean_ctor_get(v_l_2142_, 3);
lean_dec(v_unused_2689_);
v_unused_2690_ = lean_ctor_get(v_l_2142_, 2);
lean_dec(v_unused_2690_);
v_unused_2691_ = lean_ctor_get(v_l_2142_, 1);
lean_dec(v_unused_2691_);
v_unused_2692_ = lean_ctor_get(v_l_2142_, 0);
lean_dec(v_unused_2692_);
v___x_2632_ = v_l_2142_;
v_isShared_2633_ = v_isSharedCheck_2687_;
goto v_resetjp_2631_;
}
else
{
lean_dec(v_l_2142_);
v___x_2632_ = lean_box(0);
v_isShared_2633_ = v_isSharedCheck_2687_;
goto v_resetjp_2631_;
}
v_resetjp_2631_:
{
lean_object* v_size_2634_; lean_object* v_size_2635_; lean_object* v_k_2636_; lean_object* v_v_2637_; lean_object* v_l_2638_; lean_object* v_r_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; uint8_t v___x_2642_; 
v_size_2634_ = lean_ctor_get(v_l_2621_, 0);
v_size_2635_ = lean_ctor_get(v_r_2622_, 0);
v_k_2636_ = lean_ctor_get(v_r_2622_, 1);
v_v_2637_ = lean_ctor_get(v_r_2622_, 2);
v_l_2638_ = lean_ctor_get(v_r_2622_, 3);
v_r_2639_ = lean_ctor_get(v_r_2622_, 4);
v___x_2640_ = lean_unsigned_to_nat(2u);
v___x_2641_ = lean_nat_mul(v___x_2640_, v_size_2634_);
v___x_2642_ = lean_nat_dec_lt(v_size_2635_, v___x_2641_);
lean_dec(v___x_2641_);
if (v___x_2642_ == 0)
{
lean_object* v___x_2644_; uint8_t v_isShared_2645_; uint8_t v_isSharedCheck_2671_; 
lean_inc(v_r_2639_);
lean_inc(v_l_2638_);
lean_inc(v_v_2637_);
lean_inc(v_k_2636_);
v_isSharedCheck_2671_ = !lean_is_exclusive(v_r_2622_);
if (v_isSharedCheck_2671_ == 0)
{
lean_object* v_unused_2672_; lean_object* v_unused_2673_; lean_object* v_unused_2674_; lean_object* v_unused_2675_; lean_object* v_unused_2676_; 
v_unused_2672_ = lean_ctor_get(v_r_2622_, 4);
lean_dec(v_unused_2672_);
v_unused_2673_ = lean_ctor_get(v_r_2622_, 3);
lean_dec(v_unused_2673_);
v_unused_2674_ = lean_ctor_get(v_r_2622_, 2);
lean_dec(v_unused_2674_);
v_unused_2675_ = lean_ctor_get(v_r_2622_, 1);
lean_dec(v_unused_2675_);
v_unused_2676_ = lean_ctor_get(v_r_2622_, 0);
lean_dec(v_unused_2676_);
v___x_2644_ = v_r_2622_;
v_isShared_2645_ = v_isSharedCheck_2671_;
goto v_resetjp_2643_;
}
else
{
lean_dec(v_r_2622_);
v___x_2644_ = lean_box(0);
v_isShared_2645_ = v_isSharedCheck_2671_;
goto v_resetjp_2643_;
}
v_resetjp_2643_:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; lean_object* v___x_2659_; lean_object* v___y_2661_; 
v___x_2646_ = lean_nat_add(v___x_2616_, v_size_2618_);
lean_dec(v_size_2618_);
v___x_2647_ = lean_nat_add(v___x_2646_, v_size_2617_);
lean_dec(v___x_2646_);
v___x_2659_ = lean_nat_add(v___x_2616_, v_size_2634_);
if (!lean_is_scalar(v_l_2638_))
{
lean_object* v_size_2669_; 
v_size_2669_ = lean_ctor_get(v_l_2638_, 0);
lean_inc(v_size_2669_);
v___y_2661_ = v_size_2669_;
goto v___jp_2660_;
}
else
{
lean_object* v___x_2670_; 
v___x_2670_ = lean_unsigned_to_nat(0u);
v___y_2661_ = v___x_2670_;
goto v___jp_2660_;
}
v___jp_2648_:
{
lean_object* v___x_2652_; lean_object* v___x_2654_; 
v___x_2652_ = lean_nat_add(v___y_2649_, v___y_2651_);
lean_dec(v___y_2651_);
lean_dec(v___y_2649_);
if (v_isShared_2645_ == 0)
{
lean_ctor_set(v___x_2644_, 4, v_impl_2615_);
lean_ctor_set(v___x_2644_, 3, v_r_2639_);
lean_ctor_set(v___x_2644_, 2, v_v_2141_);
lean_ctor_set(v___x_2644_, 1, v_k_2140_);
lean_ctor_set(v___x_2644_, 0, v___x_2652_);
v___x_2654_ = v___x_2644_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2658_; 
v_reuseFailAlloc_2658_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2658_, 0, v___x_2652_);
lean_ctor_set(v_reuseFailAlloc_2658_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2658_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2658_, 3, v_r_2639_);
lean_ctor_set(v_reuseFailAlloc_2658_, 4, v_impl_2615_);
v___x_2654_ = v_reuseFailAlloc_2658_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
lean_object* v___x_2656_; 
if (v_isShared_2633_ == 0)
{
lean_ctor_set(v___x_2632_, 4, v___x_2654_);
lean_ctor_set(v___x_2632_, 3, v___y_2650_);
lean_ctor_set(v___x_2632_, 2, v_v_2637_);
lean_ctor_set(v___x_2632_, 1, v_k_2636_);
lean_ctor_set(v___x_2632_, 0, v___x_2647_);
v___x_2656_ = v___x_2632_;
goto v_reusejp_2655_;
}
else
{
lean_object* v_reuseFailAlloc_2657_; 
v_reuseFailAlloc_2657_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2657_, 0, v___x_2647_);
lean_ctor_set(v_reuseFailAlloc_2657_, 1, v_k_2636_);
lean_ctor_set(v_reuseFailAlloc_2657_, 2, v_v_2637_);
lean_ctor_set(v_reuseFailAlloc_2657_, 3, v___y_2650_);
lean_ctor_set(v_reuseFailAlloc_2657_, 4, v___x_2654_);
v___x_2656_ = v_reuseFailAlloc_2657_;
goto v_reusejp_2655_;
}
v_reusejp_2655_:
{
return v___x_2656_;
}
}
}
v___jp_2660_:
{
lean_object* v___x_2662_; lean_object* v___x_2664_; 
v___x_2662_ = lean_nat_add(v___x_2659_, v___y_2661_);
lean_dec(v___y_2661_);
lean_dec(v___x_2659_);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v_l_2638_);
lean_ctor_set(v___x_2145_, 3, v_l_2621_);
lean_ctor_set(v___x_2145_, 2, v_v_2620_);
lean_ctor_set(v___x_2145_, 1, v_k_2619_);
lean_ctor_set(v___x_2145_, 0, v___x_2662_);
v___x_2664_ = v___x_2145_;
goto v_reusejp_2663_;
}
else
{
lean_object* v_reuseFailAlloc_2668_; 
v_reuseFailAlloc_2668_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2668_, 0, v___x_2662_);
lean_ctor_set(v_reuseFailAlloc_2668_, 1, v_k_2619_);
lean_ctor_set(v_reuseFailAlloc_2668_, 2, v_v_2620_);
lean_ctor_set(v_reuseFailAlloc_2668_, 3, v_l_2621_);
lean_ctor_set(v_reuseFailAlloc_2668_, 4, v_l_2638_);
v___x_2664_ = v_reuseFailAlloc_2668_;
goto v_reusejp_2663_;
}
v_reusejp_2663_:
{
lean_object* v___x_2665_; 
v___x_2665_ = lean_nat_add(v___x_2616_, v_size_2617_);
if (!lean_is_scalar(v_r_2639_))
{
lean_object* v_size_2666_; 
v_size_2666_ = lean_ctor_get(v_r_2639_, 0);
lean_inc(v_size_2666_);
v___y_2649_ = v___x_2665_;
v___y_2650_ = v___x_2664_;
v___y_2651_ = v_size_2666_;
goto v___jp_2648_;
}
else
{
lean_object* v___x_2667_; 
v___x_2667_ = lean_unsigned_to_nat(0u);
v___y_2649_ = v___x_2665_;
v___y_2650_ = v___x_2664_;
v___y_2651_ = v___x_2667_;
goto v___jp_2648_;
}
}
}
}
}
else
{
lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2682_; 
v___x_2677_ = lean_nat_add(v___x_2616_, v_size_2618_);
lean_dec(v_size_2618_);
v___x_2678_ = lean_nat_add(v___x_2677_, v_size_2617_);
lean_dec(v___x_2677_);
v___x_2679_ = lean_nat_add(v___x_2616_, v_size_2617_);
v___x_2680_ = lean_nat_add(v___x_2679_, v_size_2635_);
lean_dec(v___x_2679_);
if (v_isShared_2633_ == 0)
{
lean_ctor_set(v___x_2632_, 4, v_impl_2615_);
lean_ctor_set(v___x_2632_, 3, v_r_2622_);
lean_ctor_set(v___x_2632_, 2, v_v_2141_);
lean_ctor_set(v___x_2632_, 1, v_k_2140_);
lean_ctor_set(v___x_2632_, 0, v___x_2680_);
v___x_2682_ = v___x_2632_;
goto v_reusejp_2681_;
}
else
{
lean_object* v_reuseFailAlloc_2686_; 
v_reuseFailAlloc_2686_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2686_, 0, v___x_2680_);
lean_ctor_set(v_reuseFailAlloc_2686_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2686_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2686_, 3, v_r_2622_);
lean_ctor_set(v_reuseFailAlloc_2686_, 4, v_impl_2615_);
v___x_2682_ = v_reuseFailAlloc_2686_;
goto v_reusejp_2681_;
}
v_reusejp_2681_:
{
lean_object* v___x_2684_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v___x_2682_);
lean_ctor_set(v___x_2145_, 3, v_l_2621_);
lean_ctor_set(v___x_2145_, 2, v_v_2620_);
lean_ctor_set(v___x_2145_, 1, v_k_2619_);
lean_ctor_set(v___x_2145_, 0, v___x_2678_);
v___x_2684_ = v___x_2145_;
goto v_reusejp_2683_;
}
else
{
lean_object* v_reuseFailAlloc_2685_; 
v_reuseFailAlloc_2685_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2685_, 0, v___x_2678_);
lean_ctor_set(v_reuseFailAlloc_2685_, 1, v_k_2619_);
lean_ctor_set(v_reuseFailAlloc_2685_, 2, v_v_2620_);
lean_ctor_set(v_reuseFailAlloc_2685_, 3, v_l_2621_);
lean_ctor_set(v_reuseFailAlloc_2685_, 4, v___x_2682_);
v___x_2684_ = v_reuseFailAlloc_2685_;
goto v_reusejp_2683_;
}
v_reusejp_2683_:
{
return v___x_2684_;
}
}
}
}
}
}
else
{
lean_object* v_size_2693_; lean_object* v___x_2694_; lean_object* v___x_2696_; 
v_size_2693_ = lean_ctor_get(v_impl_2615_, 0);
v___x_2694_ = lean_nat_add(v___x_2616_, v_size_2693_);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v_impl_2615_);
lean_ctor_set(v___x_2145_, 0, v___x_2694_);
v___x_2696_ = v___x_2145_;
goto v_reusejp_2695_;
}
else
{
lean_object* v_reuseFailAlloc_2697_; 
v_reuseFailAlloc_2697_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2697_, 0, v___x_2694_);
lean_ctor_set(v_reuseFailAlloc_2697_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2697_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2697_, 3, v_l_2142_);
lean_ctor_set(v_reuseFailAlloc_2697_, 4, v_impl_2615_);
v___x_2696_ = v_reuseFailAlloc_2697_;
goto v_reusejp_2695_;
}
v_reusejp_2695_:
{
return v___x_2696_;
}
}
}
else
{
if (!lean_is_scalar(v_l_2142_))
{
lean_object* v_l_2698_; 
v_l_2698_ = lean_ctor_get(v_l_2142_, 3);
if (!lean_is_scalar(v_l_2698_))
{
lean_object* v_r_2699_; 
lean_inc_ref(v_l_2698_);
v_r_2699_ = lean_ctor_get(v_l_2142_, 4);
lean_inc(v_r_2699_);
if (!lean_is_scalar(v_r_2699_))
{
lean_object* v_size_2700_; lean_object* v_k_2701_; lean_object* v_v_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2715_; 
v_size_2700_ = lean_ctor_get(v_l_2142_, 0);
v_k_2701_ = lean_ctor_get(v_l_2142_, 1);
v_v_2702_ = lean_ctor_get(v_l_2142_, 2);
v_isSharedCheck_2715_ = !lean_is_exclusive(v_l_2142_);
if (v_isSharedCheck_2715_ == 0)
{
lean_object* v_unused_2716_; lean_object* v_unused_2717_; 
v_unused_2716_ = lean_ctor_get(v_l_2142_, 4);
lean_dec(v_unused_2716_);
v_unused_2717_ = lean_ctor_get(v_l_2142_, 3);
lean_dec(v_unused_2717_);
v___x_2704_ = v_l_2142_;
v_isShared_2705_ = v_isSharedCheck_2715_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_v_2702_);
lean_inc(v_k_2701_);
lean_inc(v_size_2700_);
lean_dec(v_l_2142_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2715_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v_size_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2710_; 
v_size_2706_ = lean_ctor_get(v_r_2699_, 0);
v___x_2707_ = lean_nat_add(v___x_2616_, v_size_2700_);
lean_dec(v_size_2700_);
v___x_2708_ = lean_nat_add(v___x_2616_, v_size_2706_);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 4, v_impl_2615_);
lean_ctor_set(v___x_2704_, 3, v_r_2699_);
lean_ctor_set(v___x_2704_, 2, v_v_2141_);
lean_ctor_set(v___x_2704_, 1, v_k_2140_);
lean_ctor_set(v___x_2704_, 0, v___x_2708_);
v___x_2710_ = v___x_2704_;
goto v_reusejp_2709_;
}
else
{
lean_object* v_reuseFailAlloc_2714_; 
v_reuseFailAlloc_2714_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2714_, 0, v___x_2708_);
lean_ctor_set(v_reuseFailAlloc_2714_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2714_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2714_, 3, v_r_2699_);
lean_ctor_set(v_reuseFailAlloc_2714_, 4, v_impl_2615_);
v___x_2710_ = v_reuseFailAlloc_2714_;
goto v_reusejp_2709_;
}
v_reusejp_2709_:
{
lean_object* v___x_2712_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v___x_2710_);
lean_ctor_set(v___x_2145_, 3, v_l_2698_);
lean_ctor_set(v___x_2145_, 2, v_v_2702_);
lean_ctor_set(v___x_2145_, 1, v_k_2701_);
lean_ctor_set(v___x_2145_, 0, v___x_2707_);
v___x_2712_ = v___x_2145_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v___x_2707_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v_k_2701_);
lean_ctor_set(v_reuseFailAlloc_2713_, 2, v_v_2702_);
lean_ctor_set(v_reuseFailAlloc_2713_, 3, v_l_2698_);
lean_ctor_set(v_reuseFailAlloc_2713_, 4, v___x_2710_);
v___x_2712_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
return v___x_2712_;
}
}
}
}
else
{
lean_object* v_k_2718_; lean_object* v_v_2719_; lean_object* v___x_2721_; uint8_t v_isShared_2722_; uint8_t v_isSharedCheck_2730_; 
v_k_2718_ = lean_ctor_get(v_l_2142_, 1);
v_v_2719_ = lean_ctor_get(v_l_2142_, 2);
v_isSharedCheck_2730_ = !lean_is_exclusive(v_l_2142_);
if (v_isSharedCheck_2730_ == 0)
{
lean_object* v_unused_2731_; lean_object* v_unused_2732_; lean_object* v_unused_2733_; 
v_unused_2731_ = lean_ctor_get(v_l_2142_, 4);
lean_dec(v_unused_2731_);
v_unused_2732_ = lean_ctor_get(v_l_2142_, 3);
lean_dec(v_unused_2732_);
v_unused_2733_ = lean_ctor_get(v_l_2142_, 0);
lean_dec(v_unused_2733_);
v___x_2721_ = v_l_2142_;
v_isShared_2722_ = v_isSharedCheck_2730_;
goto v_resetjp_2720_;
}
else
{
lean_inc(v_v_2719_);
lean_inc(v_k_2718_);
lean_dec(v_l_2142_);
v___x_2721_ = lean_box(0);
v_isShared_2722_ = v_isSharedCheck_2730_;
goto v_resetjp_2720_;
}
v_resetjp_2720_:
{
lean_object* v___x_2723_; lean_object* v___x_2725_; 
v___x_2723_ = lean_unsigned_to_nat(3u);
if (v_isShared_2722_ == 0)
{
lean_ctor_set(v___x_2721_, 3, v_r_2699_);
lean_ctor_set(v___x_2721_, 2, v_v_2141_);
lean_ctor_set(v___x_2721_, 1, v_k_2140_);
lean_ctor_set(v___x_2721_, 0, v___x_2616_);
v___x_2725_ = v___x_2721_;
goto v_reusejp_2724_;
}
else
{
lean_object* v_reuseFailAlloc_2729_; 
v_reuseFailAlloc_2729_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2729_, 0, v___x_2616_);
lean_ctor_set(v_reuseFailAlloc_2729_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2729_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2729_, 3, v_r_2699_);
lean_ctor_set(v_reuseFailAlloc_2729_, 4, v_r_2699_);
v___x_2725_ = v_reuseFailAlloc_2729_;
goto v_reusejp_2724_;
}
v_reusejp_2724_:
{
lean_object* v___x_2727_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v___x_2725_);
lean_ctor_set(v___x_2145_, 3, v_l_2698_);
lean_ctor_set(v___x_2145_, 2, v_v_2719_);
lean_ctor_set(v___x_2145_, 1, v_k_2718_);
lean_ctor_set(v___x_2145_, 0, v___x_2723_);
v___x_2727_ = v___x_2145_;
goto v_reusejp_2726_;
}
else
{
lean_object* v_reuseFailAlloc_2728_; 
v_reuseFailAlloc_2728_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2728_, 0, v___x_2723_);
lean_ctor_set(v_reuseFailAlloc_2728_, 1, v_k_2718_);
lean_ctor_set(v_reuseFailAlloc_2728_, 2, v_v_2719_);
lean_ctor_set(v_reuseFailAlloc_2728_, 3, v_l_2698_);
lean_ctor_set(v_reuseFailAlloc_2728_, 4, v___x_2725_);
v___x_2727_ = v_reuseFailAlloc_2728_;
goto v_reusejp_2726_;
}
v_reusejp_2726_:
{
return v___x_2727_;
}
}
}
}
}
else
{
lean_object* v_r_2734_; 
v_r_2734_ = lean_ctor_get(v_l_2142_, 4);
lean_inc(v_r_2734_);
if (!lean_is_scalar(v_r_2734_))
{
lean_object* v_k_2735_; lean_object* v_v_2736_; lean_object* v___x_2738_; uint8_t v_isShared_2739_; uint8_t v_isSharedCheck_2759_; 
lean_inc(v_l_2698_);
v_k_2735_ = lean_ctor_get(v_l_2142_, 1);
v_v_2736_ = lean_ctor_get(v_l_2142_, 2);
v_isSharedCheck_2759_ = !lean_is_exclusive(v_l_2142_);
if (v_isSharedCheck_2759_ == 0)
{
lean_object* v_unused_2760_; lean_object* v_unused_2761_; lean_object* v_unused_2762_; 
v_unused_2760_ = lean_ctor_get(v_l_2142_, 4);
lean_dec(v_unused_2760_);
v_unused_2761_ = lean_ctor_get(v_l_2142_, 3);
lean_dec(v_unused_2761_);
v_unused_2762_ = lean_ctor_get(v_l_2142_, 0);
lean_dec(v_unused_2762_);
v___x_2738_ = v_l_2142_;
v_isShared_2739_ = v_isSharedCheck_2759_;
goto v_resetjp_2737_;
}
else
{
lean_inc(v_v_2736_);
lean_inc(v_k_2735_);
lean_dec(v_l_2142_);
v___x_2738_ = lean_box(0);
v_isShared_2739_ = v_isSharedCheck_2759_;
goto v_resetjp_2737_;
}
v_resetjp_2737_:
{
lean_object* v_k_2740_; lean_object* v_v_2741_; lean_object* v___x_2743_; uint8_t v_isShared_2744_; uint8_t v_isSharedCheck_2755_; 
v_k_2740_ = lean_ctor_get(v_r_2734_, 1);
v_v_2741_ = lean_ctor_get(v_r_2734_, 2);
v_isSharedCheck_2755_ = !lean_is_exclusive(v_r_2734_);
if (v_isSharedCheck_2755_ == 0)
{
lean_object* v_unused_2756_; lean_object* v_unused_2757_; lean_object* v_unused_2758_; 
v_unused_2756_ = lean_ctor_get(v_r_2734_, 4);
lean_dec(v_unused_2756_);
v_unused_2757_ = lean_ctor_get(v_r_2734_, 3);
lean_dec(v_unused_2757_);
v_unused_2758_ = lean_ctor_get(v_r_2734_, 0);
lean_dec(v_unused_2758_);
v___x_2743_ = v_r_2734_;
v_isShared_2744_ = v_isSharedCheck_2755_;
goto v_resetjp_2742_;
}
else
{
lean_inc(v_v_2741_);
lean_inc(v_k_2740_);
lean_dec(v_r_2734_);
v___x_2743_ = lean_box(0);
v_isShared_2744_ = v_isSharedCheck_2755_;
goto v_resetjp_2742_;
}
v_resetjp_2742_:
{
lean_object* v___x_2745_; lean_object* v___x_2747_; 
v___x_2745_ = lean_unsigned_to_nat(3u);
if (v_isShared_2744_ == 0)
{
lean_ctor_set(v___x_2743_, 4, v_l_2698_);
lean_ctor_set(v___x_2743_, 3, v_l_2698_);
lean_ctor_set(v___x_2743_, 2, v_v_2736_);
lean_ctor_set(v___x_2743_, 1, v_k_2735_);
lean_ctor_set(v___x_2743_, 0, v___x_2616_);
v___x_2747_ = v___x_2743_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2754_; 
v_reuseFailAlloc_2754_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2754_, 0, v___x_2616_);
lean_ctor_set(v_reuseFailAlloc_2754_, 1, v_k_2735_);
lean_ctor_set(v_reuseFailAlloc_2754_, 2, v_v_2736_);
lean_ctor_set(v_reuseFailAlloc_2754_, 3, v_l_2698_);
lean_ctor_set(v_reuseFailAlloc_2754_, 4, v_l_2698_);
v___x_2747_ = v_reuseFailAlloc_2754_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
lean_object* v___x_2749_; 
if (v_isShared_2739_ == 0)
{
lean_ctor_set(v___x_2738_, 4, v_l_2698_);
lean_ctor_set(v___x_2738_, 2, v_v_2141_);
lean_ctor_set(v___x_2738_, 1, v_k_2140_);
lean_ctor_set(v___x_2738_, 0, v___x_2616_);
v___x_2749_ = v___x_2738_;
goto v_reusejp_2748_;
}
else
{
lean_object* v_reuseFailAlloc_2753_; 
v_reuseFailAlloc_2753_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2753_, 0, v___x_2616_);
lean_ctor_set(v_reuseFailAlloc_2753_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2753_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2753_, 3, v_l_2698_);
lean_ctor_set(v_reuseFailAlloc_2753_, 4, v_l_2698_);
v___x_2749_ = v_reuseFailAlloc_2753_;
goto v_reusejp_2748_;
}
v_reusejp_2748_:
{
lean_object* v___x_2751_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v___x_2749_);
lean_ctor_set(v___x_2145_, 3, v___x_2747_);
lean_ctor_set(v___x_2145_, 2, v_v_2741_);
lean_ctor_set(v___x_2145_, 1, v_k_2740_);
lean_ctor_set(v___x_2145_, 0, v___x_2745_);
v___x_2751_ = v___x_2145_;
goto v_reusejp_2750_;
}
else
{
lean_object* v_reuseFailAlloc_2752_; 
v_reuseFailAlloc_2752_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2752_, 0, v___x_2745_);
lean_ctor_set(v_reuseFailAlloc_2752_, 1, v_k_2740_);
lean_ctor_set(v_reuseFailAlloc_2752_, 2, v_v_2741_);
lean_ctor_set(v_reuseFailAlloc_2752_, 3, v___x_2747_);
lean_ctor_set(v_reuseFailAlloc_2752_, 4, v___x_2749_);
v___x_2751_ = v_reuseFailAlloc_2752_;
goto v_reusejp_2750_;
}
v_reusejp_2750_:
{
return v___x_2751_;
}
}
}
}
}
}
else
{
lean_object* v___x_2763_; lean_object* v___x_2765_; 
v___x_2763_ = lean_unsigned_to_nat(2u);
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v_r_2734_);
lean_ctor_set(v___x_2145_, 0, v___x_2763_);
v___x_2765_ = v___x_2145_;
goto v_reusejp_2764_;
}
else
{
lean_object* v_reuseFailAlloc_2766_; 
v_reuseFailAlloc_2766_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2766_, 0, v___x_2763_);
lean_ctor_set(v_reuseFailAlloc_2766_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2766_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2766_, 3, v_l_2142_);
lean_ctor_set(v_reuseFailAlloc_2766_, 4, v_r_2734_);
v___x_2765_ = v_reuseFailAlloc_2766_;
goto v_reusejp_2764_;
}
v_reusejp_2764_:
{
return v___x_2765_;
}
}
}
}
else
{
lean_object* v___x_2768_; 
if (v_isShared_2146_ == 0)
{
lean_ctor_set(v___x_2145_, 4, v_l_2142_);
lean_ctor_set(v___x_2145_, 0, v___x_2616_);
v___x_2768_ = v___x_2145_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2769_; 
v_reuseFailAlloc_2769_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2769_, 0, v___x_2616_);
lean_ctor_set(v_reuseFailAlloc_2769_, 1, v_k_2140_);
lean_ctor_set(v_reuseFailAlloc_2769_, 2, v_v_2141_);
lean_ctor_set(v_reuseFailAlloc_2769_, 3, v_l_2142_);
lean_ctor_set(v_reuseFailAlloc_2769_, 4, v_l_2142_);
v___x_2768_ = v_reuseFailAlloc_2769_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
return v___x_2768_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
return v_t_2139_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___redArg___boxed(lean_object* v_k_2772_, lean_object* v_t_2773_){
_start:
{
lean_object* v_res_2774_; 
v_res_2774_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___redArg(v_k_2772_, v_t_2773_);
lean_dec(v_k_2772_);
return v_res_2774_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr(lean_object* v_ext_2775_, lean_object* v_declName_2776_, lean_object* v_a_2777_, lean_object* v_a_2778_){
_start:
{
lean_object* v___x_2780_; lean_object* v___x_2781_; lean_object* v_ext_2782_; lean_object* v_toEnvExtension_2783_; lean_object* v_env_2784_; lean_object* v_asyncMode_2785_; uint8_t v___x_2786_; lean_object* v___x_2787_; lean_object* v_funCC_2788_; lean_object* v___y_2790_; uint8_t v___x_2816_; 
v___x_2780_ = l_Lean_Meta_Grind_instInhabitedExtensionState_default;
v___x_2781_ = lean_st_ref_get(v_a_2778_);
v_ext_2782_ = lean_ctor_get(v_ext_2775_, 1);
v_toEnvExtension_2783_ = lean_ctor_get(v_ext_2782_, 0);
v_env_2784_ = lean_ctor_get(v___x_2781_, 0);
lean_inc_ref(v_env_2784_);
lean_dec(v___x_2781_);
v_asyncMode_2785_ = lean_ctor_get(v_toEnvExtension_2783_, 2);
v___x_2786_ = 0;
v___x_2787_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2780_, v_ext_2775_, v_env_2784_, v_asyncMode_2785_, v___x_2786_);
lean_dec_ref(v_env_2784_);
v_funCC_2788_ = lean_ctor_get(v___x_2787_, 2);
lean_inc(v_funCC_2788_);
lean_dec(v___x_2787_);
v___x_2816_ = l_Lean_NameSet_contains(v_funCC_2788_, v_declName_2776_);
if (v___x_2816_ == 0)
{
lean_object* v___y_2817_; uint8_t v___y_2818_; 
lean_inc(v_declName_2776_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_throwNotMarkedWithGrindAttribute___redArg(v_declName_2776_, v_a_2777_, v_a_2778_);
v___y_2817_ = _res.v0;
v___y_2818_ = _res.v1;
}
if (v___y_2818_ == 0)
{
lean_dec(v___y_2817_);
v___y_2790_ = v_a_2778_;
goto v___jp_2789_;
}
else
{
lean_dec(v_funCC_2788_);
lean_dec(v_declName_2776_);
lean_dec_ref(v_ext_2775_);
struct lean_results_1 _res = {v___y_2817_, v___y_2818_};
return _res;
}
}
else
{
v___y_2790_ = v_a_2778_;
goto v___jp_2789_;
}
v___jp_2789_:
{
lean_object* v___x_2791_; lean_object* v___f_2792_; lean_object* v___x_2793_; lean_object* v_env_2794_; lean_object* v_nextMacroScope_2795_; lean_object* v_ngen_2796_; lean_object* v_auxDeclNGen_2797_; lean_object* v_traceState_2798_; lean_object* v_recordedDeps_2799_; lean_object* v_messages_2800_; lean_object* v_infoState_2801_; lean_object* v_snapshotTasks_2802_; lean_object* v___x_2804_; uint8_t v_isShared_2805_; uint8_t v_isSharedCheck_2814_; 
v___x_2791_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___redArg(v_declName_2776_, v_funCC_2788_);
lean_dec(v_declName_2776_);
v___f_2792_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr___lam__0), 2, 1);
lean_closure_set(v___f_2792_, 0, v___x_2791_);
v___x_2793_ = lean_st_ref_take(v___y_2790_);
v_env_2794_ = lean_ctor_get(v___x_2793_, 0);
v_nextMacroScope_2795_ = lean_ctor_get(v___x_2793_, 1);
v_ngen_2796_ = lean_ctor_get(v___x_2793_, 2);
v_auxDeclNGen_2797_ = lean_ctor_get(v___x_2793_, 3);
v_traceState_2798_ = lean_ctor_get(v___x_2793_, 4);
v_recordedDeps_2799_ = lean_ctor_get(v___x_2793_, 6);
v_messages_2800_ = lean_ctor_get(v___x_2793_, 7);
v_infoState_2801_ = lean_ctor_get(v___x_2793_, 8);
v_snapshotTasks_2802_ = lean_ctor_get(v___x_2793_, 9);
v_isSharedCheck_2814_ = !lean_is_exclusive(v___x_2793_);
if (v_isSharedCheck_2814_ == 0)
{
lean_object* v_unused_2815_; 
v_unused_2815_ = lean_ctor_get(v___x_2793_, 5);
lean_dec(v_unused_2815_);
v___x_2804_ = v___x_2793_;
v_isShared_2805_ = v_isSharedCheck_2814_;
goto v_resetjp_2803_;
}
else
{
lean_inc(v_snapshotTasks_2802_);
lean_inc(v_infoState_2801_);
lean_inc(v_messages_2800_);
lean_inc(v_recordedDeps_2799_);
lean_inc(v_traceState_2798_);
lean_inc(v_auxDeclNGen_2797_);
lean_inc(v_ngen_2796_);
lean_inc(v_nextMacroScope_2795_);
lean_inc(v_env_2794_);
lean_dec(v___x_2793_);
v___x_2804_ = lean_box(0);
v_isShared_2805_ = v_isSharedCheck_2814_;
goto v_resetjp_2803_;
}
v_resetjp_2803_:
{
lean_object* v___x_2806_; lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2810_; 
v___x_2806_ = lean_box(0);
v___x_2807_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v_ext_2775_, v_env_2794_, v___f_2792_);
v___x_2808_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1);
if (v_isShared_2805_ == 0)
{
lean_ctor_set(v___x_2804_, 5, v___x_2808_);
lean_ctor_set(v___x_2804_, 0, v___x_2807_);
v___x_2810_ = v___x_2804_;
goto v_reusejp_2809_;
}
else
{
lean_object* v_reuseFailAlloc_2813_; 
v_reuseFailAlloc_2813_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2813_, 0, v___x_2807_);
lean_ctor_set(v_reuseFailAlloc_2813_, 1, v_nextMacroScope_2795_);
lean_ctor_set(v_reuseFailAlloc_2813_, 2, v_ngen_2796_);
lean_ctor_set(v_reuseFailAlloc_2813_, 3, v_auxDeclNGen_2797_);
lean_ctor_set(v_reuseFailAlloc_2813_, 4, v_traceState_2798_);
lean_ctor_set(v_reuseFailAlloc_2813_, 5, v___x_2808_);
lean_ctor_set(v_reuseFailAlloc_2813_, 6, v_recordedDeps_2799_);
lean_ctor_set(v_reuseFailAlloc_2813_, 7, v_messages_2800_);
lean_ctor_set(v_reuseFailAlloc_2813_, 8, v_infoState_2801_);
lean_ctor_set(v_reuseFailAlloc_2813_, 9, v_snapshotTasks_2802_);
v___x_2810_ = v_reuseFailAlloc_2813_;
goto v_reusejp_2809_;
}
v_reusejp_2809_:
{
lean_object* v___x_2811_; uint8_t v_tag_2812_; 
v___x_2811_ = lean_st_ref_put(v___y_2790_, v___x_2810_);
v_tag_2812_ = 0;
struct lean_results_1 _res = {v___x_2806_, v_tag_2812_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr___boxed(lean_object* v_ext_2819_, lean_object* v_declName_2820_, lean_object* v_a_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_){
_start:
{
lean_object* v_res_2824_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr(v_ext_2819_, v_declName_2820_, v_a_2821_, v_a_2822_);
v_res_2824_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2824_, 0, _res.v0);
}
lean_dec(v_a_2822_);
lean_dec_ref(v_a_2821_);
return v_res_2824_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0(lean_object* v_00_u03b2_2825_, lean_object* v_k_2826_, lean_object* v_t_2827_, lean_object* v_h_2828_){
_start:
{
lean_object* v___x_2829_; 
v___x_2829_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___redArg(v_k_2826_, v_t_2827_);
return v___x_2829_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0___boxed(lean_object* v_00_u03b2_2830_, lean_object* v_k_2831_, lean_object* v_t_2832_, lean_object* v_h_2833_){
_start:
{
lean_object* v_res_2834_; 
v_res_2834_ = l_Std_DTreeMap_Internal_Impl_erase___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr_spec__0(v_00_u03b2_2830_, v_k_2831_, v_t_2832_, v_h_2833_);
lean_dec(v_k_2831_);
return v_res_2834_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseEMatchAttr___lam__0(lean_object* v_a_2835_, lean_object* v_s_2836_){
_start:
{
lean_object* v_casesTypes_2837_; lean_object* v_extThms_2838_; lean_object* v_funCC_2839_; lean_object* v_inj_2840_; lean_object* v___x_2842_; uint8_t v_isShared_2843_; uint8_t v_isSharedCheck_2847_; 
v_casesTypes_2837_ = lean_ctor_get(v_s_2836_, 0);
v_extThms_2838_ = lean_ctor_get(v_s_2836_, 1);
v_funCC_2839_ = lean_ctor_get(v_s_2836_, 2);
v_inj_2840_ = lean_ctor_get(v_s_2836_, 4);
v_isSharedCheck_2847_ = !lean_is_exclusive(v_s_2836_);
if (v_isSharedCheck_2847_ == 0)
{
lean_object* v_unused_2848_; 
v_unused_2848_ = lean_ctor_get(v_s_2836_, 3);
lean_dec(v_unused_2848_);
v___x_2842_ = v_s_2836_;
v_isShared_2843_ = v_isSharedCheck_2847_;
goto v_resetjp_2841_;
}
else
{
lean_inc(v_inj_2840_);
lean_inc(v_funCC_2839_);
lean_inc(v_extThms_2838_);
lean_inc(v_casesTypes_2837_);
lean_dec(v_s_2836_);
v___x_2842_ = lean_box(0);
v_isShared_2843_ = v_isSharedCheck_2847_;
goto v_resetjp_2841_;
}
v_resetjp_2841_:
{
lean_object* v___x_2845_; 
if (v_isShared_2843_ == 0)
{
lean_ctor_set(v___x_2842_, 3, v_a_2835_);
v___x_2845_ = v___x_2842_;
goto v_reusejp_2844_;
}
else
{
lean_object* v_reuseFailAlloc_2846_; 
v_reuseFailAlloc_2846_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2846_, 0, v_casesTypes_2837_);
lean_ctor_set(v_reuseFailAlloc_2846_, 1, v_extThms_2838_);
lean_ctor_set(v_reuseFailAlloc_2846_, 2, v_funCC_2839_);
lean_ctor_set(v_reuseFailAlloc_2846_, 3, v_a_2835_);
lean_ctor_set(v_reuseFailAlloc_2846_, 4, v_inj_2840_);
v___x_2845_ = v_reuseFailAlloc_2846_;
goto v_reusejp_2844_;
}
v_reusejp_2844_:
{
return v___x_2845_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseEMatchAttr(lean_object* v_ext_2849_, lean_object* v_declName_2850_, lean_object* v_a_2851_, lean_object* v_a_2852_, lean_object* v_a_2853_, lean_object* v_a_2854_){
_start:
{
lean_object* v___x_2856_; lean_object* v___x_2857_; lean_object* v_ext_2858_; lean_object* v_toEnvExtension_2859_; lean_object* v_env_2860_; lean_object* v_asyncMode_2861_; uint8_t v___x_2862_; lean_object* v___x_2863_; lean_object* v_ematch_2864_; lean_object* v___y_2865_; uint8_t v___y_2866_; 
v___x_2856_ = l_Lean_Meta_Grind_instInhabitedExtensionState_default;
v___x_2857_ = lean_st_ref_get(v_a_2854_);
v_ext_2858_ = lean_ctor_get(v_ext_2849_, 1);
v_toEnvExtension_2859_ = lean_ctor_get(v_ext_2858_, 0);
v_env_2860_ = lean_ctor_get(v___x_2857_, 0);
lean_inc_ref(v_env_2860_);
lean_dec(v___x_2857_);
v_asyncMode_2861_ = lean_ctor_get(v_toEnvExtension_2859_, 2);
v___x_2862_ = 0;
v___x_2863_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2856_, v_ext_2849_, v_env_2860_, v_asyncMode_2861_, v___x_2862_);
lean_dec_ref(v_env_2860_);
v_ematch_2864_ = lean_ctor_get(v___x_2863_, 3);
lean_inc_ref(v_ematch_2864_);
lean_dec(v___x_2863_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Theorems_eraseDecl___redArg(v_ematch_2864_, v_declName_2850_, v_a_2851_, v_a_2852_, v_a_2853_, v_a_2854_);
v___y_2865_ = _res.v0;
v___y_2866_ = _res.v1;
}
if (v___y_2866_ == 0)
{
lean_object* v___f_2867_; lean_object* v___x_2868_; lean_object* v_env_2869_; lean_object* v_nextMacroScope_2870_; lean_object* v_ngen_2871_; lean_object* v_auxDeclNGen_2872_; lean_object* v_traceState_2873_; lean_object* v_recordedDeps_2874_; lean_object* v_messages_2875_; lean_object* v_infoState_2876_; lean_object* v_snapshotTasks_2877_; lean_object* v___x_2879_; uint8_t v_isShared_2880_; uint8_t v_isSharedCheck_2904_; 
v___f_2867_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseEMatchAttr___lam__0), 2, 1);
lean_closure_set(v___f_2867_, 0, v___y_2865_);
v___x_2868_ = lean_st_ref_take(v_a_2854_);
v_env_2869_ = lean_ctor_get(v___x_2868_, 0);
v_nextMacroScope_2870_ = lean_ctor_get(v___x_2868_, 1);
v_ngen_2871_ = lean_ctor_get(v___x_2868_, 2);
v_auxDeclNGen_2872_ = lean_ctor_get(v___x_2868_, 3);
v_traceState_2873_ = lean_ctor_get(v___x_2868_, 4);
v_recordedDeps_2874_ = lean_ctor_get(v___x_2868_, 6);
v_messages_2875_ = lean_ctor_get(v___x_2868_, 7);
v_infoState_2876_ = lean_ctor_get(v___x_2868_, 8);
v_snapshotTasks_2877_ = lean_ctor_get(v___x_2868_, 9);
v_isSharedCheck_2904_ = !lean_is_exclusive(v___x_2868_);
if (v_isSharedCheck_2904_ == 0)
{
lean_object* v_unused_2905_; 
v_unused_2905_ = lean_ctor_get(v___x_2868_, 5);
lean_dec(v_unused_2905_);
v___x_2879_ = v___x_2868_;
v_isShared_2880_ = v_isSharedCheck_2904_;
goto v_resetjp_2878_;
}
else
{
lean_inc(v_snapshotTasks_2877_);
lean_inc(v_infoState_2876_);
lean_inc(v_messages_2875_);
lean_inc(v_recordedDeps_2874_);
lean_inc(v_traceState_2873_);
lean_inc(v_auxDeclNGen_2872_);
lean_inc(v_ngen_2871_);
lean_inc(v_nextMacroScope_2870_);
lean_inc(v_env_2869_);
lean_dec(v___x_2868_);
v___x_2879_ = lean_box(0);
v_isShared_2880_ = v_isSharedCheck_2904_;
goto v_resetjp_2878_;
}
v_resetjp_2878_:
{
lean_object* v___x_2881_; lean_object* v___x_2882_; lean_object* v___x_2884_; 
v___x_2881_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v_ext_2849_, v_env_2869_, v___f_2867_);
v___x_2882_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1);
if (v_isShared_2880_ == 0)
{
lean_ctor_set(v___x_2879_, 5, v___x_2882_);
lean_ctor_set(v___x_2879_, 0, v___x_2881_);
v___x_2884_ = v___x_2879_;
goto v_reusejp_2883_;
}
else
{
lean_object* v_reuseFailAlloc_2903_; 
v_reuseFailAlloc_2903_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2903_, 0, v___x_2881_);
lean_ctor_set(v_reuseFailAlloc_2903_, 1, v_nextMacroScope_2870_);
lean_ctor_set(v_reuseFailAlloc_2903_, 2, v_ngen_2871_);
lean_ctor_set(v_reuseFailAlloc_2903_, 3, v_auxDeclNGen_2872_);
lean_ctor_set(v_reuseFailAlloc_2903_, 4, v_traceState_2873_);
lean_ctor_set(v_reuseFailAlloc_2903_, 5, v___x_2882_);
lean_ctor_set(v_reuseFailAlloc_2903_, 6, v_recordedDeps_2874_);
lean_ctor_set(v_reuseFailAlloc_2903_, 7, v_messages_2875_);
lean_ctor_set(v_reuseFailAlloc_2903_, 8, v_infoState_2876_);
lean_ctor_set(v_reuseFailAlloc_2903_, 9, v_snapshotTasks_2877_);
v___x_2884_ = v_reuseFailAlloc_2903_;
goto v_reusejp_2883_;
}
v_reusejp_2883_:
{
lean_object* v___x_2885_; lean_object* v___x_2886_; lean_object* v_mctx_2887_; lean_object* v_zetaDeltaFVarIds_2888_; lean_object* v_postponed_2889_; lean_object* v_diag_2890_; lean_object* v___x_2892_; uint8_t v_isShared_2893_; uint8_t v_isSharedCheck_2901_; 
v___x_2885_ = lean_st_ref_put(v_a_2854_, v___x_2884_);
v___x_2886_ = lean_st_ref_take(v_a_2852_);
v_mctx_2887_ = lean_ctor_get(v___x_2886_, 0);
v_zetaDeltaFVarIds_2888_ = lean_ctor_get(v___x_2886_, 2);
v_postponed_2889_ = lean_ctor_get(v___x_2886_, 3);
v_diag_2890_ = lean_ctor_get(v___x_2886_, 4);
v_isSharedCheck_2901_ = !lean_is_exclusive(v___x_2886_);
if (v_isSharedCheck_2901_ == 0)
{
lean_object* v_unused_2902_; 
v_unused_2902_ = lean_ctor_get(v___x_2886_, 1);
lean_dec(v_unused_2902_);
v___x_2892_ = v___x_2886_;
v_isShared_2893_ = v_isSharedCheck_2901_;
goto v_resetjp_2891_;
}
else
{
lean_inc(v_diag_2890_);
lean_inc(v_postponed_2889_);
lean_inc(v_zetaDeltaFVarIds_2888_);
lean_inc(v_mctx_2887_);
lean_dec(v___x_2886_);
v___x_2892_ = lean_box(0);
v_isShared_2893_ = v_isSharedCheck_2901_;
goto v_resetjp_2891_;
}
v_resetjp_2891_:
{
lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2897_; 
v___x_2894_ = lean_box(0);
v___x_2895_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7);
if (v_isShared_2893_ == 0)
{
lean_ctor_set(v___x_2892_, 1, v___x_2895_);
v___x_2897_ = v___x_2892_;
goto v_reusejp_2896_;
}
else
{
lean_object* v_reuseFailAlloc_2900_; 
v_reuseFailAlloc_2900_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2900_, 0, v_mctx_2887_);
lean_ctor_set(v_reuseFailAlloc_2900_, 1, v___x_2895_);
lean_ctor_set(v_reuseFailAlloc_2900_, 2, v_zetaDeltaFVarIds_2888_);
lean_ctor_set(v_reuseFailAlloc_2900_, 3, v_postponed_2889_);
lean_ctor_set(v_reuseFailAlloc_2900_, 4, v_diag_2890_);
v___x_2897_ = v_reuseFailAlloc_2900_;
goto v_reusejp_2896_;
}
v_reusejp_2896_:
{
lean_object* v___x_2898_; uint8_t v_tag_2899_; 
v___x_2898_ = lean_st_ref_put(v_a_2852_, v___x_2897_);
v_tag_2899_ = 0;
struct lean_results_1 _res = {v___x_2894_, v_tag_2899_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2906_; 
lean_dec_ref(v_ext_2849_);
v_tag_2906_ = 1;
struct lean_results_1 _res = {v___y_2865_, v_tag_2906_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseEMatchAttr___boxed(lean_object* v_ext_2907_, lean_object* v_declName_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_){
_start:
{
lean_object* v_res_2914_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseEMatchAttr(v_ext_2907_, v_declName_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_);
v_res_2914_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2914_, 0, _res.v0);
}
lean_dec(v_a_2912_);
lean_dec_ref(v_a_2911_);
lean_dec(v_a_2910_);
lean_dec_ref(v_a_2909_);
return v_res_2914_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseInjectiveAttr___lam__0(lean_object* v_a_2915_, lean_object* v_s_2916_){
_start:
{
lean_object* v_casesTypes_2917_; lean_object* v_extThms_2918_; lean_object* v_funCC_2919_; lean_object* v_ematch_2920_; lean_object* v___x_2922_; uint8_t v_isShared_2923_; uint8_t v_isSharedCheck_2927_; 
v_casesTypes_2917_ = lean_ctor_get(v_s_2916_, 0);
v_extThms_2918_ = lean_ctor_get(v_s_2916_, 1);
v_funCC_2919_ = lean_ctor_get(v_s_2916_, 2);
v_ematch_2920_ = lean_ctor_get(v_s_2916_, 3);
v_isSharedCheck_2927_ = !lean_is_exclusive(v_s_2916_);
if (v_isSharedCheck_2927_ == 0)
{
lean_object* v_unused_2928_; 
v_unused_2928_ = lean_ctor_get(v_s_2916_, 4);
lean_dec(v_unused_2928_);
v___x_2922_ = v_s_2916_;
v_isShared_2923_ = v_isSharedCheck_2927_;
goto v_resetjp_2921_;
}
else
{
lean_inc(v_ematch_2920_);
lean_inc(v_funCC_2919_);
lean_inc(v_extThms_2918_);
lean_inc(v_casesTypes_2917_);
lean_dec(v_s_2916_);
v___x_2922_ = lean_box(0);
v_isShared_2923_ = v_isSharedCheck_2927_;
goto v_resetjp_2921_;
}
v_resetjp_2921_:
{
lean_object* v___x_2925_; 
if (v_isShared_2923_ == 0)
{
lean_ctor_set(v___x_2922_, 4, v_a_2915_);
v___x_2925_ = v___x_2922_;
goto v_reusejp_2924_;
}
else
{
lean_object* v_reuseFailAlloc_2926_; 
v_reuseFailAlloc_2926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2926_, 0, v_casesTypes_2917_);
lean_ctor_set(v_reuseFailAlloc_2926_, 1, v_extThms_2918_);
lean_ctor_set(v_reuseFailAlloc_2926_, 2, v_funCC_2919_);
lean_ctor_set(v_reuseFailAlloc_2926_, 3, v_ematch_2920_);
lean_ctor_set(v_reuseFailAlloc_2926_, 4, v_a_2915_);
v___x_2925_ = v_reuseFailAlloc_2926_;
goto v_reusejp_2924_;
}
v_reusejp_2924_:
{
return v___x_2925_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseInjectiveAttr(lean_object* v_ext_2929_, lean_object* v_declName_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_, lean_object* v_a_2933_, lean_object* v_a_2934_){
_start:
{
lean_object* v___x_2936_; lean_object* v___x_2937_; lean_object* v_ext_2938_; lean_object* v_toEnvExtension_2939_; lean_object* v_env_2940_; lean_object* v_asyncMode_2941_; uint8_t v___x_2942_; lean_object* v___x_2943_; lean_object* v_inj_2944_; lean_object* v___y_2945_; uint8_t v___y_2946_; 
v___x_2936_ = l_Lean_Meta_Grind_instInhabitedExtensionState_default;
v___x_2937_ = lean_st_ref_get(v_a_2934_);
v_ext_2938_ = lean_ctor_get(v_ext_2929_, 1);
v_toEnvExtension_2939_ = lean_ctor_get(v_ext_2938_, 0);
v_env_2940_ = lean_ctor_get(v___x_2937_, 0);
lean_inc_ref(v_env_2940_);
lean_dec(v___x_2937_);
v_asyncMode_2941_ = lean_ctor_get(v_toEnvExtension_2939_, 2);
v___x_2942_ = 0;
v___x_2943_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_2936_, v_ext_2929_, v_env_2940_, v_asyncMode_2941_, v___x_2942_);
lean_dec_ref(v_env_2940_);
v_inj_2944_ = lean_ctor_get(v___x_2943_, 4);
lean_inc_ref(v_inj_2944_);
lean_dec(v___x_2943_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Theorems_eraseDecl___redArg(v_inj_2944_, v_declName_2930_, v_a_2931_, v_a_2932_, v_a_2933_, v_a_2934_);
v___y_2945_ = _res.v0;
v___y_2946_ = _res.v1;
}
if (v___y_2946_ == 0)
{
lean_object* v___f_2947_; lean_object* v___x_2948_; lean_object* v_env_2949_; lean_object* v_nextMacroScope_2950_; lean_object* v_ngen_2951_; lean_object* v_auxDeclNGen_2952_; lean_object* v_traceState_2953_; lean_object* v_recordedDeps_2954_; lean_object* v_messages_2955_; lean_object* v_infoState_2956_; lean_object* v_snapshotTasks_2957_; lean_object* v___x_2959_; uint8_t v_isShared_2960_; uint8_t v_isSharedCheck_2984_; 
v___f_2947_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseInjectiveAttr___lam__0), 2, 1);
lean_closure_set(v___f_2947_, 0, v___y_2945_);
v___x_2948_ = lean_st_ref_take(v_a_2934_);
v_env_2949_ = lean_ctor_get(v___x_2948_, 0);
v_nextMacroScope_2950_ = lean_ctor_get(v___x_2948_, 1);
v_ngen_2951_ = lean_ctor_get(v___x_2948_, 2);
v_auxDeclNGen_2952_ = lean_ctor_get(v___x_2948_, 3);
v_traceState_2953_ = lean_ctor_get(v___x_2948_, 4);
v_recordedDeps_2954_ = lean_ctor_get(v___x_2948_, 6);
v_messages_2955_ = lean_ctor_get(v___x_2948_, 7);
v_infoState_2956_ = lean_ctor_get(v___x_2948_, 8);
v_snapshotTasks_2957_ = lean_ctor_get(v___x_2948_, 9);
v_isSharedCheck_2984_ = !lean_is_exclusive(v___x_2948_);
if (v_isSharedCheck_2984_ == 0)
{
lean_object* v_unused_2985_; 
v_unused_2985_ = lean_ctor_get(v___x_2948_, 5);
lean_dec(v_unused_2985_);
v___x_2959_ = v___x_2948_;
v_isShared_2960_ = v_isSharedCheck_2984_;
goto v_resetjp_2958_;
}
else
{
lean_inc(v_snapshotTasks_2957_);
lean_inc(v_infoState_2956_);
lean_inc(v_messages_2955_);
lean_inc(v_recordedDeps_2954_);
lean_inc(v_traceState_2953_);
lean_inc(v_auxDeclNGen_2952_);
lean_inc(v_ngen_2951_);
lean_inc(v_nextMacroScope_2950_);
lean_inc(v_env_2949_);
lean_dec(v___x_2948_);
v___x_2959_ = lean_box(0);
v_isShared_2960_ = v_isSharedCheck_2984_;
goto v_resetjp_2958_;
}
v_resetjp_2958_:
{
lean_object* v___x_2961_; lean_object* v___x_2962_; lean_object* v___x_2964_; 
v___x_2961_ = l_Lean_ScopedEnvExtension_modifyState___redArg(v_ext_2929_, v_env_2949_, v___f_2947_);
v___x_2962_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1);
if (v_isShared_2960_ == 0)
{
lean_ctor_set(v___x_2959_, 5, v___x_2962_);
lean_ctor_set(v___x_2959_, 0, v___x_2961_);
v___x_2964_ = v___x_2959_;
goto v_reusejp_2963_;
}
else
{
lean_object* v_reuseFailAlloc_2983_; 
v_reuseFailAlloc_2983_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_2983_, 0, v___x_2961_);
lean_ctor_set(v_reuseFailAlloc_2983_, 1, v_nextMacroScope_2950_);
lean_ctor_set(v_reuseFailAlloc_2983_, 2, v_ngen_2951_);
lean_ctor_set(v_reuseFailAlloc_2983_, 3, v_auxDeclNGen_2952_);
lean_ctor_set(v_reuseFailAlloc_2983_, 4, v_traceState_2953_);
lean_ctor_set(v_reuseFailAlloc_2983_, 5, v___x_2962_);
lean_ctor_set(v_reuseFailAlloc_2983_, 6, v_recordedDeps_2954_);
lean_ctor_set(v_reuseFailAlloc_2983_, 7, v_messages_2955_);
lean_ctor_set(v_reuseFailAlloc_2983_, 8, v_infoState_2956_);
lean_ctor_set(v_reuseFailAlloc_2983_, 9, v_snapshotTasks_2957_);
v___x_2964_ = v_reuseFailAlloc_2983_;
goto v_reusejp_2963_;
}
v_reusejp_2963_:
{
lean_object* v___x_2965_; lean_object* v___x_2966_; lean_object* v_mctx_2967_; lean_object* v_zetaDeltaFVarIds_2968_; lean_object* v_postponed_2969_; lean_object* v_diag_2970_; lean_object* v___x_2972_; uint8_t v_isShared_2973_; uint8_t v_isSharedCheck_2981_; 
v___x_2965_ = lean_st_ref_put(v_a_2934_, v___x_2964_);
v___x_2966_ = lean_st_ref_take(v_a_2932_);
v_mctx_2967_ = lean_ctor_get(v___x_2966_, 0);
v_zetaDeltaFVarIds_2968_ = lean_ctor_get(v___x_2966_, 2);
v_postponed_2969_ = lean_ctor_get(v___x_2966_, 3);
v_diag_2970_ = lean_ctor_get(v___x_2966_, 4);
v_isSharedCheck_2981_ = !lean_is_exclusive(v___x_2966_);
if (v_isSharedCheck_2981_ == 0)
{
lean_object* v_unused_2982_; 
v_unused_2982_ = lean_ctor_get(v___x_2966_, 1);
lean_dec(v_unused_2982_);
v___x_2972_ = v___x_2966_;
v_isShared_2973_ = v_isSharedCheck_2981_;
goto v_resetjp_2971_;
}
else
{
lean_inc(v_diag_2970_);
lean_inc(v_postponed_2969_);
lean_inc(v_zetaDeltaFVarIds_2968_);
lean_inc(v_mctx_2967_);
lean_dec(v___x_2966_);
v___x_2972_ = lean_box(0);
v_isShared_2973_ = v_isSharedCheck_2981_;
goto v_resetjp_2971_;
}
v_resetjp_2971_:
{
lean_object* v___x_2974_; lean_object* v___x_2975_; lean_object* v___x_2977_; 
v___x_2974_ = lean_box(0);
v___x_2975_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7);
if (v_isShared_2973_ == 0)
{
lean_ctor_set(v___x_2972_, 1, v___x_2975_);
v___x_2977_ = v___x_2972_;
goto v_reusejp_2976_;
}
else
{
lean_object* v_reuseFailAlloc_2980_; 
v_reuseFailAlloc_2980_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2980_, 0, v_mctx_2967_);
lean_ctor_set(v_reuseFailAlloc_2980_, 1, v___x_2975_);
lean_ctor_set(v_reuseFailAlloc_2980_, 2, v_zetaDeltaFVarIds_2968_);
lean_ctor_set(v_reuseFailAlloc_2980_, 3, v_postponed_2969_);
lean_ctor_set(v_reuseFailAlloc_2980_, 4, v_diag_2970_);
v___x_2977_ = v_reuseFailAlloc_2980_;
goto v_reusejp_2976_;
}
v_reusejp_2976_:
{
lean_object* v___x_2978_; uint8_t v_tag_2979_; 
v___x_2978_ = lean_st_ref_put(v_a_2932_, v___x_2977_);
v_tag_2979_ = 0;
struct lean_results_1 _res = {v___x_2974_, v_tag_2979_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2986_; 
lean_dec_ref(v_ext_2929_);
v_tag_2986_ = 1;
struct lean_results_1 _res = {v___y_2945_, v_tag_2986_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseInjectiveAttr___boxed(lean_object* v_ext_2987_, lean_object* v_declName_2988_, lean_object* v_a_2989_, lean_object* v_a_2990_, lean_object* v_a_2991_, lean_object* v_a_2992_, lean_object* v_a_2993_){
_start:
{
lean_object* v_res_2994_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseInjectiveAttr(v_ext_2987_, v_declName_2988_, v_a_2989_, v_a_2990_, v_a_2991_, v_a_2992_);
v_res_2994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2994_, 0, _res.v0);
}
lean_dec(v_a_2992_);
lean_dec_ref(v_a_2991_);
lean_dec(v_a_2990_);
lean_dec_ref(v_a_2989_);
return v_res_2994_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_2995_, lean_object* v_k_2996_, uint8_t v_miss_2997_, size_t v_i_2998_){
_start:
{
size_t v___x_2999_; uint8_t v___x_3000_; 
v___x_2999_ = lean_array_size(v_keys_2995_);
v___x_3000_ = lean_usize_dec_lt(v_i_2998_, v___x_2999_);
if (v___x_3000_ == 0)
{
return v_miss_2997_;
}
else
{
lean_object* v_key_3001_; uint8_t v___x_3002_; 
v_key_3001_ = lean_array_uget_borrowed(v_keys_2995_, v_i_2998_);
v___x_3002_ = lean_name_eq(v_k_2996_, v_key_3001_);
if (v___x_3002_ == 0)
{
size_t v___x_3003_; size_t v___x_3004_; 
v___x_3003_ = ((size_t)1ULL);
v___x_3004_ = lean_usize_add(v_i_2998_, v___x_3003_);
v_i_2998_ = v___x_3004_;
goto _start;
}
else
{
return v___x_3002_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_3006_, lean_object* v_k_3007_, lean_object* v_miss_3008_, lean_object* v_i_3009_){
_start:
{
uint8_t v_miss_boxed_3010_; size_t v_i_boxed_3011_; uint8_t v_res_3012_; lean_object* v_r_3013_; 
v_miss_boxed_3010_ = lean_unbox(v_miss_3008_);
v_i_boxed_3011_ = lean_unbox_usize(v_i_3009_);
lean_dec(v_i_3009_);
v_res_3012_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1___redArg(v_keys_3006_, v_k_3007_, v_miss_boxed_3010_, v_i_boxed_3011_);
lean_dec(v_k_3007_);
lean_dec_ref(v_keys_3006_);
v_r_3013_ = lean_box(v_res_3012_);
return v_r_3013_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0___redArg(lean_object* v_x_3014_, size_t v_x_3015_, lean_object* v_x_3016_){
_start:
{
if (lean_ptr_tag(v_x_3014_) == 0)
{
lean_object* v_es_3017_; lean_object* v___x_3018_; size_t v___x_3019_; size_t v___x_3020_; lean_object* v_j_3021_; lean_object* v___x_3022_; 
v_es_3017_ = lean_ctor_get(v_x_3014_, 0);
v___x_3018_ = lean_box(2);
v___x_3019_ = ((size_t)31ULL);
v___x_3020_ = lean_usize_land(v_x_3015_, v___x_3019_);
v_j_3021_ = lean_usize_to_nat(v___x_3020_);
v___x_3022_ = lean_array_get_borrowed(v___x_3018_, v_es_3017_, v_j_3021_);
lean_dec(v_j_3021_);
switch(lean_obj_tag(v___x_3022_))
{
case 0:
{
lean_object* v_key_3023_; uint8_t v___x_3024_; 
v_key_3023_ = lean_ctor_get(v___x_3022_, 0);
v___x_3024_ = lean_name_eq(v_x_3016_, v_key_3023_);
return v___x_3024_;
}
case 1:
{
lean_object* v_node_3025_; size_t v___x_3026_; size_t v___x_3027_; 
v_node_3025_ = lean_ctor_get(v___x_3022_, 0);
v___x_3026_ = ((size_t)5ULL);
v___x_3027_ = lean_usize_shift_right(v_x_3015_, v___x_3026_);
v_x_3014_ = v_node_3025_;
v_x_3015_ = v___x_3027_;
goto _start;
}
case 2:
{
uint8_t v___x_3029_; 
v___x_3029_ = 0;
return v___x_3029_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_3030_; uint8_t v___x_3031_; size_t v_i_3032_; uint8_t v___x_3033_; 
v_ks_3030_ = lean_ctor_get(v_x_3014_, 0);
v___x_3031_ = 0;
v_i_3032_ = ((size_t)0ULL);
v___x_3033_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1___redArg(v_ks_3030_, v_x_3016_, v___x_3031_, v_i_3032_);
return v___x_3033_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0___redArg___boxed(lean_object* v_x_3034_, lean_object* v_x_3035_, lean_object* v_x_3036_){
_start:
{
size_t v_x_255__boxed_3037_; uint8_t v_res_3038_; lean_object* v_r_3039_; 
v_x_255__boxed_3037_ = lean_unbox_usize(v_x_3035_);
lean_dec(v_x_3035_);
v_res_3038_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0___redArg(v_x_3034_, v_x_255__boxed_3037_, v_x_3036_);
lean_dec(v_x_3036_);
lean_dec_ref(v_x_3034_);
v_r_3039_ = lean_box(v_res_3038_);
return v_r_3039_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0___redArg(lean_object* v_x_3040_, lean_object* v_x_3041_){
_start:
{
uint64_t v___y_3043_; 
if (lean_obj_tag(v_x_3041_) == 0)
{
uint64_t v___x_3046_; 
v___x_3046_ = 1723ULL;
v___y_3043_ = v___x_3046_;
goto v___jp_3042_;
}
else
{
uint64_t v_hash_3047_; 
v_hash_3047_ = lean_ctor_get_uint64(v_x_3041_, sizeof(void*)*2);
v___y_3043_ = v_hash_3047_;
goto v___jp_3042_;
}
v___jp_3042_:
{
size_t v___x_3044_; uint8_t v___x_3045_; 
v___x_3044_ = lean_uint64_to_usize(v___y_3043_);
v___x_3045_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0___redArg(v_x_3040_, v___x_3044_, v_x_3041_);
return v___x_3045_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0___redArg___boxed(lean_object* v_x_3048_, lean_object* v_x_3049_){
_start:
{
uint8_t v_res_3050_; lean_object* v_r_3051_; 
v_res_3050_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0___redArg(v_x_3048_, v_x_3049_);
lean_dec(v_x_3049_);
lean_dec_ref(v_x_3048_);
v_r_3051_ = lean_box(v_res_3050_);
return v_r_3051_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem___redArg(lean_object* v_ext_3052_, lean_object* v_declName_3053_, lean_object* v_a_3054_){
_start:
{
lean_object* v___x_3056_; lean_object* v___x_3057_; lean_object* v_ext_3058_; lean_object* v_toEnvExtension_3059_; lean_object* v_env_3060_; lean_object* v_asyncMode_3061_; uint8_t v___x_3062_; lean_object* v___x_3063_; lean_object* v_extThms_3064_; uint8_t v___x_3065_; uint8_t v_tag_3066_; lean_object* v___x_3067_; 
v___x_3056_ = l_Lean_Meta_Grind_instInhabitedExtensionState_default;
v___x_3057_ = lean_st_ref_get(v_a_3054_);
v_ext_3058_ = lean_ctor_get(v_ext_3052_, 1);
v_toEnvExtension_3059_ = lean_ctor_get(v_ext_3058_, 0);
v_env_3060_ = lean_ctor_get(v___x_3057_, 0);
lean_inc_ref(v_env_3060_);
lean_dec(v___x_3057_);
v_asyncMode_3061_ = lean_ctor_get(v_toEnvExtension_3059_, 2);
v___x_3062_ = 0;
v___x_3063_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3056_, v_ext_3052_, v_env_3060_, v_asyncMode_3061_, v___x_3062_);
lean_dec_ref(v_env_3060_);
v_extThms_3064_ = lean_ctor_get(v___x_3063_, 1);
lean_inc_ref(v_extThms_3064_);
lean_dec(v___x_3063_);
v___x_3065_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0___redArg(v_extThms_3064_, v_declName_3053_);
lean_dec_ref(v_extThms_3064_);
v_tag_3066_ = 0;
v___x_3067_ = lean_box(v___x_3065_);
struct lean_results_1 _res = {v___x_3067_, v_tag_3066_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem___redArg___boxed(lean_object* v_ext_3068_, lean_object* v_declName_3069_, lean_object* v_a_3070_, lean_object* v_a_3071_){
_start:
{
lean_object* v_res_3072_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem___redArg(v_ext_3068_, v_declName_3069_, v_a_3070_);
v_res_3072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3072_, 0, _res.v0);
}
lean_dec(v_a_3070_);
lean_dec(v_declName_3069_);
lean_dec_ref(v_ext_3068_);
return v_res_3072_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem(lean_object* v_ext_3073_, lean_object* v_declName_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem___redArg(v_ext_3073_, v_declName_3074_, v_a_3076_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem___boxed(lean_object* v_ext_3080_, lean_object* v_declName_3081_, lean_object* v_a_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_){
_start:
{
lean_object* v_res_3085_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem(v_ext_3080_, v_declName_3081_, v_a_3082_, v_a_3083_);
v_res_3085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3085_, 0, _res.v0);
}
lean_dec(v_a_3083_);
lean_dec_ref(v_a_3082_);
lean_dec(v_declName_3081_);
lean_dec_ref(v_ext_3080_);
return v_res_3085_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0(lean_object* v_00_u03b2_3086_, lean_object* v_x_3087_, lean_object* v_x_3088_){
_start:
{
uint8_t v___x_3089_; 
v___x_3089_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0___redArg(v_x_3087_, v_x_3088_);
return v___x_3089_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0___boxed(lean_object* v_00_u03b2_3090_, lean_object* v_x_3091_, lean_object* v_x_3092_){
_start:
{
uint8_t v_res_3093_; lean_object* v_r_3094_; 
v_res_3093_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0(v_00_u03b2_3090_, v_x_3091_, v_x_3092_);
lean_dec(v_x_3092_);
lean_dec_ref(v_x_3091_);
v_r_3094_ = lean_box(v_res_3093_);
return v_r_3094_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0(lean_object* v_00_u03b2_3095_, lean_object* v_x_3096_, size_t v_x_3097_, lean_object* v_x_3098_){
_start:
{
uint8_t v___x_3099_; 
v___x_3099_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0___redArg(v_x_3096_, v_x_3097_, v_x_3098_);
return v___x_3099_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3100_, lean_object* v_x_3101_, lean_object* v_x_3102_, lean_object* v_x_3103_){
_start:
{
size_t v_x_347__boxed_3104_; uint8_t v_res_3105_; lean_object* v_r_3106_; 
v_x_347__boxed_3104_ = lean_unbox_usize(v_x_3102_);
lean_dec(v_x_3102_);
v_res_3105_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0(v_00_u03b2_3100_, v_x_3101_, v_x_347__boxed_3104_, v_x_3103_);
lean_dec(v_x_3103_);
lean_dec_ref(v_x_3101_);
v_r_3106_ = lean_box(v_res_3105_);
return v_r_3106_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3107_, lean_object* v_keys_3108_, lean_object* v_vals_3109_, lean_object* v_heq_3110_, lean_object* v_k_3111_, uint8_t v_miss_3112_, size_t v_i_3113_){
_start:
{
uint8_t v___x_3114_; 
v___x_3114_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1___redArg(v_keys_3108_, v_k_3111_, v_miss_3112_, v_i_3113_);
return v___x_3114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3115_, lean_object* v_keys_3116_, lean_object* v_vals_3117_, lean_object* v_heq_3118_, lean_object* v_k_3119_, lean_object* v_miss_3120_, lean_object* v_i_3121_){
_start:
{
uint8_t v_miss_boxed_3122_; size_t v_i_boxed_3123_; uint8_t v_res_3124_; lean_object* v_r_3125_; 
v_miss_boxed_3122_ = lean_unbox(v_miss_3120_);
v_i_boxed_3123_ = lean_unbox_usize(v_i_3121_);
lean_dec(v_i_3121_);
v_res_3124_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem_spec__0_spec__0_spec__1(v_00_u03b2_3115_, v_keys_3116_, v_vals_3117_, v_heq_3118_, v_k_3119_, v_miss_boxed_3122_, v_i_boxed_3123_);
lean_dec(v_k_3119_);
lean_dec_ref(v_vals_3117_);
lean_dec_ref(v_keys_3116_);
v_r_3125_ = lean_box(v_res_3124_);
return v_r_3125_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem___redArg(lean_object* v_ext_3126_, lean_object* v_declName_3127_, lean_object* v_a_3128_){
_start:
{
lean_object* v___x_3130_; lean_object* v___x_3131_; lean_object* v_ext_3132_; lean_object* v_toEnvExtension_3133_; lean_object* v_env_3134_; lean_object* v_asyncMode_3135_; uint8_t v___x_3136_; lean_object* v___x_3137_; lean_object* v_inj_3138_; lean_object* v___x_3139_; uint8_t v___x_3140_; uint8_t v_tag_3141_; lean_object* v___x_3142_; 
v___x_3130_ = l_Lean_Meta_Grind_instInhabitedExtensionState_default;
v___x_3131_ = lean_st_ref_get(v_a_3128_);
v_ext_3132_ = lean_ctor_get(v_ext_3126_, 1);
v_toEnvExtension_3133_ = lean_ctor_get(v_ext_3132_, 0);
v_env_3134_ = lean_ctor_get(v___x_3131_, 0);
lean_inc_ref(v_env_3134_);
lean_dec(v___x_3131_);
v_asyncMode_3135_ = lean_ctor_get(v_toEnvExtension_3133_, 2);
v___x_3136_ = 0;
v___x_3137_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3130_, v_ext_3126_, v_env_3134_, v_asyncMode_3135_, v___x_3136_);
lean_dec_ref(v_env_3134_);
v_inj_3138_ = lean_ctor_get(v___x_3137_, 4);
lean_inc_ref(v_inj_3138_);
lean_dec(v___x_3137_);
v___x_3139_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3139_, 0, v_declName_3127_);
v___x_3140_ = l_Lean_Meta_Grind_Theorems_contains___redArg(v_inj_3138_, v___x_3139_);
lean_dec_ref_known(v___x_3139_, 1);
lean_dec_ref(v_inj_3138_);
v_tag_3141_ = 0;
v___x_3142_ = lean_box(v___x_3140_);
struct lean_results_1 _res = {v___x_3142_, v_tag_3141_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem___redArg___boxed(lean_object* v_ext_3143_, lean_object* v_declName_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_){
_start:
{
lean_object* v_res_3147_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem___redArg(v_ext_3143_, v_declName_3144_, v_a_3145_);
v_res_3147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3147_, 0, _res.v0);
}
lean_dec(v_a_3145_);
lean_dec_ref(v_ext_3143_);
return v_res_3147_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem(lean_object* v_ext_3148_, lean_object* v_declName_3149_, lean_object* v_a_3150_, lean_object* v_a_3151_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem___redArg(v_ext_3148_, v_declName_3149_, v_a_3151_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem___boxed(lean_object* v_ext_3155_, lean_object* v_declName_3156_, lean_object* v_a_3157_, lean_object* v_a_3158_, lean_object* v_a_3159_){
_start:
{
lean_object* v_res_3160_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem(v_ext_3155_, v_declName_3156_, v_a_3157_, v_a_3158_);
v_res_3160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3160_, 0, _res.v0);
}
lean_dec(v_a_3158_);
lean_dec_ref(v_a_3157_);
lean_dec_ref(v_ext_3155_);
return v_res_3160_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr___redArg(lean_object* v_ext_3161_, lean_object* v_declName_3162_, lean_object* v_a_3163_){
_start:
{
lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v_ext_3167_; lean_object* v_toEnvExtension_3168_; lean_object* v_env_3169_; lean_object* v_asyncMode_3170_; uint8_t v___x_3171_; lean_object* v___x_3172_; lean_object* v_funCC_3173_; uint8_t v___x_3174_; uint8_t v_tag_3175_; lean_object* v___x_3176_; 
v___x_3165_ = l_Lean_Meta_Grind_instInhabitedExtensionState_default;
v___x_3166_ = lean_st_ref_get(v_a_3163_);
v_ext_3167_ = lean_ctor_get(v_ext_3161_, 1);
v_toEnvExtension_3168_ = lean_ctor_get(v_ext_3167_, 0);
v_env_3169_ = lean_ctor_get(v___x_3166_, 0);
lean_inc_ref(v_env_3169_);
lean_dec(v___x_3166_);
v_asyncMode_3170_ = lean_ctor_get(v_toEnvExtension_3168_, 2);
v___x_3171_ = 0;
v___x_3172_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3165_, v_ext_3161_, v_env_3169_, v_asyncMode_3170_, v___x_3171_);
lean_dec_ref(v_env_3169_);
v_funCC_3173_ = lean_ctor_get(v___x_3172_, 2);
lean_inc(v_funCC_3173_);
lean_dec(v___x_3172_);
v___x_3174_ = l_Lean_NameSet_contains(v_funCC_3173_, v_declName_3162_);
lean_dec(v_funCC_3173_);
v_tag_3175_ = 0;
v___x_3176_ = lean_box(v___x_3174_);
struct lean_results_1 _res = {v___x_3176_, v_tag_3175_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr___redArg___boxed(lean_object* v_ext_3177_, lean_object* v_declName_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_){
_start:
{
lean_object* v_res_3181_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr___redArg(v_ext_3177_, v_declName_3178_, v_a_3179_);
v_res_3181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3181_, 0, _res.v0);
}
lean_dec(v_a_3179_);
lean_dec(v_declName_3178_);
lean_dec_ref(v_ext_3177_);
return v_res_3181_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr(lean_object* v_ext_3182_, lean_object* v_declName_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr___redArg(v_ext_3182_, v_declName_3183_, v_a_3185_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr___boxed(lean_object* v_ext_3189_, lean_object* v_declName_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_){
_start:
{
lean_object* v_res_3194_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr(v_ext_3189_, v_declName_3190_, v_a_3191_, v_a_3192_);
v_res_3194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3194_, 0, _res.v0);
}
lean_dec(v_a_3192_);
lean_dec_ref(v_a_3191_);
lean_dec(v_declName_3190_);
lean_dec_ref(v_ext_3189_);
return v_res_3194_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__0(lean_object* v_p_3195_, uint8_t v___x_3196_, lean_object* v_x_3197_){
_start:
{
if (!lean_is_scalar(v_x_3197_))
{
lean_object* v_head_3199_; lean_object* v_tail_3200_; uint8_t v___y_3202_; 
v_head_3199_ = lean_ctor_get(v_x_3197_, 0);
lean_inc(v_head_3199_);
v_tail_3200_ = lean_ctor_get(v_x_3197_, 1);
lean_inc(v_tail_3200_);
lean_dec_ref_known(v_x_3197_, 2);
switch(lean_obj_tag(v_head_3199_))
{
case 2:
{
lean_object* v_constName_3204_; lean_object* v___x_3205_; uint8_t v___x_3206_; 
v_constName_3204_ = lean_ctor_get(v_head_3199_, 0);
lean_inc(v_constName_3204_);
lean_dec_ref_known(v_head_3199_, 1);
lean_inc_ref(v_p_3195_);
v___x_3205_ = lean_apply_1(v_p_3195_, v_constName_3204_);
v___x_3206_ = lean_unbox(v___x_3205_);
v___y_3202_ = v___x_3206_;
goto v___jp_3201_;
}
case 3:
{
lean_object* v_structName_3207_; lean_object* v___x_3208_; uint8_t v___x_3209_; 
v_structName_3207_ = lean_ctor_get(v_head_3199_, 0);
lean_inc(v_structName_3207_);
lean_dec_ref_known(v_head_3199_, 2);
lean_inc_ref(v_p_3195_);
v___x_3208_ = lean_apply_1(v_p_3195_, v_structName_3207_);
v___x_3209_ = lean_unbox(v___x_3208_);
v___y_3202_ = v___x_3209_;
goto v___jp_3201_;
}
default: 
{
lean_dec(v_head_3199_);
v___y_3202_ = v___x_3196_;
goto v___jp_3201_;
}
}
v___jp_3201_:
{
if (v___y_3202_ == 0)
{
v_x_3197_ = v_tail_3200_;
goto _start;
}
else
{
lean_dec(v_tail_3200_);
lean_dec_ref(v_p_3195_);
return v___y_3202_;
}
}
}
else
{
uint8_t v___x_3198_; 
lean_dec_ref(v_p_3195_);
v___x_3198_ = 0;
return v___x_3198_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__0___boxed(lean_object* v_p_3210_, lean_object* v___x_3211_, lean_object* v_x_3212_){
_start:
{
uint8_t v___x_4239__boxed_3213_; uint8_t v_res_3214_; lean_object* v_r_3215_; 
v___x_4239__boxed_3213_ = lean_unbox(v___x_3211_);
v_res_3214_ = l_List_any___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__0(v_p_3210_, v___x_4239__boxed_3213_, v_x_3212_);
v_r_3215_ = lean_box(v_res_3214_);
return v_r_3215_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1___redArg(lean_object* v_inst_3216_, lean_object* v_p_3217_, uint8_t v___x_3218_, lean_object* v_x_3219_){
_start:
{
if (!lean_is_scalar(v_x_3219_))
{
lean_object* v_head_3221_; lean_object* v_tail_3222_; lean_object* v_getSymbols_3223_; lean_object* v___x_3224_; uint8_t v___x_3225_; 
v_head_3221_ = lean_ctor_get(v_x_3219_, 0);
lean_inc(v_head_3221_);
v_tail_3222_ = lean_ctor_get(v_x_3219_, 1);
lean_inc(v_tail_3222_);
lean_dec_ref_known(v_x_3219_, 2);
v_getSymbols_3223_ = lean_ctor_get(v_inst_3216_, 0);
lean_inc_ref(v_getSymbols_3223_);
v___x_3224_ = lean_apply_1(v_getSymbols_3223_, v_head_3221_);
lean_inc_ref(v_p_3217_);
v___x_3225_ = l_List_any___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__0(v_p_3217_, v___x_3218_, v___x_3224_);
if (v___x_3225_ == 0)
{
lean_dec(v_tail_3222_);
lean_dec_ref(v_p_3217_);
lean_dec_ref(v_inst_3216_);
return v___x_3225_;
}
else
{
v_x_3219_ = v_tail_3222_;
goto _start;
}
}
else
{
uint8_t v___x_3220_; 
lean_dec_ref(v_p_3217_);
lean_dec_ref(v_inst_3216_);
v___x_3220_ = 1;
return v___x_3220_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1___redArg___boxed(lean_object* v_inst_3227_, lean_object* v_p_3228_, lean_object* v___x_3229_, lean_object* v_x_3230_){
_start:
{
uint8_t v___x_4271__boxed_3231_; uint8_t v_res_3232_; lean_object* v_r_3233_; 
v___x_4271__boxed_3231_ = lean_unbox(v___x_3229_);
v_res_3232_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1___redArg(v_inst_3227_, v_p_3228_, v___x_4271__boxed_3231_, v_x_3230_);
v_r_3233_ = lean_box(v_res_3232_);
return v_r_3233_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___redArg(lean_object* v_p_3234_, lean_object* v_inst_3235_, lean_object* v_thms_3236_){
_start:
{
uint8_t v___x_3237_; 
v___x_3237_ = l_List_isEmpty___redArg(v_thms_3236_);
if (v___x_3237_ == 0)
{
uint8_t v___x_3238_; 
v___x_3238_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1___redArg(v_inst_3235_, v_p_3234_, v___x_3237_, v_thms_3236_);
return v___x_3238_;
}
else
{
uint8_t v___x_3239_; 
lean_dec(v_thms_3236_);
lean_dec_ref(v_inst_3235_);
lean_dec_ref(v_p_3234_);
v___x_3239_ = 0;
return v___x_3239_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___redArg___boxed(lean_object* v_p_3240_, lean_object* v_inst_3241_, lean_object* v_thms_3242_){
_start:
{
uint8_t v_res_3243_; lean_object* v_r_3244_; 
v_res_3243_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___redArg(v_p_3240_, v_inst_3241_, v_thms_3242_);
v_r_3244_ = lean_box(v_res_3243_);
return v_r_3244_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0(lean_object* v_p_3245_, lean_object* v_00_u03b1_3246_, lean_object* v_inst_3247_, lean_object* v_thms_3248_){
_start:
{
uint8_t v___x_3249_; 
v___x_3249_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___redArg(v_p_3245_, v_inst_3247_, v_thms_3248_);
return v___x_3249_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___boxed(lean_object* v_p_3250_, lean_object* v_00_u03b1_3251_, lean_object* v_inst_3252_, lean_object* v_thms_3253_){
_start:
{
uint8_t v_res_3254_; lean_object* v_r_3255_; 
v_res_3254_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0(v_p_3250_, v_00_u03b1_3251_, v_inst_3252_, v_thms_3253_);
v_r_3255_ = lean_box(v_res_3254_);
return v_r_3255_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1(lean_object* v_00_u03b1_3256_, lean_object* v_inst_3257_, lean_object* v_p_3258_, uint8_t v___x_3259_, lean_object* v_x_3260_){
_start:
{
uint8_t v___x_3261_; 
v___x_3261_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1___redArg(v_inst_3257_, v_p_3258_, v___x_3259_, v_x_3260_);
return v___x_3261_;
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1___boxed(lean_object* v_00_u03b1_3262_, lean_object* v_inst_3263_, lean_object* v_p_3264_, lean_object* v___x_3265_, lean_object* v_x_3266_){
_start:
{
uint8_t v___x_4306__boxed_3267_; uint8_t v_res_3268_; lean_object* v_r_3269_; 
v___x_4306__boxed_3267_ = lean_unbox(v___x_3265_);
v_res_3268_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__1(v_00_u03b1_3262_, v_inst_3263_, v_p_3264_, v___x_4306__boxed_3267_, v_x_3266_);
v_r_3269_ = lean_box(v_res_3268_);
return v_r_3269_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__3(lean_object* v___x_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_){
_start:
{
if (!lean_is_scalar(v_a_3271_))
{
lean_object* v_head_3274_; lean_object* v_tail_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; 
v_head_3274_ = lean_ctor_get(v_a_3271_, 0);
v_tail_3275_ = lean_ctor_get(v_a_3271_, 1);
lean_inc(v_head_3274_);
v___x_3276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3276_, 0, v_head_3274_);
v___x_3277_ = l_Lean_Meta_Grind_Theorems_find___redArg(v___x_3270_, v___x_3276_);
lean_dec_ref_known(v___x_3276_, 1);
v___x_3278_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_3272_, v___x_3277_);
v_a_3271_ = v_tail_3275_;
v_a_3272_ = v___x_3278_;
goto _start;
}
else
{
lean_object* v___x_3273_; 
v___x_3273_ = lean_array_to_list(v_a_3272_);
return v___x_3273_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__3___boxed(lean_object* v___x_3280_, lean_object* v_a_3281_, lean_object* v_a_3282_){
_start:
{
lean_object* v_res_3283_; 
v_res_3283_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__3(v___x_3280_, v_a_3281_, v_a_3282_);
lean_dec(v_a_3281_);
lean_dec_ref(v___x_3280_);
return v_res_3283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(lean_object* v_msg_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_){
_start:
{
lean_object* v_ref_3290_; lean_object* v___y_3291_; uint8_t v___y_3292_; lean_object* v___x_3293_; uint8_t v_tag_3294_; 
v_ref_3290_ = lean_ctor_get(v___y_3287_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0_spec__0(v_msg_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_);
v___y_3291_ = _res.v0;
v___y_3292_ = _res.v1;
}
lean_inc(v_ref_3290_);
v___x_3293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3293_, 0, v_ref_3290_);
lean_ctor_set(v___x_3293_, 1, v___y_3291_);
v_tag_3294_ = 1;
struct lean_results_1 _res = {v___x_3293_, v_tag_3294_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg___boxed(lean_object* v_msg_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_){
_start:
{
lean_object* v_res_3301_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v_msg_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_);
v_res_3301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3301_, 0, _res.v0);
}
lean_dec(v___y_3299_);
lean_dec_ref(v___y_3298_);
lean_dec(v___y_3297_);
lean_dec_ref(v___y_3296_);
return v_res_3301_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10___redArg(lean_object* v_ref_3302_, lean_object* v_msg_3303_, lean_object* v___y_3304_, lean_object* v___y_3305_, lean_object* v___y_3306_, lean_object* v___y_3307_){
_start:
{
lean_object* v_toCold_3309_; lean_object* v_currRecDepth_3310_; lean_object* v_ref_3311_; uint16_t v_optionFlags_3312_; uint8_t v_suppressElabErrors_3313_; uint8_t v_checkDeprecated_3314_; uint8_t v_isRecordingDeps_3315_; lean_object* v_ref_3316_; lean_object* v___x_3317_; lean_object* v___y_3318_; uint8_t v___y_3319_; 
v_toCold_3309_ = lean_ctor_get(v___y_3306_, 0);
v_currRecDepth_3310_ = lean_ctor_get(v___y_3306_, 1);
v_ref_3311_ = lean_ctor_get(v___y_3306_, 2);
v_optionFlags_3312_ = lean_ctor_get_uint16(v___y_3306_, sizeof(void*)*3);
v_suppressElabErrors_3313_ = lean_ctor_get_uint8(v___y_3306_, sizeof(void*)*3 + 2);
v_checkDeprecated_3314_ = lean_ctor_get_uint8(v___y_3306_, sizeof(void*)*3 + 3);
v_isRecordingDeps_3315_ = lean_ctor_get_uint8(v___y_3306_, sizeof(void*)*3 + 4);
v_ref_3316_ = l_Lean_replaceRef(v_ref_3302_, v_ref_3311_);
lean_inc(v_currRecDepth_3310_);
lean_inc_ref(v_toCold_3309_);
v___x_3317_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_3317_, 0, v_toCold_3309_);
lean_ctor_set(v___x_3317_, 1, v_currRecDepth_3310_);
lean_ctor_set(v___x_3317_, 2, v_ref_3316_);
lean_ctor_set_uint16(v___x_3317_, sizeof(void*)*3, v_optionFlags_3312_);
lean_ctor_set_uint8(v___x_3317_, sizeof(void*)*3 + 2, v_suppressElabErrors_3313_);
lean_ctor_set_uint8(v___x_3317_, sizeof(void*)*3 + 3, v_checkDeprecated_3314_);
lean_ctor_set_uint8(v___x_3317_, sizeof(void*)*3 + 4, v_isRecordingDeps_3315_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v_msg_3303_, v___y_3304_, v___y_3305_, v___x_3317_, v___y_3307_);
v___y_3318_ = _res.v0;
v___y_3319_ = _res.v1;
}
lean_dec_ref_known(v___x_3317_, 3);
struct lean_results_1 _res = {v___y_3318_, v___y_3319_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10___redArg___boxed(lean_object* v_ref_3320_, lean_object* v_msg_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_, lean_object* v___y_3326_){
_start:
{
lean_object* v_res_3327_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10___redArg(v_ref_3320_, v_msg_3321_, v___y_3322_, v___y_3323_, v___y_3324_, v___y_3325_);
v_res_3327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3327_, 0, _res.v0);
}
lean_dec(v___y_3325_);
lean_dec_ref(v___y_3324_);
lean_dec(v___y_3323_);
lean_dec_ref(v___y_3322_);
lean_dec(v_ref_3320_);
return v_res_3327_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_3329_; lean_object* v___x_3330_; 
v___x_3329_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__0));
v___x_3330_ = l_Lean_stringToMessageData(v___x_3329_);
return v___x_3330_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__3(void){
_start:
{
lean_object* v___x_3332_; lean_object* v___x_3333_; 
v___x_3332_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__2));
v___x_3333_ = l_Lean_stringToMessageData(v___x_3332_);
return v___x_3333_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__5(void){
_start:
{
lean_object* v___x_3335_; lean_object* v___x_3336_; 
v___x_3335_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__4));
v___x_3336_ = l_Lean_stringToMessageData(v___x_3335_);
return v___x_3336_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__7(void){
_start:
{
lean_object* v___x_3338_; lean_object* v___x_3339_; 
v___x_3338_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__6));
v___x_3339_ = l_Lean_stringToMessageData(v___x_3338_);
return v___x_3339_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__9(void){
_start:
{
lean_object* v___x_3341_; lean_object* v___x_3342_; 
v___x_3341_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__8));
v___x_3342_ = l_Lean_stringToMessageData(v___x_3341_);
return v___x_3342_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__11(void){
_start:
{
lean_object* v___x_3344_; lean_object* v___x_3345_; 
v___x_3344_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__10));
v___x_3345_ = l_Lean_stringToMessageData(v___x_3344_);
return v___x_3345_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__13(void){
_start:
{
lean_object* v___x_3347_; lean_object* v___x_3348_; 
v___x_3347_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__12));
v___x_3348_ = l_Lean_stringToMessageData(v___x_3347_);
return v___x_3348_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__15(void){
_start:
{
lean_object* v___x_3350_; lean_object* v___x_3351_; 
v___x_3350_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__14));
v___x_3351_ = l_Lean_stringToMessageData(v___x_3350_);
return v___x_3351_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__17(void){
_start:
{
lean_object* v___x_3353_; lean_object* v___x_3354_; 
v___x_3353_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__16));
v___x_3354_ = l_Lean_stringToMessageData(v___x_3353_);
return v___x_3354_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__19(void){
_start:
{
lean_object* v___x_3356_; lean_object* v___x_3357_; 
v___x_3356_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__18));
v___x_3357_ = l_Lean_stringToMessageData(v___x_3356_);
return v___x_3357_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__21(void){
_start:
{
lean_object* v___x_3359_; lean_object* v___x_3360_; 
v___x_3359_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__20));
v___x_3360_ = l_Lean_stringToMessageData(v___x_3359_);
return v___x_3360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg(lean_object* v_msg_3361_, lean_object* v_declHint_3362_, lean_object* v___y_3363_){
_start:
{
lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v_env_3367_; uint8_t v___x_3368_; 
v___x_3365_ = lean_box(0);
v___x_3366_ = lean_st_ref_get(v___y_3363_);
v_env_3367_ = lean_ctor_get(v___x_3366_, 0);
lean_inc_ref(v_env_3367_);
lean_dec(v___x_3366_);
v___x_3368_ = l_Lean_Name_isAnonymous(v_declHint_3362_);
if (v___x_3368_ == 0)
{
uint8_t v_isExporting_3369_; 
v_isExporting_3369_ = lean_ctor_get_uint8(v_env_3367_, sizeof(void*)*13);
if (v_isExporting_3369_ == 0)
{
uint8_t v_tag_3370_; 
lean_dec_ref(v_env_3367_);
lean_dec(v_declHint_3362_);
v_tag_3370_ = 0;
struct lean_results_1 _res = {v_msg_3361_, v_tag_3370_};
return _res;
}
else
{
lean_object* v___x_3371_; uint8_t v___x_3372_; 
lean_inc_ref(v_env_3367_);
v___x_3371_ = l_Lean_Environment_setExporting(v_env_3367_, v___x_3368_);
v___x_3372_ = l_Lean_Environment_contains(v___x_3371_, v_declHint_3362_, v_isExporting_3369_);
if (v___x_3372_ == 0)
{
uint8_t v_tag_3373_; 
lean_dec_ref(v___x_3371_);
lean_dec_ref(v_env_3367_);
lean_dec(v_declHint_3362_);
v_tag_3373_ = 0;
struct lean_results_1 _res = {v_msg_3361_, v_tag_3373_};
return _res;
}
else
{
lean_object* v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3378_; lean_object* v_c_3379_; lean_object* v___x_3380_; 
v___x_3374_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__1, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__1_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__1);
v___x_3375_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__4, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__4_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__4);
v___x_3376_ = l_Lean_Options_empty;
lean_inc_ref(v___x_3371_);
v___x_3377_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_3377_, 0, v___x_3371_);
lean_ctor_set(v___x_3377_, 1, v___x_3374_);
lean_ctor_set(v___x_3377_, 2, v___x_3375_);
lean_ctor_set(v___x_3377_, 3, v___x_3376_);
lean_inc(v_declHint_3362_);
v___x_3378_ = l_Lean_MessageData_ofConstName(v_declHint_3362_, v___x_3368_);
v_c_3379_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_3379_, 0, v___x_3377_);
lean_ctor_set(v_c_3379_, 1, v___x_3378_);
v___x_3380_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_3371_, v_declHint_3362_);
lean_dec_ref(v___x_3371_);
if (!lean_is_scalar(v___x_3380_))
{
lean_object* v_val_3388_; lean_object* v___x_3389_; lean_object* v_modules_3390_; lean_object* v_moduleNames_3391_; lean_object* v_mod_3392_; uint8_t v___x_3405_; 
v_val_3388_ = lean_ctor_get(v___x_3380_, 0);
lean_inc(v_val_3388_);
lean_dec_ref_known(v___x_3380_, 1);
v___x_3389_ = l_Lean_Environment_header(v_env_3367_);
lean_dec_ref(v_env_3367_);
v_modules_3390_ = lean_ctor_get(v___x_3389_, 3);
lean_inc_ref(v_modules_3390_);
v_moduleNames_3391_ = lean_ctor_get(v___x_3389_, 4);
lean_inc_ref(v_moduleNames_3391_);
lean_dec_ref(v___x_3389_);
v_mod_3392_ = lean_array_get(v___x_3365_, v_moduleNames_3391_, v_val_3388_);
lean_dec_ref(v_moduleNames_3391_);
v___x_3405_ = l_Lean_isPrivateName(v_declHint_3362_);
lean_dec(v_declHint_3362_);
if (v___x_3405_ == 0)
{
lean_object* v___x_3406_; uint8_t v___x_3407_; 
v___x_3406_ = lean_array_get_size(v_modules_3390_);
v___x_3407_ = lean_nat_dec_lt(v_val_3388_, v___x_3406_);
if (v___x_3407_ == 0)
{
lean_dec_ref(v_modules_3390_);
lean_dec(v_val_3388_);
goto v___jp_3393_;
}
else
{
lean_object* v___x_3408_; lean_object* v_toImport_3409_; uint8_t v_isExported_3410_; 
v___x_3408_ = lean_array_fget(v_modules_3390_, v_val_3388_);
lean_dec(v_val_3388_);
lean_dec_ref(v_modules_3390_);
v_toImport_3409_ = lean_ctor_get(v___x_3408_, 0);
lean_inc_ref(v_toImport_3409_);
lean_dec(v___x_3408_);
v_isExported_3410_ = lean_ctor_get_uint8(v_toImport_3409_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_3409_);
if (v_isExported_3410_ == 0)
{
goto v___jp_3393_;
}
else
{
lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; uint8_t v_tag_3424_; 
v___x_3411_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__11);
v___x_3412_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3412_, 0, v___x_3411_);
lean_ctor_set(v___x_3412_, 1, v_c_3379_);
v___x_3413_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__13);
v___x_3414_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3414_, 0, v___x_3412_);
lean_ctor_set(v___x_3414_, 1, v___x_3413_);
v___x_3415_ = l_Lean_MessageData_ofName(v_mod_3392_);
lean_inc_ref(v___x_3415_);
v___x_3416_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3416_, 0, v___x_3414_);
lean_ctor_set(v___x_3416_, 1, v___x_3415_);
v___x_3417_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__15);
v___x_3418_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3418_, 0, v___x_3416_);
lean_ctor_set(v___x_3418_, 1, v___x_3417_);
v___x_3419_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3419_, 0, v___x_3418_);
lean_ctor_set(v___x_3419_, 1, v___x_3415_);
v___x_3420_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__17);
v___x_3421_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3421_, 0, v___x_3419_);
lean_ctor_set(v___x_3421_, 1, v___x_3420_);
v___x_3422_ = l_Lean_MessageData_note(v___x_3421_);
v___x_3423_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3423_, 0, v_msg_3361_);
lean_ctor_set(v___x_3423_, 1, v___x_3422_);
v_tag_3424_ = 0;
struct lean_results_1 _res = {v___x_3423_, v_tag_3424_};
return _res;
}
}
}
else
{
lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; uint8_t v_tag_3435_; 
lean_dec_ref(v_modules_3390_);
lean_dec(v_val_3388_);
v___x_3425_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__1);
v___x_3426_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3426_, 0, v___x_3425_);
lean_ctor_set(v___x_3426_, 1, v_c_3379_);
v___x_3427_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__19);
v___x_3428_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3428_, 0, v___x_3426_);
lean_ctor_set(v___x_3428_, 1, v___x_3427_);
v___x_3429_ = l_Lean_MessageData_ofName(v_mod_3392_);
v___x_3430_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3430_, 0, v___x_3428_);
lean_ctor_set(v___x_3430_, 1, v___x_3429_);
v___x_3431_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__21);
v___x_3432_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3432_, 0, v___x_3430_);
lean_ctor_set(v___x_3432_, 1, v___x_3431_);
v___x_3433_ = l_Lean_MessageData_note(v___x_3432_);
v___x_3434_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3434_, 0, v_msg_3361_);
lean_ctor_set(v___x_3434_, 1, v___x_3433_);
v_tag_3435_ = 0;
struct lean_results_1 _res = {v___x_3434_, v_tag_3435_};
return _res;
}
v___jp_3393_:
{
lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; uint8_t v_tag_3404_; 
v___x_3394_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__5);
v___x_3395_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3395_, 0, v___x_3394_);
lean_ctor_set(v___x_3395_, 1, v_c_3379_);
v___x_3396_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__7);
v___x_3397_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3397_, 0, v___x_3395_);
lean_ctor_set(v___x_3397_, 1, v___x_3396_);
v___x_3398_ = l_Lean_MessageData_ofName(v_mod_3392_);
v___x_3399_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3399_, 0, v___x_3397_);
lean_ctor_set(v___x_3399_, 1, v___x_3398_);
v___x_3400_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__9);
v___x_3401_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3401_, 0, v___x_3399_);
lean_ctor_set(v___x_3401_, 1, v___x_3400_);
v___x_3402_ = l_Lean_MessageData_note(v___x_3401_);
v___x_3403_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3403_, 0, v_msg_3361_);
lean_ctor_set(v___x_3403_, 1, v___x_3402_);
v_tag_3404_ = 0;
struct lean_results_1 _res = {v___x_3403_, v_tag_3404_};
return _res;
}
}
else
{
lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; uint8_t v_tag_3387_; 
lean_dec_ref(v_env_3367_);
lean_dec(v_declHint_3362_);
v___x_3381_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__1);
v___x_3382_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3382_, 0, v___x_3381_);
lean_ctor_set(v___x_3382_, 1, v_c_3379_);
v___x_3383_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___closed__3);
v___x_3384_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3384_, 0, v___x_3382_);
lean_ctor_set(v___x_3384_, 1, v___x_3383_);
v___x_3385_ = l_Lean_MessageData_note(v___x_3384_);
v___x_3386_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3386_, 0, v_msg_3361_);
lean_ctor_set(v___x_3386_, 1, v___x_3385_);
v_tag_3387_ = 0;
struct lean_results_1 _res = {v___x_3386_, v_tag_3387_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3436_; 
lean_dec_ref(v_env_3367_);
lean_dec(v_declHint_3362_);
v_tag_3436_ = 0;
struct lean_results_1 _res = {v_msg_3361_, v_tag_3436_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg___boxed(lean_object* v_msg_3437_, lean_object* v_declHint_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_){
_start:
{
lean_object* v_res_3441_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg(v_msg_3437_, v_declHint_3438_, v___y_3439_);
v_res_3441_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3441_, 0, _res.v0);
}
lean_dec(v___y_3439_);
return v_res_3441_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9(lean_object* v_msg_3442_, lean_object* v_declHint_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_){
_start:
{
lean_object* v___y_3449_; uint8_t v___y_3450_; lean_object* v___x_3451_; lean_object* v___x_3452_; uint8_t v_tag_3453_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg(v_msg_3442_, v_declHint_3443_, v___y_3447_);
v___y_3449_ = _res.v0;
v___y_3450_ = _res.v1;
}
v___x_3451_ = l_Lean_unknownIdentifierMessageTag;
v___x_3452_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_3452_, 0, v___x_3451_);
lean_ctor_set(v___x_3452_, 1, v___y_3449_);
v_tag_3453_ = 0;
struct lean_results_1 _res = {v___x_3452_, v_tag_3453_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9___boxed(lean_object* v_msg_3454_, lean_object* v_declHint_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_){
_start:
{
lean_object* v_res_3461_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9(v_msg_3454_, v_declHint_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_);
v_res_3461_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3461_, 0, _res.v0);
}
lean_dec(v___y_3459_);
lean_dec_ref(v___y_3458_);
lean_dec(v___y_3457_);
lean_dec_ref(v___y_3456_);
return v_res_3461_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6___redArg(lean_object* v_ref_3462_, lean_object* v_msg_3463_, lean_object* v_declHint_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_){
_start:
{
lean_object* v___y_3470_; uint8_t v___y_3471_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9(v_msg_3463_, v_declHint_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_);
v___y_3470_ = _res.v0;
v___y_3471_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10___redArg(v_ref_3462_, v___y_3470_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6___redArg___boxed(lean_object* v_ref_3474_, lean_object* v_msg_3475_, lean_object* v_declHint_3476_, lean_object* v___y_3477_, lean_object* v___y_3478_, lean_object* v___y_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_){
_start:
{
lean_object* v_res_3482_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6___redArg(v_ref_3474_, v_msg_3475_, v_declHint_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_);
v_res_3482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3482_, 0, _res.v0);
}
lean_dec(v___y_3480_);
lean_dec_ref(v___y_3479_);
lean_dec(v___y_3478_);
lean_dec_ref(v___y_3477_);
lean_dec(v_ref_3474_);
return v_res_3482_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_3484_; lean_object* v___x_3485_; 
v___x_3484_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___closed__0));
v___x_3485_ = l_Lean_stringToMessageData(v___x_3484_);
return v___x_3485_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg(lean_object* v_ref_3486_, lean_object* v_constName_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_){
_start:
{
lean_object* v___x_3493_; uint8_t v___x_3494_; lean_object* v___x_3495_; lean_object* v___x_3496_; lean_object* v___x_3497_; lean_object* v___x_3498_; 
v___x_3493_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___closed__1);
v___x_3494_ = 0;
lean_inc(v_constName_3487_);
v___x_3495_ = l_Lean_MessageData_ofConstName(v_constName_3487_, v___x_3494_);
v___x_3496_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3496_, 0, v___x_3493_);
lean_ctor_set(v___x_3496_, 1, v___x_3495_);
v___x_3497_ = lean_obj_once(&l_Lean_Meta_Grind_getAttrKindCore___closed__6, &l_Lean_Meta_Grind_getAttrKindCore___closed__6_once, _init_l_Lean_Meta_Grind_getAttrKindCore___closed__6);
v___x_3498_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3498_, 0, v___x_3496_);
lean_ctor_set(v___x_3498_, 1, v___x_3497_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6___redArg(v_ref_3486_, v___x_3498_, v_constName_3487_, v___y_3488_, v___y_3489_, v___y_3490_, v___y_3491_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg___boxed(lean_object* v_ref_3501_, lean_object* v_constName_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_){
_start:
{
lean_object* v_res_3508_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg(v_ref_3501_, v_constName_3502_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_);
v_res_3508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3508_, 0, _res.v0);
}
lean_dec(v___y_3506_);
lean_dec_ref(v___y_3505_);
lean_dec(v___y_3504_);
lean_dec_ref(v___y_3503_);
lean_dec(v_ref_3501_);
return v_res_3508_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4___redArg(lean_object* v_constName_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_){
_start:
{
lean_object* v_ref_3515_; 
v_ref_3515_ = lean_ctor_get(v___y_3512_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg(v_ref_3515_, v_constName_3509_, v___y_3510_, v___y_3511_, v___y_3512_, v___y_3513_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4___redArg___boxed(lean_object* v_constName_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_){
_start:
{
lean_object* v_res_3524_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4___redArg(v_constName_3518_, v___y_3519_, v___y_3520_, v___y_3521_, v___y_3522_);
v_res_3524_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3524_, 0, _res.v0);
}
lean_dec(v___y_3522_);
lean_dec_ref(v___y_3521_);
lean_dec(v___y_3520_);
lean_dec_ref(v___y_3519_);
return v_res_3524_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4(lean_object* v_constName_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_){
_start:
{
lean_object* v___x_3531_; lean_object* v_env_3532_; uint8_t v___x_3533_; lean_object* v___x_3534_; 
v___x_3531_ = lean_st_ref_get(v___y_3529_);
v_env_3532_ = lean_ctor_get(v___x_3531_, 0);
lean_inc_ref(v_env_3532_);
lean_dec(v___x_3531_);
v___x_3533_ = 0;
v___x_3534_ = l_Lean_Environment_find_x3f(v_env_3532_, v_constName_3525_, v___x_3533_);
lean_dec_ref(v_env_3532_);
if (!lean_is_scalar(v___x_3534_))
{
lean_object* v_val_3537_; uint8_t v_tag_3538_; 
lean_dec(v_constName_3525_);
v_val_3537_ = lean_ctor_get(v___x_3534_, 0);
lean_inc(v_val_3537_);
lean_dec_ref_known(v___x_3534_, 1);
v_tag_3538_ = 0;
struct lean_results_1 _res = {v_val_3537_, v_tag_3538_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4___redArg(v_constName_3525_, v___y_3526_, v___y_3527_, v___y_3528_, v___y_3529_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4___boxed(lean_object* v_constName_3539_, lean_object* v___y_3540_, lean_object* v___y_3541_, lean_object* v___y_3542_, lean_object* v___y_3543_, lean_object* v___y_3544_){
_start:
{
lean_object* v_res_3545_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4(v_constName_3539_, v___y_3540_, v___y_3541_, v___y_3542_, v___y_3543_);
v_res_3545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3545_, 0, _res.v0);
}
lean_dec(v___y_3543_);
lean_dec_ref(v___y_3542_);
lean_dec(v___y_3541_);
lean_dec_ref(v___y_3540_);
return v_res_3545_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7_spec__9(lean_object* v_p_3546_, uint8_t v___x_3547_, lean_object* v_x_3548_){
_start:
{
if (!lean_is_scalar(v_x_3548_))
{
lean_object* v_head_3550_; lean_object* v_tail_3551_; lean_object* v_symbols_3552_; uint8_t v___x_3553_; 
v_head_3550_ = lean_ctor_get(v_x_3548_, 0);
lean_inc(v_head_3550_);
v_tail_3551_ = lean_ctor_get(v_x_3548_, 1);
lean_inc(v_tail_3551_);
lean_dec_ref_known(v_x_3548_, 2);
v_symbols_3552_ = lean_ctor_get(v_head_3550_, 2);
lean_inc(v_symbols_3552_);
lean_dec(v_head_3550_);
lean_inc_ref(v_p_3546_);
v___x_3553_ = l_List_any___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__0(v_p_3546_, v___x_3547_, v_symbols_3552_);
if (v___x_3553_ == 0)
{
lean_dec(v_tail_3551_);
lean_dec_ref(v_p_3546_);
return v___x_3553_;
}
else
{
v_x_3548_ = v_tail_3551_;
goto _start;
}
}
else
{
uint8_t v___x_3549_; 
lean_dec_ref(v_p_3546_);
v___x_3549_ = 1;
return v___x_3549_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7_spec__9___boxed(lean_object* v_p_3555_, lean_object* v___x_3556_, lean_object* v_x_3557_){
_start:
{
uint8_t v___x_4813__boxed_3558_; uint8_t v_res_3559_; lean_object* v_r_3560_; 
v___x_4813__boxed_3558_ = lean_unbox(v___x_3556_);
v_res_3559_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7_spec__9(v_p_3555_, v___x_4813__boxed_3558_, v_x_3557_);
v_r_3560_ = lean_box(v_res_3559_);
return v_r_3560_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7(lean_object* v_p_3561_, lean_object* v_thms_3562_){
_start:
{
uint8_t v___x_3563_; 
v___x_3563_ = l_List_isEmpty___redArg(v_thms_3562_);
if (v___x_3563_ == 0)
{
uint8_t v___x_3564_; 
v___x_3564_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7_spec__9(v_p_3561_, v___x_3563_, v_thms_3562_);
return v___x_3564_;
}
else
{
uint8_t v___x_3565_; 
lean_dec(v_thms_3562_);
lean_dec_ref(v_p_3561_);
v___x_3565_ = 0;
return v___x_3565_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7___boxed(lean_object* v_p_3566_, lean_object* v_thms_3567_){
_start:
{
uint8_t v_res_3568_; lean_object* v_r_3569_; 
v_res_3568_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7(v_p_3566_, v_thms_3567_);
v_r_3569_ = lean_box(v_res_3568_);
return v_r_3569_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6_spec__7(lean_object* v_p_3570_, uint8_t v___x_3571_, lean_object* v_x_3572_){
_start:
{
if (!lean_is_scalar(v_x_3572_))
{
lean_object* v_head_3574_; lean_object* v_tail_3575_; lean_object* v_symbols_3576_; uint8_t v___x_3577_; 
v_head_3574_ = lean_ctor_get(v_x_3572_, 0);
lean_inc(v_head_3574_);
v_tail_3575_ = lean_ctor_get(v_x_3572_, 1);
lean_inc(v_tail_3575_);
lean_dec_ref_known(v_x_3572_, 2);
v_symbols_3576_ = lean_ctor_get(v_head_3574_, 4);
lean_inc(v_symbols_3576_);
lean_dec(v_head_3574_);
lean_inc_ref(v_p_3570_);
v___x_3577_ = l_List_any___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0_spec__0(v_p_3570_, v___x_3571_, v_symbols_3576_);
if (v___x_3577_ == 0)
{
lean_dec(v_tail_3575_);
lean_dec_ref(v_p_3570_);
return v___x_3577_;
}
else
{
v_x_3572_ = v_tail_3575_;
goto _start;
}
}
else
{
uint8_t v___x_3573_; 
lean_dec_ref(v_p_3570_);
v___x_3573_ = 1;
return v___x_3573_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6_spec__7___boxed(lean_object* v_p_3579_, lean_object* v___x_3580_, lean_object* v_x_3581_){
_start:
{
uint8_t v___x_4835__boxed_3582_; uint8_t v_res_3583_; lean_object* v_r_3584_; 
v___x_4835__boxed_3582_ = lean_unbox(v___x_3580_);
v_res_3583_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6_spec__7(v_p_3579_, v___x_4835__boxed_3582_, v_x_3581_);
v_r_3584_ = lean_box(v_res_3583_);
return v_r_3584_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6(lean_object* v_p_3585_, lean_object* v_thms_3586_){
_start:
{
uint8_t v___x_3587_; 
v___x_3587_ = l_List_isEmpty___redArg(v_thms_3586_);
if (v___x_3587_ == 0)
{
uint8_t v___x_3588_; 
v___x_3588_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6_spec__7(v_p_3585_, v___x_3587_, v_thms_3586_);
return v___x_3588_;
}
else
{
uint8_t v___x_3589_; 
lean_dec(v_thms_3586_);
lean_dec_ref(v_p_3585_);
v___x_3589_ = 0;
return v___x_3589_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6___boxed(lean_object* v_p_3590_, lean_object* v_thms_3591_){
_start:
{
uint8_t v_res_3592_; lean_object* v_r_3593_; 
v_res_3592_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6(v_p_3590_, v_thms_3591_);
v_r_3593_ = lean_box(v_res_3592_);
return v_r_3593_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy(lean_object* v_ext_3598_, lean_object* v_p_3599_, lean_object* v_declName_3600_, lean_object* v_stx_3601_, lean_object* v_a_3602_, lean_object* v_a_3603_, lean_object* v_a_3604_, lean_object* v_a_3605_){
_start:
{
lean_object* v___x_3614_; lean_object* v_origins_3616_; lean_object* v___y_3617_; lean_object* v___y_3632_; uint8_t v___y_3633_; 
v___x_3614_ = l_Lean_Meta_Grind_instInhabitedExtensionState_default;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getAttrKindFromOpt(v_stx_3601_, v_a_3604_, v_a_3605_);
v___y_3632_ = _res.v0;
v___y_3633_ = _res.v1;
}
if (v___y_3633_ == 0)
{
switch(lean_obj_tag(v___y_3632_))
{
case 0:
{
lean_object* v_k_3634_; 
v_k_3634_ = lean_ctor_get(v___y_3632_, 0);
lean_inc(v_k_3634_);
lean_dec_ref_known(v___y_3632_, 1);
if (lean_obj_tag(v_k_3634_) == 9)
{
lean_dec(v_declName_3600_);
lean_dec_ref(v_p_3599_);
goto v___jp_3607_;
}
else
{
lean_object* v___y_3635_; uint8_t v___y_3636_; 
lean_dec(v_k_3634_);
lean_inc(v_declName_3600_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4(v_declName_3600_, v_a_3602_, v_a_3603_, v_a_3604_, v_a_3605_);
v___y_3635_ = _res.v0;
v___y_3636_ = _res.v1;
}
if (v___y_3636_ == 0)
{
lean_object* v___x_3637_; lean_object* v_env_3642_; uint8_t v___x_3643_; 
v___x_3637_ = lean_st_ref_get(v_a_3605_);
v_env_3642_ = lean_ctor_get(v___x_3637_, 0);
lean_inc_ref(v_env_3642_);
lean_dec(v___x_3637_);
lean_inc(v_declName_3600_);
v___x_3643_ = l_Lean_wasOriginallyTheorem(v_env_3642_, v_declName_3600_);
if (v___x_3643_ == 0)
{
uint8_t v___x_3644_; 
v___x_3644_ = l_Lean_ConstantInfo_isCtor(v___y_3635_);
if (v___x_3644_ == 0)
{
uint8_t v___x_3645_; 
v___x_3645_ = l_Lean_ConstantInfo_isAxiom(v___y_3635_);
lean_dec(v___y_3635_);
if (v___x_3645_ == 0)
{
lean_object* v___y_3646_; uint8_t v___y_3647_; 
{
struct lean_results_1 _res = l_Lean_Meta_getEqnsFor_x3f(v_declName_3600_, v_a_3602_, v_a_3603_, v_a_3604_, v_a_3605_);
v___y_3646_ = _res.v0;
v___y_3647_ = _res.v1;
}
if (v___y_3647_ == 0)
{
if (!lean_is_scalar(v___y_3646_))
{
lean_object* v_val_3649_; 
v_val_3649_ = lean_ctor_get(v___y_3646_, 0);
lean_inc(v_val_3649_);
lean_dec_ref_known(v___y_3646_, 1);
v_origins_3616_ = v_val_3649_;
v___y_3617_ = v_a_3605_;
goto v___jp_3615_;
}
else
{
lean_object* v___x_3648_; 
v___x_3648_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___closed__1));
v_origins_3616_ = v___x_3648_;
v___y_3617_ = v_a_3605_;
goto v___jp_3615_;
}
}
else
{
uint8_t v_tag_3650_; 
lean_dec_ref(v_p_3599_);
v_tag_3650_ = 1;
struct lean_results_1 _res = {v___y_3646_, v_tag_3650_};
return _res;
}
}
else
{
goto v___jp_3638_;
}
}
else
{
lean_dec(v___y_3635_);
goto v___jp_3638_;
}
}
else
{
lean_dec(v___y_3635_);
goto v___jp_3638_;
}
v___jp_3638_:
{
lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___x_3641_; 
v___x_3639_ = lean_unsigned_to_nat(1u);
v___x_3640_ = lean_mk_empty_array_with_capacity(v___x_3639_);
v___x_3641_ = lean_array_push(v___x_3640_, v_declName_3600_);
v_origins_3616_ = v___x_3641_;
v___y_3617_ = v_a_3605_;
goto v___jp_3615_;
}
}
else
{
uint8_t v_tag_3651_; 
lean_dec(v_declName_3600_);
lean_dec_ref(v_p_3599_);
v_tag_3651_ = 1;
struct lean_results_1 _res = {v___y_3635_, v_tag_3651_};
return _res;
}
}
}
case 2:
{
uint8_t v___x_3652_; lean_object* v___y_3653_; uint8_t v___y_3654_; 
v___x_3652_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCasesAttrPredicateCandidate_x3f(v_declName_3600_, v___x_3652_, v_a_3602_, v_a_3603_, v_a_3604_, v_a_3605_);
v___y_3653_ = _res.v0;
v___y_3654_ = _res.v1;
}
if (v___y_3654_ == 0)
{
if (lean_obj_tag(v___y_3653_) == 1)
{
lean_object* v_val_3655_; lean_object* v_ctors_3656_; lean_object* v___x_3657_; 
v_val_3655_ = lean_ctor_get(v___y_3653_, 0);
lean_inc(v_val_3655_);
lean_dec_ref_known(v___y_3653_, 1);
v_ctors_3656_ = lean_ctor_get(v_val_3655_, 4);
lean_inc(v_ctors_3656_);
lean_dec(v_val_3655_);
v___x_3657_ = lean_array_mk(v_ctors_3656_);
v_origins_3616_ = v___x_3657_;
v___y_3617_ = v_a_3605_;
goto v___jp_3615_;
}
else
{
uint8_t v_tag_3658_; lean_object* v___x_3659_; 
lean_dec(v___y_3653_);
lean_dec_ref(v_p_3599_);
v_tag_3658_ = 0;
v___x_3659_ = lean_box(v___x_3652_);
struct lean_results_1 _res = {v___x_3659_, v_tag_3658_};
return _res;
}
}
else
{
uint8_t v_tag_3660_; 
lean_dec_ref(v_p_3599_);
v_tag_3660_ = 1;
struct lean_results_1 _res = {v___y_3653_, v_tag_3660_};
return _res;
}
}
case 3:
{
uint8_t v___x_3661_; lean_object* v___y_3662_; uint8_t v___y_3663_; 
v___x_3661_ = 0;
lean_inc(v_declName_3600_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCasesAttrCandidate(v_declName_3600_, v___x_3661_, v_a_3604_, v_a_3605_);
v___y_3662_ = _res.v0;
v___y_3663_ = _res.v1;
}
if (v___y_3663_ == 0)
{
uint8_t v___x_3664_; 
v___x_3664_ = lean_unbox(v___y_3662_);
lean_dec(v___y_3662_);
if (v___x_3664_ == 0)
{
lean_object* v___y_3665_; uint8_t v___y_3666_; 
lean_inc(v_declName_3600_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4(v_declName_3600_, v_a_3602_, v_a_3603_, v_a_3604_, v_a_3605_);
v___y_3665_ = _res.v0;
v___y_3666_ = _res.v1;
}
if (v___y_3666_ == 0)
{
lean_object* v___x_3667_; lean_object* v_env_3672_; uint8_t v___x_3673_; 
v___x_3667_ = lean_st_ref_get(v_a_3605_);
v_env_3672_ = lean_ctor_get(v___x_3667_, 0);
lean_inc_ref(v_env_3672_);
lean_dec(v___x_3667_);
lean_inc(v_declName_3600_);
v___x_3673_ = l_Lean_wasOriginallyTheorem(v_env_3672_, v_declName_3600_);
if (v___x_3673_ == 0)
{
uint8_t v___x_3674_; 
v___x_3674_ = l_Lean_ConstantInfo_isCtor(v___y_3665_);
if (v___x_3674_ == 0)
{
uint8_t v___x_3675_; 
v___x_3675_ = l_Lean_ConstantInfo_isAxiom(v___y_3665_);
lean_dec(v___y_3665_);
if (v___x_3675_ == 0)
{
lean_object* v___y_3676_; uint8_t v___y_3677_; 
{
struct lean_results_1 _res = l_Lean_Meta_getEqnsFor_x3f(v_declName_3600_, v_a_3602_, v_a_3603_, v_a_3604_, v_a_3605_);
v___y_3676_ = _res.v0;
v___y_3677_ = _res.v1;
}
if (v___y_3677_ == 0)
{
if (!lean_is_scalar(v___y_3676_))
{
lean_object* v_val_3679_; 
v_val_3679_ = lean_ctor_get(v___y_3676_, 0);
lean_inc(v_val_3679_);
lean_dec_ref_known(v___y_3676_, 1);
v_origins_3616_ = v_val_3679_;
v___y_3617_ = v_a_3605_;
goto v___jp_3615_;
}
else
{
lean_object* v___x_3678_; 
v___x_3678_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___closed__1));
v_origins_3616_ = v___x_3678_;
v___y_3617_ = v_a_3605_;
goto v___jp_3615_;
}
}
else
{
uint8_t v_tag_3680_; 
lean_dec_ref(v_p_3599_);
v_tag_3680_ = 1;
struct lean_results_1 _res = {v___y_3676_, v_tag_3680_};
return _res;
}
}
else
{
goto v___jp_3668_;
}
}
else
{
lean_dec(v___y_3665_);
goto v___jp_3668_;
}
}
else
{
lean_dec(v___y_3665_);
goto v___jp_3668_;
}
v___jp_3668_:
{
lean_object* v___x_3669_; lean_object* v___x_3670_; lean_object* v___x_3671_; 
v___x_3669_ = lean_unsigned_to_nat(1u);
v___x_3670_ = lean_mk_empty_array_with_capacity(v___x_3669_);
v___x_3671_ = lean_array_push(v___x_3670_, v_declName_3600_);
v_origins_3616_ = v___x_3671_;
v___y_3617_ = v_a_3605_;
goto v___jp_3615_;
}
}
else
{
uint8_t v_tag_3681_; 
lean_dec(v_declName_3600_);
lean_dec_ref(v_p_3599_);
v_tag_3681_ = 1;
struct lean_results_1 _res = {v___y_3665_, v_tag_3681_};
return _res;
}
}
else
{
uint8_t v_tag_3682_; lean_object* v___x_3683_; 
lean_dec(v_declName_3600_);
lean_dec_ref(v_p_3599_);
v_tag_3682_ = 0;
v___x_3683_ = lean_box(v___x_3661_);
struct lean_results_1 _res = {v___x_3683_, v_tag_3682_};
return _res;
}
}
else
{
lean_dec(v_declName_3600_);
lean_dec_ref(v_p_3599_);
struct lean_results_1 _res = {v___y_3662_, v___y_3663_};
return _res;
}
}
case 4:
{
lean_dec(v_declName_3600_);
lean_dec_ref(v_p_3599_);
goto v___jp_3607_;
}
case 5:
{
lean_object* v___x_3684_; uint8_t v_tag_3685_; 
lean_dec_ref_known(v___y_3632_, 1);
v___x_3684_ = lean_apply_1(v_p_3599_, v_declName_3600_);
v_tag_3685_ = 0;
struct lean_results_1 _res = {v___x_3684_, v_tag_3685_};
return _res;
}
case 6:
{
lean_object* v___x_3686_; lean_object* v_ext_3687_; lean_object* v_toEnvExtension_3688_; lean_object* v_env_3689_; lean_object* v_asyncMode_3690_; uint8_t v___x_3691_; lean_object* v___x_3692_; lean_object* v_inj_3693_; lean_object* v___x_3694_; lean_object* v___x_3695_; uint8_t v___x_3696_; uint8_t v_tag_3697_; lean_object* v___x_3698_; 
v___x_3686_ = lean_st_ref_get(v_a_3605_);
v_ext_3687_ = lean_ctor_get(v_ext_3598_, 1);
v_toEnvExtension_3688_ = lean_ctor_get(v_ext_3687_, 0);
v_env_3689_ = lean_ctor_get(v___x_3686_, 0);
lean_inc_ref(v_env_3689_);
lean_dec(v___x_3686_);
v_asyncMode_3690_ = lean_ctor_get(v_toEnvExtension_3688_, 2);
v___x_3691_ = 0;
v___x_3692_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3614_, v_ext_3598_, v_env_3689_, v_asyncMode_3690_, v___x_3691_);
lean_dec_ref(v_env_3689_);
v_inj_3693_ = lean_ctor_get(v___x_3692_, 4);
lean_inc_ref(v_inj_3693_);
lean_dec(v___x_3692_);
v___x_3694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3694_, 0, v_declName_3600_);
v___x_3695_ = l_Lean_Meta_Grind_Theorems_find___redArg(v_inj_3693_, v___x_3694_);
lean_dec_ref_known(v___x_3694_, 1);
lean_dec_ref(v_inj_3693_);
v___x_3696_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__7(v_p_3599_, v___x_3695_);
v_tag_3697_ = 0;
v___x_3698_ = lean_box(v___x_3696_);
struct lean_results_1 _res = {v___x_3698_, v_tag_3697_};
return _res;
}
case 7:
{
goto v___jp_3611_;
}
case 8:
{
uint8_t v_inv_3699_; 
v_inv_3699_ = lean_ctor_get_uint8(v___y_3632_, 1);
lean_dec_ref_known(v___y_3632_, 0);
return l_Lean_Meta_isSimpTheoremFromConstGuardedBy(v_p_3599_, v_declName_3600_, v_inv_3699_, v_a_3602_, v_a_3603_, v_a_3604_, v_a_3605_);
}
case 9:
{
goto v___jp_3611_;
}
case 11:
{
lean_dec(v_declName_3600_);
lean_dec_ref(v_p_3599_);
goto v___jp_3607_;
}
default: 
{
uint8_t v___x_3702_; uint8_t v_tag_3703_; lean_object* v___x_3704_; 
lean_dec(v___y_3632_);
lean_dec(v_declName_3600_);
lean_dec_ref(v_p_3599_);
v___x_3702_ = 0;
v_tag_3703_ = 0;
v___x_3704_ = lean_box(v___x_3702_);
struct lean_results_1 _res = {v___x_3704_, v_tag_3703_};
return _res;
}
}
}
else
{
uint8_t v_tag_3705_; 
lean_dec(v_declName_3600_);
lean_dec_ref(v_p_3599_);
v_tag_3705_ = 1;
struct lean_results_1 _res = {v___y_3632_, v_tag_3705_};
return _res;
}
v___jp_3607_:
{
uint8_t v___x_3608_; uint8_t v_tag_3609_; lean_object* v___x_3610_; 
v___x_3608_ = 0;
v_tag_3609_ = 0;
v___x_3610_ = lean_box(v___x_3608_);
struct lean_results_1 _res = {v___x_3610_, v_tag_3609_};
return _res;
}
v___jp_3611_:
{
lean_object* v___x_3612_; uint8_t v_tag_3613_; 
v___x_3612_ = lean_apply_1(v_p_3599_, v_declName_3600_);
v_tag_3613_ = 0;
struct lean_results_1 _res = {v___x_3612_, v_tag_3613_};
return _res;
}
v___jp_3615_:
{
lean_object* v___x_3618_; lean_object* v_ext_3619_; lean_object* v_toEnvExtension_3620_; lean_object* v_env_3621_; lean_object* v_asyncMode_3622_; uint8_t v___x_3623_; lean_object* v___x_3624_; lean_object* v_ematch_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; uint8_t v___x_3629_; uint8_t v_tag_3630_; lean_object* v___x_3631_; 
v___x_3618_ = lean_st_ref_get(v___y_3617_);
v_ext_3619_ = lean_ctor_get(v_ext_3598_, 1);
v_toEnvExtension_3620_ = lean_ctor_get(v_ext_3619_, 0);
v_env_3621_ = lean_ctor_get(v___x_3618_, 0);
lean_inc_ref(v_env_3621_);
lean_dec(v___x_3618_);
v_asyncMode_3622_ = lean_ctor_get(v_toEnvExtension_3620_, 2);
v___x_3623_ = 0;
v___x_3624_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_3614_, v_ext_3598_, v_env_3621_, v_asyncMode_3622_, v___x_3623_);
lean_dec_ref(v_env_3621_);
v_ematch_3625_ = lean_ctor_get(v___x_3624_, 3);
lean_inc_ref(v_ematch_3625_);
lean_dec(v___x_3624_);
v___x_3626_ = lean_array_to_list(v_origins_3616_);
v___x_3627_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___closed__0));
v___x_3628_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__3(v_ematch_3625_, v___x_3626_, v___x_3627_);
lean_dec(v___x_3626_);
lean_dec_ref(v_ematch_3625_);
v___x_3629_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___elam__0___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__6(v_p_3599_, v___x_3628_);
v_tag_3630_ = 0;
v___x_3631_ = lean_box(v___x_3629_);
struct lean_results_1 _res = {v___x_3631_, v_tag_3630_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy___boxed(lean_object* v_ext_3706_, lean_object* v_p_3707_, lean_object* v_declName_3708_, lean_object* v_stx_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_, lean_object* v_a_3714_){
_start:
{
lean_object* v_res_3715_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy(v_ext_3706_, v_p_3707_, v_declName_3708_, v_stx_3709_, v_a_3710_, v_a_3711_, v_a_3712_, v_a_3713_);
v_res_3715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3715_, 0, _res.v0);
}
lean_dec(v_a_3713_);
lean_dec_ref(v_a_3712_);
lean_dec(v_a_3711_);
lean_dec_ref(v_a_3710_);
lean_dec(v_stx_3709_);
lean_dec_ref(v_ext_3706_);
return v_res_3715_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4(lean_object* v_00_u03b1_3716_, lean_object* v_constName_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4___redArg(v_constName_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4___boxed(lean_object* v_00_u03b1_3725_, lean_object* v_constName_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_){
_start:
{
lean_object* v_res_3732_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4(v_00_u03b1_3725_, v_constName_3726_, v___y_3727_, v___y_3728_, v___y_3729_, v___y_3730_);
v_res_3732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3732_, 0, _res.v0);
}
lean_dec(v___y_3730_);
lean_dec_ref(v___y_3729_);
lean_dec(v___y_3728_);
lean_dec_ref(v___y_3727_);
return v_res_3732_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4(lean_object* v_00_u03b1_3733_, lean_object* v_ref_3734_, lean_object* v_constName_3735_, lean_object* v___y_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___redArg(v_ref_3734_, v_constName_3735_, v___y_3736_, v___y_3737_, v___y_3738_, v___y_3739_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4___boxed(lean_object* v_00_u03b1_3743_, lean_object* v_ref_3744_, lean_object* v_constName_3745_, lean_object* v___y_3746_, lean_object* v___y_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_){
_start:
{
lean_object* v_res_3751_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4(v_00_u03b1_3743_, v_ref_3744_, v_constName_3745_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_);
v_res_3751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3751_, 0, _res.v0);
}
lean_dec(v___y_3749_);
lean_dec_ref(v___y_3748_);
lean_dec(v___y_3747_);
lean_dec_ref(v___y_3746_);
lean_dec(v_ref_3744_);
return v_res_3751_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6(lean_object* v_00_u03b1_3752_, lean_object* v_ref_3753_, lean_object* v_msg_3754_, lean_object* v_declHint_3755_, lean_object* v___y_3756_, lean_object* v___y_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6___redArg(v_ref_3753_, v_msg_3754_, v_declHint_3755_, v___y_3756_, v___y_3757_, v___y_3758_, v___y_3759_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6___boxed(lean_object* v_00_u03b1_3763_, lean_object* v_ref_3764_, lean_object* v_msg_3765_, lean_object* v_declHint_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_, lean_object* v___y_3770_, lean_object* v___y_3771_){
_start:
{
lean_object* v_res_3772_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6(v_00_u03b1_3763_, v_ref_3764_, v_msg_3765_, v_declHint_3766_, v___y_3767_, v___y_3768_, v___y_3769_, v___y_3770_);
v_res_3772_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3772_, 0, _res.v0);
}
lean_dec(v___y_3770_);
lean_dec_ref(v___y_3769_);
lean_dec(v___y_3768_);
lean_dec_ref(v___y_3767_);
lean_dec(v_ref_3764_);
return v_res_3772_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12(lean_object* v_msg_3773_, lean_object* v_declHint_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___redArg(v_msg_3773_, v_declHint_3774_, v___y_3778_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12___boxed(lean_object* v_msg_3782_, lean_object* v_declHint_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_){
_start:
{
lean_object* v_res_3789_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__9_spec__12(v_msg_3782_, v_declHint_3783_, v___y_3784_, v___y_3785_, v___y_3786_, v___y_3787_);
v_res_3789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3789_, 0, _res.v0);
}
lean_dec(v___y_3787_);
lean_dec_ref(v___y_3786_);
lean_dec(v___y_3785_);
lean_dec_ref(v___y_3784_);
return v_res_3789_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10(lean_object* v_00_u03b1_3790_, lean_object* v_ref_3791_, lean_object* v_msg_3792_, lean_object* v___y_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10___redArg(v_ref_3791_, v_msg_3792_, v___y_3793_, v___y_3794_, v___y_3795_, v___y_3796_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10___boxed(lean_object* v_00_u03b1_3800_, lean_object* v_ref_3801_, lean_object* v_msg_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_){
_start:
{
lean_object* v_res_3808_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10(v_00_u03b1_3800_, v_ref_3801_, v_msg_3802_, v___y_3803_, v___y_3804_, v___y_3805_, v___y_3806_);
v_res_3808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3808_, 0, _res.v0);
}
lean_dec(v___y_3806_);
lean_dec_ref(v___y_3805_);
lean_dec(v___y_3804_);
lean_dec_ref(v___y_3803_);
lean_dec(v_ref_3801_);
return v_res_3808_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14(lean_object* v_00_u03b1_3809_, lean_object* v_msg_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v_msg_3810_, v___y_3811_, v___y_3812_, v___y_3813_, v___y_3814_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___boxed(lean_object* v_00_u03b1_3818_, lean_object* v_msg_3819_, lean_object* v___y_3820_, lean_object* v___y_3821_, lean_object* v___y_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_){
_start:
{
lean_object* v_res_3825_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14(v_00_u03b1_3818_, v_msg_3819_, v___y_3820_, v___y_3821_, v___y_3822_, v___y_3823_);
v_res_3825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3825_, 0, _res.v0);
}
lean_dec(v___y_3823_);
lean_dec_ref(v___y_3822_);
lean_dec(v___y_3821_);
lean_dec_ref(v___y_3820_);
return v_res_3825_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__9(void){
_start:
{
lean_object* v___x_3849_; lean_object* v___x_3850_; 
v___x_3849_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__7));
v___x_3850_ = l_Lean_mkAtom(v___x_3849_);
return v___x_3850_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__10(void){
_start:
{
lean_object* v___x_3851_; lean_object* v___x_3852_; lean_object* v___x_3853_; 
v___x_3851_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__9, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__9);
v___x_3852_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__2));
v___x_3853_ = lean_array_push(v___x_3852_, v___x_3851_);
return v___x_3853_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__15(void){
_start:
{
lean_object* v___x_3862_; lean_object* v___x_3863_; 
v___x_3862_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__14));
v___x_3863_ = l_Lean_mkAtom(v___x_3862_);
return v___x_3863_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__16(void){
_start:
{
lean_object* v___x_3864_; lean_object* v___x_3865_; lean_object* v___x_3866_; 
v___x_3864_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__15, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__15_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__15);
v___x_3865_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__2));
v___x_3866_ = lean_array_push(v___x_3865_, v___x_3864_);
return v___x_3866_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__17(void){
_start:
{
lean_object* v___x_3867_; lean_object* v___x_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; 
v___x_3867_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__16, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__16_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__16);
v___x_3868_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__13));
v___x_3869_ = lean_box(2);
v___x_3870_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3870_, 0, v___x_3869_);
lean_ctor_set(v___x_3870_, 1, v___x_3868_);
lean_ctor_set(v___x_3870_, 2, v___x_3867_);
return v___x_3870_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__18(void){
_start:
{
lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; 
v___x_3871_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__17, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__17_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__17);
v___x_3872_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__10, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__10);
v___x_3873_ = lean_array_push(v___x_3872_, v___x_3871_);
return v___x_3873_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__19(void){
_start:
{
lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; 
v___x_3874_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__18, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__18_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__18);
v___x_3875_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__8));
v___x_3876_ = lean_box(2);
v___x_3877_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3877_, 0, v___x_3876_);
lean_ctor_set(v___x_3877_, 1, v___x_3875_);
lean_ctor_set(v___x_3877_, 2, v___x_3874_);
return v___x_3877_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__20(void){
_start:
{
lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3880_; 
v___x_3878_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__19, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__19_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__19);
v___x_3879_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__2));
v___x_3880_ = lean_array_push(v___x_3879_, v___x_3878_);
return v___x_3880_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__21(void){
_start:
{
lean_object* v___x_3881_; lean_object* v___x_3882_; lean_object* v___x_3883_; lean_object* v___x_3884_; 
v___x_3881_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__20, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__20_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__20);
v___x_3882_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__6));
v___x_3883_ = lean_box(2);
v___x_3884_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3884_, 0, v___x_3883_);
lean_ctor_set(v___x_3884_, 1, v___x_3882_);
lean_ctor_set(v___x_3884_, 2, v___x_3881_);
return v___x_3884_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__22(void){
_start:
{
lean_object* v___x_3885_; lean_object* v___x_3886_; lean_object* v___x_3887_; 
v___x_3885_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__21, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__21_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__21);
v___x_3886_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__2));
v___x_3887_ = lean_array_push(v___x_3886_, v___x_3885_);
return v___x_3887_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__23(void){
_start:
{
lean_object* v___x_3888_; lean_object* v___x_3889_; lean_object* v___x_3890_; lean_object* v___x_3891_; 
v___x_3888_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__22, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__22_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__22);
v___x_3889_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__4));
v___x_3890_ = lean_box(2);
v___x_3891_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3891_, 0, v___x_3890_);
lean_ctor_set(v___x_3891_, 1, v___x_3889_);
lean_ctor_set(v___x_3891_, 2, v___x_3888_);
return v___x_3891_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__24(void){
_start:
{
lean_object* v___x_3892_; lean_object* v___x_3893_; lean_object* v___x_3894_; 
v___x_3892_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__23, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__23_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__23);
v___x_3893_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__2));
v___x_3894_ = lean_array_push(v___x_3893_, v___x_3892_);
return v___x_3894_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__25(void){
_start:
{
lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; 
v___x_3895_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__24, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__24_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__24);
v___x_3896_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__1));
v___x_3897_ = lean_box(2);
v___x_3898_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3898_, 0, v___x_3897_);
lean_ctor_set(v___x_3898_, 1, v___x_3896_);
lean_ctor_set(v___x_3898_, 2, v___x_3895_);
return v___x_3898_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1(void){
_start:
{
lean_object* v___x_3899_; 
v___x_3899_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__25, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__25_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__25);
return v___x_3899_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__0(lean_object* v_stx_3902_){
_start:
{
lean_object* v___x_3903_; 
v___x_3903_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__0___closed__0));
return v___x_3903_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__0___boxed(lean_object* v_stx_3904_){
_start:
{
lean_object* v_res_3905_; 
v_res_3905_ = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__0(v_stx_3904_);
lean_dec(v_stx_3904_);
return v_res_3905_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__1(lean_object* v_declName_3906_, lean_object* v_ext_3907_, lean_object* v_____r_3908_, lean_object* v___y_3909_, lean_object* v___y_3910_, lean_object* v___y_3911_, lean_object* v___y_3912_){
_start:
{
uint8_t v___x_3914_; lean_object* v___y_3915_; uint8_t v___y_3916_; 
v___x_3914_ = 0;
lean_inc(v_declName_3906_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCasesAttrCandidate(v_declName_3906_, v___x_3914_, v___y_3911_, v___y_3912_);
v___y_3915_ = _res.v0;
v___y_3916_ = _res.v1;
}
if (v___y_3916_ == 0)
{
uint8_t v___x_3917_; 
v___x_3917_ = lean_unbox(v___y_3915_);
lean_dec(v___y_3915_);
if (v___x_3917_ == 0)
{
lean_object* v___y_3918_; uint8_t v___y_3919_; uint8_t v___x_3920_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isExtTheorem___redArg(v_ext_3907_, v_declName_3906_, v___y_3912_);
v___y_3918_ = _res.v0;
v___y_3919_ = _res.v1;
}
v___x_3920_ = lean_unbox(v___y_3918_);
lean_dec(v___y_3918_);
if (v___x_3920_ == 0)
{
lean_object* v___y_3921_; uint8_t v___y_3922_; uint8_t v___x_3923_; 
lean_inc(v_declName_3906_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isInjectiveTheorem___redArg(v_ext_3907_, v_declName_3906_, v___y_3912_);
v___y_3921_ = _res.v0;
v___y_3922_ = _res.v1;
}
v___x_3923_ = lean_unbox(v___y_3921_);
lean_dec(v___y_3921_);
if (v___x_3923_ == 0)
{
lean_object* v___y_3924_; uint8_t v___y_3925_; uint8_t v___x_3926_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_hasFunCCAttr___redArg(v_ext_3907_, v_declName_3906_, v___y_3912_);
v___y_3924_ = _res.v0;
v___y_3925_ = _res.v1;
}
v___x_3926_ = lean_unbox(v___y_3924_);
lean_dec(v___y_3924_);
if (v___x_3926_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseEMatchAttr(v_ext_3907_, v_declName_3906_, v___y_3909_, v___y_3910_, v___y_3911_, v___y_3912_);
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseFunCCAttr(v_ext_3907_, v_declName_3906_, v___y_3911_, v___y_3912_);
}
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseInjectiveAttr(v_ext_3907_, v_declName_3906_, v___y_3909_, v___y_3910_, v___y_3911_, v___y_3912_);
}
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseExtAttr(v_ext_3907_, v_declName_3906_, v___y_3911_, v___y_3912_);
}
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_eraseCasesAttr(v_ext_3907_, v_declName_3906_, v___y_3911_, v___y_3912_);
}
}
else
{
uint8_t v_tag_3937_; 
lean_dec_ref(v_ext_3907_);
lean_dec(v_declName_3906_);
v_tag_3937_ = 1;
struct lean_results_1 _res = {v___y_3915_, v_tag_3937_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__1___boxed(lean_object* v_declName_3938_, lean_object* v_ext_3939_, lean_object* v_____r_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_){
_start:
{
lean_object* v_res_3946_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__1(v_declName_3938_, v_ext_3939_, v_____r_3940_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_);
v_res_3946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3946_, 0, _res.v0);
}
lean_dec(v___y_3944_);
lean_dec_ref(v___y_3943_);
lean_dec(v___y_3942_);
lean_dec_ref(v___y_3941_);
return v_res_3946_;
}
}
static uint64_t _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__1(void){
_start:
{
lean_object* v___x_3953_; uint64_t v___x_3954_; 
v___x_3953_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__0));
v___x_3954_ = l___private_Lean_Meta_Basic_0__Lean_Meta_Config_toKey(v___x_3953_);
return v___x_3954_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2(void){
_start:
{
uint64_t v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; 
v___x_3955_ = lean_uint64_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__1, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__1);
v___x_3956_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__0));
v___x_3957_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_3957_, 0, v___x_3956_);
lean_ctor_set_uint64(v___x_3957_, sizeof(void*)*1, v___x_3955_);
return v___x_3957_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3(void){
_start:
{
lean_object* v___x_3958_; lean_object* v___x_3959_; 
v___x_3958_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0, &l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0_once, _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default___closed__0);
v___x_3959_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3959_, 0, v___x_3958_);
return v___x_3959_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4(void){
_start:
{
lean_object* v___x_3960_; lean_object* v___x_3961_; lean_object* v___x_3962_; lean_object* v___x_3963_; 
v___x_3960_ = lean_box(1);
v___x_3961_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3);
v___x_3962_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3);
v___x_3963_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3963_, 0, v___x_3962_);
lean_ctor_set(v___x_3963_, 1, v___x_3961_);
lean_ctor_set(v___x_3963_, 2, v___x_3960_);
return v___x_3963_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6(void){
_start:
{
lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; 
v___x_3966_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3);
v___x_3967_ = lean_unsigned_to_nat(0u);
v___x_3968_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_3968_, 0, v___x_3967_);
lean_ctor_set(v___x_3968_, 1, v___x_3967_);
lean_ctor_set(v___x_3968_, 2, v___x_3967_);
lean_ctor_set(v___x_3968_, 3, v___x_3967_);
lean_ctor_set(v___x_3968_, 4, v___x_3966_);
lean_ctor_set(v___x_3968_, 5, v___x_3966_);
lean_ctor_set(v___x_3968_, 6, v___x_3966_);
lean_ctor_set(v___x_3968_, 7, v___x_3966_);
lean_ctor_set(v___x_3968_, 8, v___x_3966_);
lean_ctor_set(v___x_3968_, 9, v___x_3966_);
lean_ctor_set(v___x_3968_, 10, v___x_3966_);
return v___x_3968_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__7(void){
_start:
{
lean_object* v___x_3969_; lean_object* v___x_3970_; 
v___x_3969_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3);
v___x_3970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3970_, 0, v___x_3969_);
lean_ctor_set(v___x_3970_, 1, v___x_3969_);
return v___x_3970_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__8(void){
_start:
{
lean_object* v___x_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; 
v___x_3971_ = lean_unsigned_to_nat(0u);
v___x_3972_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3);
v___x_3973_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_3973_, 0, v___x_3972_);
lean_ctor_set(v___x_3973_, 1, v___x_3972_);
lean_ctor_set(v___x_3973_, 2, v___x_3971_);
return v___x_3973_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9(void){
_start:
{
lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; 
v___x_3974_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__5);
v___x_3975_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__6, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__6_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__6);
v___x_3976_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__8, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__8);
v___x_3977_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__7, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__7);
v___x_3978_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3);
v___x_3979_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__2);
v___x_3980_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_3980_, 0, v___x_3979_);
lean_ctor_set(v___x_3980_, 1, v___x_3978_);
lean_ctor_set(v___x_3980_, 2, v___x_3977_);
lean_ctor_set(v___x_3980_, 3, v___x_3978_);
lean_ctor_set(v___x_3980_, 4, v___x_3978_);
lean_ctor_set(v___x_3980_, 5, v___x_3978_);
lean_ctor_set(v___x_3980_, 6, v___x_3976_);
lean_ctor_set(v___x_3980_, 7, v___x_3975_);
lean_ctor_set(v___x_3980_, 8, v___x_3974_);
return v___x_3980_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10(void){
_start:
{
lean_object* v___x_3981_; lean_object* v___x_3982_; 
v___x_3981_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__3);
v___x_3982_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3982_, 0, v___x_3981_);
lean_ctor_set(v___x_3982_, 1, v___x_3981_);
lean_ctor_set(v___x_3982_, 2, v___x_3981_);
lean_ctor_set(v___x_3982_, 3, v___x_3981_);
lean_ctor_set(v___x_3982_, 4, v___x_3981_);
return v___x_3982_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__12(void){
_start:
{
lean_object* v___x_3984_; lean_object* v___x_3985_; 
v___x_3984_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__11));
v___x_3985_ = l_Lean_stringToMessageData(v___x_3984_);
return v___x_3985_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__14(void){
_start:
{
lean_object* v___x_3987_; lean_object* v___x_3988_; 
v___x_3987_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__13));
v___x_3988_ = l_Lean_stringToMessageData(v___x_3987_);
return v___x_3988_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__16(void){
_start:
{
lean_object* v___x_3990_; lean_object* v___x_3991_; 
v___x_3990_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__15));
v___x_3991_ = l_Lean_stringToMessageData(v___x_3990_);
return v___x_3991_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2(lean_object* v_ext_3992_, lean_object* v___x_3993_, uint8_t v_showInfo_3994_, lean_object* v_attrName_3995_, lean_object* v_declName_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_){
_start:
{
uint8_t v___x_4000_; uint8_t v___x_4001_; lean_object* v___x_4002_; lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; lean_object* v___y_4015_; 
v___x_4000_ = 1;
v___x_4001_ = 0;
v___x_4002_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2);
v___x_4003_ = lean_unsigned_to_nat(0u);
v___x_4004_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3);
v___x_4005_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4);
v___x_4006_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__5));
v___x_4007_ = lean_box(0);
lean_inc(v___x_3993_);
v___x_4008_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4008_, 0, v___x_4002_);
lean_ctor_set(v___x_4008_, 1, v___x_3993_);
lean_ctor_set(v___x_4008_, 2, v___x_4005_);
lean_ctor_set(v___x_4008_, 3, v___x_4006_);
lean_ctor_set(v___x_4008_, 4, v___x_4007_);
lean_ctor_set(v___x_4008_, 5, v___x_4003_);
lean_ctor_set(v___x_4008_, 6, v___x_4007_);
lean_ctor_set_uint8(v___x_4008_, sizeof(void*)*7, v___x_4001_);
lean_ctor_set_uint8(v___x_4008_, sizeof(void*)*7 + 1, v___x_4001_);
lean_ctor_set_uint8(v___x_4008_, sizeof(void*)*7 + 2, v___x_4001_);
lean_ctor_set_uint8(v___x_4008_, sizeof(void*)*7 + 3, v___x_4000_);
v___x_4009_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6);
v___x_4010_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9);
v___x_4011_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10);
v___x_4012_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4012_, 0, v___x_4009_);
lean_ctor_set(v___x_4012_, 1, v___x_4010_);
lean_ctor_set(v___x_4012_, 2, v___x_3993_);
lean_ctor_set(v___x_4012_, 3, v___x_4004_);
lean_ctor_set(v___x_4012_, 4, v___x_4011_);
v___x_4013_ = lean_st_mk_ref(v___x_4012_);
if (v_showInfo_3994_ == 0)
{
lean_object* v___x_4019_; lean_object* v___x_4020_; 
lean_dec(v_attrName_3995_);
v___x_4019_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__1(v_declName_3996_, v_ext_3992_, v___x_4019_, v___x_4008_, v___x_4013_, v___y_3997_, v___y_3998_);
v___x_4020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_4020_, 0, _res.v0);
}
lean_dec_ref_known(v___x_4008_, 7);
v___y_4015_ = v___x_4020_;
goto v___jp_4014_;
}
else
{
lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___x_4026_; lean_object* v___x_4027_; lean_object* v___x_4028_; lean_object* v___y_4029_; uint8_t v___y_4030_; 
lean_dec(v_declName_3996_);
lean_dec_ref(v_ext_3992_);
v___x_4021_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__12, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__12);
v___x_4022_ = l_Lean_MessageData_ofName(v_attrName_3995_);
lean_inc_ref(v___x_4022_);
v___x_4023_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4023_, 0, v___x_4021_);
lean_ctor_set(v___x_4023_, 1, v___x_4022_);
v___x_4024_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__14, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__14_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__14);
v___x_4025_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4025_, 0, v___x_4023_);
lean_ctor_set(v___x_4025_, 1, v___x_4024_);
v___x_4026_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4026_, 0, v___x_4025_);
lean_ctor_set(v___x_4026_, 1, v___x_4022_);
v___x_4027_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__16, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__16_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__16);
v___x_4028_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4028_, 0, v___x_4026_);
lean_ctor_set(v___x_4028_, 1, v___x_4027_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v___x_4028_, v___x_4008_, v___x_4013_, v___y_3997_, v___y_3998_);
v___y_4029_ = _res.v0;
v___y_4030_ = _res.v1;
}
lean_dec(v___x_4013_);
lean_dec_ref_known(v___x_4008_, 7);
struct lean_results_1 _res = {v___y_4029_, v___y_4030_};
return _res;
}
v___jp_4014_:
{
if (lean_ptr_tag(v___y_4015_) == 0)
{
lean_object* v_a_4016_; lean_object* v___x_4017_; uint8_t v_tag_4018_; 
v_a_4016_ = lean_ctor_get(v___y_4015_, 0);
lean_inc(v_a_4016_);
lean_dec_ref_known(v___y_4015_, 1);
v___x_4017_ = lean_st_ref_get(v___x_4013_);
lean_dec(v___x_4013_);
lean_dec(v___x_4017_);
v_tag_4018_ = 0;
struct lean_results_1 _res = {v_a_4016_, v_tag_4018_};
return _res;
}
else
{
lean_dec(v___x_4013_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_4015_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_4015_);
lean_dec_ref(v___y_4015_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___boxed(lean_object* v_ext_4031_, lean_object* v___x_4032_, lean_object* v_showInfo_4033_, lean_object* v_attrName_4034_, lean_object* v_declName_4035_, lean_object* v___y_4036_, lean_object* v___y_4037_, lean_object* v___y_4038_){
_start:
{
uint8_t v_showInfo_boxed_4039_; lean_object* v_res_4040_; 
v_showInfo_boxed_4039_ = lean_unbox(v_showInfo_4033_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2(v_ext_4031_, v___x_4032_, v_showInfo_boxed_4039_, v_attrName_4034_, v_declName_4035_, v___y_4036_, v___y_4037_);
v_res_4040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4040_, 0, _res.v0);
}
lean_dec(v___y_4037_);
lean_dec_ref(v___y_4036_);
return v_res_4040_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg(lean_object* v_ext_4043_, uint8_t v_attrKind_4044_, uint8_t v_showInfo_4045_, uint8_t v_minIndexable_4046_, lean_object* v_as_x27_4047_, lean_object* v_b_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_){
_start:
{
if (!lean_is_scalar(v_as_x27_4047_))
{
lean_object* v_head_4055_; lean_object* v_tail_4056_; lean_object* v___x_4057_; lean_object* v___y_4058_; uint8_t v___y_4059_; 
v_head_4055_ = lean_ctor_get(v_as_x27_4047_, 0);
v_tail_4056_ = lean_ctor_get(v_as_x27_4047_, 1);
v___x_4057_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGlobalSymbolPriorities___redArg(v___y_4052_);
v___y_4058_ = _res.v0;
v___y_4059_ = _res.v1;
}
if (v___y_4059_ == 0)
{
lean_object* v___x_4060_; lean_object* v___y_4061_; uint8_t v___y_4062_; 
v___x_4060_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg___closed__0));
lean_inc(v_head_4055_);
lean_inc_ref(v_ext_4043_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Extension_addEMatchAttr(v_ext_4043_, v_head_4055_, v_attrKind_4044_, v___x_4060_, v___y_4058_, v_showInfo_4045_, v_minIndexable_4046_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_);
v___y_4061_ = _res.v0;
v___y_4062_ = _res.v1;
}
if (v___y_4062_ == 0)
{
lean_dec(v___y_4061_);
v_as_x27_4047_ = v_tail_4056_;
v_b_4048_ = v___x_4057_;
goto _start;
}
else
{
lean_dec_ref(v_ext_4043_);
struct lean_results_1 _res = {v___y_4061_, v___y_4062_};
return _res;
}
}
else
{
uint8_t v_tag_4065_; 
lean_dec_ref(v_ext_4043_);
v_tag_4065_ = 1;
struct lean_results_1 _res = {v___y_4058_, v_tag_4065_};
return _res;
}
}
else
{
uint8_t v_tag_4054_; 
lean_dec_ref(v_ext_4043_);
v_tag_4054_ = 0;
struct lean_results_1 _res = {v_b_4048_, v_tag_4054_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg___boxed(lean_object* v_ext_4066_, lean_object* v_attrKind_4067_, lean_object* v_showInfo_4068_, lean_object* v_minIndexable_4069_, lean_object* v_as_x27_4070_, lean_object* v_b_4071_, lean_object* v___y_4072_, lean_object* v___y_4073_, lean_object* v___y_4074_, lean_object* v___y_4075_, lean_object* v___y_4076_){
_start:
{
uint8_t v_attrKind_boxed_4077_; uint8_t v_showInfo_boxed_4078_; uint8_t v_minIndexable_boxed_4079_; lean_object* v_res_4080_; 
v_attrKind_boxed_4077_ = lean_unbox(v_attrKind_4067_);
v_showInfo_boxed_4078_ = lean_unbox(v_showInfo_4068_);
v_minIndexable_boxed_4079_ = lean_unbox(v_minIndexable_4069_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg(v_ext_4066_, v_attrKind_boxed_4077_, v_showInfo_boxed_4078_, v_minIndexable_boxed_4079_, v_as_x27_4070_, v_b_4071_, v___y_4072_, v___y_4073_, v___y_4074_, v___y_4075_);
v_res_4080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4080_, 0, _res.v0);
}
lean_dec(v___y_4075_);
lean_dec_ref(v___y_4074_);
lean_dec(v___y_4073_);
lean_dec_ref(v___y_4072_);
lean_dec(v_as_x27_4070_);
return v_res_4080_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__1(void){
_start:
{
lean_object* v___x_4082_; lean_object* v___x_4083_; 
v___x_4082_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__0));
v___x_4083_ = l_Lean_stringToMessageData(v___x_4082_);
return v___x_4083_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__3(void){
_start:
{
lean_object* v___x_4085_; lean_object* v___x_4086_; 
v___x_4085_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__2));
v___x_4086_ = l_Lean_stringToMessageData(v___x_4085_);
return v___x_4086_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__5(void){
_start:
{
lean_object* v___x_4088_; lean_object* v___x_4089_; 
v___x_4088_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__4));
v___x_4089_ = l_Lean_stringToMessageData(v___x_4088_);
return v___x_4089_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__7(void){
_start:
{
lean_object* v___x_4091_; lean_object* v___x_4092_; 
v___x_4091_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__6));
v___x_4092_ = l_Lean_stringToMessageData(v___x_4091_);
return v___x_4092_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__10(void){
_start:
{
lean_object* v___x_4096_; lean_object* v___x_4097_; 
v___x_4096_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__9));
v___x_4097_ = l_Lean_stringToMessageData(v___x_4096_);
return v___x_4097_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__12(void){
_start:
{
lean_object* v___x_4099_; lean_object* v___x_4100_; 
v___x_4099_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__11));
v___x_4100_ = l_Lean_stringToMessageData(v___x_4099_);
return v___x_4100_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__14(void){
_start:
{
lean_object* v___x_4102_; lean_object* v___x_4103_; 
v___x_4102_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__13));
v___x_4103_ = l_Lean_stringToMessageData(v___x_4102_);
return v___x_4103_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__16(void){
_start:
{
lean_object* v___x_4105_; lean_object* v___x_4106_; 
v___x_4105_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__15));
v___x_4106_ = l_Lean_stringToMessageData(v___x_4105_);
return v___x_4106_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__18(void){
_start:
{
lean_object* v___x_4108_; lean_object* v___x_4109_; 
v___x_4108_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__17));
v___x_4109_ = l_Lean_stringToMessageData(v___x_4108_);
return v___x_4109_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3(lean_object* v_declName_4110_, uint8_t v_attrKind_4111_, lean_object* v_stx_4112_, lean_object* v_ext_4113_, uint8_t v_showInfo_4114_, uint8_t v_minIndexable_4115_, uint8_t v___x_4116_, lean_object* v_attrName_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_){
_start:
{
lean_object* v___y_4133_; uint8_t v___y_4134_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getAttrKindFromOpt(v_stx_4112_, v___y_4120_, v___y_4121_);
v___y_4133_ = _res.v0;
v___y_4134_ = _res.v1;
}
if (v___y_4134_ == 0)
{
switch(lean_obj_tag(v___y_4133_))
{
case 0:
{
lean_object* v_k_4135_; 
lean_dec(v_attrName_4117_);
lean_dec(v_stx_4112_);
v_k_4135_ = lean_ctor_get(v___y_4133_, 0);
lean_inc(v_k_4135_);
lean_dec_ref_known(v___y_4133_, 1);
if (lean_obj_tag(v_k_4135_) == 9)
{
lean_dec_ref(v_ext_4113_);
lean_dec(v_declName_4110_);
return l_Lean_Meta_Grind_throwInvalidUsrModifier___redArg(v___y_4120_, v___y_4121_);
}
else
{
lean_object* v___y_4138_; uint8_t v___y_4139_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGlobalSymbolPriorities___redArg(v___y_4121_);
v___y_4138_ = _res.v0;
v___y_4139_ = _res.v1;
}
if (v___y_4139_ == 0)
{
return l_Lean_Meta_Grind_Extension_addEMatchAttr(v_ext_4113_, v_declName_4110_, v_attrKind_4111_, v_k_4135_, v___y_4138_, v_showInfo_4114_, v_minIndexable_4115_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
else
{
uint8_t v_tag_4142_; 
lean_dec(v_k_4135_);
lean_dec_ref(v_ext_4113_);
lean_dec(v_declName_4110_);
v_tag_4142_ = 1;
struct lean_results_1 _res = {v___y_4138_, v_tag_4142_};
return _res;
}
}
}
case 1:
{
uint8_t v_eager_4143_; 
lean_dec(v_attrName_4117_);
lean_dec(v_stx_4112_);
v_eager_4143_ = lean_ctor_get_uint8(v___y_4133_, 0);
lean_dec_ref_known(v___y_4133_, 0);
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr(v_ext_4113_, v_declName_4110_, v_eager_4143_, v_attrKind_4111_, v___y_4120_, v___y_4121_);
}
case 2:
{
lean_object* v___y_4146_; uint8_t v___y_4147_; 
lean_dec(v_stx_4112_);
lean_inc(v_declName_4110_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCasesAttrPredicateCandidate_x3f(v_declName_4110_, v___x_4116_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
v___y_4146_ = _res.v0;
v___y_4147_ = _res.v1;
}
if (v___y_4147_ == 0)
{
if (lean_obj_tag(v___y_4146_) == 1)
{
lean_object* v_val_4148_; lean_object* v_ctors_4149_; lean_object* v___x_4150_; lean_object* v___y_4151_; uint8_t v___y_4152_; 
lean_dec(v_attrName_4117_);
lean_dec(v_declName_4110_);
v_val_4148_ = lean_ctor_get(v___y_4146_, 0);
lean_inc(v_val_4148_);
lean_dec_ref_known(v___y_4146_, 1);
v_ctors_4149_ = lean_ctor_get(v_val_4148_, 4);
lean_inc(v_ctors_4149_);
lean_dec(v_val_4148_);
v___x_4150_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg(v_ext_4113_, v_attrKind_4111_, v_showInfo_4114_, v_minIndexable_4115_, v_ctors_4149_, v___x_4150_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
v___y_4151_ = _res.v0;
v___y_4152_ = _res.v1;
}
lean_dec(v_ctors_4149_);
if (v___y_4152_ == 0)
{
uint8_t v_tag_4153_; 
lean_dec(v___y_4151_);
v_tag_4153_ = 0;
struct lean_results_1 _res = {v___x_4150_, v_tag_4153_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_4151_, v___y_4152_};
return _res;
}
}
else
{
lean_object* v___x_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; lean_object* v___x_4157_; lean_object* v___x_4158_; lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; lean_object* v___x_4162_; 
lean_dec(v___y_4146_);
lean_dec_ref(v_ext_4113_);
v___x_4154_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__3, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__3);
v___x_4155_ = l_Lean_MessageData_ofName(v_attrName_4117_);
v___x_4156_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4156_, 0, v___x_4154_);
lean_ctor_set(v___x_4156_, 1, v___x_4155_);
v___x_4157_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__5, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__5);
v___x_4158_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4158_, 0, v___x_4156_);
lean_ctor_set(v___x_4158_, 1, v___x_4157_);
v___x_4159_ = l_Lean_MessageData_ofConstName(v_declName_4110_, v___x_4116_);
v___x_4160_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4160_, 0, v___x_4158_);
lean_ctor_set(v___x_4160_, 1, v___x_4159_);
v___x_4161_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__7, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__7);
v___x_4162_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4162_, 0, v___x_4160_);
lean_ctor_set(v___x_4162_, 1, v___x_4161_);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v___x_4162_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
}
else
{
uint8_t v_tag_4165_; 
lean_dec(v_attrName_4117_);
lean_dec_ref(v_ext_4113_);
lean_dec(v_declName_4110_);
v_tag_4165_ = 1;
struct lean_results_1 _res = {v___y_4146_, v_tag_4165_};
return _res;
}
}
case 3:
{
lean_object* v___y_4166_; uint8_t v___y_4167_; 
lean_dec(v_attrName_4117_);
lean_inc(v_declName_4110_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCasesAttrCandidate_x3f(v_declName_4110_, v___x_4116_, v___y_4120_, v___y_4121_);
v___y_4166_ = _res.v0;
v___y_4167_ = _res.v1;
}
if (v___y_4167_ == 0)
{
if (lean_obj_tag(v___y_4166_) == 1)
{
lean_object* v_val_4168_; lean_object* v___y_4169_; uint8_t v___y_4170_; 
lean_dec(v_stx_4112_);
lean_dec(v_declName_4110_);
v_val_4168_ = lean_ctor_get(v___y_4166_, 0);
lean_inc_n(v_val_4168_, 2);
lean_dec_ref_known(v___y_4166_, 1);
lean_inc_ref(v_ext_4113_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addCasesAttr(v_ext_4113_, v_val_4168_, v___x_4116_, v_attrKind_4111_, v___y_4120_, v___y_4121_);
v___y_4169_ = _res.v0;
v___y_4170_ = _res.v1;
}
if (v___y_4170_ == 0)
{
lean_object* v___y_4171_; uint8_t v___y_4172_; 
lean_dec(v___y_4169_);
{
struct lean_results_1 _res = l_Lean_Meta_isInductivePredicate_x3f(v_val_4168_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
v___y_4171_ = _res.v0;
v___y_4172_ = _res.v1;
}
lean_dec(v_val_4168_);
if (v___y_4172_ == 0)
{
if (lean_obj_tag(v___y_4171_) == 1)
{
lean_object* v_val_4173_; lean_object* v_ctors_4174_; lean_object* v___x_4175_; lean_object* v___y_4176_; uint8_t v___y_4177_; 
v_val_4173_ = lean_ctor_get(v___y_4171_, 0);
lean_inc(v_val_4173_);
lean_dec_ref_known(v___y_4171_, 1);
v_ctors_4174_ = lean_ctor_get(v_val_4173_, 4);
lean_inc(v_ctors_4174_);
lean_dec(v_val_4173_);
v___x_4175_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg(v_ext_4113_, v_attrKind_4111_, v_showInfo_4114_, v_minIndexable_4115_, v_ctors_4174_, v___x_4175_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
v___y_4176_ = _res.v0;
v___y_4177_ = _res.v1;
}
lean_dec(v_ctors_4174_);
if (v___y_4177_ == 0)
{
uint8_t v_tag_4178_; 
lean_dec(v___y_4176_);
v_tag_4178_ = 0;
struct lean_results_1 _res = {v___x_4175_, v_tag_4178_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_4176_, v___y_4177_};
return _res;
}
}
else
{
lean_object* v___x_4179_; uint8_t v_tag_4180_; 
lean_dec(v___y_4171_);
lean_dec_ref(v_ext_4113_);
v___x_4179_ = lean_box(0);
v_tag_4180_ = 0;
struct lean_results_1 _res = {v___x_4179_, v_tag_4180_};
return _res;
}
}
else
{
uint8_t v_tag_4181_; 
lean_dec_ref(v_ext_4113_);
v_tag_4181_ = 1;
struct lean_results_1 _res = {v___y_4171_, v_tag_4181_};
return _res;
}
}
else
{
lean_dec(v_val_4168_);
lean_dec_ref(v_ext_4113_);
struct lean_results_1 _res = {v___y_4169_, v___y_4170_};
return _res;
}
}
else
{
lean_object* v___y_4182_; uint8_t v___y_4183_; 
lean_dec(v___y_4166_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGlobalSymbolPriorities___redArg(v___y_4121_);
v___y_4182_ = _res.v0;
v___y_4183_ = _res.v1;
}
if (v___y_4183_ == 0)
{
return l_Lean_Meta_Grind_Extension_addEMatchAttrAndSuggest(v_ext_4113_, v_stx_4112_, v_declName_4110_, v_attrKind_4111_, v___y_4182_, v_minIndexable_4115_, v_showInfo_4114_, v___x_4116_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
else
{
uint8_t v_tag_4186_; 
lean_dec_ref(v_ext_4113_);
lean_dec(v_stx_4112_);
lean_dec(v_declName_4110_);
v_tag_4186_ = 1;
struct lean_results_1 _res = {v___y_4182_, v_tag_4186_};
return _res;
}
}
}
else
{
uint8_t v_tag_4187_; 
lean_dec_ref(v_ext_4113_);
lean_dec(v_stx_4112_);
lean_dec(v_declName_4110_);
v_tag_4187_ = 1;
struct lean_results_1 _res = {v___y_4166_, v_tag_4187_};
return _res;
}
}
case 4:
{
lean_dec(v_attrName_4117_);
lean_dec(v_stx_4112_);
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addExtAttr(v_ext_4113_, v_declName_4110_, v_attrKind_4111_, v___y_4120_, v___y_4121_);
}
case 5:
{
lean_object* v_prio_4190_; lean_object* v___x_4191_; uint8_t v___x_4192_; 
lean_dec_ref(v_ext_4113_);
lean_dec(v_stx_4112_);
v_prio_4190_ = lean_ctor_get(v___y_4133_, 0);
lean_inc(v_prio_4190_);
lean_dec_ref_known(v___y_4133_, 1);
v___x_4191_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__8));
v___x_4192_ = lean_name_eq(v_attrName_4117_, v___x_4191_);
lean_dec(v_attrName_4117_);
if (v___x_4192_ == 0)
{
lean_object* v___x_4193_; 
lean_dec(v_prio_4190_);
lean_dec(v_declName_4110_);
v___x_4193_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__10, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__10);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v___x_4193_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
else
{
return l_Lean_Meta_Grind_addSymbolPriorityAttr(v_declName_4110_, v_attrKind_4111_, v_prio_4190_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
}
case 6:
{
lean_dec(v_attrName_4117_);
lean_dec(v_stx_4112_);
return l_Lean_Meta_Grind_Extension_addInjectiveAttr(v_ext_4113_, v_declName_4110_, v_attrKind_4111_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
case 7:
{
lean_dec(v_attrName_4117_);
lean_dec(v_stx_4112_);
return l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_addFunCCAttr(v_ext_4113_, v_declName_4110_, v_attrKind_4111_, v___y_4120_, v___y_4121_);
}
case 8:
{
uint8_t v_post_4202_; uint8_t v_inv_4203_; lean_object* v___y_4205_; lean_object* v___y_4206_; lean_object* v___y_4207_; lean_object* v___y_4208_; lean_object* v___x_4212_; uint8_t v___x_4213_; 
lean_dec_ref(v_ext_4113_);
lean_dec(v_stx_4112_);
v_post_4202_ = lean_ctor_get_uint8(v___y_4133_, 0);
v_inv_4203_ = lean_ctor_get_uint8(v___y_4133_, 1);
lean_dec_ref_known(v___y_4133_, 0);
v___x_4212_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__8));
v___x_4213_ = lean_name_eq(v_attrName_4117_, v___x_4212_);
lean_dec(v_attrName_4117_);
if (v___x_4213_ == 0)
{
lean_object* v___x_4214_; 
lean_dec(v_declName_4110_);
v___x_4214_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__12, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__12);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v___x_4214_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
else
{
v___y_4205_ = v___y_4118_;
v___y_4206_ = v___y_4119_;
v___y_4207_ = v___y_4120_;
v___y_4208_ = v___y_4121_;
goto v___jp_4204_;
}
v___jp_4204_:
{
lean_object* v___x_4209_; 
v___x_4209_ = lean_unsigned_to_nat(1000u);
return l_Lean_Meta_Grind_addNormTheorem(v_declName_4110_, v_post_4202_, v_inv_4203_, v_attrKind_4111_, v___x_4209_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_);
}
}
case 9:
{
lean_object* v___x_4217_; uint8_t v___x_4218_; 
lean_dec_ref(v_ext_4113_);
lean_dec(v_stx_4112_);
v___x_4217_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__8));
v___x_4218_ = lean_name_eq(v_attrName_4117_, v___x_4217_);
lean_dec(v_attrName_4117_);
if (v___x_4218_ == 0)
{
lean_object* v___x_4219_; 
lean_dec(v_declName_4110_);
v___x_4219_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__14, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__14_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__14);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v___x_4219_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
else
{
goto v___jp_4123_;
}
}
case 10:
{
uint8_t v_fallback_4222_; lean_object* v___x_4223_; uint8_t v___x_4224_; 
lean_dec_ref(v_ext_4113_);
lean_dec(v_stx_4112_);
v_fallback_4222_ = lean_ctor_get_uint8(v___y_4133_, 0);
lean_dec_ref_known(v___y_4133_, 0);
v___x_4223_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__8));
v___x_4224_ = lean_name_eq(v_attrName_4117_, v___x_4223_);
lean_dec(v_attrName_4117_);
if (v___x_4224_ == 0)
{
lean_object* v___x_4225_; 
lean_dec(v_declName_4110_);
v___x_4225_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__16, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__16_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__16);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v___x_4225_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
else
{
return l_Lean_Meta_Grind_addHomoAttr(v_declName_4110_, v_attrKind_4111_, v_fallback_4222_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
}
case 11:
{
lean_object* v___x_4230_; uint8_t v___x_4231_; 
lean_dec_ref(v_ext_4113_);
lean_dec(v_stx_4112_);
v___x_4230_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__8));
v___x_4231_ = lean_name_eq(v_attrName_4117_, v___x_4230_);
lean_dec(v_attrName_4117_);
if (v___x_4231_ == 0)
{
lean_object* v___x_4232_; 
lean_dec(v_declName_4110_);
v___x_4232_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__18, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__18_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__18);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v___x_4232_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
else
{
return l_Lean_Meta_Grind_addHomoPredAttr(v_declName_4110_, v_attrKind_4111_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_4237_; 
lean_dec(v_attrName_4117_);
lean_dec_ref(v_ext_4113_);
lean_dec(v_stx_4112_);
lean_dec(v_declName_4110_);
v_tag_4237_ = 1;
struct lean_results_1 _res = {v___y_4133_, v_tag_4237_};
return _res;
}
v___jp_4123_:
{
lean_object* v___y_4124_; uint8_t v___y_4125_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNormDeclToUnfold(v_declName_4110_, v_attrKind_4111_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
v___y_4124_ = _res.v0;
v___y_4125_ = _res.v1;
}
if (v___y_4125_ == 0)
{
uint8_t v___x_4126_; 
v___x_4126_ = lean_unbox(v___y_4124_);
lean_dec(v___y_4124_);
if (v___x_4126_ == 0)
{
lean_object* v___x_4127_; 
v___x_4127_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__1, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__1);
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy_spec__4_spec__4_spec__4_spec__6_spec__10_spec__14___redArg(v___x_4127_, v___y_4118_, v___y_4119_, v___y_4120_, v___y_4121_);
}
else
{
lean_object* v___x_4130_; uint8_t v_tag_4131_; 
v___x_4130_ = lean_box(0);
v_tag_4131_ = 0;
struct lean_results_1 _res = {v___x_4130_, v_tag_4131_};
return _res;
}
}
else
{
uint8_t v_tag_4132_; 
v_tag_4132_ = 1;
struct lean_results_1 _res = {v___y_4124_, v_tag_4132_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___boxed(lean_object* v_declName_4238_, lean_object* v_attrKind_4239_, lean_object* v_stx_4240_, lean_object* v_ext_4241_, lean_object* v_showInfo_4242_, lean_object* v_minIndexable_4243_, lean_object* v___x_4244_, lean_object* v_attrName_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_){
_start:
{
uint8_t v_attrKind_boxed_4251_; uint8_t v_showInfo_boxed_4252_; uint8_t v_minIndexable_boxed_4253_; uint8_t v___x_11153__boxed_4254_; lean_object* v_res_4255_; 
v_attrKind_boxed_4251_ = lean_unbox(v_attrKind_4239_);
v_showInfo_boxed_4252_ = lean_unbox(v_showInfo_4242_);
v_minIndexable_boxed_4253_ = lean_unbox(v_minIndexable_4243_);
v___x_11153__boxed_4254_ = lean_unbox(v___x_4244_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3(v_declName_4238_, v_attrKind_boxed_4251_, v_stx_4240_, v_ext_4241_, v_showInfo_boxed_4252_, v_minIndexable_boxed_4253_, v___x_11153__boxed_4254_, v_attrName_4245_, v___y_4246_, v___y_4247_, v___y_4248_, v___y_4249_);
v_res_4255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4255_, 0, _res.v0);
}
lean_dec(v___y_4249_);
lean_dec_ref(v___y_4248_);
lean_dec(v___y_4247_);
lean_dec_ref(v___y_4246_);
return v_res_4255_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_keys_4256_, lean_object* v_k_4257_, uint8_t v_miss_4258_, size_t v_i_4259_){
_start:
{
size_t v___x_4260_; uint8_t v___x_4261_; 
v___x_4260_ = lean_array_size(v_keys_4256_);
v___x_4261_ = lean_usize_dec_lt(v_i_4259_, v___x_4260_);
if (v___x_4261_ == 0)
{
return v_miss_4258_;
}
else
{
lean_object* v_key_4262_; uint8_t v___x_4263_; 
v_key_4262_ = lean_array_uget_borrowed(v_keys_4256_, v_i_4259_);
v___x_4263_ = l_Lean_instBEqExtraModUse_beq(v_k_4257_, v_key_4262_);
if (v___x_4263_ == 0)
{
size_t v___x_4264_; size_t v___x_4265_; 
v___x_4264_ = ((size_t)1ULL);
v___x_4265_ = lean_usize_add(v_i_4259_, v___x_4264_);
v_i_4259_ = v___x_4265_;
goto _start;
}
else
{
return v___x_4263_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7___redArg___boxed(lean_object* v_keys_4267_, lean_object* v_k_4268_, lean_object* v_miss_4269_, lean_object* v_i_4270_){
_start:
{
uint8_t v_miss_boxed_4271_; size_t v_i_boxed_4272_; uint8_t v_res_4273_; lean_object* v_r_4274_; 
v_miss_boxed_4271_ = lean_unbox(v_miss_4269_);
v_i_boxed_4272_ = lean_unbox_usize(v_i_4270_);
lean_dec(v_i_4270_);
v_res_4273_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7___redArg(v_keys_4267_, v_k_4268_, v_miss_boxed_4271_, v_i_boxed_4272_);
lean_dec_ref(v_k_4268_);
lean_dec_ref(v_keys_4267_);
v_r_4274_ = lean_box(v_res_4273_);
return v_r_4274_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4___redArg(lean_object* v_x_4275_, size_t v_x_4276_, lean_object* v_x_4277_){
_start:
{
if (lean_ptr_tag(v_x_4275_) == 0)
{
lean_object* v_es_4278_; lean_object* v___x_4279_; size_t v___x_4280_; size_t v___x_4281_; lean_object* v_j_4282_; lean_object* v___x_4283_; 
v_es_4278_ = lean_ctor_get(v_x_4275_, 0);
v___x_4279_ = lean_box(2);
v___x_4280_ = ((size_t)31ULL);
v___x_4281_ = lean_usize_land(v_x_4276_, v___x_4280_);
v_j_4282_ = lean_usize_to_nat(v___x_4281_);
v___x_4283_ = lean_array_get_borrowed(v___x_4279_, v_es_4278_, v_j_4282_);
lean_dec(v_j_4282_);
switch(lean_obj_tag(v___x_4283_))
{
case 0:
{
lean_object* v_key_4284_; uint8_t v___x_4285_; 
v_key_4284_ = lean_ctor_get(v___x_4283_, 0);
v___x_4285_ = l_Lean_instBEqExtraModUse_beq(v_x_4277_, v_key_4284_);
return v___x_4285_;
}
case 1:
{
lean_object* v_node_4286_; size_t v___x_4287_; size_t v___x_4288_; 
v_node_4286_ = lean_ctor_get(v___x_4283_, 0);
v___x_4287_ = ((size_t)5ULL);
v___x_4288_ = lean_usize_shift_right(v_x_4276_, v___x_4287_);
v_x_4275_ = v_node_4286_;
v_x_4276_ = v___x_4288_;
goto _start;
}
case 2:
{
uint8_t v___x_4290_; 
v___x_4290_ = 0;
return v___x_4290_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_4291_; uint8_t v___x_4292_; size_t v_i_4293_; uint8_t v___x_4294_; 
v_ks_4291_ = lean_ctor_get(v_x_4275_, 0);
v___x_4292_ = 0;
v_i_4293_ = ((size_t)0ULL);
v___x_4294_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7___redArg(v_ks_4291_, v_x_4277_, v___x_4292_, v_i_4293_);
return v___x_4294_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_x_4295_, lean_object* v_x_4296_, lean_object* v_x_4297_){
_start:
{
size_t v_x_11439__boxed_4298_; uint8_t v_res_4299_; lean_object* v_r_4300_; 
v_x_11439__boxed_4298_ = lean_unbox_usize(v_x_4296_);
lean_dec(v_x_4296_);
v_res_4299_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4___redArg(v_x_4295_, v_x_11439__boxed_4298_, v_x_4297_);
lean_dec_ref(v_x_4297_);
lean_dec_ref(v_x_4295_);
v_r_4300_ = lean_box(v_res_4299_);
return v_r_4300_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2___redArg(lean_object* v_x_4301_, lean_object* v_x_4302_){
_start:
{
uint64_t v___x_4303_; size_t v___x_4304_; uint8_t v___x_4305_; 
v___x_4303_ = l_Lean_instHashableExtraModUse_hash(v_x_4302_);
v___x_4304_ = lean_uint64_to_usize(v___x_4303_);
v___x_4305_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4___redArg(v_x_4301_, v___x_4304_, v_x_4302_);
return v___x_4305_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_x_4306_, lean_object* v_x_4307_){
_start:
{
uint8_t v_res_4308_; lean_object* v_r_4309_; 
v_res_4308_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2___redArg(v_x_4306_, v_x_4307_);
lean_dec_ref(v_x_4307_);
lean_dec_ref(v_x_4306_);
v_r_4309_ = lean_box(v_res_4308_);
return v_r_4309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___lam__0(lean_object* v_addEntryFn_4310_, lean_object* v_entry_4311_, lean_object* v_s_4312_){
_start:
{
lean_object* v_importedEntries_4313_; lean_object* v_state_4314_; lean_object* v___x_4316_; uint8_t v_isShared_4317_; uint8_t v_isSharedCheck_4322_; 
v_importedEntries_4313_ = lean_ctor_get(v_s_4312_, 0);
v_state_4314_ = lean_ctor_get(v_s_4312_, 1);
v_isSharedCheck_4322_ = !lean_is_exclusive(v_s_4312_);
if (v_isSharedCheck_4322_ == 0)
{
v___x_4316_ = v_s_4312_;
v_isShared_4317_ = v_isSharedCheck_4322_;
goto v_resetjp_4315_;
}
else
{
lean_inc(v_state_4314_);
lean_inc(v_importedEntries_4313_);
lean_dec(v_s_4312_);
v___x_4316_ = lean_box(0);
v_isShared_4317_ = v_isSharedCheck_4322_;
goto v_resetjp_4315_;
}
v_resetjp_4315_:
{
lean_object* v_state_4318_; lean_object* v___x_4320_; 
v_state_4318_ = lean_apply_2(v_addEntryFn_4310_, v_state_4314_, v_entry_4311_);
if (v_isShared_4317_ == 0)
{
lean_ctor_set(v___x_4316_, 1, v_state_4318_);
v___x_4320_ = v___x_4316_;
goto v_reusejp_4319_;
}
else
{
lean_object* v_reuseFailAlloc_4321_; 
v_reuseFailAlloc_4321_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4321_, 0, v_importedEntries_4313_);
lean_ctor_set(v_reuseFailAlloc_4321_, 1, v_state_4318_);
v___x_4320_ = v_reuseFailAlloc_4321_;
goto v_reusejp_4319_;
}
v_reusejp_4319_:
{
return v___x_4320_;
}
}
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__0(void){
_start:
{
lean_object* v___x_4323_; 
v___x_4323_ = l_Lean_PersistentHashMap_empty___redArg();
return v___x_4323_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__1(void){
_start:
{
lean_object* v___x_4324_; lean_object* v___x_4325_; 
v___x_4324_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__0, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__0_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__0);
v___x_4325_ = lean_thunk_pure(v___x_4324_);
return v___x_4325_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__2(void){
_start:
{
lean_object* v___x_4326_; lean_object* v___x_4327_; lean_object* v___x_4328_; 
v___x_4326_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__1, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__1_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__1);
v___x_4327_ = lean_box(0);
v___x_4328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4328_, 0, v___x_4327_);
lean_ctor_set(v___x_4328_, 1, v___x_4326_);
return v___x_4328_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__3(void){
_start:
{
lean_object* v___x_4329_; lean_object* v___x_4330_; 
v___x_4329_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__2, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__2_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__2);
v___x_4330_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_4329_);
return v___x_4330_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__7(void){
_start:
{
lean_object* v___x_4335_; lean_object* v___x_4336_; 
v___x_4335_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__6));
v___x_4336_ = l_Lean_stringToMessageData(v___x_4335_);
return v___x_4336_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__9(void){
_start:
{
lean_object* v___x_4338_; lean_object* v___x_4339_; 
v___x_4338_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__8));
v___x_4339_ = l_Lean_stringToMessageData(v___x_4338_);
return v___x_4339_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__10(void){
_start:
{
lean_object* v___x_4340_; lean_object* v___x_4341_; 
v___x_4340_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__0));
v___x_4341_ = l_Lean_stringToMessageData(v___x_4340_);
return v___x_4341_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__11(void){
_start:
{
lean_object* v_cls_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; 
v_cls_4342_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__5));
v___x_4343_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f___closed__1));
v___x_4344_ = l_Lean_Name_append(v___x_4343_, v_cls_4342_);
return v___x_4344_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__13(void){
_start:
{
lean_object* v___x_4346_; lean_object* v___x_4347_; 
v___x_4346_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__12));
v___x_4347_ = l_Lean_stringToMessageData(v___x_4346_);
return v___x_4347_;
}
}
static lean_object* _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__15(void){
_start:
{
lean_object* v___x_4349_; lean_object* v___x_4350_; 
v___x_4349_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__14));
v___x_4350_ = l_Lean_stringToMessageData(v___x_4349_);
return v___x_4350_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1(lean_object* v_mod_4355_, uint8_t v_isMeta_4356_, lean_object* v_hint_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_){
_start:
{
lean_object* v___y_4364_; lean_object* v___y_4365_; lean_object* v___y_4366_; lean_object* v___y_4367_; lean_object* v___y_4368_; lean_object* v___y_4369_; lean_object* v___y_4370_; lean_object* v___y_4371_; lean_object* v___y_4372_; lean_object* v___y_4373_; lean_object* v___y_4374_; lean_object* v___x_4395_; lean_object* v_env_4396_; uint8_t v_isExporting_4397_; lean_object* v_entry_4398_; lean_object* v___x_4399_; lean_object* v_env_4400_; lean_object* v___x_4401_; lean_object* v_toEnvExtension_4402_; lean_object* v_addEntryFn_4403_; lean_object* v___x_4404_; lean_object* v___x_4405_; uint8_t v___x_4406_; lean_object* v___x_4407_; lean_object* v___x_4408_; lean_object* v_state_4409_; lean_object* v___x_4411_; uint8_t v_isShared_4412_; uint8_t v_isSharedCheck_4495_; 
v___x_4395_ = lean_st_ref_get(v___y_4361_);
v_env_4396_ = lean_ctor_get(v___x_4395_, 0);
lean_inc_ref(v_env_4396_);
lean_dec(v___x_4395_);
v_isExporting_4397_ = lean_ctor_get_uint8(v_env_4396_, sizeof(void*)*13);
lean_dec_ref(v_env_4396_);
lean_inc(v_mod_4355_);
v_entry_4398_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_4398_, 0, v_mod_4355_);
lean_ctor_set_uint8(v_entry_4398_, sizeof(void*)*1, v_isExporting_4397_);
lean_ctor_set_uint8(v_entry_4398_, sizeof(void*)*1 + 1, v_isMeta_4356_);
v___x_4399_ = lean_st_ref_get(v___y_4361_);
v_env_4400_ = lean_ctor_get(v___x_4399_, 0);
lean_inc_ref(v_env_4400_);
lean_dec(v___x_4399_);
v___x_4401_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_4402_ = lean_ctor_get(v___x_4401_, 0);
v_addEntryFn_4403_ = lean_ctor_get(v___x_4401_, 3);
v___x_4404_ = lean_box(1);
v___x_4405_ = lean_box(0);
v___x_4406_ = 0;
v___x_4407_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__3);
v___x_4408_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4407_, v_toEnvExtension_4402_, v_env_4400_, v___x_4404_, v___x_4405_, v___x_4406_);
lean_dec_ref(v_env_4400_);
v_state_4409_ = lean_ctor_get(v___x_4408_, 1);
v_isSharedCheck_4495_ = !lean_is_exclusive(v___x_4408_);
if (v_isSharedCheck_4495_ == 0)
{
lean_object* v_unused_4496_; 
v_unused_4496_ = lean_ctor_get(v___x_4408_, 0);
lean_dec(v_unused_4496_);
v___x_4411_ = v___x_4408_;
v_isShared_4412_ = v_isSharedCheck_4495_;
goto v_resetjp_4410_;
}
else
{
lean_inc(v_state_4409_);
lean_dec(v___x_4408_);
v___x_4411_ = lean_box(0);
v_isShared_4412_ = v_isSharedCheck_4495_;
goto v_resetjp_4410_;
}
v___jp_4363_:
{
lean_object* v___x_4375_; lean_object* v___x_4376_; lean_object* v___x_4377_; lean_object* v___x_4378_; lean_object* v_mctx_4379_; lean_object* v_zetaDeltaFVarIds_4380_; lean_object* v_postponed_4381_; lean_object* v_diag_4382_; lean_object* v___x_4384_; uint8_t v_isShared_4385_; uint8_t v_isSharedCheck_4393_; 
v___x_4375_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1);
v___x_4376_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_4376_, 0, v___y_4374_);
lean_ctor_set(v___x_4376_, 1, v___y_4367_);
lean_ctor_set(v___x_4376_, 2, v___y_4365_);
lean_ctor_set(v___x_4376_, 3, v___y_4364_);
lean_ctor_set(v___x_4376_, 4, v___y_4371_);
lean_ctor_set(v___x_4376_, 5, v___x_4375_);
lean_ctor_set(v___x_4376_, 6, v___y_4373_);
lean_ctor_set(v___x_4376_, 7, v___y_4369_);
lean_ctor_set(v___x_4376_, 8, v___y_4368_);
lean_ctor_set(v___x_4376_, 9, v___y_4370_);
v___x_4377_ = lean_st_ref_put(v___y_4372_, v___x_4376_);
v___x_4378_ = lean_st_ref_take(v___y_4366_);
v_mctx_4379_ = lean_ctor_get(v___x_4378_, 0);
v_zetaDeltaFVarIds_4380_ = lean_ctor_get(v___x_4378_, 2);
v_postponed_4381_ = lean_ctor_get(v___x_4378_, 3);
v_diag_4382_ = lean_ctor_get(v___x_4378_, 4);
v_isSharedCheck_4393_ = !lean_is_exclusive(v___x_4378_);
if (v_isSharedCheck_4393_ == 0)
{
lean_object* v_unused_4394_; 
v_unused_4394_ = lean_ctor_get(v___x_4378_, 1);
lean_dec(v_unused_4394_);
v___x_4384_ = v___x_4378_;
v_isShared_4385_ = v_isSharedCheck_4393_;
goto v_resetjp_4383_;
}
else
{
lean_inc(v_diag_4382_);
lean_inc(v_postponed_4381_);
lean_inc(v_zetaDeltaFVarIds_4380_);
lean_inc(v_mctx_4379_);
lean_dec(v___x_4378_);
v___x_4384_ = lean_box(0);
v_isShared_4385_ = v_isSharedCheck_4393_;
goto v_resetjp_4383_;
}
v_resetjp_4383_:
{
lean_object* v___x_4386_; lean_object* v___x_4387_; lean_object* v___x_4389_; 
v___x_4386_ = lean_box(0);
v___x_4387_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__7);
if (v_isShared_4385_ == 0)
{
lean_ctor_set(v___x_4384_, 1, v___x_4387_);
v___x_4389_ = v___x_4384_;
goto v_reusejp_4388_;
}
else
{
lean_object* v_reuseFailAlloc_4392_; 
v_reuseFailAlloc_4392_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4392_, 0, v_mctx_4379_);
lean_ctor_set(v_reuseFailAlloc_4392_, 1, v___x_4387_);
lean_ctor_set(v_reuseFailAlloc_4392_, 2, v_zetaDeltaFVarIds_4380_);
lean_ctor_set(v_reuseFailAlloc_4392_, 3, v_postponed_4381_);
lean_ctor_set(v_reuseFailAlloc_4392_, 4, v_diag_4382_);
v___x_4389_ = v_reuseFailAlloc_4392_;
goto v_reusejp_4388_;
}
v_reusejp_4388_:
{
lean_object* v___x_4390_; uint8_t v_tag_4391_; 
v___x_4390_ = lean_st_ref_put(v___y_4366_, v___x_4389_);
v_tag_4391_ = 0;
struct lean_results_1 _res = {v___x_4386_, v_tag_4391_};
return _res;
}
}
}
v_resetjp_4410_:
{
lean_object* v_snd_4413_; lean_object* v___x_4415_; uint8_t v_isShared_4416_; uint8_t v_isSharedCheck_4493_; 
v_snd_4413_ = lean_ctor_get(v_state_4409_, 1);
v_isSharedCheck_4493_ = !lean_is_exclusive(v_state_4409_);
if (v_isSharedCheck_4493_ == 0)
{
lean_object* v_unused_4494_; 
v_unused_4494_ = lean_ctor_get(v_state_4409_, 0);
lean_dec(v_unused_4494_);
v___x_4415_ = v_state_4409_;
v_isShared_4416_ = v_isSharedCheck_4493_;
goto v_resetjp_4414_;
}
else
{
lean_inc(v_snd_4413_);
lean_dec(v_state_4409_);
v___x_4415_ = lean_box(0);
v_isShared_4416_ = v_isSharedCheck_4493_;
goto v_resetjp_4414_;
}
v_resetjp_4414_:
{
lean_object* v___x_4417_; uint8_t v___x_4418_; 
v___x_4417_ = lean_thunk_get_own(v_snd_4413_);
lean_dec(v_snd_4413_);
v___x_4418_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2___redArg(v___x_4417_, v_entry_4398_);
lean_dec(v___x_4417_);
if (v___x_4418_ == 0)
{
lean_object* v_toCold_4419_; lean_object* v_options_4420_; lean_object* v_inheritedTraceOptions_4421_; uint8_t v_hasTrace_4422_; lean_object* v___f_4423_; uint8_t v___x_4424_; lean_object* v___y_4426_; lean_object* v___y_4427_; 
v_toCold_4419_ = lean_ctor_get(v___y_4360_, 0);
v_options_4420_ = lean_ctor_get(v_toCold_4419_, 2);
v_inheritedTraceOptions_4421_ = lean_ctor_get(v_toCold_4419_, 11);
v_hasTrace_4422_ = lean_ctor_get_uint8(v_options_4420_, sizeof(void*)*1);
lean_inc(v_addEntryFn_4403_);
v___f_4423_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___lam__0), 3, 2);
lean_closure_set(v___f_4423_, 0, v_addEntryFn_4403_);
lean_closure_set(v___f_4423_, 1, v_entry_4398_);
v___x_4424_ = 1;
if (v_hasTrace_4422_ == 0)
{
lean_del_object(v___x_4415_);
lean_del_object(v___x_4411_);
lean_dec(v_hint_4357_);
lean_dec(v_mod_4355_);
v___y_4426_ = v___y_4359_;
v___y_4427_ = v___y_4361_;
goto v___jp_4425_;
}
else
{
lean_object* v_cls_4453_; lean_object* v___y_4455_; lean_object* v___y_4456_; lean_object* v___y_4463_; lean_object* v___y_4464_; lean_object* v___x_4478_; uint8_t v___x_4479_; 
v_cls_4453_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__5));
v___x_4478_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__11);
v___x_4479_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4421_, v_options_4420_, v___x_4478_);
if (v___x_4479_ == 0)
{
lean_del_object(v___x_4415_);
lean_del_object(v___x_4411_);
lean_dec(v_hint_4357_);
lean_dec(v_mod_4355_);
v___y_4426_ = v___y_4359_;
v___y_4427_ = v___y_4361_;
goto v___jp_4425_;
}
else
{
lean_object* v___x_4480_; lean_object* v___y_4482_; 
v___x_4480_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__13);
if (v_isExporting_4397_ == 0)
{
lean_object* v___x_4489_; 
v___x_4489_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__18));
v___y_4482_ = v___x_4489_;
goto v___jp_4481_;
}
else
{
lean_object* v___x_4490_; 
v___x_4490_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__19));
v___y_4482_ = v___x_4490_;
goto v___jp_4481_;
}
v___jp_4481_:
{
lean_object* v___x_4483_; lean_object* v___x_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; 
lean_inc_ref(v___y_4482_);
v___x_4483_ = l_Lean_stringToMessageData(v___y_4482_);
v___x_4484_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4484_, 0, v___x_4480_);
lean_ctor_set(v___x_4484_, 1, v___x_4483_);
v___x_4485_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__15);
v___x_4486_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4486_, 0, v___x_4484_);
lean_ctor_set(v___x_4486_, 1, v___x_4485_);
if (v_isMeta_4356_ == 0)
{
lean_object* v___x_4487_; 
v___x_4487_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__16));
v___y_4463_ = v___x_4486_;
v___y_4464_ = v___x_4487_;
goto v___jp_4462_;
}
else
{
lean_object* v___x_4488_; 
v___x_4488_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__17));
v___y_4463_ = v___x_4486_;
v___y_4464_ = v___x_4488_;
goto v___jp_4462_;
}
}
}
v___jp_4454_:
{
lean_object* v___x_4458_; 
if (v_isShared_4416_ == 0)
{
lean_ctor_set_tag(v___x_4415_, 8);
lean_ctor_set(v___x_4415_, 1, v___y_4456_);
lean_ctor_set(v___x_4415_, 0, v___y_4455_);
v___x_4458_ = v___x_4415_;
goto v_reusejp_4457_;
}
else
{
lean_object* v_reuseFailAlloc_4461_; 
v_reuseFailAlloc_4461_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4461_, 0, v___y_4455_);
lean_ctor_set(v_reuseFailAlloc_4461_, 1, v___y_4456_);
v___x_4458_ = v_reuseFailAlloc_4461_;
goto v_reusejp_4457_;
}
v_reusejp_4457_:
{
lean_object* v___y_4459_; uint8_t v___y_4460_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0(v_cls_4453_, v___x_4458_, v___y_4358_, v___y_4359_, v___y_4360_, v___y_4361_);
v___y_4459_ = _res.v0;
v___y_4460_ = _res.v1;
}
if (v___y_4460_ == 0)
{
lean_dec(v___y_4459_);
v___y_4426_ = v___y_4359_;
v___y_4427_ = v___y_4361_;
goto v___jp_4425_;
}
else
{
lean_dec_ref(v___f_4423_);
struct lean_results_1 _res = {v___y_4459_, v___y_4460_};
return _res;
}
}
}
v___jp_4462_:
{
lean_object* v___x_4465_; lean_object* v___x_4467_; 
lean_inc_ref(v___y_4464_);
v___x_4465_ = l_Lean_stringToMessageData(v___y_4464_);
if (v_isShared_4412_ == 0)
{
lean_ctor_set_tag(v___x_4411_, 8);
lean_ctor_set(v___x_4411_, 1, v___x_4465_);
lean_ctor_set(v___x_4411_, 0, v___y_4463_);
v___x_4467_ = v___x_4411_;
goto v_reusejp_4466_;
}
else
{
lean_object* v_reuseFailAlloc_4477_; 
v_reuseFailAlloc_4477_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4477_, 0, v___y_4463_);
lean_ctor_set(v_reuseFailAlloc_4477_, 1, v___x_4465_);
v___x_4467_ = v_reuseFailAlloc_4477_;
goto v_reusejp_4466_;
}
v_reusejp_4466_:
{
lean_object* v___x_4468_; lean_object* v___x_4469_; lean_object* v___x_4470_; lean_object* v___x_4471_; uint8_t v___x_4472_; 
v___x_4468_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__7);
v___x_4469_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4469_, 0, v___x_4467_);
lean_ctor_set(v___x_4469_, 1, v___x_4468_);
v___x_4470_ = l_Lean_MessageData_ofName(v_mod_4355_);
v___x_4471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4471_, 0, v___x_4469_);
lean_ctor_set(v___x_4471_, 1, v___x_4470_);
v___x_4472_ = l_Lean_Name_isAnonymous(v_hint_4357_);
if (v___x_4472_ == 0)
{
lean_object* v___x_4473_; lean_object* v___x_4474_; lean_object* v___x_4475_; 
v___x_4473_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__9);
v___x_4474_ = l_Lean_MessageData_ofName(v_hint_4357_);
v___x_4475_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4475_, 0, v___x_4473_);
lean_ctor_set(v___x_4475_, 1, v___x_4474_);
v___y_4455_ = v___x_4471_;
v___y_4456_ = v___x_4475_;
goto v___jp_4454_;
}
else
{
lean_object* v___x_4476_; 
lean_dec(v_hint_4357_);
v___x_4476_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__10);
v___y_4455_ = v___x_4471_;
v___y_4456_ = v___x_4476_;
goto v___jp_4454_;
}
}
}
}
v___jp_4425_:
{
lean_object* v___x_4428_; uint8_t v_logWrites_4429_; 
v___x_4428_ = lean_st_ref_take(v___y_4427_);
v_logWrites_4429_ = lean_ctor_get_uint8(v_toEnvExtension_4402_, sizeof(void*)*6);
if (v_logWrites_4429_ == 0)
{
lean_object* v_env_4430_; lean_object* v_nextMacroScope_4431_; lean_object* v_ngen_4432_; lean_object* v_auxDeclNGen_4433_; lean_object* v_traceState_4434_; lean_object* v_recordedDeps_4435_; lean_object* v_messages_4436_; lean_object* v_infoState_4437_; lean_object* v_snapshotTasks_4438_; lean_object* v_asyncMode_4439_; lean_object* v___x_4440_; 
v_env_4430_ = lean_ctor_get(v___x_4428_, 0);
lean_inc_ref(v_env_4430_);
v_nextMacroScope_4431_ = lean_ctor_get(v___x_4428_, 1);
lean_inc(v_nextMacroScope_4431_);
v_ngen_4432_ = lean_ctor_get(v___x_4428_, 2);
lean_inc_ref(v_ngen_4432_);
v_auxDeclNGen_4433_ = lean_ctor_get(v___x_4428_, 3);
lean_inc_ref(v_auxDeclNGen_4433_);
v_traceState_4434_ = lean_ctor_get(v___x_4428_, 4);
lean_inc_ref(v_traceState_4434_);
v_recordedDeps_4435_ = lean_ctor_get(v___x_4428_, 6);
lean_inc_ref(v_recordedDeps_4435_);
v_messages_4436_ = lean_ctor_get(v___x_4428_, 7);
lean_inc_ref(v_messages_4436_);
v_infoState_4437_ = lean_ctor_get(v___x_4428_, 8);
lean_inc_ref(v_infoState_4437_);
v_snapshotTasks_4438_ = lean_ctor_get(v___x_4428_, 9);
lean_inc_ref(v_snapshotTasks_4438_);
lean_dec(v___x_4428_);
v_asyncMode_4439_ = lean_ctor_get(v_toEnvExtension_4402_, 2);
lean_inc_ref(v_toEnvExtension_4402_);
v___x_4440_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4402_, v_env_4430_, v___f_4423_, v_asyncMode_4439_, v___x_4405_, v___x_4424_);
v___y_4364_ = v_auxDeclNGen_4433_;
v___y_4365_ = v_ngen_4432_;
v___y_4366_ = v___y_4426_;
v___y_4367_ = v_nextMacroScope_4431_;
v___y_4368_ = v_infoState_4437_;
v___y_4369_ = v_messages_4436_;
v___y_4370_ = v_snapshotTasks_4438_;
v___y_4371_ = v_traceState_4434_;
v___y_4372_ = v___y_4427_;
v___y_4373_ = v_recordedDeps_4435_;
v___y_4374_ = v___x_4440_;
goto v___jp_4363_;
}
else
{
lean_object* v_env_4441_; lean_object* v_nextMacroScope_4442_; lean_object* v_ngen_4443_; lean_object* v_auxDeclNGen_4444_; lean_object* v_traceState_4445_; lean_object* v_recordedDeps_4446_; lean_object* v_messages_4447_; lean_object* v_infoState_4448_; lean_object* v_snapshotTasks_4449_; lean_object* v_asyncMode_4450_; lean_object* v___x_4451_; lean_object* v___x_4452_; 
v_env_4441_ = lean_ctor_get(v___x_4428_, 0);
lean_inc_ref(v_env_4441_);
v_nextMacroScope_4442_ = lean_ctor_get(v___x_4428_, 1);
lean_inc(v_nextMacroScope_4442_);
v_ngen_4443_ = lean_ctor_get(v___x_4428_, 2);
lean_inc_ref(v_ngen_4443_);
v_auxDeclNGen_4444_ = lean_ctor_get(v___x_4428_, 3);
lean_inc_ref(v_auxDeclNGen_4444_);
v_traceState_4445_ = lean_ctor_get(v___x_4428_, 4);
lean_inc_ref(v_traceState_4445_);
v_recordedDeps_4446_ = lean_ctor_get(v___x_4428_, 6);
lean_inc_ref(v_recordedDeps_4446_);
v_messages_4447_ = lean_ctor_get(v___x_4428_, 7);
lean_inc_ref(v_messages_4447_);
v_infoState_4448_ = lean_ctor_get(v___x_4428_, 8);
lean_inc_ref(v_infoState_4448_);
v_snapshotTasks_4449_ = lean_ctor_get(v___x_4428_, 9);
lean_inc_ref(v_snapshotTasks_4449_);
lean_dec(v___x_4428_);
v_asyncMode_4450_ = lean_ctor_get(v_toEnvExtension_4402_, 2);
lean_inc_ref_n(v_toEnvExtension_4402_, 2);
v___x_4451_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_4402_, v_env_4441_);
lean_dec_ref(v_env_4441_);
v___x_4452_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_4402_, v___x_4451_, v___f_4423_, v_asyncMode_4450_, v___x_4405_, v___x_4424_);
v___y_4364_ = v_auxDeclNGen_4444_;
v___y_4365_ = v_ngen_4443_;
v___y_4366_ = v___y_4426_;
v___y_4367_ = v_nextMacroScope_4442_;
v___y_4368_ = v_infoState_4448_;
v___y_4369_ = v_messages_4447_;
v___y_4370_ = v_snapshotTasks_4449_;
v___y_4371_ = v_traceState_4445_;
v___y_4372_ = v___y_4427_;
v___y_4373_ = v_recordedDeps_4446_;
v___y_4374_ = v___x_4452_;
goto v___jp_4363_;
}
}
}
else
{
lean_object* v___x_4491_; uint8_t v_tag_4492_; 
lean_del_object(v___x_4415_);
lean_del_object(v___x_4411_);
lean_dec_ref_known(v_entry_4398_, 1);
lean_dec(v_hint_4357_);
lean_dec(v_mod_4355_);
v___x_4491_ = lean_box(0);
v_tag_4492_ = 0;
struct lean_results_1 _res = {v___x_4491_, v_tag_4492_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___boxed(lean_object* v_mod_4497_, lean_object* v_isMeta_4498_, lean_object* v_hint_4499_, lean_object* v___y_4500_, lean_object* v___y_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_){
_start:
{
uint8_t v_isMeta_boxed_4505_; lean_object* v_res_4506_; 
v_isMeta_boxed_4505_ = lean_unbox(v_isMeta_4498_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1(v_mod_4497_, v_isMeta_boxed_4505_, v_hint_4499_, v___y_4500_, v___y_4501_, v___y_4502_, v___y_4503_);
v_res_4506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4506_, 0, _res.v0);
}
lean_dec(v___y_4503_);
lean_dec_ref(v___y_4502_);
lean_dec(v___y_4501_);
lean_dec_ref(v___y_4500_);
return v_res_4506_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5___redArg(lean_object* v_a_4507_, lean_object* v_x_4508_){
_start:
{
if (!lean_is_scalar(v_x_4508_))
{
lean_object* v_key_4510_; lean_object* v_value_4511_; lean_object* v_tail_4512_; uint8_t v___x_4513_; 
v_key_4510_ = lean_ctor_get(v_x_4508_, 0);
v_value_4511_ = lean_ctor_get(v_x_4508_, 1);
v_tail_4512_ = lean_ctor_get(v_x_4508_, 2);
v___x_4513_ = lean_name_eq(v_key_4510_, v_a_4507_);
if (v___x_4513_ == 0)
{
v_x_4508_ = v_tail_4512_;
goto _start;
}
else
{
lean_object* v___x_4515_; 
lean_inc(v_value_4511_);
v___x_4515_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4515_, 0, v_value_4511_);
return v___x_4515_;
}
}
else
{
lean_object* v___x_4509_; 
v___x_4509_ = lean_box(0);
return v___x_4509_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_a_4516_, lean_object* v_x_4517_){
_start:
{
lean_object* v_res_4518_; 
v_res_4518_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5___redArg(v_a_4516_, v_x_4517_);
lean_dec(v_x_4517_);
lean_dec(v_a_4516_);
return v_res_4518_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___redArg(lean_object* v_m_4519_, lean_object* v_a_4520_){
_start:
{
lean_object* v_buckets_4521_; lean_object* v___x_4522_; uint64_t v___y_4524_; 
v_buckets_4521_ = lean_ctor_get(v_m_4519_, 1);
v___x_4522_ = lean_array_get_size(v_buckets_4521_);
if (lean_obj_tag(v_a_4520_) == 0)
{
uint64_t v___x_4538_; 
v___x_4538_ = 1723ULL;
v___y_4524_ = v___x_4538_;
goto v___jp_4523_;
}
else
{
uint64_t v_hash_4539_; 
v_hash_4539_ = lean_ctor_get_uint64(v_a_4520_, sizeof(void*)*2);
v___y_4524_ = v_hash_4539_;
goto v___jp_4523_;
}
v___jp_4523_:
{
uint64_t v___x_4525_; uint64_t v___x_4526_; uint64_t v_fold_4527_; uint64_t v___x_4528_; uint64_t v___x_4529_; uint64_t v___x_4530_; size_t v___x_4531_; size_t v___x_4532_; size_t v___x_4533_; size_t v___x_4534_; size_t v___x_4535_; lean_object* v___x_4536_; lean_object* v___x_4537_; 
v___x_4525_ = 32ULL;
v___x_4526_ = lean_uint64_shift_right(v___y_4524_, v___x_4525_);
v_fold_4527_ = lean_uint64_xor(v___y_4524_, v___x_4526_);
v___x_4528_ = 16ULL;
v___x_4529_ = lean_uint64_shift_right(v_fold_4527_, v___x_4528_);
v___x_4530_ = lean_uint64_xor(v_fold_4527_, v___x_4529_);
v___x_4531_ = lean_uint64_to_usize(v___x_4530_);
v___x_4532_ = lean_usize_of_nat(v___x_4522_);
v___x_4533_ = ((size_t)1ULL);
v___x_4534_ = lean_usize_sub(v___x_4532_, v___x_4533_);
v___x_4535_ = lean_usize_land(v___x_4531_, v___x_4534_);
v___x_4536_ = lean_array_uget_borrowed(v_buckets_4521_, v___x_4535_);
v___x_4537_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5___redArg(v_a_4520_, v___x_4536_);
return v___x_4537_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___redArg___boxed(lean_object* v_m_4540_, lean_object* v_a_4541_){
_start:
{
lean_object* v_res_4542_; 
v_res_4542_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___redArg(v_m_4540_, v_a_4541_);
lean_dec(v_a_4541_);
lean_dec_ref(v_m_4540_);
return v_res_4542_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__2(lean_object* v___x_4543_, lean_object* v_declName_4544_, lean_object* v_as_4545_, size_t v_sz_4546_, size_t v_i_4547_, lean_object* v_b_4548_, lean_object* v___y_4549_, lean_object* v___y_4550_, lean_object* v___y_4551_, lean_object* v___y_4552_){
_start:
{
uint8_t v___x_4554_; 
v___x_4554_ = lean_usize_dec_lt(v_i_4547_, v_sz_4546_);
if (v___x_4554_ == 0)
{
uint8_t v_tag_4555_; 
lean_dec(v_declName_4544_);
v_tag_4555_ = 0;
struct lean_results_1 _res = {v_b_4548_, v_tag_4555_};
return _res;
}
else
{
lean_object* v___x_4556_; lean_object* v_modules_4557_; lean_object* v___x_4558_; lean_object* v_a_4559_; lean_object* v___x_4560_; lean_object* v_toImport_4561_; lean_object* v_module_4562_; lean_object* v___x_4563_; uint8_t v___x_4564_; lean_object* v___y_4565_; uint8_t v___y_4566_; 
v___x_4556_ = l_Lean_Environment_header(v___x_4543_);
v_modules_4557_ = lean_ctor_get(v___x_4556_, 3);
lean_inc_ref(v_modules_4557_);
lean_dec_ref(v___x_4556_);
v___x_4558_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_4559_ = lean_array_uget_borrowed(v_as_4545_, v_i_4547_);
v___x_4560_ = lean_array_get(v___x_4558_, v_modules_4557_, v_a_4559_);
lean_dec_ref(v_modules_4557_);
v_toImport_4561_ = lean_ctor_get(v___x_4560_, 0);
lean_inc_ref(v_toImport_4561_);
lean_dec(v___x_4560_);
v_module_4562_ = lean_ctor_get(v_toImport_4561_, 0);
lean_inc(v_module_4562_);
lean_dec_ref(v_toImport_4561_);
v___x_4563_ = lean_box(0);
v___x_4564_ = 0;
lean_inc(v_declName_4544_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1(v_module_4562_, v___x_4564_, v_declName_4544_, v___y_4549_, v___y_4550_, v___y_4551_, v___y_4552_);
v___y_4565_ = _res.v0;
v___y_4566_ = _res.v1;
}
if (v___y_4566_ == 0)
{
size_t v___x_4567_; size_t v___x_4568_; 
lean_dec(v___y_4565_);
v___x_4567_ = ((size_t)1ULL);
v___x_4568_ = lean_usize_add(v_i_4547_, v___x_4567_);
v_i_4547_ = v___x_4568_;
v_b_4548_ = v___x_4563_;
goto _start;
}
else
{
lean_dec(v_declName_4544_);
struct lean_results_1 _res = {v___y_4565_, v___y_4566_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__2___boxed(lean_object* v___x_4571_, lean_object* v_declName_4572_, lean_object* v_as_4573_, lean_object* v_sz_4574_, lean_object* v_i_4575_, lean_object* v_b_4576_, lean_object* v___y_4577_, lean_object* v___y_4578_, lean_object* v___y_4579_, lean_object* v___y_4580_, lean_object* v___y_4581_){
_start:
{
size_t v_sz_boxed_4582_; size_t v_i_boxed_4583_; lean_object* v_res_4584_; 
v_sz_boxed_4582_ = lean_unbox_usize(v_sz_4574_);
lean_dec(v_sz_4574_);
v_i_boxed_4583_ = lean_unbox_usize(v_i_4575_);
lean_dec(v_i_4575_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__2(v___x_4571_, v_declName_4572_, v_as_4573_, v_sz_boxed_4582_, v_i_boxed_4583_, v_b_4576_, v___y_4577_, v___y_4578_, v___y_4579_, v___y_4580_);
v_res_4584_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4584_, 0, _res.v0);
}
lean_dec(v___y_4580_);
lean_dec_ref(v___y_4579_);
lean_dec(v___y_4578_);
lean_dec_ref(v___y_4577_);
lean_dec_ref(v_as_4573_);
lean_dec_ref(v___x_4571_);
return v_res_4584_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__0(void){
_start:
{
lean_object* v___x_4585_; 
v___x_4585_ = l_Std_HashMap_instInhabited___redArg();
return v___x_4585_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__1(void){
_start:
{
lean_object* v___x_4586_; lean_object* v___x_4587_; 
v___x_4586_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__0, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__0_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__0);
v___x_4587_ = lean_thunk_pure(v___x_4586_);
return v___x_4587_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__2(void){
_start:
{
lean_object* v___x_4588_; lean_object* v___x_4589_; lean_object* v___x_4590_; 
v___x_4588_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__1, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__1_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__1);
v___x_4589_ = lean_box(0);
v___x_4590_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4590_, 0, v___x_4589_);
lean_ctor_set(v___x_4590_, 1, v___x_4588_);
return v___x_4590_;
}
}
static lean_object* _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__3(void){
_start:
{
lean_object* v___x_4591_; lean_object* v___x_4592_; 
v___x_4591_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__2, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__2_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__2);
v___x_4592_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_4591_);
return v___x_4592_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1(lean_object* v_declName_4595_, uint8_t v_isMeta_4596_, lean_object* v___y_4597_, lean_object* v___y_4598_, lean_object* v___y_4599_, lean_object* v___y_4600_){
_start:
{
lean_object* v___x_4602_; lean_object* v_env_4606_; lean_object* v___y_4608_; lean_object* v___x_4615_; 
v___x_4602_ = lean_st_ref_get(v___y_4600_);
v_env_4606_ = lean_ctor_get(v___x_4602_, 0);
lean_inc_ref(v_env_4606_);
lean_dec(v___x_4602_);
v___x_4615_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_4606_, v_declName_4595_);
if (!lean_is_scalar(v___x_4615_))
{
lean_object* v_val_4616_; lean_object* v___x_4617_; lean_object* v_modules_4618_; lean_object* v___x_4619_; uint8_t v___x_4620_; 
v_val_4616_ = lean_ctor_get(v___x_4615_, 0);
lean_inc(v_val_4616_);
lean_dec_ref_known(v___x_4615_, 1);
v___x_4617_ = l_Lean_Environment_header(v_env_4606_);
v_modules_4618_ = lean_ctor_get(v___x_4617_, 3);
lean_inc_ref(v_modules_4618_);
lean_dec_ref(v___x_4617_);
v___x_4619_ = lean_array_get_size(v_modules_4618_);
v___x_4620_ = lean_nat_dec_lt(v_val_4616_, v___x_4619_);
if (v___x_4620_ == 0)
{
lean_dec_ref(v_modules_4618_);
lean_dec(v_val_4616_);
lean_dec_ref(v_env_4606_);
lean_dec(v_declName_4595_);
goto v___jp_4603_;
}
else
{
lean_object* v___x_4621_; lean_object* v___x_4622_; uint8_t v___y_4624_; 
v___x_4621_ = lean_array_fget(v_modules_4618_, v_val_4616_);
lean_dec(v_val_4616_);
lean_dec_ref(v_modules_4618_);
v___x_4622_ = lean_st_ref_get(v___y_4600_);
if (v_isMeta_4596_ == 0)
{
lean_dec(v___x_4622_);
v___y_4624_ = v_isMeta_4596_;
goto v___jp_4623_;
}
else
{
lean_object* v_env_4642_; lean_object* v___x_4643_; uint8_t v___x_4644_; 
v_env_4642_ = lean_ctor_get(v___x_4622_, 0);
lean_inc_ref(v_env_4642_);
lean_dec(v___x_4622_);
v___x_4643_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_4642_, v_declName_4595_);
lean_inc(v_declName_4595_);
v___x_4644_ = l_Lean_isMarkedMeta(v_env_4642_, v_declName_4595_, v___x_4643_);
lean_dec(v___x_4643_);
lean_dec_ref(v_env_4642_);
if (v___x_4644_ == 0)
{
v___y_4624_ = v_isMeta_4596_;
goto v___jp_4623_;
}
else
{
uint8_t v___x_4645_; 
v___x_4645_ = 0;
v___y_4624_ = v___x_4645_;
goto v___jp_4623_;
}
}
v___jp_4623_:
{
lean_object* v_toImport_4625_; lean_object* v_module_4626_; lean_object* v___y_4627_; uint8_t v___y_4628_; 
v_toImport_4625_ = lean_ctor_get(v___x_4621_, 0);
lean_inc_ref(v_toImport_4625_);
lean_dec(v___x_4621_);
v_module_4626_ = lean_ctor_get(v_toImport_4625_, 0);
lean_inc(v_module_4626_);
lean_dec_ref(v_toImport_4625_);
lean_inc(v_declName_4595_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1(v_module_4626_, v___y_4624_, v_declName_4595_, v___y_4597_, v___y_4598_, v___y_4599_, v___y_4600_);
v___y_4627_ = _res.v0;
v___y_4628_ = _res.v1;
}
if (v___y_4628_ == 0)
{
lean_object* v___x_4629_; lean_object* v_toEnvExtension_4630_; lean_object* v___x_4631_; lean_object* v___x_4632_; uint8_t v___x_4633_; lean_object* v___x_4634_; lean_object* v___x_4635_; lean_object* v_state_4636_; lean_object* v_snd_4637_; lean_object* v___x_4638_; lean_object* v___x_4639_; 
lean_dec(v___y_4627_);
v___x_4629_ = l_Lean_indirectModUseExt;
v_toEnvExtension_4630_ = lean_ctor_get(v___x_4629_, 0);
v___x_4631_ = lean_box(1);
v___x_4632_ = lean_box(0);
v___x_4633_ = 0;
v___x_4634_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__3);
v___x_4635_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_4634_, v_toEnvExtension_4630_, v_env_4606_, v___x_4631_, v___x_4632_, v___x_4633_);
v_state_4636_ = lean_ctor_get(v___x_4635_, 1);
lean_inc(v_state_4636_);
lean_dec(v___x_4635_);
v_snd_4637_ = lean_ctor_get(v_state_4636_, 1);
lean_inc(v_snd_4637_);
lean_dec(v_state_4636_);
v___x_4638_ = lean_thunk_get_own(v_snd_4637_);
lean_dec(v_snd_4637_);
v___x_4639_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___redArg(v___x_4638_, v_declName_4595_);
lean_dec(v___x_4638_);
if (!lean_is_scalar(v___x_4639_))
{
lean_object* v_val_4641_; 
v_val_4641_ = lean_ctor_get(v___x_4639_, 0);
lean_inc(v_val_4641_);
lean_dec_ref_known(v___x_4639_, 1);
v___y_4608_ = v_val_4641_;
goto v___jp_4607_;
}
else
{
lean_object* v___x_4640_; 
v___x_4640_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__4));
v___y_4608_ = v___x_4640_;
goto v___jp_4607_;
}
}
else
{
lean_dec_ref(v_env_4606_);
lean_dec(v_declName_4595_);
struct lean_results_1 _res = {v___y_4627_, v___y_4628_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_4606_);
lean_dec(v_declName_4595_);
goto v___jp_4603_;
}
v___jp_4603_:
{
lean_object* v___x_4604_; uint8_t v_tag_4605_; 
v___x_4604_ = lean_box(0);
v_tag_4605_ = 0;
struct lean_results_1 _res = {v___x_4604_, v_tag_4605_};
return _res;
}
v___jp_4607_:
{
lean_object* v___x_4609_; size_t v_sz_4610_; size_t v___x_4611_; lean_object* v___y_4612_; uint8_t v___y_4613_; 
v___x_4609_ = lean_box(0);
v_sz_4610_ = lean_array_size(v___y_4608_);
v___x_4611_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__2(v_env_4606_, v_declName_4595_, v___y_4608_, v_sz_4610_, v___x_4611_, v___x_4609_, v___y_4597_, v___y_4598_, v___y_4599_, v___y_4600_);
v___y_4612_ = _res.v0;
v___y_4613_ = _res.v1;
}
lean_dec_ref(v___y_4608_);
lean_dec_ref(v_env_4606_);
if (v___y_4613_ == 0)
{
uint8_t v_tag_4614_; 
lean_dec(v___y_4612_);
v_tag_4614_ = 0;
struct lean_results_1 _res = {v___x_4609_, v_tag_4614_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_4612_, v___y_4613_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___boxed(lean_object* v_declName_4646_, lean_object* v_isMeta_4647_, lean_object* v___y_4648_, lean_object* v___y_4649_, lean_object* v___y_4650_, lean_object* v___y_4651_, lean_object* v___y_4652_){
_start:
{
uint8_t v_isMeta_boxed_4653_; lean_object* v_res_4654_; 
v_isMeta_boxed_4653_ = lean_unbox(v_isMeta_4647_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1(v_declName_4646_, v_isMeta_boxed_4653_, v___y_4648_, v___y_4649_, v___y_4650_, v___y_4651_);
v_res_4654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4654_, 0, _res.v0);
}
lean_dec(v___y_4651_);
lean_dec_ref(v___y_4650_);
lean_dec(v___y_4649_);
lean_dec_ref(v___y_4648_);
return v_res_4654_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2___redArg(lean_object* v_x_4655_, uint8_t v_when_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_){
_start:
{
if (v_when_4656_ == 0)
{
lean_object* v___x_4662_; 
lean_inc(v___y_4660_);
lean_inc_ref(v___y_4659_);
lean_inc(v___y_4658_);
lean_inc_ref(v___y_4657_);
v___x_4662_ = lean_apply_5(v_x_4655_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4662_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4662_);
lean_dec_ref(v___x_4662_);
return _res;
}
else
{
uint8_t v___x_4663_; 
v___x_4663_ = 0;
return l_Lean_withExporting___at___00Lean_Meta_Grind_addNormTheorem_spec__0___redArg(v_x_4655_, v___x_4663_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2___redArg___boxed(lean_object* v_x_4666_, lean_object* v_when_4667_, lean_object* v___y_4668_, lean_object* v___y_4669_, lean_object* v___y_4670_, lean_object* v___y_4671_, lean_object* v___y_4672_){
_start:
{
uint8_t v_when_boxed_4673_; lean_object* v_res_4674_; 
v_when_boxed_4673_ = lean_unbox(v_when_4667_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2___redArg(v_x_4666_, v_when_boxed_4673_, v___y_4668_, v___y_4669_, v___y_4670_, v___y_4671_);
v_res_4674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4674_, 0, _res.v0);
}
lean_dec(v___y_4671_);
lean_dec_ref(v___y_4670_);
lean_dec(v___y_4669_);
lean_dec_ref(v___y_4668_);
return v_res_4674_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__4(lean_object* v_ext_4675_, uint8_t v_showInfo_4676_, uint8_t v_minIndexable_4677_, lean_object* v_attrName_4678_, lean_object* v___x_4679_, lean_object* v_declName_4680_, lean_object* v_stx_4681_, uint8_t v_attrKind_4682_, lean_object* v___y_4683_, lean_object* v___y_4684_){
_start:
{
uint8_t v___x_4686_; lean_object* v___x_4687_; lean_object* v___x_4688_; lean_object* v___x_4689_; lean_object* v___x_4690_; lean_object* v___f_4691_; uint8_t v___x_4692_; lean_object* v___x_4693_; lean_object* v___x_4694_; lean_object* v___x_4695_; lean_object* v___x_4696_; lean_object* v___x_4697_; lean_object* v___x_4698_; lean_object* v___x_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; lean_object* v___x_4702_; lean_object* v___x_4703_; lean_object* v___x_4704_; lean_object* v___x_4705_; lean_object* v___x_4706_; lean_object* v___y_4707_; uint8_t v___y_4708_; 
v___x_4686_ = 0;
v___x_4687_ = lean_box(v_attrKind_4682_);
v___x_4688_ = lean_box(v_showInfo_4676_);
v___x_4689_ = lean_box(v_minIndexable_4677_);
v___x_4690_ = lean_box(v___x_4686_);
lean_inc(v_declName_4680_);
v___f_4691_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___boxed), 13, 8);
lean_closure_set(v___f_4691_, 0, v_declName_4680_);
lean_closure_set(v___f_4691_, 1, v___x_4687_);
lean_closure_set(v___f_4691_, 2, v_stx_4681_);
lean_closure_set(v___f_4691_, 3, v_ext_4675_);
lean_closure_set(v___f_4691_, 4, v___x_4688_);
lean_closure_set(v___f_4691_, 5, v___x_4689_);
lean_closure_set(v___f_4691_, 6, v___x_4690_);
lean_closure_set(v___f_4691_, 7, v_attrName_4678_);
v___x_4692_ = 1;
v___x_4693_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2);
v___x_4694_ = lean_unsigned_to_nat(32u);
v___x_4695_ = lean_mk_empty_array_with_capacity(v___x_4694_);
lean_dec_ref(v___x_4695_);
v___x_4696_ = lean_unsigned_to_nat(0u);
v___x_4697_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3);
v___x_4698_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4);
v___x_4699_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__5));
v___x_4700_ = lean_box(0);
lean_inc(v___x_4679_);
v___x_4701_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4701_, 0, v___x_4693_);
lean_ctor_set(v___x_4701_, 1, v___x_4679_);
lean_ctor_set(v___x_4701_, 2, v___x_4698_);
lean_ctor_set(v___x_4701_, 3, v___x_4699_);
lean_ctor_set(v___x_4701_, 4, v___x_4700_);
lean_ctor_set(v___x_4701_, 5, v___x_4696_);
lean_ctor_set(v___x_4701_, 6, v___x_4700_);
lean_ctor_set_uint8(v___x_4701_, sizeof(void*)*7, v___x_4686_);
lean_ctor_set_uint8(v___x_4701_, sizeof(void*)*7 + 1, v___x_4686_);
lean_ctor_set_uint8(v___x_4701_, sizeof(void*)*7 + 2, v___x_4686_);
lean_ctor_set_uint8(v___x_4701_, sizeof(void*)*7 + 3, v___x_4692_);
v___x_4702_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6);
v___x_4703_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9);
v___x_4704_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10);
v___x_4705_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4705_, 0, v___x_4702_);
lean_ctor_set(v___x_4705_, 1, v___x_4703_);
lean_ctor_set(v___x_4705_, 2, v___x_4679_);
lean_ctor_set(v___x_4705_, 3, v___x_4697_);
lean_ctor_set(v___x_4705_, 4, v___x_4704_);
v___x_4706_ = lean_st_mk_ref(v___x_4705_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1(v_declName_4680_, v___x_4686_, v___x_4701_, v___x_4706_, v___y_4683_, v___y_4684_);
v___y_4707_ = _res.v0;
v___y_4708_ = _res.v1;
}
if (v___y_4708_ == 0)
{
lean_object* v___y_4709_; uint8_t v___y_4710_; 
lean_dec(v___y_4707_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2___redArg(v___f_4691_, v___x_4692_, v___x_4701_, v___x_4706_, v___y_4683_, v___y_4684_);
v___y_4709_ = _res.v0;
v___y_4710_ = _res.v1;
}
lean_dec_ref_known(v___x_4701_, 7);
if (v___y_4710_ == 0)
{
lean_object* v___x_4711_; uint8_t v_tag_4712_; 
v___x_4711_ = lean_st_ref_get(v___x_4706_);
lean_dec(v___x_4706_);
lean_dec(v___x_4711_);
v_tag_4712_ = 0;
struct lean_results_1 _res = {v___y_4709_, v_tag_4712_};
return _res;
}
else
{
lean_dec(v___x_4706_);
struct lean_results_1 _res = {v___y_4709_, v___y_4710_};
return _res;
}
}
else
{
lean_dec(v___x_4706_);
lean_dec_ref_known(v___x_4701_, 7);
lean_dec_ref(v___f_4691_);
struct lean_results_1 _res = {v___y_4707_, v___y_4708_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__4___boxed(lean_object* v_ext_4713_, lean_object* v_showInfo_4714_, lean_object* v_minIndexable_4715_, lean_object* v_attrName_4716_, lean_object* v___x_4717_, lean_object* v_declName_4718_, lean_object* v_stx_4719_, lean_object* v_attrKind_4720_, lean_object* v___y_4721_, lean_object* v___y_4722_, lean_object* v___y_4723_){
_start:
{
uint8_t v_showInfo_boxed_4724_; uint8_t v_minIndexable_boxed_4725_; uint8_t v_attrKind_boxed_4726_; lean_object* v_res_4727_; 
v_showInfo_boxed_4724_ = lean_unbox(v_showInfo_4714_);
v_minIndexable_boxed_4725_ = lean_unbox(v_minIndexable_4715_);
v_attrKind_boxed_4726_ = lean_unbox(v_attrKind_4720_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__4(v_ext_4713_, v_showInfo_boxed_4724_, v_minIndexable_boxed_4725_, v_attrName_4716_, v___x_4717_, v_declName_4718_, v_stx_4719_, v_attrKind_boxed_4726_, v___y_4721_, v___y_4722_);
v_res_4727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4727_, 0, _res.v0);
}
lean_dec(v___y_4722_);
lean_dec_ref(v___y_4721_);
return v_res_4727_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__5(lean_object* v___x_4728_, lean_object* v_ext_4729_, lean_object* v_p_4730_, lean_object* v_declName_4731_, lean_object* v_stx_4732_, lean_object* v___y_4733_, lean_object* v___y_4734_){
_start:
{
uint8_t v___x_4736_; uint8_t v___x_4737_; lean_object* v___x_4738_; lean_object* v___x_4739_; lean_object* v___x_4740_; lean_object* v___x_4741_; lean_object* v___x_4742_; lean_object* v___x_4743_; lean_object* v___x_4744_; lean_object* v___x_4745_; lean_object* v___x_4746_; lean_object* v___x_4747_; lean_object* v___x_4748_; lean_object* v___x_4749_; lean_object* v___x_4750_; lean_object* v___x_4751_; lean_object* v___y_4752_; uint8_t v___y_4753_; 
v___x_4736_ = 0;
v___x_4737_ = 1;
v___x_4738_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__2);
v___x_4739_ = lean_unsigned_to_nat(32u);
v___x_4740_ = lean_mk_empty_array_with_capacity(v___x_4739_);
lean_dec_ref(v___x_4740_);
v___x_4741_ = lean_unsigned_to_nat(0u);
v___x_4742_ = lean_obj_once(&l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3, &l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3_once, _init_l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0___closed__3);
v___x_4743_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__4);
v___x_4744_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__5));
v___x_4745_ = lean_box(0);
lean_inc(v___x_4728_);
v___x_4746_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4746_, 0, v___x_4738_);
lean_ctor_set(v___x_4746_, 1, v___x_4728_);
lean_ctor_set(v___x_4746_, 2, v___x_4743_);
lean_ctor_set(v___x_4746_, 3, v___x_4744_);
lean_ctor_set(v___x_4746_, 4, v___x_4745_);
lean_ctor_set(v___x_4746_, 5, v___x_4741_);
lean_ctor_set(v___x_4746_, 6, v___x_4745_);
lean_ctor_set_uint8(v___x_4746_, sizeof(void*)*7, v___x_4736_);
lean_ctor_set_uint8(v___x_4746_, sizeof(void*)*7 + 1, v___x_4736_);
lean_ctor_set_uint8(v___x_4746_, sizeof(void*)*7 + 2, v___x_4736_);
lean_ctor_set_uint8(v___x_4746_, sizeof(void*)*7 + 3, v___x_4737_);
v___x_4747_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__6);
v___x_4748_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__9);
v___x_4749_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___closed__10);
v___x_4750_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4750_, 0, v___x_4747_);
lean_ctor_set(v___x_4750_, 1, v___x_4748_);
lean_ctor_set(v___x_4750_, 2, v___x_4728_);
lean_ctor_set(v___x_4750_, 3, v___x_4742_);
lean_ctor_set(v___x_4750_, 4, v___x_4749_);
v___x_4751_ = lean_st_mk_ref(v___x_4750_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_Extension_isGuardedBy(v_ext_4729_, v_p_4730_, v_declName_4731_, v_stx_4732_, v___x_4746_, v___x_4751_, v___y_4733_, v___y_4734_);
v___y_4752_ = _res.v0;
v___y_4753_ = _res.v1;
}
lean_dec_ref_known(v___x_4746_, 7);
if (v___y_4753_ == 0)
{
lean_object* v___x_4754_; uint8_t v_tag_4755_; 
v___x_4754_ = lean_st_ref_get(v___x_4751_);
lean_dec(v___x_4751_);
lean_dec(v___x_4754_);
v_tag_4755_ = 0;
struct lean_results_1 _res = {v___y_4752_, v_tag_4755_};
return _res;
}
else
{
lean_dec(v___x_4751_);
struct lean_results_1 _res = {v___y_4752_, v___y_4753_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__5___boxed(lean_object* v___x_4756_, lean_object* v_ext_4757_, lean_object* v_p_4758_, lean_object* v_declName_4759_, lean_object* v_stx_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_, lean_object* v___y_4763_){
_start:
{
lean_object* v_res_4764_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__5(v___x_4756_, v_ext_4757_, v_p_4758_, v_declName_4759_, v_stx_4760_, v___y_4761_, v___y_4762_);
v_res_4764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4764_, 0, _res.v0);
}
lean_dec(v___y_4762_);
lean_dec_ref(v___y_4761_);
lean_dec(v_stx_4760_);
lean_dec_ref(v_ext_4757_);
return v_res_4764_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr(lean_object* v_attrName_4788_, uint8_t v_minIndexable_4789_, uint8_t v_showInfo_4790_, lean_object* v_ext_4791_, lean_object* v_ref_4792_){
_start:
{
lean_object* v___f_4794_; lean_object* v___x_4795_; lean_object* v___x_4796_; lean_object* v___f_4797_; lean_object* v___x_4798_; lean_object* v___x_4799_; lean_object* v___f_4800_; lean_object* v___y_4802_; lean_object* v___y_4803_; lean_object* v___f_4846_; lean_object* v___y_4848_; 
v___f_4794_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__0));
v___x_4795_ = lean_box(1);
v___x_4796_ = lean_box(v_showInfo_4790_);
lean_inc_n(v_attrName_4788_, 2);
lean_inc_ref_n(v_ext_4791_, 2);
v___f_4797_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__2___boxed), 8, 4);
lean_closure_set(v___f_4797_, 0, v_ext_4791_);
lean_closure_set(v___f_4797_, 1, v___x_4795_);
lean_closure_set(v___f_4797_, 2, v___x_4796_);
lean_closure_set(v___f_4797_, 3, v_attrName_4788_);
v___x_4798_ = lean_box(v_showInfo_4790_);
v___x_4799_ = lean_box(v_minIndexable_4789_);
v___f_4800_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__4___boxed), 11, 5);
lean_closure_set(v___f_4800_, 0, v_ext_4791_);
lean_closure_set(v___f_4800_, 1, v___x_4798_);
lean_closure_set(v___f_4800_, 2, v___x_4799_);
lean_closure_set(v___f_4800_, 3, v_attrName_4788_);
lean_closure_set(v___f_4800_, 4, v___x_4795_);
v___f_4846_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__5___boxed), 8, 2);
lean_closure_set(v___f_4846_, 0, v___x_4795_);
lean_closure_set(v___f_4846_, 1, v_ext_4791_);
if (v_minIndexable_4789_ == 0)
{
if (v_showInfo_4790_ == 0)
{
lean_inc(v_attrName_4788_);
v___y_4848_ = v_attrName_4788_;
goto v___jp_4847_;
}
else
{
lean_object* v___x_4878_; lean_object* v___x_4879_; 
v___x_4878_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__20));
lean_inc(v_attrName_4788_);
v___x_4879_ = lean_name_append_after(v_attrName_4788_, v___x_4878_);
v___y_4848_ = v___x_4879_;
goto v___jp_4847_;
}
}
else
{
if (v_showInfo_4790_ == 0)
{
lean_object* v___x_4880_; lean_object* v___x_4881_; 
v___x_4880_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__21));
lean_inc(v_attrName_4788_);
v___x_4881_ = lean_name_append_after(v_attrName_4788_, v___x_4880_);
v___y_4848_ = v___x_4881_;
goto v___jp_4847_;
}
else
{
lean_object* v___x_4882_; lean_object* v___x_4883_; 
v___x_4882_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__22));
lean_inc(v_attrName_4788_);
v___x_4883_ = lean_name_append_after(v_attrName_4788_, v___x_4882_);
v___y_4848_ = v___x_4883_;
goto v___jp_4847_;
}
}
v___jp_4801_:
{
lean_object* v___x_4804_; uint8_t v___x_4805_; lean_object* v___x_4806_; lean_object* v___x_4807_; lean_object* v___x_4808_; lean_object* v___x_4809_; lean_object* v___x_4810_; lean_object* v___x_4811_; lean_object* v___x_4812_; lean_object* v___x_4813_; lean_object* v___x_4814_; lean_object* v___x_4815_; lean_object* v___x_4816_; lean_object* v___x_4817_; lean_object* v___x_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; lean_object* v___x_4821_; lean_object* v___x_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; lean_object* v___x_4825_; lean_object* v___x_4826_; lean_object* v___x_4827_; lean_object* v___x_4828_; lean_object* v___x_4829_; lean_object* v___x_4830_; lean_object* v___x_4831_; lean_object* v___x_4832_; lean_object* v___x_4833_; lean_object* v___x_4834_; lean_object* v___x_4835_; lean_object* v___x_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; lean_object* v___x_4840_; uint8_t v___x_4841_; lean_object* v___x_4842_; lean_object* v___x_4843_; 
v___x_4804_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__1));
v___x_4805_ = 1;
v___x_4806_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4788_, v___x_4805_);
v___x_4807_ = lean_string_append(v___x_4804_, v___x_4806_);
v___x_4808_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__2));
v___x_4809_ = lean_string_append(v___x_4807_, v___x_4808_);
v___x_4810_ = lean_string_append(v___x_4809_, v___x_4806_);
v___x_4811_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__3));
v___x_4812_ = lean_string_append(v___x_4810_, v___x_4811_);
v___x_4813_ = lean_string_append(v___x_4812_, v___x_4806_);
v___x_4814_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__4));
v___x_4815_ = lean_string_append(v___x_4813_, v___x_4814_);
v___x_4816_ = lean_string_append(v___x_4815_, v___x_4806_);
v___x_4817_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__5));
v___x_4818_ = lean_string_append(v___x_4816_, v___x_4817_);
v___x_4819_ = lean_string_append(v___x_4818_, v___x_4806_);
v___x_4820_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__6));
v___x_4821_ = lean_string_append(v___x_4819_, v___x_4820_);
v___x_4822_ = lean_string_append(v___x_4821_, v___x_4806_);
v___x_4823_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__7));
v___x_4824_ = lean_string_append(v___x_4822_, v___x_4823_);
v___x_4825_ = lean_string_append(v___x_4824_, v___x_4806_);
v___x_4826_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__8));
v___x_4827_ = lean_string_append(v___x_4825_, v___x_4826_);
v___x_4828_ = lean_string_append(v___x_4827_, v___x_4806_);
v___x_4829_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__9));
v___x_4830_ = lean_string_append(v___x_4828_, v___x_4829_);
v___x_4831_ = lean_string_append(v___x_4830_, v___x_4806_);
v___x_4832_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__10));
v___x_4833_ = lean_string_append(v___x_4831_, v___x_4832_);
v___x_4834_ = lean_string_append(v___x_4833_, v___x_4806_);
v___x_4835_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__11));
v___x_4836_ = lean_string_append(v___x_4834_, v___x_4835_);
v___x_4837_ = lean_string_append(v___x_4836_, v___x_4806_);
lean_dec_ref(v___x_4806_);
v___x_4838_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__12));
v___x_4839_ = lean_string_append(v___x_4837_, v___x_4838_);
v___x_4840_ = lean_string_append(v___y_4803_, v___x_4839_);
lean_dec_ref(v___x_4839_);
v___x_4841_ = 1;
v___x_4842_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_4842_, 0, v_ref_4792_);
lean_ctor_set(v___x_4842_, 1, v___y_4802_);
lean_ctor_set(v___x_4842_, 2, v___x_4840_);
lean_ctor_set_uint8(v___x_4842_, sizeof(void*)*3, v___x_4841_);
v___x_4843_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4843_, 0, v___x_4842_);
lean_ctor_set(v___x_4843_, 1, v___f_4800_);
lean_ctor_set(v___x_4843_, 2, v___f_4797_);
lean_ctor_set(v___x_4843_, 3, v___f_4794_);
return l_Lean_registerBuiltinAttribute(v___x_4843_);
}
v___jp_4847_:
{
lean_object* v___y_4849_; uint8_t v___y_4850_; 
lean_inc(v___y_4848_);
{
struct lean_results_1 _res = l_Lean_registerAutomationAttr(v___y_4848_, v___f_4846_);
v___y_4849_ = _res.v0;
v___y_4850_ = _res.v1;
}
if (v___y_4850_ == 0)
{
lean_dec(v___y_4849_);
if (v_minIndexable_4789_ == 0)
{
if (v_showInfo_4790_ == 0)
{
lean_object* v___x_4851_; uint8_t v___x_4852_; lean_object* v___x_4853_; lean_object* v___x_4854_; lean_object* v___x_4855_; lean_object* v___x_4856_; 
v___x_4851_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__13));
v___x_4852_ = 1;
lean_inc(v_attrName_4788_);
v___x_4853_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4788_, v___x_4852_);
v___x_4854_ = lean_string_append(v___x_4851_, v___x_4853_);
lean_dec_ref(v___x_4853_);
v___x_4855_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__14));
v___x_4856_ = lean_string_append(v___x_4854_, v___x_4855_);
v___y_4802_ = v___y_4848_;
v___y_4803_ = v___x_4856_;
goto v___jp_4801_;
}
else
{
lean_object* v___x_4857_; lean_object* v___x_4858_; lean_object* v___x_4859_; lean_object* v___x_4860_; lean_object* v___x_4861_; lean_object* v___x_4862_; lean_object* v___x_4863_; lean_object* v___x_4864_; 
v___x_4857_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__13));
lean_inc(v_attrName_4788_);
v___x_4858_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4788_, v_showInfo_4790_);
v___x_4859_ = lean_string_append(v___x_4857_, v___x_4858_);
v___x_4860_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__15));
v___x_4861_ = lean_string_append(v___x_4859_, v___x_4860_);
v___x_4862_ = lean_string_append(v___x_4861_, v___x_4858_);
lean_dec_ref(v___x_4858_);
v___x_4863_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__16));
v___x_4864_ = lean_string_append(v___x_4862_, v___x_4863_);
v___y_4802_ = v___y_4848_;
v___y_4803_ = v___x_4864_;
goto v___jp_4801_;
}
}
else
{
if (v_showInfo_4790_ == 0)
{
lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; lean_object* v___x_4869_; 
v___x_4865_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__13));
lean_inc(v_attrName_4788_);
v___x_4866_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4788_, v_minIndexable_4789_);
v___x_4867_ = lean_string_append(v___x_4865_, v___x_4866_);
lean_dec_ref(v___x_4866_);
v___x_4868_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__17));
v___x_4869_ = lean_string_append(v___x_4867_, v___x_4868_);
v___y_4802_ = v___y_4848_;
v___y_4803_ = v___x_4869_;
goto v___jp_4801_;
}
else
{
lean_object* v___x_4870_; lean_object* v___x_4871_; lean_object* v___x_4872_; lean_object* v___x_4873_; lean_object* v___x_4874_; lean_object* v___x_4875_; lean_object* v___x_4876_; lean_object* v___x_4877_; 
v___x_4870_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__13));
lean_inc(v_attrName_4788_);
v___x_4871_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_attrName_4788_, v_showInfo_4790_);
v___x_4872_ = lean_string_append(v___x_4870_, v___x_4871_);
v___x_4873_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__18));
v___x_4874_ = lean_string_append(v___x_4872_, v___x_4873_);
v___x_4875_ = lean_string_append(v___x_4874_, v___x_4871_);
lean_dec_ref(v___x_4871_);
v___x_4876_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___closed__19));
v___x_4877_ = lean_string_append(v___x_4875_, v___x_4876_);
v___y_4802_ = v___y_4848_;
v___y_4803_ = v___x_4877_;
goto v___jp_4801_;
}
}
}
else
{
lean_dec(v___y_4848_);
lean_dec_ref(v___f_4800_);
lean_dec_ref(v___f_4797_);
lean_dec(v_ref_4792_);
lean_dec(v_attrName_4788_);
struct lean_results_1 _res = {v___y_4849_, v___y_4850_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___boxed(lean_object* v_attrName_4884_, lean_object* v_minIndexable_4885_, lean_object* v_showInfo_4886_, lean_object* v_ext_4887_, lean_object* v_ref_4888_, lean_object* v_a_4889_){
_start:
{
uint8_t v_minIndexable_boxed_4890_; uint8_t v_showInfo_boxed_4891_; lean_object* v_res_4892_; 
v_minIndexable_boxed_4890_ = lean_unbox(v_minIndexable_4885_);
v_showInfo_boxed_4891_ = lean_unbox(v_showInfo_4886_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr(v_attrName_4884_, v_minIndexable_boxed_4890_, v_showInfo_boxed_4891_, v_ext_4887_, v_ref_4888_);
v_res_4892_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4892_, 0, _res.v0);
}
return v_res_4892_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0(lean_object* v_ext_4893_, uint8_t v_attrKind_4894_, uint8_t v_showInfo_4895_, uint8_t v_minIndexable_4896_, lean_object* v_as_4897_, lean_object* v_as_x27_4898_, lean_object* v_b_4899_, lean_object* v_a_4900_, lean_object* v___y_4901_, lean_object* v___y_4902_, lean_object* v___y_4903_, lean_object* v___y_4904_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___redArg(v_ext_4893_, v_attrKind_4894_, v_showInfo_4895_, v_minIndexable_4896_, v_as_x27_4898_, v_b_4899_, v___y_4901_, v___y_4902_, v___y_4903_, v___y_4904_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0___boxed(lean_object* v_ext_4908_, lean_object* v_attrKind_4909_, lean_object* v_showInfo_4910_, lean_object* v_minIndexable_4911_, lean_object* v_as_4912_, lean_object* v_as_x27_4913_, lean_object* v_b_4914_, lean_object* v_a_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_, lean_object* v___y_4919_, lean_object* v___y_4920_){
_start:
{
uint8_t v_attrKind_boxed_4921_; uint8_t v_showInfo_boxed_4922_; uint8_t v_minIndexable_boxed_4923_; lean_object* v_res_4924_; 
v_attrKind_boxed_4921_ = lean_unbox(v_attrKind_4909_);
v_showInfo_boxed_4922_ = lean_unbox(v_showInfo_4910_);
v_minIndexable_boxed_4923_ = lean_unbox(v_minIndexable_4911_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__0(v_ext_4908_, v_attrKind_boxed_4921_, v_showInfo_boxed_4922_, v_minIndexable_boxed_4923_, v_as_4912_, v_as_x27_4913_, v_b_4914_, v_a_4915_, v___y_4916_, v___y_4917_, v___y_4918_, v___y_4919_);
v_res_4924_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4924_, 0, _res.v0);
}
lean_dec(v___y_4919_);
lean_dec_ref(v___y_4918_);
lean_dec(v___y_4917_);
lean_dec_ref(v___y_4916_);
lean_dec(v_as_x27_4913_);
lean_dec(v_as_4912_);
return v_res_4924_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2(lean_object* v_00_u03b1_4925_, lean_object* v_x_4926_, uint8_t v_when_4927_, lean_object* v___y_4928_, lean_object* v___y_4929_, lean_object* v___y_4930_, lean_object* v___y_4931_){
_start:
{
return l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2___redArg(v_x_4926_, v_when_4927_, v___y_4928_, v___y_4929_, v___y_4930_, v___y_4931_);
}
}
LEAN_EXPORT lean_object* l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2___boxed(lean_object* v_00_u03b1_4935_, lean_object* v_x_4936_, lean_object* v_when_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_, lean_object* v___y_4942_){
_start:
{
uint8_t v_when_boxed_4943_; lean_object* v_res_4944_; 
v_when_boxed_4943_ = lean_unbox(v_when_4937_);
{
struct lean_results_1 _res = l_Lean_withoutExporting___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__2(v_00_u03b1_4935_, v_x_4936_, v_when_boxed_4943_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_);
v_res_4944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4944_, 0, _res.v0);
}
lean_dec(v___y_4941_);
lean_dec_ref(v___y_4940_);
lean_dec(v___y_4939_);
lean_dec_ref(v___y_4938_);
return v_res_4944_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3(lean_object* v_00_u03b2_4945_, lean_object* v_m_4946_, lean_object* v_a_4947_){
_start:
{
lean_object* v___x_4948_; 
v___x_4948_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___redArg(v_m_4946_, v_a_4947_);
return v___x_4948_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___boxed(lean_object* v_00_u03b2_4949_, lean_object* v_m_4950_, lean_object* v_a_4951_){
_start:
{
lean_object* v_res_4952_; 
v_res_4952_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3(v_00_u03b2_4949_, v_m_4950_, v_a_4951_);
lean_dec(v_a_4951_);
lean_dec_ref(v_m_4950_);
return v_res_4952_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_4953_, lean_object* v_x_4954_, lean_object* v_x_4955_){
_start:
{
uint8_t v___x_4956_; 
v___x_4956_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2___redArg(v_x_4954_, v_x_4955_);
return v___x_4956_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_4957_, lean_object* v_x_4958_, lean_object* v_x_4959_){
_start:
{
uint8_t v_res_4960_; lean_object* v_r_4961_; 
v_res_4960_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2(v_00_u03b2_4957_, v_x_4958_, v_x_4959_);
lean_dec_ref(v_x_4959_);
lean_dec_ref(v_x_4958_);
v_r_4961_ = lean_box(v_res_4960_);
return v_r_4961_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5(lean_object* v_00_u03b2_4962_, lean_object* v_a_4963_, lean_object* v_x_4964_){
_start:
{
lean_object* v___x_4965_; 
v___x_4965_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5___redArg(v_a_4963_, v_x_4964_);
return v___x_4965_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b2_4966_, lean_object* v_a_4967_, lean_object* v_x_4968_){
_start:
{
lean_object* v_res_4969_; 
v_res_4969_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3_spec__5(v_00_u03b2_4966_, v_a_4967_, v_x_4968_);
lean_dec(v_x_4968_);
lean_dec(v_a_4967_);
return v_res_4969_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_4970_, lean_object* v_x_4971_, size_t v_x_4972_, lean_object* v_x_4973_){
_start:
{
uint8_t v___x_4974_; 
v___x_4974_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4___redArg(v_x_4971_, v_x_4972_, v_x_4973_);
return v___x_4974_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b2_4975_, lean_object* v_x_4976_, lean_object* v_x_4977_, lean_object* v_x_4978_){
_start:
{
size_t v_x_12741__boxed_4979_; uint8_t v_res_4980_; lean_object* v_r_4981_; 
v_x_12741__boxed_4979_ = lean_unbox_usize(v_x_4977_);
lean_dec(v_x_4977_);
v_res_4980_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4(v_00_u03b2_4975_, v_x_4976_, v_x_12741__boxed_4979_, v_x_4978_);
lean_dec_ref(v_x_4978_);
lean_dec_ref(v_x_4976_);
v_r_4981_ = lean_box(v_res_4980_);
return v_r_4981_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_4982_, lean_object* v_keys_4983_, lean_object* v_vals_4984_, lean_object* v_heq_4985_, lean_object* v_k_4986_, uint8_t v_miss_4987_, size_t v_i_4988_){
_start:
{
uint8_t v___x_4989_; 
v___x_4989_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7___redArg(v_keys_4983_, v_k_4986_, v_miss_4987_, v_i_4988_);
return v___x_4989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7___boxed(lean_object* v_00_u03b2_4990_, lean_object* v_keys_4991_, lean_object* v_vals_4992_, lean_object* v_heq_4993_, lean_object* v_k_4994_, lean_object* v_miss_4995_, lean_object* v_i_4996_){
_start:
{
uint8_t v_miss_boxed_4997_; size_t v_i_boxed_4998_; uint8_t v_res_4999_; lean_object* v_r_5000_; 
v_miss_boxed_4997_ = lean_unbox(v_miss_4995_);
v_i_boxed_4998_ = lean_unbox_usize(v_i_4996_);
lean_dec(v_i_4996_);
v_res_4999_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2_spec__4_spec__7(v_00_u03b2_4990_, v_keys_4991_, v_vals_4992_, v_heq_4993_, v_k_4994_, v_miss_boxed_4997_, v_i_boxed_4998_);
lean_dec_ref(v_k_4994_);
lean_dec_ref(v_vals_4992_);
lean_dec_ref(v_keys_4991_);
v_r_5000_ = lean_box(v_res_4999_);
return v_r_5000_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5001_; lean_object* v___x_5002_; lean_object* v___x_5003_; 
v___x_5001_ = lean_box(0);
v___x_5002_ = lean_unsigned_to_nat(16u);
v___x_5003_ = lean_mk_array(v___x_5002_, v___x_5001_);
return v___x_5003_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_5004_; lean_object* v___x_5005_; lean_object* v___x_5006_; 
v___x_5004_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_);
v___x_5005_ = lean_unsigned_to_nat(0u);
v___x_5006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5006_, 0, v___x_5005_);
lean_ctor_set(v___x_5006_, 1, v___x_5004_);
return v___x_5006_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5008_; lean_object* v___x_5009_; uint8_t v_tag_5010_; 
v___x_5008_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_);
v___x_5009_ = lean_st_mk_ref(v___x_5008_);
v_tag_5010_ = 0;
struct lean_results_1 _res = {v___x_5009_, v_tag_5010_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2____boxed(lean_object* v_a_5011_){
_start:
{
lean_object* v_res_5012_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2_();
v_res_5012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5012_, 0, _res.v0);
}
return v_res_5012_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0_spec__1(lean_object* v_cls_5013_, lean_object* v_msg_5014_, lean_object* v___y_5015_, lean_object* v___y_5016_){
_start:
{
lean_object* v_ref_5018_; lean_object* v___y_5019_; uint8_t v___y_5020_; lean_object* v___x_5021_; lean_object* v_traceState_5022_; lean_object* v_env_5023_; lean_object* v_nextMacroScope_5024_; lean_object* v_ngen_5025_; lean_object* v_auxDeclNGen_5026_; lean_object* v_cache_5027_; lean_object* v_recordedDeps_5028_; lean_object* v_messages_5029_; lean_object* v_infoState_5030_; lean_object* v_snapshotTasks_5031_; lean_object* v___x_5033_; uint8_t v_isShared_5034_; uint8_t v_isSharedCheck_5059_; 
v_ref_5018_ = lean_ctor_get(v___y_5015_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_Meta_Grind_getAttrKindCore_spec__0_spec__0(v_msg_5014_, v___y_5015_, v___y_5016_);
v___y_5019_ = _res.v0;
v___y_5020_ = _res.v1;
}
v___x_5021_ = lean_st_ref_take(v___y_5016_);
v_traceState_5022_ = lean_ctor_get(v___x_5021_, 4);
v_env_5023_ = lean_ctor_get(v___x_5021_, 0);
v_nextMacroScope_5024_ = lean_ctor_get(v___x_5021_, 1);
v_ngen_5025_ = lean_ctor_get(v___x_5021_, 2);
v_auxDeclNGen_5026_ = lean_ctor_get(v___x_5021_, 3);
v_cache_5027_ = lean_ctor_get(v___x_5021_, 5);
v_recordedDeps_5028_ = lean_ctor_get(v___x_5021_, 6);
v_messages_5029_ = lean_ctor_get(v___x_5021_, 7);
v_infoState_5030_ = lean_ctor_get(v___x_5021_, 8);
v_snapshotTasks_5031_ = lean_ctor_get(v___x_5021_, 9);
v_isSharedCheck_5059_ = !lean_is_exclusive(v___x_5021_);
if (v_isSharedCheck_5059_ == 0)
{
v___x_5033_ = v___x_5021_;
v_isShared_5034_ = v_isSharedCheck_5059_;
goto v_resetjp_5032_;
}
else
{
lean_inc(v_snapshotTasks_5031_);
lean_inc(v_infoState_5030_);
lean_inc(v_messages_5029_);
lean_inc(v_recordedDeps_5028_);
lean_inc(v_cache_5027_);
lean_inc(v_traceState_5022_);
lean_inc(v_auxDeclNGen_5026_);
lean_inc(v_ngen_5025_);
lean_inc(v_nextMacroScope_5024_);
lean_inc(v_env_5023_);
lean_dec(v___x_5021_);
v___x_5033_ = lean_box(0);
v_isShared_5034_ = v_isSharedCheck_5059_;
goto v_resetjp_5032_;
}
v_resetjp_5032_:
{
uint64_t v_tid_5035_; lean_object* v_traces_5036_; lean_object* v___x_5038_; uint8_t v_isShared_5039_; uint8_t v_isSharedCheck_5058_; 
v_tid_5035_ = lean_ctor_get_uint64(v_traceState_5022_, sizeof(void*)*1);
v_traces_5036_ = lean_ctor_get(v_traceState_5022_, 0);
v_isSharedCheck_5058_ = !lean_is_exclusive(v_traceState_5022_);
if (v_isSharedCheck_5058_ == 0)
{
v___x_5038_ = v_traceState_5022_;
v_isShared_5039_ = v_isSharedCheck_5058_;
goto v_resetjp_5037_;
}
else
{
lean_inc(v_traces_5036_);
lean_dec(v_traceState_5022_);
v___x_5038_ = lean_box(0);
v_isShared_5039_ = v_isSharedCheck_5058_;
goto v_resetjp_5037_;
}
v_resetjp_5037_:
{
lean_object* v___x_5040_; lean_object* v___x_5041_; double v___x_5042_; uint8_t v___x_5043_; lean_object* v___x_5044_; lean_object* v___x_5045_; lean_object* v___x_5046_; lean_object* v___x_5047_; lean_object* v___x_5048_; lean_object* v___x_5049_; lean_object* v___x_5051_; 
v___x_5040_ = lean_box(0);
v___x_5041_ = lean_box(0);
v___x_5042_ = lean_float_of_bits(0ULL);
v___x_5043_ = 0;
v___x_5044_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__0));
v___x_5045_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_5045_, 0, v_cls_5013_);
lean_ctor_set(v___x_5045_, 1, v___x_5041_);
lean_ctor_set(v___x_5045_, 2, v___x_5044_);
lean_ctor_set_float(v___x_5045_, sizeof(void*)*3, v___x_5042_);
lean_ctor_set_float(v___x_5045_, sizeof(void*)*3 + 8, v___x_5042_);
lean_ctor_set_uint8(v___x_5045_, sizeof(void*)*3 + 16, v___x_5043_);
v___x_5046_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkNormSymTheorem_x3f_spec__0___closed__1));
v___x_5047_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_5047_, 0, v___x_5045_);
lean_ctor_set(v___x_5047_, 1, v___y_5019_);
lean_ctor_set(v___x_5047_, 2, v___x_5046_);
lean_inc(v_ref_5018_);
v___x_5048_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5048_, 0, v_ref_5018_);
lean_ctor_set(v___x_5048_, 1, v___x_5047_);
v___x_5049_ = l_Lean_PersistentArray_push___redArg(v_traces_5036_, v___x_5048_);
if (v_isShared_5039_ == 0)
{
lean_ctor_set(v___x_5038_, 0, v___x_5049_);
v___x_5051_ = v___x_5038_;
goto v_reusejp_5050_;
}
else
{
lean_object* v_reuseFailAlloc_5057_; 
v_reuseFailAlloc_5057_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_5057_, 0, v___x_5049_);
lean_ctor_set_uint64(v_reuseFailAlloc_5057_, sizeof(void*)*1, v_tid_5035_);
v___x_5051_ = v_reuseFailAlloc_5057_;
goto v_reusejp_5050_;
}
v_reusejp_5050_:
{
lean_object* v___x_5053_; 
if (v_isShared_5034_ == 0)
{
lean_ctor_set(v___x_5033_, 4, v___x_5051_);
v___x_5053_ = v___x_5033_;
goto v_reusejp_5052_;
}
else
{
lean_object* v_reuseFailAlloc_5056_; 
v_reuseFailAlloc_5056_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_5056_, 0, v_env_5023_);
lean_ctor_set(v_reuseFailAlloc_5056_, 1, v_nextMacroScope_5024_);
lean_ctor_set(v_reuseFailAlloc_5056_, 2, v_ngen_5025_);
lean_ctor_set(v_reuseFailAlloc_5056_, 3, v_auxDeclNGen_5026_);
lean_ctor_set(v_reuseFailAlloc_5056_, 4, v___x_5051_);
lean_ctor_set(v_reuseFailAlloc_5056_, 5, v_cache_5027_);
lean_ctor_set(v_reuseFailAlloc_5056_, 6, v_recordedDeps_5028_);
lean_ctor_set(v_reuseFailAlloc_5056_, 7, v_messages_5029_);
lean_ctor_set(v_reuseFailAlloc_5056_, 8, v_infoState_5030_);
lean_ctor_set(v_reuseFailAlloc_5056_, 9, v_snapshotTasks_5031_);
v___x_5053_ = v_reuseFailAlloc_5056_;
goto v_reusejp_5052_;
}
v_reusejp_5052_:
{
lean_object* v___x_5054_; uint8_t v_tag_5055_; 
v___x_5054_ = lean_st_ref_put(v___y_5016_, v___x_5053_);
v_tag_5055_ = 0;
struct lean_results_1 _res = {v___x_5040_, v_tag_5055_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_cls_5060_, lean_object* v_msg_5061_, lean_object* v___y_5062_, lean_object* v___y_5063_, lean_object* v___y_5064_){
_start:
{
lean_object* v_res_5065_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0_spec__1(v_cls_5060_, v_msg_5061_, v___y_5062_, v___y_5063_);
v_res_5065_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5065_, 0, _res.v0);
}
lean_dec(v___y_5063_);
lean_dec_ref(v___y_5062_);
return v_res_5065_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0(lean_object* v_mod_5066_, uint8_t v_isMeta_5067_, lean_object* v_hint_5068_, lean_object* v___y_5069_, lean_object* v___y_5070_){
_start:
{
lean_object* v___y_5073_; lean_object* v___y_5074_; lean_object* v___y_5075_; lean_object* v___y_5076_; lean_object* v___y_5077_; lean_object* v___y_5078_; lean_object* v___y_5079_; lean_object* v___y_5080_; lean_object* v___y_5081_; lean_object* v___y_5082_; lean_object* v___y_5083_; lean_object* v___x_5088_; lean_object* v_env_5089_; uint8_t v_isExporting_5090_; lean_object* v_entry_5091_; lean_object* v___x_5092_; lean_object* v_env_5093_; lean_object* v___x_5094_; lean_object* v_toEnvExtension_5095_; lean_object* v_addEntryFn_5096_; lean_object* v___x_5097_; lean_object* v___x_5098_; uint8_t v___x_5099_; lean_object* v___x_5100_; lean_object* v___x_5101_; lean_object* v_state_5102_; lean_object* v___x_5104_; uint8_t v_isShared_5105_; uint8_t v_isSharedCheck_5178_; 
v___x_5088_ = lean_st_ref_get(v___y_5070_);
v_env_5089_ = lean_ctor_get(v___x_5088_, 0);
lean_inc_ref(v_env_5089_);
lean_dec(v___x_5088_);
v_isExporting_5090_ = lean_ctor_get_uint8(v_env_5089_, sizeof(void*)*13);
lean_dec_ref(v_env_5089_);
lean_inc(v_mod_5066_);
v_entry_5091_ = lean_alloc_ctor(0, 1, 2);
lean_ctor_set(v_entry_5091_, 0, v_mod_5066_);
lean_ctor_set_uint8(v_entry_5091_, sizeof(void*)*1, v_isExporting_5090_);
lean_ctor_set_uint8(v_entry_5091_, sizeof(void*)*1 + 1, v_isMeta_5067_);
v___x_5092_ = lean_st_ref_get(v___y_5070_);
v_env_5093_ = lean_ctor_get(v___x_5092_, 0);
lean_inc_ref(v_env_5093_);
lean_dec(v___x_5092_);
v___x_5094_ = l___private_Lean_ExtraModUses_0__Lean_extraModUses;
v_toEnvExtension_5095_ = lean_ctor_get(v___x_5094_, 0);
v_addEntryFn_5096_ = lean_ctor_get(v___x_5094_, 3);
v___x_5097_ = lean_box(1);
v___x_5098_ = lean_box(0);
v___x_5099_ = 0;
v___x_5100_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__3, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__3_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__3);
v___x_5101_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_5100_, v_toEnvExtension_5095_, v_env_5093_, v___x_5097_, v___x_5098_, v___x_5099_);
lean_dec_ref(v_env_5093_);
v_state_5102_ = lean_ctor_get(v___x_5101_, 1);
v_isSharedCheck_5178_ = !lean_is_exclusive(v___x_5101_);
if (v_isSharedCheck_5178_ == 0)
{
lean_object* v_unused_5179_; 
v_unused_5179_ = lean_ctor_get(v___x_5101_, 0);
lean_dec(v_unused_5179_);
v___x_5104_ = v___x_5101_;
v_isShared_5105_ = v_isSharedCheck_5178_;
goto v_resetjp_5103_;
}
else
{
lean_inc(v_state_5102_);
lean_dec(v___x_5101_);
v___x_5104_ = lean_box(0);
v_isShared_5105_ = v_isSharedCheck_5178_;
goto v_resetjp_5103_;
}
v___jp_5072_:
{
lean_object* v___x_5084_; lean_object* v___x_5085_; lean_object* v___x_5086_; uint8_t v_tag_5087_; 
v___x_5084_ = lean_obj_once(&l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1, &l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1_once, _init_l_Lean_ScopedEnvExtension_add___at___00Lean_Meta_Grind_addNormTheorem_spec__1___redArg___closed__1);
v___x_5085_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v___x_5085_, 0, v___y_5083_);
lean_ctor_set(v___x_5085_, 1, v___y_5075_);
lean_ctor_set(v___x_5085_, 2, v___y_5080_);
lean_ctor_set(v___x_5085_, 3, v___y_5076_);
lean_ctor_set(v___x_5085_, 4, v___y_5077_);
lean_ctor_set(v___x_5085_, 5, v___x_5084_);
lean_ctor_set(v___x_5085_, 6, v___y_5079_);
lean_ctor_set(v___x_5085_, 7, v___y_5082_);
lean_ctor_set(v___x_5085_, 8, v___y_5074_);
lean_ctor_set(v___x_5085_, 9, v___y_5078_);
v___x_5086_ = lean_st_ref_put(v___y_5081_, v___x_5085_);
v_tag_5087_ = 0;
struct lean_results_1 _res = {v___y_5073_, v_tag_5087_};
return _res;
}
v_resetjp_5103_:
{
lean_object* v_snd_5106_; lean_object* v___x_5108_; uint8_t v_isShared_5109_; uint8_t v_isSharedCheck_5176_; 
v_snd_5106_ = lean_ctor_get(v_state_5102_, 1);
v_isSharedCheck_5176_ = !lean_is_exclusive(v_state_5102_);
if (v_isSharedCheck_5176_ == 0)
{
lean_object* v_unused_5177_; 
v_unused_5177_ = lean_ctor_get(v_state_5102_, 0);
lean_dec(v_unused_5177_);
v___x_5108_ = v_state_5102_;
v_isShared_5109_ = v_isSharedCheck_5176_;
goto v_resetjp_5107_;
}
else
{
lean_inc(v_snd_5106_);
lean_dec(v_state_5102_);
v___x_5108_ = lean_box(0);
v_isShared_5109_ = v_isSharedCheck_5176_;
goto v_resetjp_5107_;
}
v_resetjp_5107_:
{
lean_object* v___x_5110_; uint8_t v___x_5111_; 
v___x_5110_ = lean_thunk_get_own(v_snd_5106_);
lean_dec(v_snd_5106_);
v___x_5111_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1_spec__2___redArg(v___x_5110_, v_entry_5091_);
lean_dec(v___x_5110_);
if (v___x_5111_ == 0)
{
lean_object* v_toCold_5112_; lean_object* v_options_5113_; lean_object* v_inheritedTraceOptions_5114_; uint8_t v_hasTrace_5115_; lean_object* v___f_5116_; uint8_t v___x_5117_; lean_object* v___y_5119_; 
v_toCold_5112_ = lean_ctor_get(v___y_5069_, 0);
v_options_5113_ = lean_ctor_get(v_toCold_5112_, 2);
v_inheritedTraceOptions_5114_ = lean_ctor_get(v_toCold_5112_, 11);
v_hasTrace_5115_ = lean_ctor_get_uint8(v_options_5113_, sizeof(void*)*1);
lean_inc(v_addEntryFn_5096_);
v___f_5116_ = lean_alloc_closure((void*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___lam__0), 3, 2);
lean_closure_set(v___f_5116_, 0, v_addEntryFn_5096_);
lean_closure_set(v___f_5116_, 1, v_entry_5091_);
v___x_5117_ = 1;
if (v_hasTrace_5115_ == 0)
{
lean_del_object(v___x_5108_);
lean_del_object(v___x_5104_);
lean_dec(v_hint_5068_);
lean_dec(v_mod_5066_);
v___y_5119_ = v___y_5070_;
goto v___jp_5118_;
}
else
{
lean_object* v_cls_5136_; lean_object* v___y_5138_; lean_object* v___y_5139_; lean_object* v___y_5146_; lean_object* v___y_5147_; lean_object* v___x_5161_; uint8_t v___x_5162_; 
v_cls_5136_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__5));
v___x_5161_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__11, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__11_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__11);
v___x_5162_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5114_, v_options_5113_, v___x_5161_);
if (v___x_5162_ == 0)
{
lean_del_object(v___x_5108_);
lean_del_object(v___x_5104_);
lean_dec(v_hint_5068_);
lean_dec(v_mod_5066_);
v___y_5119_ = v___y_5070_;
goto v___jp_5118_;
}
else
{
lean_object* v___x_5163_; lean_object* v___y_5165_; 
v___x_5163_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__13, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__13_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__13);
if (v_isExporting_5090_ == 0)
{
lean_object* v___x_5172_; 
v___x_5172_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__18));
v___y_5165_ = v___x_5172_;
goto v___jp_5164_;
}
else
{
lean_object* v___x_5173_; 
v___x_5173_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__19));
v___y_5165_ = v___x_5173_;
goto v___jp_5164_;
}
v___jp_5164_:
{
lean_object* v___x_5166_; lean_object* v___x_5167_; lean_object* v___x_5168_; lean_object* v___x_5169_; 
lean_inc_ref(v___y_5165_);
v___x_5166_ = l_Lean_stringToMessageData(v___y_5165_);
v___x_5167_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5167_, 0, v___x_5163_);
lean_ctor_set(v___x_5167_, 1, v___x_5166_);
v___x_5168_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__15, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__15_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__15);
v___x_5169_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5169_, 0, v___x_5167_);
lean_ctor_set(v___x_5169_, 1, v___x_5168_);
if (v_isMeta_5067_ == 0)
{
lean_object* v___x_5170_; 
v___x_5170_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__16));
v___y_5146_ = v___x_5169_;
v___y_5147_ = v___x_5170_;
goto v___jp_5145_;
}
else
{
lean_object* v___x_5171_; 
v___x_5171_ = ((lean_object*)(l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__17));
v___y_5146_ = v___x_5169_;
v___y_5147_ = v___x_5171_;
goto v___jp_5145_;
}
}
}
v___jp_5137_:
{
lean_object* v___x_5141_; 
if (v_isShared_5109_ == 0)
{
lean_ctor_set_tag(v___x_5108_, 8);
lean_ctor_set(v___x_5108_, 1, v___y_5139_);
lean_ctor_set(v___x_5108_, 0, v___y_5138_);
v___x_5141_ = v___x_5108_;
goto v_reusejp_5140_;
}
else
{
lean_object* v_reuseFailAlloc_5144_; 
v_reuseFailAlloc_5144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5144_, 0, v___y_5138_);
lean_ctor_set(v_reuseFailAlloc_5144_, 1, v___y_5139_);
v___x_5141_ = v_reuseFailAlloc_5144_;
goto v_reusejp_5140_;
}
v_reusejp_5140_:
{
lean_object* v___y_5142_; uint8_t v___y_5143_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0_spec__1(v_cls_5136_, v___x_5141_, v___y_5069_, v___y_5070_);
v___y_5142_ = _res.v0;
v___y_5143_ = _res.v1;
}
if (v___y_5143_ == 0)
{
lean_dec(v___y_5142_);
v___y_5119_ = v___y_5070_;
goto v___jp_5118_;
}
else
{
lean_dec_ref(v___f_5116_);
struct lean_results_1 _res = {v___y_5142_, v___y_5143_};
return _res;
}
}
}
v___jp_5145_:
{
lean_object* v___x_5148_; lean_object* v___x_5150_; 
lean_inc_ref(v___y_5147_);
v___x_5148_ = l_Lean_stringToMessageData(v___y_5147_);
if (v_isShared_5105_ == 0)
{
lean_ctor_set_tag(v___x_5104_, 8);
lean_ctor_set(v___x_5104_, 1, v___x_5148_);
lean_ctor_set(v___x_5104_, 0, v___y_5146_);
v___x_5150_ = v___x_5104_;
goto v_reusejp_5149_;
}
else
{
lean_object* v_reuseFailAlloc_5160_; 
v_reuseFailAlloc_5160_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5160_, 0, v___y_5146_);
lean_ctor_set(v_reuseFailAlloc_5160_, 1, v___x_5148_);
v___x_5150_ = v_reuseFailAlloc_5160_;
goto v_reusejp_5149_;
}
v_reusejp_5149_:
{
lean_object* v___x_5151_; lean_object* v___x_5152_; lean_object* v___x_5153_; lean_object* v___x_5154_; uint8_t v___x_5155_; 
v___x_5151_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__7, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__7_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__7);
v___x_5152_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5152_, 0, v___x_5150_);
lean_ctor_set(v___x_5152_, 1, v___x_5151_);
v___x_5153_ = l_Lean_MessageData_ofName(v_mod_5066_);
v___x_5154_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5154_, 0, v___x_5152_);
lean_ctor_set(v___x_5154_, 1, v___x_5153_);
v___x_5155_ = l_Lean_Name_isAnonymous(v_hint_5068_);
if (v___x_5155_ == 0)
{
lean_object* v___x_5156_; lean_object* v___x_5157_; lean_object* v___x_5158_; 
v___x_5156_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__9, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__9_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__9);
v___x_5157_ = l_Lean_MessageData_ofName(v_hint_5068_);
v___x_5158_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_5158_, 0, v___x_5156_);
lean_ctor_set(v___x_5158_, 1, v___x_5157_);
v___y_5138_ = v___x_5154_;
v___y_5139_ = v___x_5158_;
goto v___jp_5137_;
}
else
{
lean_object* v___x_5159_; 
lean_dec(v_hint_5068_);
v___x_5159_ = lean_obj_once(&l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__10, &l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__10_once, _init_l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__1___closed__10);
v___y_5138_ = v___x_5154_;
v___y_5139_ = v___x_5159_;
goto v___jp_5137_;
}
}
}
}
v___jp_5118_:
{
lean_object* v___x_5120_; lean_object* v_env_5121_; lean_object* v_nextMacroScope_5122_; lean_object* v_ngen_5123_; lean_object* v_auxDeclNGen_5124_; lean_object* v_traceState_5125_; lean_object* v_recordedDeps_5126_; lean_object* v_messages_5127_; lean_object* v_infoState_5128_; lean_object* v_snapshotTasks_5129_; lean_object* v_asyncMode_5130_; uint8_t v_logWrites_5131_; lean_object* v___x_5132_; 
v___x_5120_ = lean_st_ref_take(v___y_5119_);
v_env_5121_ = lean_ctor_get(v___x_5120_, 0);
lean_inc_ref(v_env_5121_);
v_nextMacroScope_5122_ = lean_ctor_get(v___x_5120_, 1);
lean_inc(v_nextMacroScope_5122_);
v_ngen_5123_ = lean_ctor_get(v___x_5120_, 2);
lean_inc_ref(v_ngen_5123_);
v_auxDeclNGen_5124_ = lean_ctor_get(v___x_5120_, 3);
lean_inc_ref(v_auxDeclNGen_5124_);
v_traceState_5125_ = lean_ctor_get(v___x_5120_, 4);
lean_inc_ref(v_traceState_5125_);
v_recordedDeps_5126_ = lean_ctor_get(v___x_5120_, 6);
lean_inc_ref(v_recordedDeps_5126_);
v_messages_5127_ = lean_ctor_get(v___x_5120_, 7);
lean_inc_ref(v_messages_5127_);
v_infoState_5128_ = lean_ctor_get(v___x_5120_, 8);
lean_inc_ref(v_infoState_5128_);
v_snapshotTasks_5129_ = lean_ctor_get(v___x_5120_, 9);
lean_inc_ref(v_snapshotTasks_5129_);
lean_dec(v___x_5120_);
v_asyncMode_5130_ = lean_ctor_get(v_toEnvExtension_5095_, 2);
v_logWrites_5131_ = lean_ctor_get_uint8(v_toEnvExtension_5095_, sizeof(void*)*6);
v___x_5132_ = lean_box(0);
if (v_logWrites_5131_ == 0)
{
lean_object* v___x_5133_; 
lean_inc_ref(v_toEnvExtension_5095_);
v___x_5133_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_5095_, v_env_5121_, v___f_5116_, v_asyncMode_5130_, v___x_5098_, v___x_5117_);
v___y_5073_ = v___x_5132_;
v___y_5074_ = v_infoState_5128_;
v___y_5075_ = v_nextMacroScope_5122_;
v___y_5076_ = v_auxDeclNGen_5124_;
v___y_5077_ = v_traceState_5125_;
v___y_5078_ = v_snapshotTasks_5129_;
v___y_5079_ = v_recordedDeps_5126_;
v___y_5080_ = v_ngen_5123_;
v___y_5081_ = v___y_5119_;
v___y_5082_ = v_messages_5127_;
v___y_5083_ = v___x_5133_;
goto v___jp_5072_;
}
else
{
lean_object* v___x_5134_; lean_object* v___x_5135_; 
lean_inc_ref_n(v_toEnvExtension_5095_, 2);
v___x_5134_ = l___private_Lean_Environment_0__Lean_EnvExtension_panicUnloggedWrite(lean_box(0), v_toEnvExtension_5095_, v_env_5121_);
lean_dec_ref(v_env_5121_);
v___x_5135_ = l___private_Lean_Environment_0__Lean_EnvExtension_modifyStateCore(lean_box(0), v_toEnvExtension_5095_, v___x_5134_, v___f_5116_, v_asyncMode_5130_, v___x_5098_, v___x_5117_);
v___y_5073_ = v___x_5132_;
v___y_5074_ = v_infoState_5128_;
v___y_5075_ = v_nextMacroScope_5122_;
v___y_5076_ = v_auxDeclNGen_5124_;
v___y_5077_ = v_traceState_5125_;
v___y_5078_ = v_snapshotTasks_5129_;
v___y_5079_ = v_recordedDeps_5126_;
v___y_5080_ = v_ngen_5123_;
v___y_5081_ = v___y_5119_;
v___y_5082_ = v_messages_5127_;
v___y_5083_ = v___x_5135_;
goto v___jp_5072_;
}
}
}
else
{
lean_object* v___x_5174_; uint8_t v_tag_5175_; 
lean_del_object(v___x_5108_);
lean_del_object(v___x_5104_);
lean_dec_ref_known(v_entry_5091_, 1);
lean_dec(v_hint_5068_);
lean_dec(v_mod_5066_);
v___x_5174_ = lean_box(0);
v_tag_5175_ = 0;
struct lean_results_1 _res = {v___x_5174_, v_tag_5175_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0___boxed(lean_object* v_mod_5180_, lean_object* v_isMeta_5181_, lean_object* v_hint_5182_, lean_object* v___y_5183_, lean_object* v___y_5184_, lean_object* v___y_5185_){
_start:
{
uint8_t v_isMeta_boxed_5186_; lean_object* v_res_5187_; 
v_isMeta_boxed_5186_ = lean_unbox(v_isMeta_5181_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0(v_mod_5180_, v_isMeta_boxed_5186_, v_hint_5182_, v___y_5183_, v___y_5184_);
v_res_5187_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5187_, 0, _res.v0);
}
lean_dec(v___y_5184_);
lean_dec_ref(v___y_5183_);
return v_res_5187_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__1(lean_object* v___x_5188_, lean_object* v_declName_5189_, lean_object* v_as_5190_, size_t v_sz_5191_, size_t v_i_5192_, lean_object* v_b_5193_, lean_object* v___y_5194_, lean_object* v___y_5195_){
_start:
{
uint8_t v___x_5197_; 
v___x_5197_ = lean_usize_dec_lt(v_i_5192_, v_sz_5191_);
if (v___x_5197_ == 0)
{
uint8_t v_tag_5198_; 
lean_dec(v_declName_5189_);
v_tag_5198_ = 0;
struct lean_results_1 _res = {v_b_5193_, v_tag_5198_};
return _res;
}
else
{
lean_object* v___x_5199_; lean_object* v_modules_5200_; lean_object* v___x_5201_; lean_object* v_a_5202_; lean_object* v___x_5203_; lean_object* v_toImport_5204_; lean_object* v_module_5205_; lean_object* v___x_5206_; uint8_t v___x_5207_; lean_object* v___y_5208_; uint8_t v___y_5209_; 
v___x_5199_ = l_Lean_Environment_header(v___x_5188_);
v_modules_5200_ = lean_ctor_get(v___x_5199_, 3);
lean_inc_ref(v_modules_5200_);
lean_dec_ref(v___x_5199_);
v___x_5201_ = l_Lean_instInhabitedEffectiveImport_default;
v_a_5202_ = lean_array_uget_borrowed(v_as_5190_, v_i_5192_);
v___x_5203_ = lean_array_get(v___x_5201_, v_modules_5200_, v_a_5202_);
lean_dec_ref(v_modules_5200_);
v_toImport_5204_ = lean_ctor_get(v___x_5203_, 0);
lean_inc_ref(v_toImport_5204_);
lean_dec(v___x_5203_);
v_module_5205_ = lean_ctor_get(v_toImport_5204_, 0);
lean_inc(v_module_5205_);
lean_dec_ref(v_toImport_5204_);
v___x_5206_ = lean_box(0);
v___x_5207_ = 0;
lean_inc(v_declName_5189_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0(v_module_5205_, v___x_5207_, v_declName_5189_, v___y_5194_, v___y_5195_);
v___y_5208_ = _res.v0;
v___y_5209_ = _res.v1;
}
if (v___y_5209_ == 0)
{
size_t v___x_5210_; size_t v___x_5211_; 
lean_dec(v___y_5208_);
v___x_5210_ = ((size_t)1ULL);
v___x_5211_ = lean_usize_add(v_i_5192_, v___x_5210_);
v_i_5192_ = v___x_5211_;
v_b_5193_ = v___x_5206_;
goto _start;
}
else
{
lean_dec(v_declName_5189_);
struct lean_results_1 _res = {v___y_5208_, v___y_5209_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__1___boxed(lean_object* v___x_5214_, lean_object* v_declName_5215_, lean_object* v_as_5216_, lean_object* v_sz_5217_, lean_object* v_i_5218_, lean_object* v_b_5219_, lean_object* v___y_5220_, lean_object* v___y_5221_, lean_object* v___y_5222_){
_start:
{
size_t v_sz_boxed_5223_; size_t v_i_boxed_5224_; lean_object* v_res_5225_; 
v_sz_boxed_5223_ = lean_unbox_usize(v_sz_5217_);
lean_dec(v_sz_5217_);
v_i_boxed_5224_ = lean_unbox_usize(v_i_5218_);
lean_dec(v_i_5218_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__1(v___x_5214_, v_declName_5215_, v_as_5216_, v_sz_boxed_5223_, v_i_boxed_5224_, v_b_5219_, v___y_5220_, v___y_5221_);
v_res_5225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5225_, 0, _res.v0);
}
lean_dec(v___y_5221_);
lean_dec_ref(v___y_5220_);
lean_dec_ref(v_as_5216_);
lean_dec_ref(v___x_5214_);
return v_res_5225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0(lean_object* v_declName_5226_, uint8_t v_isMeta_5227_, lean_object* v___y_5228_, lean_object* v___y_5229_){
_start:
{
lean_object* v___x_5231_; lean_object* v_env_5235_; lean_object* v___y_5237_; lean_object* v___x_5244_; 
v___x_5231_ = lean_st_ref_get(v___y_5229_);
v_env_5235_ = lean_ctor_get(v___x_5231_, 0);
lean_inc_ref(v_env_5235_);
lean_dec(v___x_5231_);
v___x_5244_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_5235_, v_declName_5226_);
if (!lean_is_scalar(v___x_5244_))
{
lean_object* v_val_5245_; lean_object* v___x_5246_; lean_object* v_modules_5247_; lean_object* v___x_5248_; uint8_t v___x_5249_; 
v_val_5245_ = lean_ctor_get(v___x_5244_, 0);
lean_inc(v_val_5245_);
lean_dec_ref_known(v___x_5244_, 1);
v___x_5246_ = l_Lean_Environment_header(v_env_5235_);
v_modules_5247_ = lean_ctor_get(v___x_5246_, 3);
lean_inc_ref(v_modules_5247_);
lean_dec_ref(v___x_5246_);
v___x_5248_ = lean_array_get_size(v_modules_5247_);
v___x_5249_ = lean_nat_dec_lt(v_val_5245_, v___x_5248_);
if (v___x_5249_ == 0)
{
lean_dec_ref(v_modules_5247_);
lean_dec(v_val_5245_);
lean_dec_ref(v_env_5235_);
lean_dec(v_declName_5226_);
goto v___jp_5232_;
}
else
{
lean_object* v___x_5250_; lean_object* v___x_5251_; uint8_t v___y_5253_; 
v___x_5250_ = lean_array_fget(v_modules_5247_, v_val_5245_);
lean_dec(v_val_5245_);
lean_dec_ref(v_modules_5247_);
v___x_5251_ = lean_st_ref_get(v___y_5229_);
if (v_isMeta_5227_ == 0)
{
lean_dec(v___x_5251_);
v___y_5253_ = v_isMeta_5227_;
goto v___jp_5252_;
}
else
{
lean_object* v_env_5271_; lean_object* v___x_5272_; uint8_t v___x_5273_; 
v_env_5271_ = lean_ctor_get(v___x_5251_, 0);
lean_inc_ref(v_env_5271_);
lean_dec(v___x_5251_);
v___x_5272_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_5271_, v_declName_5226_);
lean_inc(v_declName_5226_);
v___x_5273_ = l_Lean_isMarkedMeta(v_env_5271_, v_declName_5226_, v___x_5272_);
lean_dec(v___x_5272_);
lean_dec_ref(v_env_5271_);
if (v___x_5273_ == 0)
{
v___y_5253_ = v_isMeta_5227_;
goto v___jp_5252_;
}
else
{
uint8_t v___x_5274_; 
v___x_5274_ = 0;
v___y_5253_ = v___x_5274_;
goto v___jp_5252_;
}
}
v___jp_5252_:
{
lean_object* v_toImport_5254_; lean_object* v_module_5255_; lean_object* v___y_5256_; uint8_t v___y_5257_; 
v_toImport_5254_ = lean_ctor_get(v___x_5250_, 0);
lean_inc_ref(v_toImport_5254_);
lean_dec(v___x_5250_);
v_module_5255_ = lean_ctor_get(v_toImport_5254_, 0);
lean_inc(v_module_5255_);
lean_dec_ref(v_toImport_5254_);
lean_inc(v_declName_5226_);
{
struct lean_results_1 _res = l___private_Lean_ExtraModUses_0__Lean_recordExtraModUseCore___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__0(v_module_5255_, v___y_5253_, v_declName_5226_, v___y_5228_, v___y_5229_);
v___y_5256_ = _res.v0;
v___y_5257_ = _res.v1;
}
if (v___y_5257_ == 0)
{
lean_object* v___x_5258_; lean_object* v_toEnvExtension_5259_; lean_object* v___x_5260_; lean_object* v___x_5261_; uint8_t v___x_5262_; lean_object* v___x_5263_; lean_object* v___x_5264_; lean_object* v_state_5265_; lean_object* v_snd_5266_; lean_object* v___x_5267_; lean_object* v___x_5268_; 
lean_dec(v___y_5256_);
v___x_5258_ = l_Lean_indirectModUseExt;
v_toEnvExtension_5259_ = lean_ctor_get(v___x_5258_, 0);
v___x_5260_ = lean_box(1);
v___x_5261_ = lean_box(0);
v___x_5262_ = 0;
v___x_5263_ = lean_obj_once(&l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__3, &l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__3_once, _init_l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__3);
v___x_5264_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_5263_, v_toEnvExtension_5259_, v_env_5235_, v___x_5260_, v___x_5261_, v___x_5262_);
v_state_5265_ = lean_ctor_get(v___x_5264_, 1);
lean_inc(v_state_5265_);
lean_dec(v___x_5264_);
v_snd_5266_ = lean_ctor_get(v_state_5265_, 1);
lean_inc(v_snd_5266_);
lean_dec(v_state_5265_);
v___x_5267_ = lean_thunk_get_own(v_snd_5266_);
lean_dec(v_snd_5266_);
v___x_5268_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___redArg(v___x_5267_, v_declName_5226_);
lean_dec(v___x_5267_);
if (!lean_is_scalar(v___x_5268_))
{
lean_object* v_val_5270_; 
v_val_5270_ = lean_ctor_get(v___x_5268_, 0);
lean_inc(v_val_5270_);
lean_dec_ref_known(v___x_5268_, 1);
v___y_5237_ = v_val_5270_;
goto v___jp_5236_;
}
else
{
lean_object* v___x_5269_; 
v___x_5269_ = ((lean_object*)(l_Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1___closed__4));
v___y_5237_ = v___x_5269_;
goto v___jp_5236_;
}
}
else
{
lean_dec_ref(v_env_5235_);
lean_dec(v_declName_5226_);
struct lean_results_1 _res = {v___y_5256_, v___y_5257_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_env_5235_);
lean_dec(v_declName_5226_);
goto v___jp_5232_;
}
v___jp_5232_:
{
lean_object* v___x_5233_; uint8_t v_tag_5234_; 
v___x_5233_ = lean_box(0);
v_tag_5234_ = 0;
struct lean_results_1 _res = {v___x_5233_, v_tag_5234_};
return _res;
}
v___jp_5236_:
{
lean_object* v___x_5238_; size_t v_sz_5239_; size_t v___x_5240_; lean_object* v___y_5241_; uint8_t v___y_5242_; 
v___x_5238_ = lean_box(0);
v_sz_5239_ = lean_array_size(v___y_5237_);
v___x_5240_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0_spec__1(v_env_5235_, v_declName_5226_, v___y_5237_, v_sz_5239_, v___x_5240_, v___x_5238_, v___y_5228_, v___y_5229_);
v___y_5241_ = _res.v0;
v___y_5242_ = _res.v1;
}
lean_dec_ref(v___y_5237_);
lean_dec_ref(v_env_5235_);
if (v___y_5242_ == 0)
{
uint8_t v_tag_5243_; 
lean_dec(v___y_5241_);
v_tag_5243_ = 0;
struct lean_results_1 _res = {v___x_5238_, v_tag_5243_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_5241_, v___y_5242_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0___boxed(lean_object* v_declName_5275_, lean_object* v_isMeta_5276_, lean_object* v___y_5277_, lean_object* v___y_5278_, lean_object* v___y_5279_){
_start:
{
uint8_t v_isMeta_boxed_5280_; lean_object* v_res_5281_; 
v_isMeta_boxed_5280_ = lean_unbox(v_isMeta_5276_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0(v_declName_5275_, v_isMeta_boxed_5280_, v___y_5277_, v___y_5278_);
v_res_5281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5281_, 0, _res.v0);
}
lean_dec(v___y_5278_);
lean_dec_ref(v___y_5277_);
return v_res_5281_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getExtension_x3f(lean_object* v_attrName_5282_, lean_object* v_a_5283_, lean_object* v_a_5284_){
_start:
{
lean_object* v___x_5286_; lean_object* v___x_5287_; lean_object* v___x_5288_; 
v___x_5286_ = l_Lean_Meta_Grind_extensionMapRef;
v___x_5287_ = lean_st_ref_get(v___x_5286_);
v___x_5288_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_recordExtraModUseFromDecl___at___00__private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr_spec__1_spec__3___redArg(v___x_5287_, v_attrName_5282_);
lean_dec(v___x_5287_);
if (lean_obj_tag(v___x_5288_) == 1)
{
lean_object* v_val_5289_; lean_object* v_ext_5290_; lean_object* v_name_5291_; uint8_t v___x_5292_; lean_object* v___y_5293_; uint8_t v___y_5294_; 
v_val_5289_ = lean_ctor_get(v___x_5288_, 0);
v_ext_5290_ = lean_ctor_get(v_val_5289_, 1);
v_name_5291_ = lean_ctor_get(v_ext_5290_, 1);
v___x_5292_ = 1;
lean_inc(v_name_5291_);
{
struct lean_results_1 _res = l_Lean_recordExtraModUseFromDecl___at___00Lean_Meta_Grind_getExtension_x3f_spec__0(v_name_5291_, v___x_5292_, v_a_5283_, v_a_5284_);
v___y_5293_ = _res.v0;
v___y_5294_ = _res.v1;
}
if (v___y_5294_ == 0)
{
uint8_t v_tag_5295_; 
lean_dec(v___y_5293_);
v_tag_5295_ = 0;
struct lean_results_1 _res = {v___x_5288_, v_tag_5295_};
return _res;
}
else
{
uint8_t v_tag_5296_; 
lean_dec_ref_known(v___x_5288_, 1);
v_tag_5296_ = 1;
struct lean_results_1 _res = {v___y_5293_, v_tag_5296_};
return _res;
}
}
else
{
uint8_t v_tag_5297_; 
v_tag_5297_ = 0;
struct lean_results_1 _res = {v___x_5288_, v_tag_5297_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getExtension_x3f___boxed(lean_object* v_attrName_5298_, lean_object* v_a_5299_, lean_object* v_a_5300_, lean_object* v_a_5301_){
_start:
{
lean_object* v_res_5302_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getExtension_x3f(v_attrName_5298_, v_a_5299_, v_a_5300_);
v_res_5302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5302_, 0, _res.v0);
}
lean_dec(v_a_5300_);
lean_dec_ref(v_a_5299_);
lean_dec(v_attrName_5298_);
return v_res_5302_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_registerAttr___auto__1(void){
_start:
{
lean_object* v___x_5303_; 
v___x_5303_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__25, &l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__25_once, _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1___closed__25);
return v___x_5303_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_5304_, lean_object* v_x_5305_){
_start:
{
if (!lean_is_scalar(v_x_5305_))
{
lean_object* v_key_5306_; lean_object* v_value_5307_; lean_object* v_tail_5308_; lean_object* v___x_5310_; uint8_t v_isShared_5311_; uint8_t v_isSharedCheck_5334_; 
v_key_5306_ = lean_ctor_get(v_x_5305_, 0);
v_value_5307_ = lean_ctor_get(v_x_5305_, 1);
v_tail_5308_ = lean_ctor_get(v_x_5305_, 2);
v_isSharedCheck_5334_ = !lean_is_exclusive(v_x_5305_);
if (v_isSharedCheck_5334_ == 0)
{
v___x_5310_ = v_x_5305_;
v_isShared_5311_ = v_isSharedCheck_5334_;
goto v_resetjp_5309_;
}
else
{
lean_inc(v_tail_5308_);
lean_inc(v_value_5307_);
lean_inc(v_key_5306_);
lean_dec(v_x_5305_);
v___x_5310_ = lean_box(0);
v_isShared_5311_ = v_isSharedCheck_5334_;
goto v_resetjp_5309_;
}
v_resetjp_5309_:
{
lean_object* v___x_5312_; uint64_t v___y_5314_; 
v___x_5312_ = lean_array_get_size(v_x_5304_);
if (lean_obj_tag(v_key_5306_) == 0)
{
uint64_t v___x_5332_; 
v___x_5332_ = 1723ULL;
v___y_5314_ = v___x_5332_;
goto v___jp_5313_;
}
else
{
uint64_t v_hash_5333_; 
v_hash_5333_ = lean_ctor_get_uint64(v_key_5306_, sizeof(void*)*2);
v___y_5314_ = v_hash_5333_;
goto v___jp_5313_;
}
v___jp_5313_:
{
uint64_t v___x_5315_; uint64_t v___x_5316_; uint64_t v_fold_5317_; uint64_t v___x_5318_; uint64_t v___x_5319_; uint64_t v___x_5320_; size_t v___x_5321_; size_t v___x_5322_; size_t v___x_5323_; size_t v___x_5324_; size_t v___x_5325_; lean_object* v___x_5326_; lean_object* v___x_5328_; 
v___x_5315_ = 32ULL;
v___x_5316_ = lean_uint64_shift_right(v___y_5314_, v___x_5315_);
v_fold_5317_ = lean_uint64_xor(v___y_5314_, v___x_5316_);
v___x_5318_ = 16ULL;
v___x_5319_ = lean_uint64_shift_right(v_fold_5317_, v___x_5318_);
v___x_5320_ = lean_uint64_xor(v_fold_5317_, v___x_5319_);
v___x_5321_ = lean_uint64_to_usize(v___x_5320_);
v___x_5322_ = lean_usize_of_nat(v___x_5312_);
v___x_5323_ = ((size_t)1ULL);
v___x_5324_ = lean_usize_sub(v___x_5322_, v___x_5323_);
v___x_5325_ = lean_usize_land(v___x_5321_, v___x_5324_);
v___x_5326_ = lean_array_uget_borrowed(v_x_5304_, v___x_5325_);
lean_inc(v___x_5326_);
if (v_isShared_5311_ == 0)
{
lean_ctor_set(v___x_5310_, 2, v___x_5326_);
v___x_5328_ = v___x_5310_;
goto v_reusejp_5327_;
}
else
{
lean_object* v_reuseFailAlloc_5331_; 
v_reuseFailAlloc_5331_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5331_, 0, v_key_5306_);
lean_ctor_set(v_reuseFailAlloc_5331_, 1, v_value_5307_);
lean_ctor_set(v_reuseFailAlloc_5331_, 2, v___x_5326_);
v___x_5328_ = v_reuseFailAlloc_5331_;
goto v_reusejp_5327_;
}
v_reusejp_5327_:
{
lean_object* v___x_5329_; 
v___x_5329_ = lean_array_uset(v_x_5304_, v___x_5325_, v___x_5328_);
v_x_5304_ = v___x_5329_;
v_x_5305_ = v_tail_5308_;
goto _start;
}
}
}
}
else
{
return v_x_5304_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2___redArg(lean_object* v_i_5335_, lean_object* v_source_5336_, lean_object* v_target_5337_){
_start:
{
lean_object* v___x_5338_; uint8_t v___x_5339_; 
v___x_5338_ = lean_array_get_size(v_source_5336_);
v___x_5339_ = lean_nat_dec_lt(v_i_5335_, v___x_5338_);
if (v___x_5339_ == 0)
{
lean_dec_ref(v_source_5336_);
lean_dec(v_i_5335_);
return v_target_5337_;
}
else
{
lean_object* v_xs_5340_; lean_object* v_es_5341_; lean_object* v___x_5342_; lean_object* v_source_5343_; lean_object* v_target_5344_; lean_object* v___x_5345_; lean_object* v___x_5346_; 
v_xs_5340_ = lean_ensure_exclusive_array(v_source_5336_);
v_es_5341_ = lean_array_fget_borrowed(v_xs_5340_, v_i_5335_);
v___x_5342_ = lean_box(0);
v_source_5343_ = lean_array_fset_exclusive_no_dec(v_xs_5340_, v_i_5335_, v___x_5342_);
v_target_5344_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2_spec__3___redArg(v_target_5337_, v_es_5341_);
v___x_5345_ = lean_unsigned_to_nat(1u);
v___x_5346_ = lean_nat_add(v_i_5335_, v___x_5345_);
lean_dec(v_i_5335_);
v_i_5335_ = v___x_5346_;
v_source_5336_ = v_source_5343_;
v_target_5337_ = v_target_5344_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1___redArg(lean_object* v_data_5348_){
_start:
{
lean_object* v___x_5349_; lean_object* v___x_5350_; lean_object* v_nbuckets_5351_; lean_object* v___x_5352_; lean_object* v___x_5353_; lean_object* v___x_5354_; lean_object* v___x_5355_; lean_object* v___x_5356_; 
v___x_5349_ = lean_array_get_size(v_data_5348_);
v___x_5350_ = lean_unsigned_to_nat(2u);
v_nbuckets_5351_ = lean_nat_mul(v___x_5349_, v___x_5350_);
v___x_5352_ = lean_unsigned_to_nat(0u);
v___x_5353_ = lean_box(0);
v___x_5354_ = lean_mk_array(v_nbuckets_5351_, v___x_5353_);
v___x_5355_ = lean_array_propagate_mark(v_data_5348_, v___x_5354_);
v___x_5356_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2___redArg(v___x_5352_, v_data_5348_, v___x_5355_);
return v___x_5356_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0___redArg(lean_object* v_a_5357_, lean_object* v_x_5358_){
_start:
{
if (!lean_is_scalar(v_x_5358_))
{
lean_object* v_key_5360_; lean_object* v_tail_5361_; uint8_t v___x_5362_; 
v_key_5360_ = lean_ctor_get(v_x_5358_, 0);
v_tail_5361_ = lean_ctor_get(v_x_5358_, 2);
v___x_5362_ = lean_name_eq(v_key_5360_, v_a_5357_);
if (v___x_5362_ == 0)
{
v_x_5358_ = v_tail_5361_;
goto _start;
}
else
{
return v___x_5362_;
}
}
else
{
uint8_t v___x_5359_; 
v___x_5359_ = 0;
return v___x_5359_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0___redArg___boxed(lean_object* v_a_5364_, lean_object* v_x_5365_){
_start:
{
uint8_t v_res_5366_; lean_object* v_r_5367_; 
v_res_5366_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0___redArg(v_a_5364_, v_x_5365_);
lean_dec(v_x_5365_);
lean_dec(v_a_5364_);
v_r_5367_ = lean_box(v_res_5366_);
return v_r_5367_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__2___redArg(lean_object* v_a_5368_, lean_object* v_b_5369_, lean_object* v_x_5370_){
_start:
{
if (!lean_is_scalar(v_x_5370_))
{
lean_object* v_key_5371_; lean_object* v_value_5372_; lean_object* v_tail_5373_; lean_object* v___x_5375_; uint8_t v_isShared_5376_; uint8_t v_isSharedCheck_5385_; 
v_key_5371_ = lean_ctor_get(v_x_5370_, 0);
v_value_5372_ = lean_ctor_get(v_x_5370_, 1);
v_tail_5373_ = lean_ctor_get(v_x_5370_, 2);
v_isSharedCheck_5385_ = !lean_is_exclusive(v_x_5370_);
if (v_isSharedCheck_5385_ == 0)
{
v___x_5375_ = v_x_5370_;
v_isShared_5376_ = v_isSharedCheck_5385_;
goto v_resetjp_5374_;
}
else
{
lean_inc(v_tail_5373_);
lean_inc(v_value_5372_);
lean_inc(v_key_5371_);
lean_dec(v_x_5370_);
v___x_5375_ = lean_box(0);
v_isShared_5376_ = v_isSharedCheck_5385_;
goto v_resetjp_5374_;
}
v_resetjp_5374_:
{
uint8_t v___x_5377_; 
v___x_5377_ = lean_name_eq(v_key_5371_, v_a_5368_);
if (v___x_5377_ == 0)
{
lean_object* v___x_5378_; lean_object* v___x_5380_; 
v___x_5378_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__2___redArg(v_a_5368_, v_b_5369_, v_tail_5373_);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 2, v___x_5378_);
v___x_5380_ = v___x_5375_;
goto v_reusejp_5379_;
}
else
{
lean_object* v_reuseFailAlloc_5381_; 
v_reuseFailAlloc_5381_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5381_, 0, v_key_5371_);
lean_ctor_set(v_reuseFailAlloc_5381_, 1, v_value_5372_);
lean_ctor_set(v_reuseFailAlloc_5381_, 2, v___x_5378_);
v___x_5380_ = v_reuseFailAlloc_5381_;
goto v_reusejp_5379_;
}
v_reusejp_5379_:
{
return v___x_5380_;
}
}
else
{
lean_object* v___x_5383_; 
lean_dec(v_value_5372_);
lean_dec(v_key_5371_);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 1, v_b_5369_);
lean_ctor_set(v___x_5375_, 0, v_a_5368_);
v___x_5383_ = v___x_5375_;
goto v_reusejp_5382_;
}
else
{
lean_object* v_reuseFailAlloc_5384_; 
v_reuseFailAlloc_5384_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5384_, 0, v_a_5368_);
lean_ctor_set(v_reuseFailAlloc_5384_, 1, v_b_5369_);
lean_ctor_set(v_reuseFailAlloc_5384_, 2, v_tail_5373_);
v___x_5383_ = v_reuseFailAlloc_5384_;
goto v_reusejp_5382_;
}
v_reusejp_5382_:
{
return v___x_5383_;
}
}
}
}
else
{
lean_dec(v_b_5369_);
lean_dec(v_a_5368_);
return v_x_5370_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0___redArg(lean_object* v_m_5386_, lean_object* v_a_5387_, lean_object* v_b_5388_){
_start:
{
lean_object* v_size_5389_; lean_object* v_buckets_5390_; lean_object* v___x_5392_; uint8_t v_isShared_5393_; uint8_t v_isSharedCheck_5436_; 
v_size_5389_ = lean_ctor_get(v_m_5386_, 0);
v_buckets_5390_ = lean_ctor_get(v_m_5386_, 1);
v_isSharedCheck_5436_ = !lean_is_exclusive(v_m_5386_);
if (v_isSharedCheck_5436_ == 0)
{
v___x_5392_ = v_m_5386_;
v_isShared_5393_ = v_isSharedCheck_5436_;
goto v_resetjp_5391_;
}
else
{
lean_inc(v_buckets_5390_);
lean_inc(v_size_5389_);
lean_dec(v_m_5386_);
v___x_5392_ = lean_box(0);
v_isShared_5393_ = v_isSharedCheck_5436_;
goto v_resetjp_5391_;
}
v_resetjp_5391_:
{
lean_object* v___x_5394_; uint64_t v___y_5396_; 
v___x_5394_ = lean_array_get_size(v_buckets_5390_);
if (lean_obj_tag(v_a_5387_) == 0)
{
uint64_t v___x_5434_; 
v___x_5434_ = 1723ULL;
v___y_5396_ = v___x_5434_;
goto v___jp_5395_;
}
else
{
uint64_t v_hash_5435_; 
v_hash_5435_ = lean_ctor_get_uint64(v_a_5387_, sizeof(void*)*2);
v___y_5396_ = v_hash_5435_;
goto v___jp_5395_;
}
v___jp_5395_:
{
uint64_t v___x_5397_; uint64_t v___x_5398_; uint64_t v_fold_5399_; uint64_t v___x_5400_; uint64_t v___x_5401_; uint64_t v___x_5402_; size_t v___x_5403_; size_t v___x_5404_; size_t v___x_5405_; size_t v___x_5406_; size_t v___x_5407_; lean_object* v_bkt_5408_; uint8_t v___x_5409_; 
v___x_5397_ = 32ULL;
v___x_5398_ = lean_uint64_shift_right(v___y_5396_, v___x_5397_);
v_fold_5399_ = lean_uint64_xor(v___y_5396_, v___x_5398_);
v___x_5400_ = 16ULL;
v___x_5401_ = lean_uint64_shift_right(v_fold_5399_, v___x_5400_);
v___x_5402_ = lean_uint64_xor(v_fold_5399_, v___x_5401_);
v___x_5403_ = lean_uint64_to_usize(v___x_5402_);
v___x_5404_ = lean_usize_of_nat(v___x_5394_);
v___x_5405_ = ((size_t)1ULL);
v___x_5406_ = lean_usize_sub(v___x_5404_, v___x_5405_);
v___x_5407_ = lean_usize_land(v___x_5403_, v___x_5406_);
v_bkt_5408_ = lean_array_uget_borrowed(v_buckets_5390_, v___x_5407_);
v___x_5409_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0___redArg(v_a_5387_, v_bkt_5408_);
if (v___x_5409_ == 0)
{
lean_object* v___x_5410_; lean_object* v_size_x27_5411_; lean_object* v___x_5412_; lean_object* v_buckets_x27_5413_; lean_object* v___x_5414_; lean_object* v___x_5415_; lean_object* v___x_5416_; lean_object* v___x_5417_; lean_object* v___x_5418_; uint8_t v___x_5419_; 
v___x_5410_ = lean_unsigned_to_nat(1u);
v_size_x27_5411_ = lean_nat_add(v_size_5389_, v___x_5410_);
lean_dec(v_size_5389_);
lean_inc(v_bkt_5408_);
v___x_5412_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_5412_, 0, v_a_5387_);
lean_ctor_set(v___x_5412_, 1, v_b_5388_);
lean_ctor_set(v___x_5412_, 2, v_bkt_5408_);
v_buckets_x27_5413_ = lean_array_uset(v_buckets_5390_, v___x_5407_, v___x_5412_);
v___x_5414_ = lean_unsigned_to_nat(4u);
v___x_5415_ = lean_nat_mul(v_size_x27_5411_, v___x_5414_);
v___x_5416_ = lean_unsigned_to_nat(3u);
v___x_5417_ = lean_nat_div(v___x_5415_, v___x_5416_);
lean_dec(v___x_5415_);
v___x_5418_ = lean_array_get_size(v_buckets_x27_5413_);
v___x_5419_ = lean_nat_dec_le(v___x_5417_, v___x_5418_);
lean_dec(v___x_5417_);
if (v___x_5419_ == 0)
{
lean_object* v_val_5420_; lean_object* v___x_5422_; 
v_val_5420_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1___redArg(v_buckets_x27_5413_);
if (v_isShared_5393_ == 0)
{
lean_ctor_set(v___x_5392_, 1, v_val_5420_);
lean_ctor_set(v___x_5392_, 0, v_size_x27_5411_);
v___x_5422_ = v___x_5392_;
goto v_reusejp_5421_;
}
else
{
lean_object* v_reuseFailAlloc_5423_; 
v_reuseFailAlloc_5423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5423_, 0, v_size_x27_5411_);
lean_ctor_set(v_reuseFailAlloc_5423_, 1, v_val_5420_);
v___x_5422_ = v_reuseFailAlloc_5423_;
goto v_reusejp_5421_;
}
v_reusejp_5421_:
{
return v___x_5422_;
}
}
else
{
lean_object* v___x_5425_; 
if (v_isShared_5393_ == 0)
{
lean_ctor_set(v___x_5392_, 1, v_buckets_x27_5413_);
lean_ctor_set(v___x_5392_, 0, v_size_x27_5411_);
v___x_5425_ = v___x_5392_;
goto v_reusejp_5424_;
}
else
{
lean_object* v_reuseFailAlloc_5426_; 
v_reuseFailAlloc_5426_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5426_, 0, v_size_x27_5411_);
lean_ctor_set(v_reuseFailAlloc_5426_, 1, v_buckets_x27_5413_);
v___x_5425_ = v_reuseFailAlloc_5426_;
goto v_reusejp_5424_;
}
v_reusejp_5424_:
{
return v___x_5425_;
}
}
}
else
{
lean_object* v___x_5427_; lean_object* v_buckets_x27_5428_; lean_object* v___x_5429_; lean_object* v___x_5430_; lean_object* v___x_5432_; 
lean_inc(v_bkt_5408_);
v___x_5427_ = lean_box(0);
v_buckets_x27_5428_ = lean_array_uset(v_buckets_5390_, v___x_5407_, v___x_5427_);
v___x_5429_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__2___redArg(v_a_5387_, v_b_5388_, v_bkt_5408_);
v___x_5430_ = lean_array_uset(v_buckets_x27_5428_, v___x_5407_, v___x_5429_);
if (v_isShared_5393_ == 0)
{
lean_ctor_set(v___x_5392_, 1, v___x_5430_);
v___x_5432_ = v___x_5392_;
goto v_reusejp_5431_;
}
else
{
lean_object* v_reuseFailAlloc_5433_; 
v_reuseFailAlloc_5433_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5433_, 0, v_size_5389_);
lean_ctor_set(v_reuseFailAlloc_5433_, 1, v___x_5430_);
v___x_5432_ = v_reuseFailAlloc_5433_;
goto v_reusejp_5431_;
}
v_reusejp_5431_:
{
return v___x_5432_;
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_registerAttr(lean_object* v_attrName_5437_, lean_object* v_ref_5438_){
_start:
{
lean_object* v___y_5440_; uint8_t v___y_5441_; 
lean_inc(v_ref_5438_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkExtension(v_ref_5438_);
v___y_5440_ = _res.v0;
v___y_5441_ = _res.v1;
}
if (v___y_5441_ == 0)
{
uint8_t v___x_5442_; uint8_t v___x_5443_; lean_object* v___y_5444_; uint8_t v___y_5445_; 
v___x_5442_ = 0;
v___x_5443_ = 1;
lean_inc(v_ref_5438_);
lean_inc(v___y_5440_);
lean_inc(v_attrName_5437_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr(v_attrName_5437_, v___x_5442_, v___x_5443_, v___y_5440_, v_ref_5438_);
v___y_5444_ = _res.v0;
v___y_5445_ = _res.v1;
}
if (v___y_5445_ == 0)
{
lean_object* v___y_5446_; uint8_t v___y_5447_; 
lean_dec(v___y_5444_);
lean_inc(v_ref_5438_);
lean_inc(v___y_5440_);
lean_inc(v_attrName_5437_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr(v_attrName_5437_, v___x_5442_, v___x_5442_, v___y_5440_, v_ref_5438_);
v___y_5446_ = _res.v0;
v___y_5447_ = _res.v1;
}
if (v___y_5447_ == 0)
{
lean_object* v___y_5448_; uint8_t v___y_5449_; 
lean_dec(v___y_5446_);
lean_inc(v_ref_5438_);
lean_inc(v___y_5440_);
lean_inc(v_attrName_5437_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr(v_attrName_5437_, v___x_5443_, v___x_5443_, v___y_5440_, v_ref_5438_);
v___y_5448_ = _res.v0;
v___y_5449_ = _res.v1;
}
if (v___y_5449_ == 0)
{
lean_object* v___y_5450_; uint8_t v___y_5451_; 
lean_dec(v___y_5448_);
lean_inc(v___y_5440_);
lean_inc(v_attrName_5437_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr(v_attrName_5437_, v___x_5443_, v___x_5442_, v___y_5440_, v_ref_5438_);
v___y_5450_ = _res.v0;
v___y_5451_ = _res.v1;
}
if (v___y_5451_ == 0)
{
lean_object* v___x_5452_; lean_object* v___x_5453_; lean_object* v___x_5454_; lean_object* v___x_5455_; uint8_t v_tag_5456_; 
lean_dec(v___y_5450_);
v___x_5452_ = l_Lean_Meta_Grind_extensionMapRef;
v___x_5453_ = lean_st_ref_take(v___x_5452_);
lean_inc(v___y_5440_);
v___x_5454_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0___redArg(v___x_5453_, v_attrName_5437_, v___y_5440_);
v___x_5455_ = lean_st_ref_put(v___x_5452_, v___x_5454_);
v_tag_5456_ = 0;
struct lean_results_1 _res = {v___y_5440_, v_tag_5456_};
return _res;
}
else
{
uint8_t v_tag_5457_; 
lean_dec(v___y_5440_);
lean_dec(v_attrName_5437_);
v_tag_5457_ = 1;
struct lean_results_1 _res = {v___y_5450_, v_tag_5457_};
return _res;
}
}
else
{
uint8_t v_tag_5458_; 
lean_dec(v___y_5440_);
lean_dec(v_ref_5438_);
lean_dec(v_attrName_5437_);
v_tag_5458_ = 1;
struct lean_results_1 _res = {v___y_5448_, v_tag_5458_};
return _res;
}
}
else
{
uint8_t v_tag_5459_; 
lean_dec(v___y_5440_);
lean_dec(v_ref_5438_);
lean_dec(v_attrName_5437_);
v_tag_5459_ = 1;
struct lean_results_1 _res = {v___y_5446_, v_tag_5459_};
return _res;
}
}
else
{
uint8_t v_tag_5460_; 
lean_dec(v___y_5440_);
lean_dec(v_ref_5438_);
lean_dec(v_attrName_5437_);
v_tag_5460_ = 1;
struct lean_results_1 _res = {v___y_5444_, v_tag_5460_};
return _res;
}
}
else
{
lean_dec(v_ref_5438_);
lean_dec(v_attrName_5437_);
struct lean_results_1 _res = {v___y_5440_, v___y_5441_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_registerAttr___boxed(lean_object* v_attrName_5461_, lean_object* v_ref_5462_, lean_object* v_a_5463_){
_start:
{
lean_object* v_res_5464_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_registerAttr(v_attrName_5461_, v_ref_5462_);
v_res_5464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5464_, 0, _res.v0);
}
return v_res_5464_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0(lean_object* v_00_u03b2_5465_, lean_object* v_m_5466_, lean_object* v_a_5467_, lean_object* v_b_5468_){
_start:
{
lean_object* v___x_5469_; 
v___x_5469_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0___redArg(v_m_5466_, v_a_5467_, v_b_5468_);
return v___x_5469_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0(lean_object* v_00_u03b2_5470_, lean_object* v_a_5471_, lean_object* v_x_5472_){
_start:
{
uint8_t v___x_5473_; 
v___x_5473_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0___redArg(v_a_5471_, v_x_5472_);
return v___x_5473_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0___boxed(lean_object* v_00_u03b2_5474_, lean_object* v_a_5475_, lean_object* v_x_5476_){
_start:
{
uint8_t v_res_5477_; lean_object* v_r_5478_; 
v_res_5477_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__0(v_00_u03b2_5474_, v_a_5475_, v_x_5476_);
lean_dec(v_x_5476_);
lean_dec(v_a_5475_);
v_r_5478_ = lean_box(v_res_5477_);
return v_r_5478_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1(lean_object* v_00_u03b2_5479_, lean_object* v_data_5480_){
_start:
{
lean_object* v___x_5481_; 
v___x_5481_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1___redArg(v_data_5480_);
return v___x_5481_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__2(lean_object* v_00_u03b2_5482_, lean_object* v_a_5483_, lean_object* v_b_5484_, lean_object* v_x_5485_){
_start:
{
lean_object* v___x_5486_; 
v___x_5486_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__2___redArg(v_a_5483_, v_b_5484_, v_x_5485_);
return v___x_5486_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_5487_, lean_object* v_i_5488_, lean_object* v_source_5489_, lean_object* v_target_5490_){
_start:
{
lean_object* v___x_5491_; 
v___x_5491_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2___redArg(v_i_5488_, v_source_5489_, v_target_5490_);
return v___x_5491_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_5492_, lean_object* v_x_5493_, lean_object* v_x_5494_){
_start:
{
lean_object* v___x_5495_; 
v___x_5495_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Meta_Grind_registerAttr_spec__0_spec__1_spec__2_spec__3___redArg(v_x_5493_, v_x_5494_);
return v___x_5495_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5502_; lean_object* v___x_5503_; 
v___x_5502_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___lam__3___closed__8));
v___x_5503_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2_));
return l_Lean_Meta_Grind_registerAttr(v___x_5502_, v___x_5503_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2____boxed(lean_object* v_a_5506_){
_start:
{
lean_object* v_res_5507_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2_();
v_res_5507_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5507_, 0, _res.v0);
}
return v_res_5507_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5518_; lean_object* v___x_5519_; 
v___x_5518_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2_));
v___x_5519_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2_));
return l_Lean_Meta_Grind_registerAttr(v___x_5518_, v___x_5519_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2____boxed(lean_object* v_a_5522_){
_start:
{
lean_object* v_res_5523_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2_();
v_res_5523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5523_, 0, _res.v0);
}
return v_res_5523_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isGlobalSplit___redArg(lean_object* v_declName_5524_, lean_object* v_a_5525_){
_start:
{
lean_object* v___x_5527_; lean_object* v___x_5528_; lean_object* v_env_5529_; lean_object* v___x_5530_; lean_object* v_ext_5531_; lean_object* v_toEnvExtension_5532_; lean_object* v_asyncMode_5533_; uint8_t v___x_5534_; lean_object* v___x_5535_; lean_object* v_casesTypes_5536_; uint8_t v___x_5537_; uint8_t v_tag_5538_; lean_object* v___x_5539_; 
v___x_5527_ = l_Lean_Meta_Grind_instInhabitedExtensionState_default;
v___x_5528_ = lean_st_ref_get(v_a_5525_);
v_env_5529_ = lean_ctor_get(v___x_5528_, 0);
lean_inc_ref(v_env_5529_);
lean_dec(v___x_5528_);
v___x_5530_ = l_Lean_Meta_Grind_grindExt;
v_ext_5531_ = lean_ctor_get(v___x_5530_, 1);
v_toEnvExtension_5532_ = lean_ctor_get(v_ext_5531_, 0);
v_asyncMode_5533_ = lean_ctor_get(v_toEnvExtension_5532_, 2);
v___x_5534_ = 0;
v___x_5535_ = l_Lean_ScopedEnvExtension_getState___redArg(v___x_5527_, v___x_5530_, v_env_5529_, v_asyncMode_5533_, v___x_5534_);
lean_dec_ref(v_env_5529_);
v_casesTypes_5536_ = lean_ctor_get(v___x_5535_, 0);
lean_inc_ref(v_casesTypes_5536_);
lean_dec(v___x_5535_);
v___x_5537_ = l_Lean_Meta_Grind_CasesTypes_isSplit(v_casesTypes_5536_, v_declName_5524_);
lean_dec_ref(v_casesTypes_5536_);
v_tag_5538_ = 0;
v___x_5539_ = lean_box(v___x_5537_);
struct lean_results_1 _res = {v___x_5539_, v_tag_5538_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isGlobalSplit___redArg___boxed(lean_object* v_declName_5540_, lean_object* v_a_5541_, lean_object* v_a_5542_){
_start:
{
lean_object* v_res_5543_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isGlobalSplit___redArg(v_declName_5540_, v_a_5541_);
v_res_5543_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5543_, 0, _res.v0);
}
lean_dec(v_a_5541_);
lean_dec(v_declName_5540_);
return v_res_5543_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isGlobalSplit(lean_object* v_declName_5544_, lean_object* v_a_5545_, lean_object* v_a_5546_){
_start:
{
return l_Lean_Meta_Grind_isGlobalSplit___redArg(v_declName_5544_, v_a_5546_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isGlobalSplit___boxed(lean_object* v_declName_5550_, lean_object* v_a_5551_, lean_object* v_a_5552_, lean_object* v_a_5553_){
_start:
{
lean_object* v_res_5554_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isGlobalSplit(v_declName_5550_, v_a_5551_, v_a_5552_);
v_res_5554_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5554_, 0, _res.v0);
}
lean_dec(v_a_5552_);
lean_dec_ref(v_a_5551_);
lean_dec(v_declName_5550_);
return v_res_5554_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Injective(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Cases(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_ExtAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Attr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Homo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Attr(uint8_t builtin);
lean_object* runtime_initialize_Lean_ExtraModUses(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Attr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Injective(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_ExtAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Homo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ExtraModUses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2724751884____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Grind_normExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Grind_normExt);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_448808965____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default = _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default();
lean_mark_persistent(l_Lean_Meta_Grind_instInhabitedNormSymTheorems_default);
l_Lean_Meta_Grind_instInhabitedNormSymTheorems = _init_l_Lean_Meta_Grind_instInhabitedNormSymTheorems();
lean_mark_persistent(l_Lean_Meta_Grind_instInhabitedNormSymTheorems);
l_Lean_Meta_Grind_instInhabitedNormSymEntry_default = _init_l_Lean_Meta_Grind_instInhabitedNormSymEntry_default();
lean_mark_persistent(l_Lean_Meta_Grind_instInhabitedNormSymEntry_default);
l_Lean_Meta_Grind_instInhabitedNormSymEntry = _init_l_Lean_Meta_Grind_instInhabitedNormSymEntry();
lean_mark_persistent(l_Lean_Meta_Grind_instInhabitedNormSymEntry);
res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_2087691235____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Grind_normSymExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Grind_normSymExt);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_420965636____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Grind_extensionMapRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Grind_extensionMapRef);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_793357512____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Grind_grindExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Grind_grindExt);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Attr_4077740362____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Grind_liaExt = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Grind_liaExt);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Attr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1 = _init_l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1();
lean_mark_persistent(l___private_Lean_Meta_Tactic_Grind_Attr_0__Lean_Meta_Grind_mkGrindAttr___auto__1);
l_Lean_Meta_Grind_registerAttr___auto__1 = _init_l_Lean_Meta_Grind_registerAttr___auto__1();
lean_mark_persistent(l_Lean_Meta_Grind_registerAttr___auto__1);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Injective(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Cases(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_ExtAttr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Attr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Homo(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_DSimp_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Attr(uint8_t builtin);
lean_object* initialize_Lean_ExtraModUses(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Attr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Injective(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_ExtAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Homo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_DSimp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ExtraModUses(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Attr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Attr(builtin);
}
#ifdef __cplusplus
}
#endif
