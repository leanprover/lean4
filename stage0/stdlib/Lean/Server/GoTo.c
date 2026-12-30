// Lean compiler output
// Module: Lean.Server.GoTo
// Imports: public import Lean.Server.Utils public import Lean.Data.Lsp.Internal public import Lean.Util.CollectFVars public import Lean.Util.ForEachExpr meta import Lean.Parser.Module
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
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Elab_Info_toElabInfo_x3f(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getKind(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Environment_allImportedModuleNames(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Server_documentUriFromModule_x3f(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
extern lean_object* l_Lean_builtinDeclRanges;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_isRecCore(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
extern lean_object* l_Lean_declRangeExt;
lean_object* l_Lean_MapDeclarationExtension_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_isAuxRecursor(lean_object*, lean_object*);
uint8_t l_Lean_isNoConfusion(lean_object*, lean_object*);
lean_object* l_Lean_DeclarationRange_toLspRange(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_Lean_Elab_Info_range_x3f(lean_object*);
lean_object* l_Lean_Syntax_Range_toLspRange(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
extern lean_object* l_Lean_errorExplanationExt;
lean_object* lean_thunk_pure(lean_object*);
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_thunk_get_own(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_TSyntax_getId(lean_object*);
lean_object* l_Lean_Syntax_getRange_x3f(lean_object*, uint8_t);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Elab_InfoTree_findInfo_x3f(lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_isInstance___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Json_getTag_x3f(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_Expr_getAppFn_x27(lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_ContextInfo_runMetaM___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x3f(lean_object*);
lean_object* l_Lean_Elab_Info_lctx(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_declaration_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_declaration_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_declaration_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_declaration_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_definition_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_definition_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_definition_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_definition_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_type_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_type_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_type_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_type_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Server_instBEqGoToKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_instBEqGoToKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_instBEqGoToKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instBEqGoToKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instBEqGoToKind___closed__0 = (const lean_object*)&l_Lean_Server_instBEqGoToKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instBEqGoToKind = (const lean_object*)&l_Lean_Server_instBEqGoToKind___closed__0_value;
static const lean_string_object l_Lean_Server_instToJsonGoToKind_toJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "declaration"};
static const lean_object* l_Lean_Server_instToJsonGoToKind_toJson___closed__0 = (const lean_object*)&l_Lean_Server_instToJsonGoToKind_toJson___closed__0_value;
static const lean_ctor_object l_Lean_Server_instToJsonGoToKind_toJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_instToJsonGoToKind_toJson___closed__0_value)}};
static const lean_object* l_Lean_Server_instToJsonGoToKind_toJson___closed__1 = (const lean_object*)&l_Lean_Server_instToJsonGoToKind_toJson___closed__1_value;
static const lean_string_object l_Lean_Server_instToJsonGoToKind_toJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "definition"};
static const lean_object* l_Lean_Server_instToJsonGoToKind_toJson___closed__2 = (const lean_object*)&l_Lean_Server_instToJsonGoToKind_toJson___closed__2_value;
static const lean_ctor_object l_Lean_Server_instToJsonGoToKind_toJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_instToJsonGoToKind_toJson___closed__2_value)}};
static const lean_object* l_Lean_Server_instToJsonGoToKind_toJson___closed__3 = (const lean_object*)&l_Lean_Server_instToJsonGoToKind_toJson___closed__3_value;
static const lean_string_object l_Lean_Server_instToJsonGoToKind_toJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "type"};
static const lean_object* l_Lean_Server_instToJsonGoToKind_toJson___closed__4 = (const lean_object*)&l_Lean_Server_instToJsonGoToKind_toJson___closed__4_value;
static const lean_ctor_object l_Lean_Server_instToJsonGoToKind_toJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Server_instToJsonGoToKind_toJson___closed__4_value)}};
static const lean_object* l_Lean_Server_instToJsonGoToKind_toJson___closed__5 = (const lean_object*)&l_Lean_Server_instToJsonGoToKind_toJson___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Server_instToJsonGoToKind_toJson(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Server_instToJsonGoToKind_toJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Server_instToJsonGoToKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instToJsonGoToKind_toJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instToJsonGoToKind___closed__0 = (const lean_object*)&l_Lean_Server_instToJsonGoToKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instToJsonGoToKind = (const lean_object*)&l_Lean_Server_instToJsonGoToKind___closed__0_value;
static const lean_string_object l_Lean_Server_instFromJsonGoToKind_fromJson___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "no inductive tag found"};
static const lean_object* l_Lean_Server_instFromJsonGoToKind_fromJson___closed__0 = (const lean_object*)&l_Lean_Server_instFromJsonGoToKind_fromJson___closed__0_value;
static const lean_ctor_object l_Lean_Server_instFromJsonGoToKind_fromJson___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instFromJsonGoToKind_fromJson___closed__0_value)}};
static const lean_object* l_Lean_Server_instFromJsonGoToKind_fromJson___closed__1 = (const lean_object*)&l_Lean_Server_instFromJsonGoToKind_fromJson___closed__1_value;
static const lean_string_object l_Lean_Server_instFromJsonGoToKind_fromJson___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "no inductive constructor matched"};
static const lean_object* l_Lean_Server_instFromJsonGoToKind_fromJson___closed__2 = (const lean_object*)&l_Lean_Server_instFromJsonGoToKind_fromJson___closed__2_value;
static const lean_ctor_object l_Lean_Server_instFromJsonGoToKind_fromJson___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_instFromJsonGoToKind_fromJson___closed__2_value)}};
static const lean_object* l_Lean_Server_instFromJsonGoToKind_fromJson___closed__3 = (const lean_object*)&l_Lean_Server_instFromJsonGoToKind_fromJson___closed__3_value;
static const lean_ctor_object l_Lean_Server_instFromJsonGoToKind_fromJson___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Server_instFromJsonGoToKind_fromJson___closed__4 = (const lean_object*)&l_Lean_Server_instFromJsonGoToKind_fromJson___closed__4_value;
static const lean_ctor_object l_Lean_Server_instFromJsonGoToKind_fromJson___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Server_instFromJsonGoToKind_fromJson___closed__5 = (const lean_object*)&l_Lean_Server_instFromJsonGoToKind_fromJson___closed__5_value;
static const lean_ctor_object l_Lean_Server_instFromJsonGoToKind_fromJson___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* l_Lean_Server_instFromJsonGoToKind_fromJson___closed__6 = (const lean_object*)&l_Lean_Server_instFromJsonGoToKind_fromJson___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instFromJsonGoToKind_fromJson(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonGoToKind_fromJson___boxed(lean_object*);
static const lean_closure_object l_Lean_Server_instFromJsonGoToKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_instFromJsonGoToKind_fromJson___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_instFromJsonGoToKind___closed__0 = (const lean_object*)&l_Lean_Server_instFromJsonGoToKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Server_instFromJsonGoToKind = (const lean_object*)&l_Lean_Server_instFromJsonGoToKind___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_GoToKind_determineTargetExprs___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_determineTargetExprs___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Server_GoToKind_determineTargetExprs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Server_GoToKind_determineTargetExprs___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Server_GoToKind_determineTargetExprs___closed__0 = (const lean_object*)&l_Lean_Server_GoToKind_determineTargetExprs___closed__0_value;
static lean_once_cell_t l_Lean_Server_GoToKind_determineTargetExprs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_GoToKind_determineTargetExprs___closed__1;
static lean_once_cell_t l_Lean_Server_GoToKind_determineTargetExprs___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_GoToKind_determineTargetExprs___closed__2;
static const lean_array_object l_Lean_Server_GoToKind_determineTargetExprs___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_GoToKind_determineTargetExprs___closed__3 = (const lean_object*)&l_Lean_Server_GoToKind_determineTargetExprs___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_GoToKind_determineTargetExprs(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_determineTargetExprs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_getInstanceProjectionArg_x3f_reduceToProjection_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_getInstanceProjectionArg_x3f_reduceToProjection_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_getInstanceProjectionArg_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_getInstanceProjectionArg_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_isInstanceProjection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_isInstanceProjection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_isInstanceProjectionInfoFor(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_isInstanceProjectionInfoFor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_GoToM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_GoToM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Server_locationLinksFromDecl___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_locationLinksFromDecl___closed__0 = (const lean_object*)&l_Lean_Server_locationLinksFromDecl___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromBinder___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromBinder___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromBinder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromBinder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_locationLinksFromImport___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__0 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__0_value;
static const lean_string_object l_Lean_Server_locationLinksFromImport___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__1 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__1_value;
static const lean_string_object l_Lean_Server_locationLinksFromImport___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Module"};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__2 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__2_value;
static const lean_string_object l_Lean_Server_locationLinksFromImport___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "import"};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__3 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__4_value_aux_0),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__4_value_aux_1),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__4_value_aux_2),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(177, 219, 158, 40, 50, 143, 61, 44)}};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__4 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__5 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__5_value;
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__5_value),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__5_value)}};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__6 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__6_value;
static const lean_string_object l_Lean_Server_locationLinksFromImport___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "all"};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__7 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__8_value_aux_0),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__8_value_aux_1),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__8_value_aux_2),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(107, 73, 92, 3, 207, 252, 164, 131)}};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__8 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__8_value;
static const lean_string_object l_Lean_Server_locationLinksFromImport___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "meta"};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__9 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__10_value_aux_0),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__10_value_aux_1),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__10_value_aux_2),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(89, 228, 64, 55, 26, 167, 248, 235)}};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__10 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__10_value;
static const lean_string_object l_Lean_Server_locationLinksFromImport___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "public"};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__11 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__11_value;
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__12_value_aux_0),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__12_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__12_value_aux_1),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(239, 68, 245, 129, 233, 83, 45, 77)}};
static const lean_ctor_object l_Lean_Server_locationLinksFromImport___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__12_value_aux_2),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__11_value),LEAN_SCALAR_PTR_LITERAL(198, 166, 14, 39, 152, 190, 236, 172)}};
static const lean_object* l_Lean_Server_locationLinksFromImport___redArg___closed__12 = (const lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__12_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromImport___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromImport___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromImport(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromImport___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Delab"};
static const lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__1 = (const lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__1_value;
static const lean_ctor_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 78, 224, 2, 255, 4, 162, 217)}};
static const lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__2 = (const lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__3 = (const lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__4 = (const lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__4_value;
static const lean_string_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "elabApp"};
static const lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__5 = (const lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__5_value;
static const lean_ctor_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(18, 176, 207, 17, 163, 78, 118, 84)}};
static const lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__6 = (const lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__6_value;
static const lean_string_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "elabIdent"};
static const lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__7 = (const lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__7_value;
static const lean_ctor_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Server_locationLinksFromImport___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(51, 171, 47, 134, 165, 146, 127, 3)}};
static const lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__8 = (const lean_object*)&l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__8_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksDefault_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksDefault_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_locationLinksDefault_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_locationLinksDefault_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksDefault(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksDefault___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromErrorNameInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromErrorNameInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromInstanceProjection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromInstanceProjection___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksFromTermInfo_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksFromTermInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromTermInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromTermInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromDelabTermInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromDelabTermInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromFieldInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromFieldInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromOptionInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromOptionInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromCommandInfo___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromCommandInfo___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromCommandInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromCommandInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksOfInfo___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksOfInfo___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksOfInfo___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksOfInfo___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksOfInfo(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksOfInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorIdx___impl(uint8_t v_x_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_2_ = lean_box(v_x_1_);
v___x_3_ = lean_obj_tag_nat(v___x_2_);
lean_dec(v___x_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorIdx___impl___boxed(lean_object* v_x_4_){
_start:
{
uint8_t v_x_4__boxed_5_; lean_object* v_res_6_; 
v_x_4__boxed_5_ = lean_unbox(v_x_4_);
v_res_6_ = l_Lean_Server_GoToKind_ctorIdx___impl(v_x_4__boxed_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorElim___redArg(lean_object* v_k_7_){
_start:
{
lean_inc(v_k_7_);
return v_k_7_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorElim___redArg___boxed(lean_object* v_k_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l_Lean_Server_GoToKind_ctorElim___redArg(v_k_8_);
lean_dec(v_k_8_);
return v_res_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, uint8_t v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_inc(v_k_14_);
return v_k_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_ctorElim___boxed(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
uint8_t v_t_boxed_20_; lean_object* v_res_21_; 
v_t_boxed_20_ = lean_unbox(v_t_17_);
v_res_21_ = l_Lean_Server_GoToKind_ctorElim(v_motive_15_, v_ctorIdx_16_, v_t_boxed_20_, v_h_18_, v_k_19_);
lean_dec(v_k_19_);
lean_dec(v_ctorIdx_16_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_declaration_elim___redArg(lean_object* v_declaration_22_){
_start:
{
lean_inc(v_declaration_22_);
return v_declaration_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_declaration_elim___redArg___boxed(lean_object* v_declaration_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Server_GoToKind_declaration_elim___redArg(v_declaration_23_);
lean_dec(v_declaration_23_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_declaration_elim(lean_object* v_motive_25_, uint8_t v_t_26_, lean_object* v_h_27_, lean_object* v_declaration_28_){
_start:
{
lean_inc(v_declaration_28_);
return v_declaration_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_declaration_elim___boxed(lean_object* v_motive_29_, lean_object* v_t_30_, lean_object* v_h_31_, lean_object* v_declaration_32_){
_start:
{
uint8_t v_t_boxed_33_; lean_object* v_res_34_; 
v_t_boxed_33_ = lean_unbox(v_t_30_);
v_res_34_ = l_Lean_Server_GoToKind_declaration_elim(v_motive_29_, v_t_boxed_33_, v_h_31_, v_declaration_32_);
lean_dec(v_declaration_32_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_definition_elim___redArg(lean_object* v_definition_35_){
_start:
{
lean_inc(v_definition_35_);
return v_definition_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_definition_elim___redArg___boxed(lean_object* v_definition_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l_Lean_Server_GoToKind_definition_elim___redArg(v_definition_36_);
lean_dec(v_definition_36_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_definition_elim(lean_object* v_motive_38_, uint8_t v_t_39_, lean_object* v_h_40_, lean_object* v_definition_41_){
_start:
{
lean_inc(v_definition_41_);
return v_definition_41_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_definition_elim___boxed(lean_object* v_motive_42_, lean_object* v_t_43_, lean_object* v_h_44_, lean_object* v_definition_45_){
_start:
{
uint8_t v_t_boxed_46_; lean_object* v_res_47_; 
v_t_boxed_46_ = lean_unbox(v_t_43_);
v_res_47_ = l_Lean_Server_GoToKind_definition_elim(v_motive_42_, v_t_boxed_46_, v_h_44_, v_definition_45_);
lean_dec(v_definition_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_type_elim___redArg(lean_object* v_type_48_){
_start:
{
lean_inc(v_type_48_);
return v_type_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_type_elim___redArg___boxed(lean_object* v_type_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lean_Server_GoToKind_type_elim___redArg(v_type_49_);
lean_dec(v_type_49_);
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_type_elim(lean_object* v_motive_51_, uint8_t v_t_52_, lean_object* v_h_53_, lean_object* v_type_54_){
_start:
{
lean_inc(v_type_54_);
return v_type_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_type_elim___boxed(lean_object* v_motive_55_, lean_object* v_t_56_, lean_object* v_h_57_, lean_object* v_type_58_){
_start:
{
uint8_t v_t_boxed_59_; lean_object* v_res_60_; 
v_t_boxed_59_ = lean_unbox(v_t_56_);
v_res_60_ = l_Lean_Server_GoToKind_type_elim(v_motive_55_, v_t_boxed_59_, v_h_57_, v_type_58_);
lean_dec(v_type_58_);
return v_res_60_;
}
}
LEAN_EXPORT uint8_t l_Lean_Server_instBEqGoToKind_beq(uint8_t v_x_61_, uint8_t v_y_62_){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_63_ = lean_box(v_x_61_);
v___x_64_ = lean_obj_tag_nat(v___x_63_);
lean_dec(v___x_63_);
v___x_65_ = lean_box(v_y_62_);
v___x_66_ = lean_obj_tag_nat(v___x_65_);
lean_dec(v___x_65_);
v___x_67_ = lean_nat_dec_eq(v___x_64_, v___x_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instBEqGoToKind_beq___boxed(lean_object* v_x_68_, lean_object* v_y_69_){
_start:
{
uint8_t v_x_24__boxed_70_; uint8_t v_y_25__boxed_71_; uint8_t v_res_72_; lean_object* v_r_73_; 
v_x_24__boxed_70_ = lean_unbox(v_x_68_);
v_y_25__boxed_71_ = lean_unbox(v_y_69_);
v_res_72_ = l_Lean_Server_instBEqGoToKind_beq(v_x_24__boxed_70_, v_y_25__boxed_71_);
v_r_73_ = lean_box(v_res_72_);
return v_r_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instToJsonGoToKind_toJson(uint8_t v_x_85_){
_start:
{
switch(v_x_85_)
{
case 0:
{
lean_object* v___x_86_; 
v___x_86_ = ((lean_object*)(l_Lean_Server_instToJsonGoToKind_toJson___closed__1));
return v___x_86_;
}
case 1:
{
lean_object* v___x_87_; 
v___x_87_ = ((lean_object*)(l_Lean_Server_instToJsonGoToKind_toJson___closed__3));
return v___x_87_;
}
case 2:
{
lean_object* v___x_88_; 
v___x_88_ = ((lean_object*)(l_Lean_Server_instToJsonGoToKind_toJson___closed__5));
return v___x_88_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instToJsonGoToKind_toJson___boxed(lean_object* v_x_89_){
_start:
{
uint8_t v_x_67__boxed_90_; lean_object* v_res_91_; 
v_x_67__boxed_90_ = lean_unbox(v_x_89_);
v_res_91_ = l_Lean_Server_instToJsonGoToKind_toJson(v_x_67__boxed_90_);
return v_res_91_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_instFromJsonGoToKind_fromJson(lean_object* v_json_109_){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = l_Lean_Json_getTag_x3f(v_json_109_);
if (!lean_is_scalar(v___x_110_))
{
lean_object* v_val_112_; lean_object* v___x_113_; uint8_t v___x_114_; 
v_val_112_ = lean_ctor_get(v___x_110_, 0);
lean_inc(v_val_112_);
lean_dec_ref_known(v___x_110_, 1);
v___x_113_ = ((lean_object*)(l_Lean_Server_instToJsonGoToKind_toJson___closed__4));
v___x_114_ = lean_string_dec_eq(v_val_112_, v___x_113_);
if (v___x_114_ == 0)
{
lean_object* v___x_115_; uint8_t v___x_116_; 
v___x_115_ = ((lean_object*)(l_Lean_Server_instToJsonGoToKind_toJson___closed__0));
v___x_116_ = lean_string_dec_eq(v_val_112_, v___x_115_);
if (v___x_116_ == 0)
{
lean_object* v___x_117_; uint8_t v___x_118_; 
v___x_117_ = ((lean_object*)(l_Lean_Server_instToJsonGoToKind_toJson___closed__2));
v___x_118_ = lean_string_dec_eq(v_val_112_, v___x_117_);
lean_dec(v_val_112_);
if (v___x_118_ == 0)
{
lean_object* v___x_119_; 
v___x_119_ = ((lean_object*)(l_Lean_Server_instFromJsonGoToKind_fromJson___closed__3));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_119_);
lean_dec_ref(v___x_119_);
return _res;
}
else
{
lean_object* v___x_120_; 
v___x_120_ = ((lean_object*)(l_Lean_Server_instFromJsonGoToKind_fromJson___closed__4));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_120_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_120_);
lean_dec_ref(v___x_120_);
return _res;
}
}
else
{
lean_object* v___x_121_; 
lean_dec(v_val_112_);
v___x_121_ = ((lean_object*)(l_Lean_Server_instFromJsonGoToKind_fromJson___closed__5));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_121_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_121_);
lean_dec_ref(v___x_121_);
return _res;
}
}
else
{
lean_object* v___x_122_; 
lean_dec(v_val_112_);
v___x_122_ = ((lean_object*)(l_Lean_Server_instFromJsonGoToKind_fromJson___closed__6));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_122_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_122_);
lean_dec_ref(v___x_122_);
return _res;
}
}
else
{
lean_object* v___x_111_; 
v___x_111_ = ((lean_object*)(l_Lean_Server_instFromJsonGoToKind_fromJson___closed__1));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_111_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_111_);
lean_dec_ref(v___x_111_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_instFromJsonGoToKind_fromJson___boxed(lean_object* v_json_123_){
_start:
{
lean_object* v_res_124_; 
{
struct lean_results_1 _res = l_Lean_Server_instFromJsonGoToKind_fromJson(v_json_123_);
v_res_124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_124_, 0, _res.v0);
}
return v_res_124_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___redArg(lean_object* v_e_127_, lean_object* v___y_128_){
_start:
{
uint8_t v___x_130_; 
v___x_130_ = l_Lean_Expr_hasMVar(v_e_127_);
if (v___x_130_ == 0)
{
uint8_t v_tag_131_; 
v_tag_131_ = 0;
struct lean_results_1 _res = {v_e_127_, v_tag_131_};
return _res;
}
else
{
lean_object* v___x_132_; lean_object* v_mctx_133_; lean_object* v___x_134_; lean_object* v_fst_135_; lean_object* v_snd_136_; lean_object* v___x_137_; lean_object* v_cache_138_; lean_object* v_zetaDeltaFVarIds_139_; lean_object* v_postponed_140_; lean_object* v_diag_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_150_; 
v___x_132_ = lean_st_ref_get(v___y_128_);
v_mctx_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc_ref(v_mctx_133_);
lean_dec(v___x_132_);
v___x_134_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_127_, v_mctx_133_);
v_fst_135_ = lean_ctor_get(v___x_134_, 0);
lean_inc(v_fst_135_);
v_snd_136_ = lean_ctor_get(v___x_134_, 1);
lean_inc(v_snd_136_);
lean_dec_ref(v___x_134_);
v___x_137_ = lean_st_ref_take(v___y_128_);
v_cache_138_ = lean_ctor_get(v___x_137_, 1);
v_zetaDeltaFVarIds_139_ = lean_ctor_get(v___x_137_, 2);
v_postponed_140_ = lean_ctor_get(v___x_137_, 3);
v_diag_141_ = lean_ctor_get(v___x_137_, 4);
v_isSharedCheck_150_ = !lean_is_exclusive(v___x_137_);
if (v_isSharedCheck_150_ == 0)
{
lean_object* v_unused_151_; 
v_unused_151_ = lean_ctor_get(v___x_137_, 0);
lean_dec(v_unused_151_);
v___x_143_ = v___x_137_;
v_isShared_144_ = v_isSharedCheck_150_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_diag_141_);
lean_inc(v_postponed_140_);
lean_inc(v_zetaDeltaFVarIds_139_);
lean_inc(v_cache_138_);
lean_dec(v___x_137_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_150_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___x_146_; 
if (v_isShared_144_ == 0)
{
lean_ctor_set(v___x_143_, 0, v_snd_136_);
v___x_146_ = v___x_143_;
goto v_reusejp_145_;
}
else
{
lean_object* v_reuseFailAlloc_149_; 
v_reuseFailAlloc_149_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_149_, 0, v_snd_136_);
lean_ctor_set(v_reuseFailAlloc_149_, 1, v_cache_138_);
lean_ctor_set(v_reuseFailAlloc_149_, 2, v_zetaDeltaFVarIds_139_);
lean_ctor_set(v_reuseFailAlloc_149_, 3, v_postponed_140_);
lean_ctor_set(v_reuseFailAlloc_149_, 4, v_diag_141_);
v___x_146_ = v_reuseFailAlloc_149_;
goto v_reusejp_145_;
}
v_reusejp_145_:
{
lean_object* v___x_147_; uint8_t v_tag_148_; 
v___x_147_ = lean_st_ref_put(v___y_128_, v___x_146_);
v_tag_148_ = 0;
struct lean_results_1 _res = {v_fst_135_, v_tag_148_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___redArg___boxed(lean_object* v_e_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_res_155_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___redArg(v_e_152_, v___y_153_);
v_res_155_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_155_, 0, _res.v0);
}
lean_dec(v___y_153_);
return v_res_155_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0(lean_object* v_e_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_, lean_object* v___y_160_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___redArg(v_e_156_, v___y_158_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___boxed(lean_object* v_e_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_){
_start:
{
lean_object* v_res_170_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0(v_e_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_);
v_res_170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_170_, 0, _res.v0);
}
lean_dec(v___y_168_);
lean_dec_ref(v___y_167_);
lean_dec(v___y_166_);
lean_dec_ref(v___y_165_);
return v_res_170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_GoToKind_determineTargetExprs___lam__0(lean_object* v_e_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_){
_start:
{
lean_object* v_snd_179_; 
switch(lean_ptr_tag(v_e_171_))
{
case 1:
{
lean_object* v___x_184_; 
v___x_184_ = lean_array_push(v___y_172_, v_e_171_);
v_snd_179_ = v___x_184_;
goto v___jp_178_;
}
case 4:
{
lean_object* v___x_185_; 
v___x_185_ = lean_array_push(v___y_172_, v_e_171_);
v_snd_179_ = v___x_185_;
goto v___jp_178_;
}
default: 
{
lean_dec_ref(v_e_171_);
v_snd_179_ = v___y_172_;
goto v___jp_178_;
}
}
v___jp_178_:
{
uint8_t v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; uint8_t v_tag_183_; 
v___x_180_ = 1;
v___x_181_ = lean_box(v___x_180_);
v___x_182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_182_, 0, v___x_181_);
lean_ctor_set(v___x_182_, 1, v_snd_179_);
v_tag_183_ = 0;
struct lean_results_1 _res = {v___x_182_, v_tag_183_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_determineTargetExprs___lam__0___boxed(lean_object* v_e_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_){
_start:
{
lean_object* v_res_193_; 
{
struct lean_results_1 _res = l_Lean_Server_GoToKind_determineTargetExprs___lam__0(v_e_186_, v___y_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
v_res_193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_193_, 0, _res.v0);
}
lean_dec(v___y_191_);
lean_dec_ref(v___y_190_);
lean_dec(v___y_189_);
lean_dec_ref(v___y_188_);
return v_res_193_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__6___redArg(lean_object* v_a_194_, lean_object* v_b_195_, lean_object* v_x_196_){
_start:
{
if (!lean_is_scalar(v_x_196_))
{
lean_object* v_key_197_; lean_object* v_value_198_; lean_object* v_tail_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_211_; 
v_key_197_ = lean_ctor_get(v_x_196_, 0);
v_value_198_ = lean_ctor_get(v_x_196_, 1);
v_tail_199_ = lean_ctor_get(v_x_196_, 2);
v_isSharedCheck_211_ = !lean_is_exclusive(v_x_196_);
if (v_isSharedCheck_211_ == 0)
{
v___x_201_ = v_x_196_;
v_isShared_202_ = v_isSharedCheck_211_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_tail_199_);
lean_inc(v_value_198_);
lean_inc(v_key_197_);
lean_dec(v_x_196_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_211_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
uint8_t v___x_203_; 
v___x_203_ = lean_expr_eqv(v_key_197_, v_a_194_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_204_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__6___redArg(v_a_194_, v_b_195_, v_tail_199_);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 2, v___x_204_);
v___x_206_ = v___x_201_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_207_; 
v_reuseFailAlloc_207_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_207_, 0, v_key_197_);
lean_ctor_set(v_reuseFailAlloc_207_, 1, v_value_198_);
lean_ctor_set(v_reuseFailAlloc_207_, 2, v___x_204_);
v___x_206_ = v_reuseFailAlloc_207_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
return v___x_206_;
}
}
else
{
lean_object* v___x_209_; 
lean_dec(v_value_198_);
lean_dec(v_key_197_);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 1, v_b_195_);
lean_ctor_set(v___x_201_, 0, v_a_194_);
v___x_209_ = v___x_201_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v_a_194_);
lean_ctor_set(v_reuseFailAlloc_210_, 1, v_b_195_);
lean_ctor_set(v_reuseFailAlloc_210_, 2, v_tail_199_);
v___x_209_ = v_reuseFailAlloc_210_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
return v___x_209_;
}
}
}
}
else
{
lean_dec(v_b_195_);
lean_dec_ref(v_a_194_);
return v_x_196_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4___redArg(lean_object* v_a_212_, lean_object* v_x_213_){
_start:
{
if (!lean_is_scalar(v_x_213_))
{
lean_object* v_key_215_; lean_object* v_tail_216_; uint8_t v___x_217_; 
v_key_215_ = lean_ctor_get(v_x_213_, 0);
v_tail_216_ = lean_ctor_get(v_x_213_, 2);
v___x_217_ = lean_expr_eqv(v_key_215_, v_a_212_);
if (v___x_217_ == 0)
{
v_x_213_ = v_tail_216_;
goto _start;
}
else
{
return v___x_217_;
}
}
else
{
uint8_t v___x_214_; 
v___x_214_ = 0;
return v___x_214_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_a_219_, lean_object* v_x_220_){
_start:
{
uint8_t v_res_221_; lean_object* v_r_222_; 
v_res_221_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4___redArg(v_a_219_, v_x_220_);
lean_dec(v_x_220_);
lean_dec_ref(v_a_219_);
v_r_222_ = lean_box(v_res_221_);
return v_r_222_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6_spec__7___redArg(lean_object* v_x_223_, lean_object* v_x_224_){
_start:
{
if (!lean_is_scalar(v_x_224_))
{
lean_object* v_key_225_; lean_object* v_value_226_; lean_object* v_tail_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_250_; 
v_key_225_ = lean_ctor_get(v_x_224_, 0);
v_value_226_ = lean_ctor_get(v_x_224_, 1);
v_tail_227_ = lean_ctor_get(v_x_224_, 2);
v_isSharedCheck_250_ = !lean_is_exclusive(v_x_224_);
if (v_isSharedCheck_250_ == 0)
{
v___x_229_ = v_x_224_;
v_isShared_230_ = v_isSharedCheck_250_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_tail_227_);
lean_inc(v_value_226_);
lean_inc(v_key_225_);
lean_dec(v_x_224_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_250_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_231_; uint64_t v___x_232_; uint64_t v___x_233_; uint64_t v___x_234_; uint64_t v_fold_235_; uint64_t v___x_236_; uint64_t v___x_237_; uint64_t v___x_238_; size_t v___x_239_; size_t v___x_240_; size_t v___x_241_; size_t v___x_242_; size_t v___x_243_; lean_object* v___x_244_; lean_object* v___x_246_; 
v___x_231_ = lean_array_get_size(v_x_223_);
v___x_232_ = l_Lean_Expr_hash(v_key_225_);
v___x_233_ = 32ULL;
v___x_234_ = lean_uint64_shift_right(v___x_232_, v___x_233_);
v_fold_235_ = lean_uint64_xor(v___x_232_, v___x_234_);
v___x_236_ = 16ULL;
v___x_237_ = lean_uint64_shift_right(v_fold_235_, v___x_236_);
v___x_238_ = lean_uint64_xor(v_fold_235_, v___x_237_);
v___x_239_ = lean_uint64_to_usize(v___x_238_);
v___x_240_ = lean_usize_of_nat(v___x_231_);
v___x_241_ = ((size_t)1ULL);
v___x_242_ = lean_usize_sub(v___x_240_, v___x_241_);
v___x_243_ = lean_usize_land(v___x_239_, v___x_242_);
v___x_244_ = lean_array_uget_borrowed(v_x_223_, v___x_243_);
lean_inc(v___x_244_);
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 2, v___x_244_);
v___x_246_ = v___x_229_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_249_; 
v_reuseFailAlloc_249_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_249_, 0, v_key_225_);
lean_ctor_set(v_reuseFailAlloc_249_, 1, v_value_226_);
lean_ctor_set(v_reuseFailAlloc_249_, 2, v___x_244_);
v___x_246_ = v_reuseFailAlloc_249_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
lean_object* v___x_247_; 
v___x_247_ = lean_array_uset(v_x_223_, v___x_243_, v___x_246_);
v_x_223_ = v___x_247_;
v_x_224_ = v_tail_227_;
goto _start;
}
}
}
else
{
return v_x_223_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6___redArg(lean_object* v_i_251_, lean_object* v_source_252_, lean_object* v_target_253_){
_start:
{
lean_object* v___x_254_; uint8_t v___x_255_; 
v___x_254_ = lean_array_get_size(v_source_252_);
v___x_255_ = lean_nat_dec_lt(v_i_251_, v___x_254_);
if (v___x_255_ == 0)
{
lean_dec_ref(v_source_252_);
lean_dec(v_i_251_);
return v_target_253_;
}
else
{
lean_object* v_xs_256_; lean_object* v_es_257_; lean_object* v___x_258_; lean_object* v_source_259_; lean_object* v_target_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v_xs_256_ = lean_ensure_exclusive_array(v_source_252_);
v_es_257_ = lean_array_fget_borrowed(v_xs_256_, v_i_251_);
v___x_258_ = lean_box(0);
v_source_259_ = lean_array_fset_exclusive_no_dec(v_xs_256_, v_i_251_, v___x_258_);
v_target_260_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6_spec__7___redArg(v_target_253_, v_es_257_);
v___x_261_ = lean_unsigned_to_nat(1u);
v___x_262_ = lean_nat_add(v_i_251_, v___x_261_);
lean_dec(v_i_251_);
v_i_251_ = v___x_262_;
v_source_252_ = v_source_259_;
v_target_253_ = v_target_260_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5___redArg(lean_object* v_data_264_){
_start:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v_nbuckets_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; 
v___x_265_ = lean_array_get_size(v_data_264_);
v___x_266_ = lean_unsigned_to_nat(2u);
v_nbuckets_267_ = lean_nat_mul(v___x_265_, v___x_266_);
v___x_268_ = lean_unsigned_to_nat(0u);
v___x_269_ = lean_box(0);
v___x_270_ = lean_mk_array(v_nbuckets_267_, v___x_269_);
v___x_271_ = lean_array_propagate_mark(v_data_264_, v___x_270_);
v___x_272_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6___redArg(v___x_268_, v_data_264_, v___x_271_);
return v___x_272_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2___redArg(lean_object* v_m_273_, lean_object* v_a_274_, lean_object* v_b_275_){
_start:
{
lean_object* v_size_276_; lean_object* v_buckets_277_; lean_object* v___x_279_; uint8_t v_isShared_280_; uint8_t v_isSharedCheck_320_; 
v_size_276_ = lean_ctor_get(v_m_273_, 0);
v_buckets_277_ = lean_ctor_get(v_m_273_, 1);
v_isSharedCheck_320_ = !lean_is_exclusive(v_m_273_);
if (v_isSharedCheck_320_ == 0)
{
v___x_279_ = v_m_273_;
v_isShared_280_ = v_isSharedCheck_320_;
goto v_resetjp_278_;
}
else
{
lean_inc(v_buckets_277_);
lean_inc(v_size_276_);
lean_dec(v_m_273_);
v___x_279_ = lean_box(0);
v_isShared_280_ = v_isSharedCheck_320_;
goto v_resetjp_278_;
}
v_resetjp_278_:
{
lean_object* v___x_281_; uint64_t v___x_282_; uint64_t v___x_283_; uint64_t v___x_284_; uint64_t v_fold_285_; uint64_t v___x_286_; uint64_t v___x_287_; uint64_t v___x_288_; size_t v___x_289_; size_t v___x_290_; size_t v___x_291_; size_t v___x_292_; size_t v___x_293_; lean_object* v_bkt_294_; uint8_t v___x_295_; 
v___x_281_ = lean_array_get_size(v_buckets_277_);
v___x_282_ = l_Lean_Expr_hash(v_a_274_);
v___x_283_ = 32ULL;
v___x_284_ = lean_uint64_shift_right(v___x_282_, v___x_283_);
v_fold_285_ = lean_uint64_xor(v___x_282_, v___x_284_);
v___x_286_ = 16ULL;
v___x_287_ = lean_uint64_shift_right(v_fold_285_, v___x_286_);
v___x_288_ = lean_uint64_xor(v_fold_285_, v___x_287_);
v___x_289_ = lean_uint64_to_usize(v___x_288_);
v___x_290_ = lean_usize_of_nat(v___x_281_);
v___x_291_ = ((size_t)1ULL);
v___x_292_ = lean_usize_sub(v___x_290_, v___x_291_);
v___x_293_ = lean_usize_land(v___x_289_, v___x_292_);
v_bkt_294_ = lean_array_uget_borrowed(v_buckets_277_, v___x_293_);
v___x_295_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4___redArg(v_a_274_, v_bkt_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; lean_object* v_size_x27_297_; lean_object* v___x_298_; lean_object* v_buckets_x27_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; uint8_t v___x_305_; 
v___x_296_ = lean_unsigned_to_nat(1u);
v_size_x27_297_ = lean_nat_add(v_size_276_, v___x_296_);
lean_dec(v_size_276_);
lean_inc(v_bkt_294_);
v___x_298_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_298_, 0, v_a_274_);
lean_ctor_set(v___x_298_, 1, v_b_275_);
lean_ctor_set(v___x_298_, 2, v_bkt_294_);
v_buckets_x27_299_ = lean_array_uset(v_buckets_277_, v___x_293_, v___x_298_);
v___x_300_ = lean_unsigned_to_nat(4u);
v___x_301_ = lean_nat_mul(v_size_x27_297_, v___x_300_);
v___x_302_ = lean_unsigned_to_nat(3u);
v___x_303_ = lean_nat_div(v___x_301_, v___x_302_);
lean_dec(v___x_301_);
v___x_304_ = lean_array_get_size(v_buckets_x27_299_);
v___x_305_ = lean_nat_dec_le(v___x_303_, v___x_304_);
lean_dec(v___x_303_);
if (v___x_305_ == 0)
{
lean_object* v_val_306_; lean_object* v___x_308_; 
v_val_306_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5___redArg(v_buckets_x27_299_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v_val_306_);
lean_ctor_set(v___x_279_, 0, v_size_x27_297_);
v___x_308_ = v___x_279_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_size_x27_297_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v_val_306_);
v___x_308_ = v_reuseFailAlloc_309_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
return v___x_308_;
}
}
else
{
lean_object* v___x_311_; 
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v_buckets_x27_299_);
lean_ctor_set(v___x_279_, 0, v_size_x27_297_);
v___x_311_ = v___x_279_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_312_; 
v_reuseFailAlloc_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_312_, 0, v_size_x27_297_);
lean_ctor_set(v_reuseFailAlloc_312_, 1, v_buckets_x27_299_);
v___x_311_ = v_reuseFailAlloc_312_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
return v___x_311_;
}
}
}
else
{
lean_object* v___x_313_; lean_object* v_buckets_x27_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
lean_inc(v_bkt_294_);
v___x_313_ = lean_box(0);
v_buckets_x27_314_ = lean_array_uset(v_buckets_277_, v___x_293_, v___x_313_);
v___x_315_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__6___redArg(v_a_274_, v_b_275_, v_bkt_294_);
v___x_316_ = lean_array_uset(v_buckets_x27_314_, v___x_293_, v___x_315_);
if (v_isShared_280_ == 0)
{
lean_ctor_set(v___x_279_, 1, v___x_316_);
v___x_318_ = v___x_279_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v_size_276_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v___x_316_);
v___x_318_ = v_reuseFailAlloc_319_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
return v___x_318_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2___redArg(lean_object* v_a_321_, lean_object* v_x_322_){
_start:
{
if (!lean_is_scalar(v_x_322_))
{
lean_object* v_key_324_; lean_object* v_value_325_; lean_object* v_tail_326_; uint8_t v___x_327_; 
v_key_324_ = lean_ctor_get(v_x_322_, 0);
v_value_325_ = lean_ctor_get(v_x_322_, 1);
v_tail_326_ = lean_ctor_get(v_x_322_, 2);
v___x_327_ = lean_expr_eqv(v_key_324_, v_a_321_);
if (v___x_327_ == 0)
{
v_x_322_ = v_tail_326_;
goto _start;
}
else
{
lean_object* v___x_329_; 
lean_inc(v_value_325_);
v___x_329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_329_, 0, v_value_325_);
return v___x_329_;
}
}
else
{
lean_object* v___x_323_; 
v___x_323_ = lean_box(0);
return v___x_323_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_a_330_, lean_object* v_x_331_){
_start:
{
lean_object* v_res_332_; 
v_res_332_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2___redArg(v_a_330_, v_x_331_);
lean_dec(v_x_331_);
lean_dec_ref(v_a_330_);
return v_res_332_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1___redArg(lean_object* v_m_333_, lean_object* v_a_334_){
_start:
{
lean_object* v_buckets_335_; lean_object* v___x_336_; uint64_t v___x_337_; uint64_t v___x_338_; uint64_t v___x_339_; uint64_t v_fold_340_; uint64_t v___x_341_; uint64_t v___x_342_; uint64_t v___x_343_; size_t v___x_344_; size_t v___x_345_; size_t v___x_346_; size_t v___x_347_; size_t v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v_buckets_335_ = lean_ctor_get(v_m_333_, 1);
v___x_336_ = lean_array_get_size(v_buckets_335_);
v___x_337_ = l_Lean_Expr_hash(v_a_334_);
v___x_338_ = 32ULL;
v___x_339_ = lean_uint64_shift_right(v___x_337_, v___x_338_);
v_fold_340_ = lean_uint64_xor(v___x_337_, v___x_339_);
v___x_341_ = 16ULL;
v___x_342_ = lean_uint64_shift_right(v_fold_340_, v___x_341_);
v___x_343_ = lean_uint64_xor(v_fold_340_, v___x_342_);
v___x_344_ = lean_uint64_to_usize(v___x_343_);
v___x_345_ = lean_usize_of_nat(v___x_336_);
v___x_346_ = ((size_t)1ULL);
v___x_347_ = lean_usize_sub(v___x_345_, v___x_346_);
v___x_348_ = lean_usize_land(v___x_344_, v___x_347_);
v___x_349_ = lean_array_uget_borrowed(v_buckets_335_, v___x_348_);
v___x_350_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2___redArg(v_a_334_, v___x_349_);
return v___x_350_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1___redArg___boxed(lean_object* v_m_351_, lean_object* v_a_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1___redArg(v_m_351_, v_a_352_);
lean_dec_ref(v_a_352_);
lean_dec_ref(v_m_351_);
return v_res_353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(lean_object* v_g_354_, lean_object* v_e_355_, lean_object* v_a_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_){
_start:
{
lean_object* v_a_364_; lean_object* v_fst_365_; lean_object* v___y_371_; lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_374_ = lean_st_ref_get(v_a_356_);
v___x_375_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1___redArg(v___x_374_, v_e_355_);
lean_dec(v___x_374_);
if (!lean_is_scalar(v___x_375_))
{
lean_object* v_val_427_; lean_object* v___x_428_; uint8_t v_tag_429_; 
lean_dec_ref(v_e_355_);
lean_dec_ref(v_g_354_);
v_val_427_ = lean_ctor_get(v___x_375_, 0);
lean_inc(v_val_427_);
lean_dec_ref_known(v___x_375_, 1);
v___x_428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_428_, 0, v_val_427_);
lean_ctor_set(v___x_428_, 1, v___y_357_);
v_tag_429_ = 0;
struct lean_results_1 _res = {v___x_428_, v_tag_429_};
return _res;
}
else
{
lean_object* v___x_376_; 
lean_inc_ref(v_g_354_);
lean_inc(v___y_361_);
lean_inc_ref(v___y_360_);
lean_inc(v___y_359_);
lean_inc_ref(v___y_358_);
lean_inc_ref(v_e_355_);
v___x_376_ = lean_apply_7(v_g_354_, v_e_355_, v___y_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_, lean_box(0));
if (lean_ptr_tag(v___x_376_) == 0)
{
lean_object* v_a_377_; lean_object* v_fst_378_; lean_object* v_snd_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_424_; 
v_a_377_ = lean_ctor_get(v___x_376_, 0);
lean_inc(v_a_377_);
lean_dec_ref_known(v___x_376_, 1);
v_fst_378_ = lean_ctor_get(v_a_377_, 0);
v_snd_379_ = lean_ctor_get(v_a_377_, 1);
v_isSharedCheck_424_ = !lean_is_exclusive(v_a_377_);
if (v_isSharedCheck_424_ == 0)
{
v___x_381_ = v_a_377_;
v_isShared_382_ = v_isSharedCheck_424_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_snd_379_);
lean_inc(v_fst_378_);
lean_dec(v_a_377_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_424_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v_d_384_; lean_object* v_b_385_; lean_object* v___y_386_; uint8_t v___x_391_; 
v___x_391_ = lean_unbox(v_fst_378_);
lean_dec(v_fst_378_);
if (v___x_391_ == 0)
{
lean_object* v___x_392_; lean_object* v___x_394_; 
lean_dec_ref(v_g_354_);
v___x_392_ = lean_box(0);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 0, v___x_392_);
v___x_394_ = v___x_381_;
goto v_reusejp_393_;
}
else
{
lean_object* v_reuseFailAlloc_395_; 
v_reuseFailAlloc_395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_395_, 0, v___x_392_);
lean_ctor_set(v_reuseFailAlloc_395_, 1, v_snd_379_);
v___x_394_ = v_reuseFailAlloc_395_;
goto v_reusejp_393_;
}
v_reusejp_393_:
{
v_a_364_ = v___x_394_;
v_fst_365_ = v___x_392_;
goto v___jp_363_;
}
}
else
{
switch(lean_ptr_tag(v_e_355_))
{
case 7:
{
lean_object* v_binderType_396_; lean_object* v_body_397_; 
lean_del_object(v___x_381_);
v_binderType_396_ = lean_ctor_get(v_e_355_, 1);
v_body_397_ = lean_ctor_get(v_e_355_, 2);
lean_inc_ref(v_body_397_);
lean_inc_ref(v_binderType_396_);
v_d_384_ = v_binderType_396_;
v_b_385_ = v_body_397_;
v___y_386_ = v_a_356_;
goto v___jp_383_;
}
case 6:
{
lean_object* v_binderType_398_; lean_object* v_body_399_; 
lean_del_object(v___x_381_);
v_binderType_398_ = lean_ctor_get(v_e_355_, 1);
v_body_399_ = lean_ctor_get(v_e_355_, 2);
lean_inc_ref(v_body_399_);
lean_inc_ref(v_binderType_398_);
v_d_384_ = v_binderType_398_;
v_b_385_ = v_body_399_;
v___y_386_ = v_a_356_;
goto v___jp_383_;
}
case 8:
{
lean_object* v_type_400_; lean_object* v_value_401_; lean_object* v_body_402_; lean_object* v___y_403_; uint8_t v___y_404_; 
lean_del_object(v___x_381_);
v_type_400_ = lean_ctor_get(v_e_355_, 1);
v_value_401_ = lean_ctor_get(v_e_355_, 2);
v_body_402_ = lean_ctor_get(v_e_355_, 3);
lean_inc_ref(v_type_400_);
lean_inc_ref(v_g_354_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v_g_354_, v_type_400_, v_a_356_, v_snd_379_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v___y_403_ = _res.v0;
v___y_404_ = _res.v1;
}
if (v___y_404_ == 0)
{
lean_object* v_snd_405_; lean_object* v___y_406_; uint8_t v___y_407_; 
v_snd_405_ = lean_ctor_get(v___y_403_, 1);
lean_inc(v_snd_405_);
lean_dec(v___y_403_);
lean_inc_ref(v_value_401_);
lean_inc_ref(v_g_354_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v_g_354_, v_value_401_, v_a_356_, v_snd_405_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v___y_406_ = _res.v0;
v___y_407_ = _res.v1;
}
if (v___y_407_ == 0)
{
lean_object* v_snd_408_; lean_object* v___x_409_; 
v_snd_408_ = lean_ctor_get(v___y_406_, 1);
lean_inc(v_snd_408_);
lean_dec(v___y_406_);
lean_inc_ref(v_body_402_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v_g_354_, v_body_402_, v_a_356_, v_snd_408_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v___x_409_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_409_, 0, _res.v0);
}
v___y_371_ = v___x_409_;
goto v___jp_370_;
}
else
{
lean_dec_ref_known(v_e_355_, 4);
lean_dec_ref(v_g_354_);
struct lean_results_1 _res = {v___y_406_, v___y_407_};
return _res;
}
}
else
{
lean_dec_ref_known(v_e_355_, 4);
lean_dec_ref(v_g_354_);
struct lean_results_1 _res = {v___y_403_, v___y_404_};
return _res;
}
}
case 5:
{
lean_object* v_fn_410_; lean_object* v_arg_411_; lean_object* v___y_412_; uint8_t v___y_413_; 
lean_del_object(v___x_381_);
v_fn_410_ = lean_ctor_get(v_e_355_, 0);
v_arg_411_ = lean_ctor_get(v_e_355_, 1);
lean_inc_ref(v_fn_410_);
lean_inc_ref(v_g_354_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v_g_354_, v_fn_410_, v_a_356_, v_snd_379_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v___y_412_ = _res.v0;
v___y_413_ = _res.v1;
}
if (v___y_413_ == 0)
{
lean_object* v_snd_414_; lean_object* v___x_415_; 
v_snd_414_ = lean_ctor_get(v___y_412_, 1);
lean_inc(v_snd_414_);
lean_dec(v___y_412_);
lean_inc_ref(v_arg_411_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v_g_354_, v_arg_411_, v_a_356_, v_snd_414_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v___x_415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_415_, 0, _res.v0);
}
v___y_371_ = v___x_415_;
goto v___jp_370_;
}
else
{
lean_dec_ref_known(v_e_355_, 2);
lean_dec_ref(v_g_354_);
struct lean_results_1 _res = {v___y_412_, v___y_413_};
return _res;
}
}
case 10:
{
lean_object* v_expr_416_; lean_object* v___x_417_; 
lean_del_object(v___x_381_);
v_expr_416_ = lean_ctor_get(v_e_355_, 1);
lean_inc_ref(v_expr_416_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v_g_354_, v_expr_416_, v_a_356_, v_snd_379_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v___x_417_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_417_, 0, _res.v0);
}
v___y_371_ = v___x_417_;
goto v___jp_370_;
}
case 11:
{
lean_object* v_struct_418_; lean_object* v___x_419_; 
lean_del_object(v___x_381_);
v_struct_418_ = lean_ctor_get(v_e_355_, 2);
lean_inc_ref(v_struct_418_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v_g_354_, v_struct_418_, v_a_356_, v_snd_379_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v___x_419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_419_, 0, _res.v0);
}
v___y_371_ = v___x_419_;
goto v___jp_370_;
}
default: 
{
lean_object* v___x_420_; lean_object* v___x_422_; 
lean_dec_ref(v_g_354_);
v___x_420_ = lean_box(0);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 0, v___x_420_);
v___x_422_ = v___x_381_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v_snd_379_);
v___x_422_ = v_reuseFailAlloc_423_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
v_a_364_ = v___x_422_;
v_fst_365_ = v___x_420_;
goto v___jp_363_;
}
}
}
}
v___jp_383_:
{
lean_object* v___y_387_; uint8_t v___y_388_; 
lean_inc_ref(v_g_354_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v_g_354_, v_d_384_, v___y_386_, v_snd_379_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
if (v___y_388_ == 0)
{
lean_object* v_snd_389_; lean_object* v___x_390_; 
v_snd_389_ = lean_ctor_get(v___y_387_, 1);
lean_inc(v_snd_389_);
lean_dec(v___y_387_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v_g_354_, v_b_385_, v___y_386_, v_snd_389_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v___x_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_390_, 0, _res.v0);
}
v___y_371_ = v___x_390_;
goto v___jp_370_;
}
else
{
lean_dec_ref(v_b_385_);
lean_dec_ref(v_e_355_);
lean_dec_ref(v_g_354_);
struct lean_results_1 _res = {v___y_387_, v___y_388_};
return _res;
}
}
}
}
else
{
lean_object* v_a_425_; uint8_t v_tag_426_; 
lean_dec_ref(v_e_355_);
lean_dec_ref(v_g_354_);
v_a_425_ = lean_ctor_get(v___x_376_, 0);
lean_inc(v_a_425_);
lean_dec_ref_known(v___x_376_, 1);
v_tag_426_ = 1;
struct lean_results_1 _res = {v_a_425_, v_tag_426_};
return _res;
}
}
v___jp_363_:
{
lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; uint8_t v_tag_369_; 
v___x_366_ = lean_st_ref_take(v_a_356_);
v___x_367_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2___redArg(v___x_366_, v_e_355_, v_fst_365_);
v___x_368_ = lean_st_ref_put(v_a_356_, v___x_367_);
v_tag_369_ = 0;
struct lean_results_1 _res = {v_a_364_, v_tag_369_};
return _res;
}
v___jp_370_:
{
if (lean_ptr_tag(v___y_371_) == 0)
{
lean_object* v_a_372_; lean_object* v_fst_373_; 
v_a_372_ = lean_ctor_get(v___y_371_, 0);
lean_inc(v_a_372_);
lean_dec_ref_known(v___y_371_, 1);
v_fst_373_ = lean_ctor_get(v_a_372_, 0);
lean_inc(v_fst_373_);
v_a_364_ = v_a_372_;
v_fst_365_ = v_fst_373_;
goto v___jp_363_;
}
else
{
lean_dec_ref(v_e_355_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_371_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_371_);
lean_dec_ref(v___y_371_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1___boxed(lean_object* v_g_430_, lean_object* v_e_431_, lean_object* v_a_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v_res_439_; 
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v_g_430_, v_e_431_, v_a_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
v_res_439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_439_, 0, _res.v0);
}
lean_dec(v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec(v___y_435_);
lean_dec_ref(v___y_434_);
lean_dec(v_a_432_);
return v_res_439_;
}
}
static lean_object* _init_l_Lean_Server_GoToKind_determineTargetExprs___closed__1(void){
_start:
{
lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_441_ = lean_box(0);
v___x_442_ = lean_unsigned_to_nat(16u);
v___x_443_ = lean_mk_array(v___x_442_, v___x_441_);
return v___x_443_;
}
}
static lean_object* _init_l_Lean_Server_GoToKind_determineTargetExprs___closed__2(void){
_start:
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_444_ = lean_obj_once(&l_Lean_Server_GoToKind_determineTargetExprs___closed__1, &l_Lean_Server_GoToKind_determineTargetExprs___closed__1_once, _init_l_Lean_Server_GoToKind_determineTargetExprs___closed__1);
v___x_445_ = lean_unsigned_to_nat(0u);
v___x_446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_446_, 0, v___x_445_);
lean_ctor_set(v___x_446_, 1, v___x_444_);
return v___x_446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_GoToKind_determineTargetExprs(uint8_t v_kind_449_, lean_object* v_ti_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_){
_start:
{
if (v_kind_449_ == 2)
{
lean_object* v_expr_456_; lean_object* v___f_457_; lean_object* v___x_458_; 
v_expr_456_ = lean_ctor_get(v_ti_450_, 3);
lean_inc_ref(v_expr_456_);
lean_dec_ref(v_ti_450_);
v___f_457_ = ((lean_object*)(l_Lean_Server_GoToKind_determineTargetExprs___closed__0));
v___x_458_ = lean_infer_type(v_expr_456_, v_a_451_, v_a_452_, v_a_453_, v_a_454_);
if (lean_ptr_tag(v___x_458_) == 0)
{
lean_object* v_a_459_; lean_object* v___y_460_; uint8_t v___y_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___y_465_; uint8_t v___y_466_; 
v_a_459_ = lean_ctor_get(v___x_458_, 0);
lean_inc(v_a_459_);
lean_dec_ref_known(v___x_458_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___redArg(v_a_459_, v_a_452_);
v___y_460_ = _res.v0;
v___y_461_ = _res.v1;
}
v___x_462_ = lean_obj_once(&l_Lean_Server_GoToKind_determineTargetExprs___closed__2, &l_Lean_Server_GoToKind_determineTargetExprs___closed__2_once, _init_l_Lean_Server_GoToKind_determineTargetExprs___closed__2);
v___x_463_ = ((lean_object*)(l_Lean_Server_GoToKind_determineTargetExprs___closed__3));
v___x_464_ = lean_st_mk_ref(v___x_462_);
{
struct lean_results_1 _res = l_Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1(v___f_457_, v___y_460_, v___x_464_, v___x_463_, v_a_451_, v_a_452_, v_a_453_, v_a_454_);
v___y_465_ = _res.v0;
v___y_466_ = _res.v1;
}
if (v___y_466_ == 0)
{
lean_object* v_snd_467_; lean_object* v___x_468_; uint8_t v_tag_469_; 
v_snd_467_ = lean_ctor_get(v___y_465_, 1);
lean_inc(v_snd_467_);
lean_dec(v___y_465_);
v___x_468_ = lean_st_ref_get(v___x_464_);
lean_dec(v___x_464_);
lean_dec(v___x_468_);
v_tag_469_ = 0;
struct lean_results_1 _res = {v_snd_467_, v_tag_469_};
return _res;
}
else
{
uint8_t v_tag_470_; 
lean_dec(v___x_464_);
v_tag_470_ = 1;
struct lean_results_1 _res = {v___y_465_, v_tag_470_};
return _res;
}
}
else
{
lean_object* v_a_471_; uint8_t v_tag_472_; 
v_a_471_ = lean_ctor_get(v___x_458_, 0);
lean_inc(v_a_471_);
lean_dec_ref_known(v___x_458_, 1);
v_tag_472_ = 1;
struct lean_results_1 _res = {v_a_471_, v_tag_472_};
return _res;
}
}
else
{
lean_object* v_expr_473_; lean_object* v___y_474_; uint8_t v___y_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; uint8_t v_tag_479_; 
v_expr_473_ = lean_ctor_get(v_ti_450_, 3);
lean_inc_ref(v_expr_473_);
lean_dec_ref(v_ti_450_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___redArg(v_expr_473_, v_a_452_);
v___y_474_ = _res.v0;
v___y_475_ = _res.v1;
}
v___x_476_ = lean_unsigned_to_nat(1u);
v___x_477_ = lean_mk_empty_array_with_capacity(v___x_476_);
v___x_478_ = lean_array_push(v___x_477_, v___y_474_);
v_tag_479_ = 0;
struct lean_results_1 _res = {v___x_478_, v_tag_479_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToKind_determineTargetExprs___boxed(lean_object* v_kind_480_, lean_object* v_ti_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
uint8_t v_kind_boxed_487_; lean_object* v_res_488_; 
v_kind_boxed_487_ = lean_unbox(v_kind_480_);
{
struct lean_results_1 _res = l_Lean_Server_GoToKind_determineTargetExprs(v_kind_boxed_487_, v_ti_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_);
v_res_488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_488_, 0, _res.v0);
}
lean_dec(v_a_485_);
lean_dec_ref(v_a_484_);
lean_dec(v_a_483_);
lean_dec_ref(v_a_482_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1(lean_object* v_00_u03b2_489_, lean_object* v_m_490_, lean_object* v_a_491_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1___redArg(v_m_490_, v_a_491_);
return v___x_492_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1___boxed(lean_object* v_00_u03b2_493_, lean_object* v_m_494_, lean_object* v_a_495_){
_start:
{
lean_object* v_res_496_; 
v_res_496_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1(v_00_u03b2_493_, v_m_494_, v_a_495_);
lean_dec_ref(v_a_495_);
lean_dec_ref(v_m_494_);
return v_res_496_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2(lean_object* v_00_u03b2_497_, lean_object* v_m_498_, lean_object* v_a_499_, lean_object* v_b_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2___redArg(v_m_498_, v_a_499_, v_b_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_502_, lean_object* v_a_503_, lean_object* v_x_504_){
_start:
{
lean_object* v___x_505_; 
v___x_505_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2___redArg(v_a_503_, v_x_504_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_506_, lean_object* v_a_507_, lean_object* v_x_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__1_spec__2(v_00_u03b2_506_, v_a_507_, v_x_508_);
lean_dec(v_x_508_);
lean_dec_ref(v_a_507_);
return v_res_509_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_510_, lean_object* v_a_511_, lean_object* v_x_512_){
_start:
{
uint8_t v___x_513_; 
v___x_513_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4___redArg(v_a_511_, v_x_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b2_514_, lean_object* v_a_515_, lean_object* v_x_516_){
_start:
{
uint8_t v_res_517_; lean_object* v_r_518_; 
v_res_517_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__4(v_00_u03b2_514_, v_a_515_, v_x_516_);
lean_dec(v_x_516_);
lean_dec_ref(v_a_515_);
v_r_518_ = lean_box(v_res_517_);
return v_r_518_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_519_, lean_object* v_data_520_){
_start:
{
lean_object* v___x_521_; 
v___x_521_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5___redArg(v_data_520_);
return v___x_521_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__6(lean_object* v_00_u03b2_522_, lean_object* v_a_523_, lean_object* v_b_524_, lean_object* v_x_525_){
_start:
{
lean_object* v___x_526_; 
v___x_526_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__6___redArg(v_a_523_, v_b_524_, v_x_525_);
return v___x_526_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6(lean_object* v_00_u03b2_527_, lean_object* v_i_528_, lean_object* v_source_529_, lean_object* v_target_530_){
_start:
{
lean_object* v___x_531_; 
v___x_531_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6___redArg(v_i_528_, v_source_529_, v_target_530_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6_spec__7(lean_object* v_00_u03b2_532_, lean_object* v_x_533_, lean_object* v_x_534_){
_start:
{
lean_object* v___x_535_; 
v___x_535_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_ForEachExpr_visit___at___00Lean_Server_GoToKind_determineTargetExprs_spec__1_spec__2_spec__5_spec__6_spec__7___redArg(v_x_533_, v_x_534_);
return v___x_535_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_getInstanceProjectionArg_x3f_reduceToProjection_x3f(lean_object* v_e_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_){
_start:
{
lean_object* v___x_542_; lean_object* v___x_543_; 
v___x_542_ = lean_st_ref_get(v_a_540_);
v___x_543_ = l_Lean_Expr_getAppFn_x27(v_e_536_);
if (lean_ptr_tag(v___x_543_) == 4)
{
lean_object* v_declName_544_; lean_object* v_env_545_; lean_object* v___x_546_; 
v_declName_544_ = lean_ctor_get(v___x_543_, 0);
lean_inc(v_declName_544_);
lean_dec_ref_known(v___x_543_, 2);
v_env_545_ = lean_ctor_get(v___x_542_, 0);
lean_inc_ref(v_env_545_);
lean_dec(v___x_542_);
v___x_546_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_545_, v_declName_544_);
lean_dec_ref(v_env_545_);
if (lean_obj_tag(v___x_546_) == 1)
{
lean_object* v_val_547_; lean_object* v___x_549_; uint8_t v_isShared_550_; uint8_t v_isSharedCheck_556_; 
v_val_547_ = lean_ctor_get(v___x_546_, 0);
v_isSharedCheck_556_ = !lean_is_exclusive(v___x_546_);
if (v_isSharedCheck_556_ == 0)
{
v___x_549_ = v___x_546_;
v_isShared_550_ = v_isSharedCheck_556_;
goto v_resetjp_548_;
}
else
{
lean_inc(v_val_547_);
lean_dec(v___x_546_);
v___x_549_ = lean_box(0);
v_isShared_550_ = v_isSharedCheck_556_;
goto v_resetjp_548_;
}
v_resetjp_548_:
{
lean_object* v___x_551_; lean_object* v___x_553_; 
v___x_551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_551_, 0, v_e_536_);
lean_ctor_set(v___x_551_, 1, v_val_547_);
if (v_isShared_550_ == 0)
{
lean_ctor_set(v___x_549_, 0, v___x_551_);
v___x_553_ = v___x_549_;
goto v_reusejp_552_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v___x_551_);
v___x_553_ = v_reuseFailAlloc_555_;
goto v_reusejp_552_;
}
v_reusejp_552_:
{
uint8_t v_tag_554_; 
v_tag_554_ = 0;
struct lean_results_1 _res = {v___x_553_, v_tag_554_};
return _res;
}
}
}
else
{
uint8_t v___x_557_; lean_object* v___y_558_; uint8_t v___y_559_; 
lean_dec(v___x_546_);
v___x_557_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v_e_536_, v___x_557_, v_a_537_, v_a_538_, v_a_539_, v_a_540_);
v___y_558_ = _res.v0;
v___y_559_ = _res.v1;
}
if (v___y_559_ == 0)
{
if (lean_obj_tag(v___y_558_) == 1)
{
lean_object* v_val_560_; 
v_val_560_ = lean_ctor_get(v___y_558_, 0);
lean_inc(v_val_560_);
lean_dec_ref_known(v___y_558_, 1);
v_e_536_ = v_val_560_;
goto _start;
}
else
{
lean_object* v___x_563_; uint8_t v_tag_564_; 
lean_dec(v___y_558_);
v___x_563_ = lean_box(0);
v_tag_564_ = 0;
struct lean_results_1 _res = {v___x_563_, v_tag_564_};
return _res;
}
}
else
{
uint8_t v_tag_565_; 
v_tag_565_ = 1;
struct lean_results_1 _res = {v___y_558_, v_tag_565_};
return _res;
}
}
}
else
{
lean_object* v___x_566_; uint8_t v_tag_567_; 
lean_dec_ref(v___x_543_);
lean_dec(v___x_542_);
lean_dec_ref(v_e_536_);
v___x_566_ = lean_box(0);
v_tag_567_ = 0;
struct lean_results_1 _res = {v___x_566_, v_tag_567_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_getInstanceProjectionArg_x3f_reduceToProjection_x3f___boxed(lean_object* v_e_568_, lean_object* v_a_569_, lean_object* v_a_570_, lean_object* v_a_571_, lean_object* v_a_572_, lean_object* v_a_573_){
_start:
{
lean_object* v_res_574_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_getInstanceProjectionArg_x3f_reduceToProjection_x3f(v_e_568_, v_a_569_, v_a_570_, v_a_571_, v_a_572_);
v_res_574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_574_, 0, _res.v0);
}
lean_dec(v_a_572_);
lean_dec_ref(v_a_571_);
lean_dec(v_a_570_);
lean_dec_ref(v_a_569_);
return v_res_574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_getInstanceProjectionArg_x3f(lean_object* v_e_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_){
_start:
{
lean_object* v___y_582_; lean_object* v___y_583_; lean_object* v___y_592_; lean_object* v___x_606_; uint8_t v_transparency_607_; uint8_t v___x_608_; uint8_t v___x_609_; 
v___x_606_ = l_Lean_Meta_Context_config(v_a_576_);
v_transparency_607_ = lean_ctor_get_uint8(v___x_606_, 9);
lean_dec_ref(v___x_606_);
v___x_608_ = 2;
v___x_609_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_607_, v___x_608_);
if (v___x_609_ == 0)
{
lean_object* v_keyedConfig_610_; uint8_t v_trackZetaDelta_611_; lean_object* v_zetaDeltaSet_612_; lean_object* v_lctx_613_; lean_object* v_localInstances_614_; lean_object* v_defEqCtx_x3f_615_; lean_object* v_synthPendingDepth_616_; lean_object* v_customCanUnfoldPredicate_x3f_617_; uint8_t v_univApprox_618_; uint8_t v_inTypeClassResolution_619_; uint8_t v_cacheInferType_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; 
v_keyedConfig_610_ = lean_ctor_get(v_a_576_, 0);
v_trackZetaDelta_611_ = lean_ctor_get_uint8(v_a_576_, sizeof(void*)*7);
v_zetaDeltaSet_612_ = lean_ctor_get(v_a_576_, 1);
v_lctx_613_ = lean_ctor_get(v_a_576_, 2);
v_localInstances_614_ = lean_ctor_get(v_a_576_, 3);
v_defEqCtx_x3f_615_ = lean_ctor_get(v_a_576_, 4);
v_synthPendingDepth_616_ = lean_ctor_get(v_a_576_, 5);
v_customCanUnfoldPredicate_x3f_617_ = lean_ctor_get(v_a_576_, 6);
v_univApprox_618_ = lean_ctor_get_uint8(v_a_576_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_619_ = lean_ctor_get_uint8(v_a_576_, sizeof(void*)*7 + 2);
v_cacheInferType_620_ = lean_ctor_get_uint8(v_a_576_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_610_);
v___x_621_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_608_, v_keyedConfig_610_);
lean_inc(v_customCanUnfoldPredicate_x3f_617_);
lean_inc(v_synthPendingDepth_616_);
lean_inc(v_defEqCtx_x3f_615_);
lean_inc_ref(v_localInstances_614_);
lean_inc_ref(v_lctx_613_);
lean_inc(v_zetaDeltaSet_612_);
v___x_622_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_622_, 0, v___x_621_);
lean_ctor_set(v___x_622_, 1, v_zetaDeltaSet_612_);
lean_ctor_set(v___x_622_, 2, v_lctx_613_);
lean_ctor_set(v___x_622_, 3, v_localInstances_614_);
lean_ctor_set(v___x_622_, 4, v_defEqCtx_x3f_615_);
lean_ctor_set(v___x_622_, 5, v_synthPendingDepth_616_);
lean_ctor_set(v___x_622_, 6, v_customCanUnfoldPredicate_x3f_617_);
lean_ctor_set_uint8(v___x_622_, sizeof(void*)*7, v_trackZetaDelta_611_);
lean_ctor_set_uint8(v___x_622_, sizeof(void*)*7 + 1, v_univApprox_618_);
lean_ctor_set_uint8(v___x_622_, sizeof(void*)*7 + 2, v_inTypeClassResolution_619_);
lean_ctor_set_uint8(v___x_622_, sizeof(void*)*7 + 3, v_cacheInferType_620_);
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_getInstanceProjectionArg_x3f_reduceToProjection_x3f(v_e_575_, v___x_622_, v_a_577_, v_a_578_, v_a_579_);
v___x_623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_623_, 0, _res.v0);
}
lean_dec_ref_known(v___x_622_, 7);
v___y_592_ = v___x_623_;
goto v___jp_591_;
}
else
{
lean_object* v___x_624_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_getInstanceProjectionArg_x3f_reduceToProjection_x3f(v_e_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_);
v___x_624_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_624_, 0, _res.v0);
}
v___y_592_ = v___x_624_;
goto v___jp_591_;
}
v___jp_581_:
{
lean_object* v___x_584_; uint8_t v___x_585_; 
v___x_584_ = lean_array_get_size(v___y_583_);
v___x_585_ = lean_nat_dec_lt(v___y_582_, v___x_584_);
if (v___x_585_ == 0)
{
lean_object* v___x_586_; uint8_t v_tag_587_; 
lean_dec_ref(v___y_583_);
lean_dec(v___y_582_);
v___x_586_ = lean_box(0);
v_tag_587_ = 0;
struct lean_results_1 _res = {v___x_586_, v_tag_587_};
return _res;
}
else
{
lean_object* v___x_588_; lean_object* v___x_589_; uint8_t v_tag_590_; 
v___x_588_ = lean_array_fget(v___y_583_, v___y_582_);
lean_dec(v___y_582_);
lean_dec_ref(v___y_583_);
v___x_589_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_589_, 0, v___x_588_);
v_tag_590_ = 0;
struct lean_results_1 _res = {v___x_589_, v_tag_590_};
return _res;
}
}
v___jp_591_:
{
if (lean_ptr_tag(v___y_592_) == 0)
{
lean_object* v_a_593_; 
v_a_593_ = lean_ctor_get(v___y_592_, 0);
lean_inc(v_a_593_);
lean_dec_ref_known(v___y_592_, 1);
if (lean_obj_tag(v_a_593_) == 1)
{
lean_object* v_val_594_; lean_object* v_snd_595_; lean_object* v_fst_596_; lean_object* v_numParams_597_; uint8_t v___x_598_; 
v_val_594_ = lean_ctor_get(v_a_593_, 0);
lean_inc(v_val_594_);
lean_dec_ref_known(v_a_593_, 1);
v_snd_595_ = lean_ctor_get(v_val_594_, 1);
lean_inc(v_snd_595_);
v_fst_596_ = lean_ctor_get(v_val_594_, 0);
lean_inc(v_fst_596_);
lean_dec(v_val_594_);
v_numParams_597_ = lean_ctor_get(v_snd_595_, 1);
lean_inc(v_numParams_597_);
lean_dec(v_snd_595_);
v___x_598_ = l_Lean_Expr_isApp(v_fst_596_);
if (v___x_598_ == 0)
{
lean_object* v___x_599_; 
lean_dec(v_fst_596_);
v___x_599_ = ((lean_object*)(l_Lean_Server_GoToKind_determineTargetExprs___closed__3));
v___y_582_ = v_numParams_597_;
v___y_583_ = v___x_599_;
goto v___jp_581_;
}
else
{
lean_object* v___x_600_; lean_object* v___x_601_; 
v___x_600_ = l_Lean_Expr_getAppNumArgs(v_fst_596_);
v___x_601_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_600_, v_fst_596_);
lean_dec(v_fst_596_);
lean_dec(v___x_600_);
v___y_582_ = v_numParams_597_;
v___y_583_ = v___x_601_;
goto v___jp_581_;
}
}
else
{
lean_object* v___x_602_; uint8_t v_tag_603_; 
lean_dec(v_a_593_);
v___x_602_ = lean_box(0);
v_tag_603_ = 0;
struct lean_results_1 _res = {v___x_602_, v_tag_603_};
return _res;
}
}
else
{
lean_object* v_a_604_; uint8_t v_tag_605_; 
v_a_604_ = lean_ctor_get(v___y_592_, 0);
lean_inc(v_a_604_);
lean_dec_ref_known(v___y_592_, 1);
v_tag_605_ = 1;
struct lean_results_1 _res = {v_a_604_, v_tag_605_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_getInstanceProjectionArg_x3f___boxed(lean_object* v_e_625_, lean_object* v_a_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_){
_start:
{
lean_object* v_res_631_; 
{
struct lean_results_1 _res = l_Lean_Server_getInstanceProjectionArg_x3f(v_e_625_, v_a_626_, v_a_627_, v_a_628_, v_a_629_);
v_res_631_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_631_, 0, _res.v0);
}
lean_dec(v_a_629_);
lean_dec_ref(v_a_628_);
lean_dec(v_a_627_);
lean_dec_ref(v_a_626_);
return v_res_631_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_isInstanceProjection(lean_object* v_e_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_){
_start:
{
lean_object* v___y_638_; uint8_t v___y_639_; 
{
struct lean_results_1 _res = l_Lean_Server_getInstanceProjectionArg_x3f(v_e_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_);
v___y_638_ = _res.v0;
v___y_639_ = _res.v1;
}
if (v___y_639_ == 0)
{
if (!lean_is_scalar(v___y_638_))
{
uint8_t v___x_643_; uint8_t v_tag_644_; lean_object* v___x_645_; 
lean_dec_ref_known(v___y_638_, 1);
v___x_643_ = 1;
v_tag_644_ = 0;
v___x_645_ = lean_box(v___x_643_);
struct lean_results_1 _res = {v___x_645_, v_tag_644_};
return _res;
}
else
{
uint8_t v___x_640_; uint8_t v_tag_641_; lean_object* v___x_642_; 
v___x_640_ = 0;
v_tag_641_ = 0;
v___x_642_ = lean_box(v___x_640_);
struct lean_results_1 _res = {v___x_642_, v_tag_641_};
return _res;
}
}
else
{
uint8_t v_tag_646_; 
v_tag_646_ = 1;
struct lean_results_1 _res = {v___y_638_, v_tag_646_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_isInstanceProjection___boxed(lean_object* v_e_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_, lean_object* v_a_652_){
_start:
{
lean_object* v_res_653_; 
{
struct lean_results_1 _res = l_Lean_Server_isInstanceProjection(v_e_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_);
v_res_653_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_653_, 0, _res.v0);
}
lean_dec(v_a_651_);
lean_dec_ref(v_a_650_);
lean_dec(v_a_649_);
lean_dec_ref(v_a_648_);
return v_res_653_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_isInstanceProjectionInfoFor(uint8_t v_kind_654_, lean_object* v_ti1_655_, lean_object* v_ti2_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_){
_start:
{
uint8_t v___x_662_; uint8_t v___x_663_; 
v___x_662_ = 2;
v___x_663_ = l_Lean_Server_instBEqGoToKind_beq(v_kind_654_, v___x_662_);
if (v___x_663_ == 0)
{
lean_object* v_toElabInfo_664_; lean_object* v_expr_665_; lean_object* v_stx_666_; uint8_t v___x_667_; lean_object* v___x_668_; 
v_toElabInfo_664_ = lean_ctor_get(v_ti1_655_, 0);
lean_inc_ref(v_toElabInfo_664_);
v_expr_665_ = lean_ctor_get(v_ti1_655_, 3);
lean_inc_ref(v_expr_665_);
lean_dec_ref(v_ti1_655_);
v_stx_666_ = lean_ctor_get(v_toElabInfo_664_, 1);
lean_inc(v_stx_666_);
lean_dec_ref(v_toElabInfo_664_);
v___x_667_ = 1;
v___x_668_ = l_Lean_Syntax_getPos_x3f(v_stx_666_, v___x_667_);
lean_dec(v_stx_666_);
if (lean_obj_tag(v___x_668_) == 1)
{
lean_object* v_toElabInfo_669_; lean_object* v_val_670_; lean_object* v_expr_671_; lean_object* v_stx_672_; lean_object* v___x_673_; 
v_toElabInfo_669_ = lean_ctor_get(v_ti2_656_, 0);
lean_inc_ref(v_toElabInfo_669_);
v_val_670_ = lean_ctor_get(v___x_668_, 0);
lean_inc(v_val_670_);
lean_dec_ref_known(v___x_668_, 1);
v_expr_671_ = lean_ctor_get(v_ti2_656_, 3);
lean_inc_ref(v_expr_671_);
lean_dec_ref(v_ti2_656_);
v_stx_672_ = lean_ctor_get(v_toElabInfo_669_, 1);
lean_inc(v_stx_672_);
lean_dec_ref(v_toElabInfo_669_);
v___x_673_ = l_Lean_Syntax_getPos_x3f(v_stx_672_, v___x_667_);
lean_dec(v_stx_672_);
if (lean_obj_tag(v___x_673_) == 1)
{
lean_object* v_val_674_; uint8_t v_decide_675_; 
v_val_674_ = lean_ctor_get(v___x_673_, 0);
lean_inc(v_val_674_);
lean_dec_ref_known(v___x_673_, 1);
v_decide_675_ = lean_nat_dec_eq(v_val_670_, v_val_674_);
lean_dec(v_val_674_);
lean_dec(v_val_670_);
if (v_decide_675_ == 0)
{
uint8_t v_tag_676_; lean_object* v___x_677_; 
lean_dec_ref(v_expr_671_);
lean_dec_ref(v_expr_665_);
v_tag_676_ = 0;
v___x_677_ = lean_box(v___x_663_);
struct lean_results_1 _res = {v___x_677_, v_tag_676_};
return _res;
}
else
{
lean_object* v___y_678_; uint8_t v___y_679_; lean_object* v___y_680_; uint8_t v___y_681_; lean_object* v___y_682_; uint8_t v___y_683_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___redArg(v_expr_665_, v_a_658_);
v___y_678_ = _res.v0;
v___y_679_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_GoToKind_determineTargetExprs_spec__0___redArg(v_expr_671_, v_a_658_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
lean_inc(v___y_678_);
{
struct lean_results_1 _res = l_Lean_Server_isInstanceProjection(v___y_678_, v_a_657_, v_a_658_, v_a_659_, v_a_660_);
v___y_682_ = _res.v0;
v___y_683_ = _res.v1;
}
if (v___y_683_ == 0)
{
lean_object* v___y_684_; uint8_t v___y_685_; 
lean_inc(v___y_680_);
{
struct lean_results_1 _res = l_Lean_Server_isInstanceProjection(v___y_680_, v_a_657_, v_a_658_, v_a_659_, v_a_660_);
v___y_684_ = _res.v0;
v___y_685_ = _res.v1;
}
if (v___y_685_ == 0)
{
uint8_t v___x_686_; 
v___x_686_ = lean_unbox(v___y_682_);
lean_dec(v___y_682_);
if (v___x_686_ == 0)
{
uint8_t v_tag_687_; lean_object* v___x_688_; 
lean_dec(v___y_684_);
lean_dec(v___y_680_);
lean_dec(v___y_678_);
v_tag_687_ = 0;
v___x_688_ = lean_box(v___x_663_);
struct lean_results_1 _res = {v___x_688_, v_tag_687_};
return _res;
}
else
{
uint8_t v___x_689_; 
v___x_689_ = lean_unbox(v___y_684_);
lean_dec(v___y_684_);
if (v___x_689_ == 0)
{
lean_object* v___x_690_; lean_object* v___x_691_; uint8_t v___x_692_; uint8_t v_tag_693_; lean_object* v___x_694_; 
v___x_690_ = l_Lean_Expr_getAppFn_x27(v___y_678_);
lean_dec(v___y_678_);
v___x_691_ = l_Lean_Expr_getAppFn_x27(v___y_680_);
lean_dec(v___y_680_);
v___x_692_ = lean_expr_eqv(v___x_690_, v___x_691_);
lean_dec_ref(v___x_691_);
lean_dec_ref(v___x_690_);
v_tag_693_ = 0;
v___x_694_ = lean_box(v___x_692_);
struct lean_results_1 _res = {v___x_694_, v_tag_693_};
return _res;
}
else
{
uint8_t v_tag_695_; lean_object* v___x_696_; 
lean_dec(v___y_680_);
lean_dec(v___y_678_);
v_tag_695_ = 0;
v___x_696_ = lean_box(v___x_663_);
struct lean_results_1 _res = {v___x_696_, v_tag_695_};
return _res;
}
}
}
else
{
lean_dec(v___y_682_);
lean_dec(v___y_680_);
lean_dec(v___y_678_);
struct lean_results_1 _res = {v___y_684_, v___y_685_};
return _res;
}
}
else
{
lean_dec(v___y_680_);
lean_dec(v___y_678_);
struct lean_results_1 _res = {v___y_682_, v___y_683_};
return _res;
}
}
}
else
{
uint8_t v_tag_697_; lean_object* v___x_698_; 
lean_dec(v___x_673_);
lean_dec_ref(v_expr_671_);
lean_dec(v_val_670_);
lean_dec_ref(v_expr_665_);
v_tag_697_ = 0;
v___x_698_ = lean_box(v___x_663_);
struct lean_results_1 _res = {v___x_698_, v_tag_697_};
return _res;
}
}
else
{
uint8_t v_tag_699_; lean_object* v___x_700_; 
lean_dec(v___x_668_);
lean_dec_ref(v_expr_665_);
lean_dec_ref(v_ti2_656_);
v_tag_699_ = 0;
v___x_700_ = lean_box(v___x_663_);
struct lean_results_1 _res = {v___x_700_, v_tag_699_};
return _res;
}
}
else
{
uint8_t v___x_701_; uint8_t v_tag_702_; lean_object* v___x_703_; 
lean_dec_ref(v_ti2_656_);
lean_dec_ref(v_ti1_655_);
v___x_701_ = 0;
v_tag_702_ = 0;
v___x_703_ = lean_box(v___x_701_);
struct lean_results_1 _res = {v___x_703_, v_tag_702_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_isInstanceProjectionInfoFor___boxed(lean_object* v_kind_704_, lean_object* v_ti1_705_, lean_object* v_ti2_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_){
_start:
{
uint8_t v_kind_boxed_712_; lean_object* v_res_713_; 
v_kind_boxed_712_ = lean_unbox(v_kind_704_);
{
struct lean_results_1 _res = l_Lean_Server_isInstanceProjectionInfoFor(v_kind_boxed_712_, v_ti1_705_, v_ti2_706_, v_a_707_, v_a_708_, v_a_709_, v_a_710_);
v_res_713_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_713_, 0, _res.v0);
}
lean_dec(v_a_710_);
lean_dec_ref(v_a_709_);
lean_dec(v_a_708_);
lean_dec_ref(v_a_707_);
return v_res_713_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_GoToM_run___redArg(lean_object* v_ctx_714_, lean_object* v_ci_715_, lean_object* v_lctx_716_, lean_object* v_act_717_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = lean_apply_1(v_act_717_, v_ctx_714_);
return l_Lean_Elab_ContextInfo_runMetaM___redArg(v_ci_715_, v_lctx_716_, v___x_719_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToM_run___redArg___boxed(lean_object* v_ctx_722_, lean_object* v_ci_723_, lean_object* v_lctx_724_, lean_object* v_act_725_, lean_object* v_a_726_){
_start:
{
lean_object* v_res_727_; 
{
struct lean_results_1 _res = l_Lean_Server_GoToM_run___redArg(v_ctx_722_, v_ci_723_, v_lctx_724_, v_act_725_);
v_res_727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_727_, 0, _res.v0);
}
return v_res_727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_GoToM_run(lean_object* v_00_u03b1_728_, lean_object* v_ctx_729_, lean_object* v_ci_730_, lean_object* v_lctx_731_, lean_object* v_act_732_){
_start:
{
return l_Lean_Server_GoToM_run___redArg(v_ctx_729_, v_ci_730_, v_lctx_731_, v_act_732_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_GoToM_run___boxed(lean_object* v_00_u03b1_736_, lean_object* v_ctx_737_, lean_object* v_ci_738_, lean_object* v_lctx_739_, lean_object* v_act_740_, lean_object* v_a_741_){
_start:
{
lean_object* v_res_742_; 
{
struct lean_results_1 _res = l_Lean_Server_GoToM_run(v_00_u03b1_736_, v_ctx_737_, v_ci_738_, v_lctx_739_, v_act_740_);
v_res_742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_742_, 0, _res.v0);
}
return v_res_742_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8(lean_object* v_msgData_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_){
_start:
{
lean_object* v___x_749_; lean_object* v_env_750_; uint8_t v___x_751_; lean_object* v_env_752_; lean_object* v___x_753_; lean_object* v_toCold_754_; lean_object* v_mctx_755_; lean_object* v_lctx_756_; lean_object* v_options_757_; lean_object* v___x_758_; lean_object* v___x_759_; uint8_t v_tag_760_; 
v___x_749_ = lean_st_ref_get(v___y_747_);
v_env_750_ = lean_ctor_get(v___x_749_, 0);
lean_inc_ref(v_env_750_);
lean_dec(v___x_749_);
v___x_751_ = 0;
v_env_752_ = l_Lean_Environment_setRecordingDeps(v_env_750_, v___x_751_);
v___x_753_ = lean_st_ref_get(v___y_745_);
v_toCold_754_ = lean_ctor_get(v___y_746_, 0);
v_mctx_755_ = lean_ctor_get(v___x_753_, 0);
lean_inc_ref(v_mctx_755_);
lean_dec(v___x_753_);
v_lctx_756_ = lean_ctor_get(v___y_744_, 2);
v_options_757_ = lean_ctor_get(v_toCold_754_, 2);
lean_inc_ref(v_options_757_);
lean_inc_ref(v_lctx_756_);
v___x_758_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_758_, 0, v_env_752_);
lean_ctor_set(v___x_758_, 1, v_mctx_755_);
lean_ctor_set(v___x_758_, 2, v_lctx_756_);
lean_ctor_set(v___x_758_, 3, v_options_757_);
v___x_759_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_759_, 0, v___x_758_);
lean_ctor_set(v___x_759_, 1, v_msgData_743_);
v_tag_760_ = 0;
struct lean_results_1 _res = {v___x_759_, v_tag_760_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8___boxed(lean_object* v_msgData_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_){
_start:
{
lean_object* v_res_767_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8(v_msgData_761_, v___y_762_, v___y_763_, v___y_764_, v___y_765_);
v_res_767_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_767_, 0, _res.v0);
}
lean_dec(v___y_765_);
lean_dec_ref(v___y_764_);
lean_dec(v___y_763_);
lean_dec_ref(v___y_762_);
return v_res_767_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(lean_object* v_msg_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_){
_start:
{
lean_object* v_ref_774_; lean_object* v___y_775_; uint8_t v___y_776_; lean_object* v___x_777_; uint8_t v_tag_778_; 
v_ref_774_ = lean_ctor_get(v___y_771_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7_spec__8(v_msg_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_);
v___y_775_ = _res.v0;
v___y_776_ = _res.v1;
}
lean_inc(v_ref_774_);
v___x_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_777_, 0, v_ref_774_);
lean_ctor_set(v___x_777_, 1, v___y_775_);
v_tag_778_ = 1;
struct lean_results_1 _res = {v___x_777_, v_tag_778_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg___boxed(lean_object* v_msg_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_){
_start:
{
lean_object* v_res_785_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_);
v_res_785_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_785_, 0, _res.v0);
}
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
lean_dec(v___y_781_);
lean_dec_ref(v___y_780_);
return v_res_785_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_ref_786_, lean_object* v_msg_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_){
_start:
{
lean_object* v_toCold_794_; lean_object* v_currRecDepth_795_; lean_object* v_ref_796_; uint16_t v_optionFlags_797_; uint8_t v_suppressElabErrors_798_; uint8_t v_checkDeprecated_799_; uint8_t v_isRecordingDeps_800_; lean_object* v_ref_801_; lean_object* v___x_802_; lean_object* v___y_803_; uint8_t v___y_804_; 
v_toCold_794_ = lean_ctor_get(v___y_791_, 0);
v_currRecDepth_795_ = lean_ctor_get(v___y_791_, 1);
v_ref_796_ = lean_ctor_get(v___y_791_, 2);
v_optionFlags_797_ = lean_ctor_get_uint16(v___y_791_, sizeof(void*)*3);
v_suppressElabErrors_798_ = lean_ctor_get_uint8(v___y_791_, sizeof(void*)*3 + 2);
v_checkDeprecated_799_ = lean_ctor_get_uint8(v___y_791_, sizeof(void*)*3 + 3);
v_isRecordingDeps_800_ = lean_ctor_get_uint8(v___y_791_, sizeof(void*)*3 + 4);
v_ref_801_ = l_Lean_replaceRef(v_ref_786_, v_ref_796_);
lean_inc(v_currRecDepth_795_);
lean_inc_ref(v_toCold_794_);
v___x_802_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_802_, 0, v_toCold_794_);
lean_ctor_set(v___x_802_, 1, v_currRecDepth_795_);
lean_ctor_set(v___x_802_, 2, v_ref_801_);
lean_ctor_set_uint16(v___x_802_, sizeof(void*)*3, v_optionFlags_797_);
lean_ctor_set_uint8(v___x_802_, sizeof(void*)*3 + 2, v_suppressElabErrors_798_);
lean_ctor_set_uint8(v___x_802_, sizeof(void*)*3 + 3, v_checkDeprecated_799_);
lean_ctor_set_uint8(v___x_802_, sizeof(void*)*3 + 4, v_isRecordingDeps_800_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_787_, v___y_789_, v___y_790_, v___x_802_, v___y_792_);
v___y_803_ = _res.v0;
v___y_804_ = _res.v1;
}
lean_dec_ref_known(v___x_802_, 3);
struct lean_results_1 _res = {v___y_803_, v___y_804_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg___boxed(lean_object* v_ref_805_, lean_object* v_msg_806_, lean_object* v___y_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_){
_start:
{
lean_object* v_res_813_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_ref_805_, v_msg_806_, v___y_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_);
v_res_813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_813_, 0, _res.v0);
}
lean_dec(v___y_811_);
lean_dec_ref(v___y_810_);
lean_dec(v___y_809_);
lean_dec_ref(v___y_808_);
lean_dec_ref(v___y_807_);
lean_dec(v_ref_805_);
return v_res_813_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_814_; 
v___x_814_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_814_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1(void){
_start:
{
lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_815_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__0);
v___x_816_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_816_, 0, v___x_815_);
return v___x_816_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2(void){
_start:
{
lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_817_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_818_ = lean_unsigned_to_nat(0u);
v___x_819_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
lean_ctor_set(v___x_819_, 1, v___x_818_);
lean_ctor_set(v___x_819_, 2, v___x_818_);
lean_ctor_set(v___x_819_, 3, v___x_818_);
lean_ctor_set(v___x_819_, 4, v___x_817_);
lean_ctor_set(v___x_819_, 5, v___x_817_);
lean_ctor_set(v___x_819_, 6, v___x_817_);
lean_ctor_set(v___x_819_, 7, v___x_817_);
lean_ctor_set(v___x_819_, 8, v___x_817_);
lean_ctor_set(v___x_819_, 9, v___x_817_);
lean_ctor_set(v___x_819_, 10, v___x_817_);
return v___x_819_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3(void){
_start:
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_820_ = lean_unsigned_to_nat(32u);
v___x_821_ = lean_mk_empty_array_with_capacity(v___x_820_);
v___x_822_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_822_, 0, v___x_821_);
return v___x_822_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4(void){
_start:
{
size_t v___x_823_; lean_object* v___x_824_; lean_object* v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_823_ = ((size_t)5ULL);
v___x_824_ = lean_unsigned_to_nat(0u);
v___x_825_ = lean_unsigned_to_nat(32u);
v___x_826_ = lean_mk_empty_array_with_capacity(v___x_825_);
v___x_827_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__3);
v___x_828_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_828_, 0, v___x_827_);
lean_ctor_set(v___x_828_, 1, v___x_826_);
lean_ctor_set(v___x_828_, 2, v___x_824_);
lean_ctor_set(v___x_828_, 3, v___x_824_);
lean_ctor_set_usize(v___x_828_, 4, v___x_823_);
return v___x_828_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; 
v___x_829_ = lean_box(1);
v___x_830_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__4);
v___x_831_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__1);
v___x_832_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_832_, 0, v___x_831_);
lean_ctor_set(v___x_832_, 1, v___x_830_);
lean_ctor_set(v___x_832_, 2, v___x_829_);
return v___x_832_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_834_; lean_object* v___x_835_; 
v___x_834_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__6));
v___x_835_ = l_Lean_stringToMessageData(v___x_834_);
return v___x_835_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9(void){
_start:
{
lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_837_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__8));
v___x_838_ = l_Lean_stringToMessageData(v___x_837_);
return v___x_838_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11(void){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_840_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__10));
v___x_841_ = l_Lean_stringToMessageData(v___x_840_);
return v___x_841_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13(void){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_843_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__12));
v___x_844_ = l_Lean_stringToMessageData(v___x_843_);
return v___x_844_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15(void){
_start:
{
lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_846_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__14));
v___x_847_ = l_Lean_stringToMessageData(v___x_846_);
return v___x_847_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17(void){
_start:
{
lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_849_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__16));
v___x_850_ = l_Lean_stringToMessageData(v___x_849_);
return v___x_850_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19(void){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_852_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__18));
v___x_853_ = l_Lean_stringToMessageData(v___x_852_);
return v___x_853_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21(void){
_start:
{
lean_object* v___x_855_; lean_object* v___x_856_; 
v___x_855_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__20));
v___x_856_ = l_Lean_stringToMessageData(v___x_855_);
return v___x_856_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23(void){
_start:
{
lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_858_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__22));
v___x_859_ = l_Lean_stringToMessageData(v___x_858_);
return v___x_859_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25(void){
_start:
{
lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_861_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__24));
v___x_862_ = l_Lean_stringToMessageData(v___x_861_);
return v___x_862_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27(void){
_start:
{
lean_object* v___x_864_; lean_object* v___x_865_; 
v___x_864_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__26));
v___x_865_ = l_Lean_stringToMessageData(v___x_864_);
return v___x_865_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(lean_object* v_msg_866_, lean_object* v_declHint_867_, lean_object* v___y_868_){
_start:
{
lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v_env_872_; uint8_t v___x_873_; 
v___x_870_ = lean_box(0);
v___x_871_ = lean_st_ref_get(v___y_868_);
v_env_872_ = lean_ctor_get(v___x_871_, 0);
lean_inc_ref(v_env_872_);
lean_dec(v___x_871_);
v___x_873_ = l_Lean_Name_isAnonymous(v_declHint_867_);
if (v___x_873_ == 0)
{
uint8_t v_isExporting_874_; 
v_isExporting_874_ = lean_ctor_get_uint8(v_env_872_, sizeof(void*)*13);
if (v_isExporting_874_ == 0)
{
uint8_t v_tag_875_; 
lean_dec_ref(v_env_872_);
lean_dec(v_declHint_867_);
v_tag_875_ = 0;
struct lean_results_1 _res = {v_msg_866_, v_tag_875_};
return _res;
}
else
{
lean_object* v___x_876_; uint8_t v___x_877_; 
lean_inc_ref(v_env_872_);
v___x_876_ = l_Lean_Environment_setExporting(v_env_872_, v___x_873_);
v___x_877_ = l_Lean_Environment_contains(v___x_876_, v_declHint_867_, v_isExporting_874_);
if (v___x_877_ == 0)
{
uint8_t v_tag_878_; 
lean_dec_ref(v___x_876_);
lean_dec_ref(v_env_872_);
lean_dec(v_declHint_867_);
v_tag_878_ = 0;
struct lean_results_1 _res = {v_msg_866_, v_tag_878_};
return _res;
}
else
{
lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v_c_884_; lean_object* v___x_885_; 
v___x_879_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__2);
v___x_880_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__5);
v___x_881_ = l_Lean_Options_empty;
lean_inc_ref(v___x_876_);
v___x_882_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_882_, 0, v___x_876_);
lean_ctor_set(v___x_882_, 1, v___x_879_);
lean_ctor_set(v___x_882_, 2, v___x_880_);
lean_ctor_set(v___x_882_, 3, v___x_881_);
lean_inc(v_declHint_867_);
v___x_883_ = l_Lean_MessageData_ofConstName(v_declHint_867_, v___x_873_);
v_c_884_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_884_, 0, v___x_882_);
lean_ctor_set(v_c_884_, 1, v___x_883_);
v___x_885_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_876_, v_declHint_867_);
lean_dec_ref(v___x_876_);
if (!lean_is_scalar(v___x_885_))
{
lean_object* v_val_893_; lean_object* v___x_894_; lean_object* v_modules_895_; lean_object* v_moduleNames_896_; lean_object* v_mod_897_; uint8_t v___x_910_; 
v_val_893_ = lean_ctor_get(v___x_885_, 0);
lean_inc(v_val_893_);
lean_dec_ref_known(v___x_885_, 1);
v___x_894_ = l_Lean_Environment_header(v_env_872_);
lean_dec_ref(v_env_872_);
v_modules_895_ = lean_ctor_get(v___x_894_, 3);
lean_inc_ref(v_modules_895_);
v_moduleNames_896_ = lean_ctor_get(v___x_894_, 4);
lean_inc_ref(v_moduleNames_896_);
lean_dec_ref(v___x_894_);
v_mod_897_ = lean_array_get(v___x_870_, v_moduleNames_896_, v_val_893_);
lean_dec_ref(v_moduleNames_896_);
v___x_910_ = l_Lean_isPrivateName(v_declHint_867_);
lean_dec(v_declHint_867_);
if (v___x_910_ == 0)
{
lean_object* v___x_911_; uint8_t v___x_912_; 
v___x_911_ = lean_array_get_size(v_modules_895_);
v___x_912_ = lean_nat_dec_lt(v_val_893_, v___x_911_);
if (v___x_912_ == 0)
{
lean_dec_ref(v_modules_895_);
lean_dec(v_val_893_);
goto v___jp_898_;
}
else
{
lean_object* v___x_913_; lean_object* v_toImport_914_; uint8_t v_isExported_915_; 
v___x_913_ = lean_array_fget(v_modules_895_, v_val_893_);
lean_dec(v_val_893_);
lean_dec_ref(v_modules_895_);
v_toImport_914_ = lean_ctor_get(v___x_913_, 0);
lean_inc_ref(v_toImport_914_);
lean_dec(v___x_913_);
v_isExported_915_ = lean_ctor_get_uint8(v_toImport_914_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_914_);
if (v_isExported_915_ == 0)
{
goto v___jp_898_;
}
else
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; uint8_t v_tag_929_; 
v___x_916_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__17);
v___x_917_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_917_, 0, v___x_916_);
lean_ctor_set(v___x_917_, 1, v_c_884_);
v___x_918_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__19);
v___x_919_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_919_, 0, v___x_917_);
lean_ctor_set(v___x_919_, 1, v___x_918_);
v___x_920_ = l_Lean_MessageData_ofName(v_mod_897_);
lean_inc_ref(v___x_920_);
v___x_921_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_921_, 0, v___x_919_);
lean_ctor_set(v___x_921_, 1, v___x_920_);
v___x_922_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__21);
v___x_923_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_923_, 0, v___x_921_);
lean_ctor_set(v___x_923_, 1, v___x_922_);
v___x_924_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_924_, 0, v___x_923_);
lean_ctor_set(v___x_924_, 1, v___x_920_);
v___x_925_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__23);
v___x_926_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_926_, 0, v___x_924_);
lean_ctor_set(v___x_926_, 1, v___x_925_);
v___x_927_ = l_Lean_MessageData_note(v___x_926_);
v___x_928_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_928_, 0, v_msg_866_);
lean_ctor_set(v___x_928_, 1, v___x_927_);
v_tag_929_ = 0;
struct lean_results_1 _res = {v___x_928_, v_tag_929_};
return _res;
}
}
}
else
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; uint8_t v_tag_940_; 
lean_dec_ref(v_modules_895_);
lean_dec(v_val_893_);
v___x_930_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_931_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_930_);
lean_ctor_set(v___x_931_, 1, v_c_884_);
v___x_932_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__25);
v___x_933_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_933_, 0, v___x_931_);
lean_ctor_set(v___x_933_, 1, v___x_932_);
v___x_934_ = l_Lean_MessageData_ofName(v_mod_897_);
v___x_935_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_935_, 0, v___x_933_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
v___x_936_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__27);
v___x_937_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_937_, 0, v___x_935_);
lean_ctor_set(v___x_937_, 1, v___x_936_);
v___x_938_ = l_Lean_MessageData_note(v___x_937_);
v___x_939_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_939_, 0, v_msg_866_);
lean_ctor_set(v___x_939_, 1, v___x_938_);
v_tag_940_ = 0;
struct lean_results_1 _res = {v___x_939_, v_tag_940_};
return _res;
}
v___jp_898_:
{
lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; uint8_t v_tag_909_; 
v___x_899_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__11);
v___x_900_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_899_);
lean_ctor_set(v___x_900_, 1, v_c_884_);
v___x_901_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__13);
v___x_902_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_900_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
v___x_903_ = l_Lean_MessageData_ofName(v_mod_897_);
v___x_904_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_904_, 0, v___x_902_);
lean_ctor_set(v___x_904_, 1, v___x_903_);
v___x_905_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__15);
v___x_906_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_906_, 0, v___x_904_);
lean_ctor_set(v___x_906_, 1, v___x_905_);
v___x_907_ = l_Lean_MessageData_note(v___x_906_);
v___x_908_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_908_, 0, v_msg_866_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
v_tag_909_ = 0;
struct lean_results_1 _res = {v___x_908_, v_tag_909_};
return _res;
}
}
else
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; lean_object* v___x_891_; uint8_t v_tag_892_; 
lean_dec_ref(v_env_872_);
lean_dec(v_declHint_867_);
v___x_886_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__7);
v___x_887_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_887_, 0, v___x_886_);
lean_ctor_set(v___x_887_, 1, v_c_884_);
v___x_888_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___closed__9);
v___x_889_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_889_, 0, v___x_887_);
lean_ctor_set(v___x_889_, 1, v___x_888_);
v___x_890_ = l_Lean_MessageData_note(v___x_889_);
v___x_891_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_891_, 0, v_msg_866_);
lean_ctor_set(v___x_891_, 1, v___x_890_);
v_tag_892_ = 0;
struct lean_results_1 _res = {v___x_891_, v_tag_892_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_941_; 
lean_dec_ref(v_env_872_);
lean_dec(v_declHint_867_);
v_tag_941_ = 0;
struct lean_results_1 _res = {v_msg_866_, v_tag_941_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg___boxed(lean_object* v_msg_942_, lean_object* v_declHint_943_, lean_object* v___y_944_, lean_object* v___y_945_){
_start:
{
lean_object* v_res_946_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_942_, v_declHint_943_, v___y_944_);
v_res_946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_946_, 0, _res.v0);
}
lean_dec(v___y_944_);
return v_res_946_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(lean_object* v_msg_947_, lean_object* v_declHint_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
lean_object* v___y_955_; uint8_t v___y_956_; lean_object* v___x_957_; lean_object* v___x_958_; uint8_t v_tag_959_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_947_, v_declHint_948_, v___y_953_);
v___y_955_ = _res.v0;
v___y_956_ = _res.v1;
}
v___x_957_ = l_Lean_unknownIdentifierMessageTag;
v___x_958_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_958_, 0, v___x_957_);
lean_ctor_set(v___x_958_, 1, v___y_955_);
v_tag_959_ = 0;
struct lean_results_1 _res = {v___x_958_, v_tag_959_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___boxed(lean_object* v_msg_960_, lean_object* v_declHint_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
lean_object* v_res_968_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(v_msg_960_, v_declHint_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_);
v_res_968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_968_, 0, _res.v0);
}
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec_ref(v___y_962_);
return v_res_968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_ref_969_, lean_object* v_msg_970_, lean_object* v_declHint_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
lean_object* v___y_978_; uint8_t v___y_979_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(v_msg_970_, v_declHint_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
v___y_978_ = _res.v0;
v___y_979_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_ref_969_, v___y_978_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_ref_982_, lean_object* v_msg_983_, lean_object* v_declHint_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_){
_start:
{
lean_object* v_res_991_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_ref_982_, v_msg_983_, v_declHint_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_, v___y_989_);
v_res_991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_991_, 0, _res.v0);
}
lean_dec(v___y_989_);
lean_dec_ref(v___y_988_);
lean_dec(v___y_987_);
lean_dec_ref(v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec(v_ref_982_);
return v_res_991_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__1(void){
_start:
{
lean_object* v___x_993_; lean_object* v___x_994_; 
v___x_993_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__0));
v___x_994_ = l_Lean_stringToMessageData(v___x_993_);
return v___x_994_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__3(void){
_start:
{
lean_object* v___x_996_; lean_object* v___x_997_; 
v___x_996_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__2));
v___x_997_ = l_Lean_stringToMessageData(v___x_996_);
return v___x_997_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_ref_998_, lean_object* v_constName_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_){
_start:
{
lean_object* v___x_1006_; uint8_t v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; 
v___x_1006_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__1);
v___x_1007_ = 0;
lean_inc(v_constName_999_);
v___x_1008_ = l_Lean_MessageData_ofConstName(v_constName_999_, v___x_1007_);
v___x_1009_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1006_);
lean_ctor_set(v___x_1009_, 1, v___x_1008_);
v___x_1010_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___closed__3);
v___x_1011_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1011_, 0, v___x_1009_);
lean_ctor_set(v___x_1011_, 1, v___x_1010_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_ref_998_, v___x_1011_, v_constName_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_ref_1014_, lean_object* v_constName_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v_res_1022_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1014_, v_constName_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
lean_dec(v___y_1020_);
lean_dec_ref(v___y_1019_);
lean_dec(v___y_1018_);
lean_dec_ref(v___y_1017_);
lean_dec_ref(v___y_1016_);
lean_dec(v_ref_1014_);
return v_res_1022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_){
_start:
{
lean_object* v_ref_1030_; 
v_ref_1030_ = lean_ctor_get(v___y_1027_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1030_, v_constName_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v_res_1040_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1___redArg(v_constName_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_);
v_res_1040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1040_, 0, _res.v0);
}
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec_ref(v___y_1034_);
return v_res_1040_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0(lean_object* v_constName_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v___x_1048_; lean_object* v_env_1049_; uint8_t v___x_1050_; lean_object* v___x_1051_; 
v___x_1048_ = lean_st_ref_get(v___y_1046_);
v_env_1049_ = lean_ctor_get(v___x_1048_, 0);
lean_inc_ref(v_env_1049_);
lean_dec(v___x_1048_);
v___x_1050_ = 0;
v___x_1051_ = l_Lean_Environment_find_x3f(v_env_1049_, v_constName_1041_, v___x_1050_);
lean_dec_ref(v_env_1049_);
if (!lean_is_scalar(v___x_1051_))
{
lean_object* v_val_1054_; uint8_t v_tag_1055_; 
lean_dec(v_constName_1041_);
v_val_1054_ = lean_ctor_get(v___x_1051_, 0);
lean_inc(v_val_1054_);
lean_dec_ref_known(v___x_1051_, 1);
v_tag_1055_ = 0;
struct lean_results_1 _res = {v_val_1054_, v_tag_1055_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1___redArg(v_constName_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0___boxed(lean_object* v_constName_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_){
_start:
{
lean_object* v_res_1063_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0(v_constName_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_);
v_res_1063_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1063_, 0, _res.v0);
}
lean_dec(v___y_1061_);
lean_dec_ref(v___y_1060_);
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
lean_dec_ref(v___y_1057_);
return v_res_1063_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0(lean_object* v_declName_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v___x_1071_; lean_object* v___y_1072_; uint8_t v___y_1073_; 
v___x_1071_ = lean_box(0);
lean_inc(v_declName_1064_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0(v_declName_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v___y_1072_ = _res.v0;
v___y_1073_ = _res.v1;
}
if (v___y_1073_ == 0)
{
lean_object* v___x_1074_; lean_object* v_env_1075_; lean_object* v___x_1076_; 
lean_dec(v___y_1072_);
v___x_1074_ = lean_st_ref_get(v___y_1069_);
v_env_1075_ = lean_ctor_get(v___x_1074_, 0);
lean_inc_ref(v_env_1075_);
lean_dec(v___x_1074_);
v___x_1076_ = l_Lean_Environment_getModuleIdxFor_x3f(v_env_1075_, v_declName_1064_);
lean_dec(v_declName_1064_);
lean_dec_ref(v_env_1075_);
if (!lean_is_scalar(v___x_1076_))
{
lean_object* v_val_1079_; lean_object* v___x_1081_; uint8_t v_isShared_1082_; uint8_t v_isSharedCheck_1091_; 
v_val_1079_ = lean_ctor_get(v___x_1076_, 0);
v_isSharedCheck_1091_ = !lean_is_exclusive(v___x_1076_);
if (v_isSharedCheck_1091_ == 0)
{
v___x_1081_ = v___x_1076_;
v_isShared_1082_ = v_isSharedCheck_1091_;
goto v_resetjp_1080_;
}
else
{
lean_inc(v_val_1079_);
lean_dec(v___x_1076_);
v___x_1081_ = lean_box(0);
v_isShared_1082_ = v_isSharedCheck_1091_;
goto v_resetjp_1080_;
}
v_resetjp_1080_:
{
lean_object* v___x_1083_; lean_object* v_env_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1088_; 
v___x_1083_ = lean_st_ref_get(v___y_1069_);
v_env_1084_ = lean_ctor_get(v___x_1083_, 0);
lean_inc_ref(v_env_1084_);
lean_dec(v___x_1083_);
v___x_1085_ = l_Lean_Environment_allImportedModuleNames(v_env_1084_);
lean_dec_ref(v_env_1084_);
v___x_1086_ = lean_array_get(v___x_1071_, v___x_1085_, v_val_1079_);
lean_dec(v_val_1079_);
lean_dec_ref(v___x_1085_);
if (v_isShared_1082_ == 0)
{
lean_ctor_set(v___x_1081_, 0, v___x_1086_);
v___x_1088_ = v___x_1081_;
goto v_reusejp_1087_;
}
else
{
lean_object* v_reuseFailAlloc_1090_; 
v_reuseFailAlloc_1090_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1090_, 0, v___x_1086_);
v___x_1088_ = v_reuseFailAlloc_1090_;
goto v_reusejp_1087_;
}
v_reusejp_1087_:
{
uint8_t v_tag_1089_; 
v_tag_1089_ = 0;
struct lean_results_1 _res = {v___x_1088_, v_tag_1089_};
return _res;
}
}
}
else
{
lean_object* v___x_1077_; uint8_t v_tag_1078_; 
v___x_1077_ = lean_box(0);
v_tag_1078_ = 0;
struct lean_results_1 _res = {v___x_1077_, v_tag_1078_};
return _res;
}
}
else
{
uint8_t v_tag_1092_; 
lean_dec(v_declName_1064_);
v_tag_1092_ = 1;
struct lean_results_1 _res = {v___y_1072_, v_tag_1092_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0___boxed(lean_object* v_declName_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_){
_start:
{
lean_object* v_res_1100_; 
{
struct lean_results_1 _res = l_Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0(v_declName_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_);
v_res_1100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1100_, 0, _res.v0);
}
lean_dec(v___y_1098_);
lean_dec_ref(v___y_1097_);
lean_dec(v___y_1096_);
lean_dec_ref(v___y_1095_);
lean_dec_ref(v___y_1094_);
return v_res_1100_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f(lean_object* v_declName_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_){
_start:
{
lean_object* v___y_1108_; uint8_t v___y_1109_; 
{
struct lean_results_1 _res = l_Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0(v_declName_1101_, v_a_1102_, v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_);
v___y_1108_ = _res.v0;
v___y_1109_ = _res.v1;
}
if (v___y_1109_ == 0)
{
if (!lean_is_scalar(v___y_1108_))
{
lean_object* v_val_1116_; lean_object* v___x_1118_; uint8_t v_isShared_1119_; uint8_t v_isSharedCheck_1142_; 
v_val_1116_ = lean_ctor_get(v___y_1108_, 0);
v_isSharedCheck_1142_ = !lean_is_exclusive(v___y_1108_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1118_ = v___y_1108_;
v_isShared_1119_ = v_isSharedCheck_1142_;
goto v_resetjp_1117_;
}
else
{
lean_inc(v_val_1116_);
lean_dec(v___y_1108_);
v___x_1118_ = lean_box(0);
v_isShared_1119_ = v_isSharedCheck_1142_;
goto v_resetjp_1117_;
}
v_resetjp_1117_:
{
lean_object* v_ref_1120_; lean_object* v___y_1121_; uint8_t v___y_1122_; 
v_ref_1120_ = lean_ctor_get(v_a_1105_, 2);
lean_inc(v_val_1116_);
{
struct lean_results_1 _res = l_Lean_Server_documentUriFromModule_x3f(v_val_1116_);
v___y_1121_ = _res.v0;
v___y_1122_ = _res.v1;
}
if (v___y_1122_ == 0)
{
lean_del_object(v___x_1118_);
if (lean_obj_tag(v___y_1121_) == 1)
{
lean_object* v_val_1123_; lean_object* v___x_1125_; uint8_t v_isShared_1126_; uint8_t v_isSharedCheck_1132_; 
v_val_1123_ = lean_ctor_get(v___y_1121_, 0);
v_isSharedCheck_1132_ = !lean_is_exclusive(v___y_1121_);
if (v_isSharedCheck_1132_ == 0)
{
v___x_1125_ = v___y_1121_;
v_isShared_1126_ = v_isSharedCheck_1132_;
goto v_resetjp_1124_;
}
else
{
lean_inc(v_val_1123_);
lean_dec(v___y_1121_);
v___x_1125_ = lean_box(0);
v_isShared_1126_ = v_isSharedCheck_1132_;
goto v_resetjp_1124_;
}
v_resetjp_1124_:
{
lean_object* v___x_1127_; lean_object* v___x_1129_; 
v___x_1127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1127_, 0, v_val_1116_);
lean_ctor_set(v___x_1127_, 1, v_val_1123_);
if (v_isShared_1126_ == 0)
{
lean_ctor_set(v___x_1125_, 0, v___x_1127_);
v___x_1129_ = v___x_1125_;
goto v_reusejp_1128_;
}
else
{
lean_object* v_reuseFailAlloc_1131_; 
v_reuseFailAlloc_1131_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1131_, 0, v___x_1127_);
v___x_1129_ = v_reuseFailAlloc_1131_;
goto v_reusejp_1128_;
}
v_reusejp_1128_:
{
uint8_t v_tag_1130_; 
v_tag_1130_ = 0;
struct lean_results_1 _res = {v___x_1129_, v_tag_1130_};
return _res;
}
}
}
else
{
lean_object* v___x_1133_; uint8_t v_tag_1134_; 
lean_dec(v___y_1121_);
lean_dec(v_val_1116_);
v___x_1133_ = lean_box(0);
v_tag_1134_ = 0;
struct lean_results_1 _res = {v___x_1133_, v_tag_1134_};
return _res;
}
}
else
{
lean_object* v___x_1135_; lean_object* v___x_1137_; 
lean_dec(v_val_1116_);
v___x_1135_ = lean_io_error_to_string(v___y_1121_);
if (v_isShared_1119_ == 0)
{
lean_ctor_set_tag(v___x_1118_, 3);
lean_ctor_set(v___x_1118_, 0, v___x_1135_);
v___x_1137_ = v___x_1118_;
goto v_reusejp_1136_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v___x_1135_);
v___x_1137_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1136_;
}
v_reusejp_1136_:
{
lean_object* v___x_1138_; lean_object* v___x_1139_; uint8_t v_tag_1140_; 
v___x_1138_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1138_, 0, v___x_1137_);
lean_inc(v_ref_1120_);
v___x_1139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1139_, 0, v_ref_1120_);
lean_ctor_set(v___x_1139_, 1, v___x_1138_);
v_tag_1140_ = 1;
struct lean_results_1 _res = {v___x_1139_, v_tag_1140_};
return _res;
}
}
}
}
else
{
lean_object* v_doc_1110_; lean_object* v_uri_1111_; lean_object* v_mod_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; uint8_t v_tag_1115_; 
v_doc_1110_ = lean_ctor_get(v_a_1102_, 0);
v_uri_1111_ = lean_ctor_get(v_doc_1110_, 0);
v_mod_1112_ = lean_ctor_get(v_doc_1110_, 1);
lean_inc_ref(v_uri_1111_);
lean_inc(v_mod_1112_);
v___x_1113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1113_, 0, v_mod_1112_);
lean_ctor_set(v___x_1113_, 1, v_uri_1111_);
v___x_1114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1114_, 0, v___x_1113_);
v_tag_1115_ = 0;
struct lean_results_1 _res = {v___x_1114_, v_tag_1115_};
return _res;
}
}
else
{
uint8_t v_tag_1143_; 
v_tag_1143_ = 1;
struct lean_results_1 _res = {v___y_1108_, v_tag_1143_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f___boxed(lean_object* v_declName_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_){
_start:
{
lean_object* v_res_1151_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f(v_declName_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_, v_a_1149_);
v_res_1151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1151_, 0, _res.v0);
}
lean_dec(v_a_1149_);
lean_dec_ref(v_a_1148_);
lean_dec(v_a_1147_);
lean_dec_ref(v_a_1146_);
lean_dec_ref(v_a_1145_);
return v_res_1151_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1152_, lean_object* v_constName_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1___redArg(v_constName_1153_, v___y_1154_, v___y_1155_, v___y_1156_, v___y_1157_, v___y_1158_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1162_, lean_object* v_constName_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
lean_object* v_res_1170_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1(v_00_u03b1_1162_, v_constName_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_);
v_res_1170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1170_, 0, _res.v0);
}
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
lean_dec_ref(v___y_1164_);
return v_res_1170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_1171_, lean_object* v_ref_1172_, lean_object* v_constName_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_1172_, v_constName_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_1182_, lean_object* v_ref_1183_, lean_object* v_constName_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_){
_start:
{
lean_object* v_res_1191_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_1182_, v_ref_1183_, v_constName_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v_res_1191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1191_, 0, _res.v0);
}
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec(v_ref_1183_);
return v_res_1191_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b1_1192_, lean_object* v_ref_1193_, lean_object* v_msg_1194_, lean_object* v_declHint_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_ref_1193_, v_msg_1194_, v_declHint_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b1_1204_, lean_object* v_ref_1205_, lean_object* v_msg_1206_, lean_object* v_declHint_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_){
_start:
{
lean_object* v_res_1214_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3(v_00_u03b1_1204_, v_ref_1205_, v_msg_1206_, v_declHint_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_);
v_res_1214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1214_, 0, _res.v0);
}
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1209_);
lean_dec_ref(v___y_1208_);
lean_dec(v_ref_1205_);
return v_res_1214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5(lean_object* v_msg_1215_, lean_object* v_declHint_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___redArg(v_msg_1215_, v_declHint_1216_, v___y_1221_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5___boxed(lean_object* v_msg_1225_, lean_object* v_declHint_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_){
_start:
{
lean_object* v_res_1233_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4_spec__5(v_msg_1225_, v_declHint_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_);
v_res_1233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1233_, 0, _res.v0);
}
lean_dec(v___y_1231_);
lean_dec_ref(v___y_1230_);
lean_dec(v___y_1229_);
lean_dec_ref(v___y_1228_);
lean_dec_ref(v___y_1227_);
return v_res_1233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b1_1234_, lean_object* v_ref_1235_, lean_object* v_msg_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___redArg(v_ref_1235_, v_msg_1236_, v___y_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_00_u03b1_1245_, lean_object* v_ref_1246_, lean_object* v_msg_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
lean_object* v_res_1254_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5(v_00_u03b1_1245_, v_ref_1246_, v_msg_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
v_res_1254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1254_, 0, _res.v0);
}
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
lean_dec(v___y_1250_);
lean_dec_ref(v___y_1249_);
lean_dec_ref(v___y_1248_);
lean_dec(v_ref_1246_);
return v_res_1254_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7(lean_object* v_00_u03b1_1255_, lean_object* v_msg_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___redArg(v_msg_1256_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7___boxed(lean_object* v_00_u03b1_1265_, lean_object* v_msg_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_){
_start:
{
lean_object* v_res_1273_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_findModuleOf_x3f___at___00__private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f_spec__0_spec__0_spec__1_spec__2_spec__3_spec__5_spec__7(v_00_u03b1_1265_, v_msg_1266_, v___y_1267_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_);
v_res_1273_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1273_, 0, _res.v0);
}
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
lean_dec(v___y_1269_);
lean_dec_ref(v___y_1268_);
lean_dec_ref(v___y_1267_);
return v_res_1273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0___redArg(lean_object* v_declName_1274_, lean_object* v___y_1275_){
_start:
{
lean_object* v___x_1277_; lean_object* v_env_1278_; uint8_t v___x_1279_; uint8_t v_tag_1280_; lean_object* v___x_1281_; 
v___x_1277_ = lean_st_ref_get(v___y_1275_);
v_env_1278_ = lean_ctor_get(v___x_1277_, 0);
lean_inc_ref(v_env_1278_);
lean_dec(v___x_1277_);
v___x_1279_ = l_Lean_isRecCore(v_env_1278_, v_declName_1274_);
lean_dec_ref(v_env_1278_);
v_tag_1280_ = 0;
v___x_1281_ = lean_box(v___x_1279_);
struct lean_results_1 _res = {v___x_1281_, v_tag_1280_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0___redArg___boxed(lean_object* v_declName_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v_res_1285_; 
{
struct lean_results_1 _res = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0___redArg(v_declName_1282_, v___y_1283_);
v_res_1285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1285_, 0, _res.v0);
}
lean_dec(v___y_1283_);
lean_dec(v_declName_1282_);
return v_res_1285_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1___redArg(lean_object* v_declName_1286_, lean_object* v___y_1287_){
_start:
{
lean_object* v___x_1289_; lean_object* v_env_1290_; lean_object* v___x_1291_; lean_object* v_env_1292_; lean_object* v___x_1293_; lean_object* v_toEnvExtension_1294_; lean_object* v_asyncMode_1295_; uint8_t v___x_1296_; lean_object* v___x_1297_; 
v___x_1289_ = lean_st_ref_get(v___y_1287_);
v_env_1290_ = lean_ctor_get(v___x_1289_, 0);
lean_inc_ref(v_env_1290_);
lean_dec(v___x_1289_);
v___x_1291_ = lean_st_ref_get(v___y_1287_);
v_env_1292_ = lean_ctor_get(v___x_1291_, 0);
lean_inc_ref(v_env_1292_);
lean_dec(v___x_1291_);
v___x_1293_ = l_Lean_declRangeExt;
v_toEnvExtension_1294_ = lean_ctor_get(v___x_1293_, 0);
v_asyncMode_1295_ = lean_ctor_get(v_toEnvExtension_1294_, 2);
v___x_1296_ = 0;
lean_inc(v_declName_1286_);
v___x_1297_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1293_, v_env_1290_, v_declName_1286_, v_asyncMode_1295_, v___x_1296_);
lean_dec_ref(v_env_1290_);
if (!lean_is_scalar(v___x_1297_))
{
uint8_t v_tag_1301_; 
lean_dec_ref(v_env_1292_);
lean_dec(v_declName_1286_);
v_tag_1301_ = 0;
struct lean_results_1 _res = {v___x_1297_, v_tag_1301_};
return _res;
}
else
{
uint8_t v___x_1298_; lean_object* v___x_1299_; uint8_t v_tag_1300_; 
v___x_1298_ = 1;
v___x_1299_ = l_Lean_MapDeclarationExtension_find_x3f___redArg(v___x_1293_, v_env_1292_, v_declName_1286_, v_asyncMode_1295_, v___x_1298_);
lean_dec_ref(v_env_1292_);
v_tag_1300_ = 0;
struct lean_results_1 _res = {v___x_1299_, v_tag_1300_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1___redArg___boxed(lean_object* v_declName_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v_res_1305_; 
{
struct lean_results_1 _res = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1___redArg(v_declName_1302_, v___y_1303_);
v_res_1305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1305_, 0, _res.v0);
}
lean_dec(v___y_1303_);
return v_res_1305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0(lean_object* v_declName_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_){
_start:
{
lean_object* v_ranges_1314_; lean_object* v___x_1320_; lean_object* v_env_1321_; lean_object* v___y_1322_; uint8_t v___y_1323_; uint8_t v___x_1328_; 
v___x_1320_ = lean_st_ref_get(v___y_1311_);
v_env_1321_ = lean_ctor_get(v___x_1320_, 0);
lean_inc_ref(v_env_1321_);
lean_dec(v___x_1320_);
{
struct lean_results_1 _res = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0___redArg(v_declName_1306_, v___y_1311_);
v___y_1322_ = _res.v0;
v___y_1323_ = _res.v1;
}
lean_inc(v_declName_1306_);
v___x_1328_ = l_Lean_isAuxRecursor(v_env_1321_, v_declName_1306_);
if (v___x_1328_ == 0)
{
uint8_t v___x_1329_; 
lean_inc(v_declName_1306_);
v___x_1329_ = l_Lean_isNoConfusion(v_env_1321_, v_declName_1306_);
lean_dec_ref(v_env_1321_);
if (v___x_1329_ == 0)
{
uint8_t v___x_1330_; 
v___x_1330_ = lean_unbox(v___y_1322_);
lean_dec(v___y_1322_);
if (v___x_1330_ == 0)
{
lean_object* v___y_1331_; uint8_t v___y_1332_; 
lean_inc(v_declName_1306_);
{
struct lean_results_1 _res = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1___redArg(v_declName_1306_, v___y_1311_);
v___y_1331_ = _res.v0;
v___y_1332_ = _res.v1;
}
v_ranges_1314_ = v___y_1331_;
goto v___jp_1313_;
}
else
{
goto v___jp_1324_;
}
}
else
{
lean_dec(v___y_1322_);
goto v___jp_1324_;
}
}
else
{
lean_dec(v___y_1322_);
lean_dec_ref(v_env_1321_);
goto v___jp_1324_;
}
v___jp_1313_:
{
if (!lean_is_scalar(v_ranges_1314_))
{
uint8_t v_tag_1319_; 
lean_dec(v_declName_1306_);
v_tag_1319_ = 0;
struct lean_results_1 _res = {v_ranges_1314_, v_tag_1319_};
return _res;
}
else
{
lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1317_; uint8_t v_tag_1318_; 
v___x_1315_ = l_Lean_builtinDeclRanges;
v___x_1316_ = lean_st_ref_get(v___x_1315_);
v___x_1317_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1316_, v_declName_1306_);
lean_dec(v_declName_1306_);
lean_dec(v___x_1316_);
v_tag_1318_ = 0;
struct lean_results_1 _res = {v___x_1317_, v_tag_1318_};
return _res;
}
}
v___jp_1324_:
{
lean_object* v___x_1325_; lean_object* v___y_1326_; uint8_t v___y_1327_; 
v___x_1325_ = l_Lean_Name_getPrefix(v_declName_1306_);
{
struct lean_results_1 _res = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1___redArg(v___x_1325_, v___y_1311_);
v___y_1326_ = _res.v0;
v___y_1327_ = _res.v1;
}
v_ranges_1314_ = v___y_1326_;
goto v___jp_1313_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0___boxed(lean_object* v_declName_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_, lean_object* v___y_1339_){
_start:
{
lean_object* v_res_1340_; 
{
struct lean_results_1 _res = l_Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0(v_declName_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_, v___y_1338_);
v_res_1340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1340_, 0, _res.v0);
}
lean_dec(v___y_1338_);
lean_dec_ref(v___y_1337_);
lean_dec(v___y_1336_);
lean_dec_ref(v___y_1335_);
lean_dec_ref(v___y_1334_);
return v_res_1340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromDecl(lean_object* v_declName_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_){
_start:
{
lean_object* v___x_1350_; lean_object* v_env_1351_; uint8_t v___x_1352_; uint8_t v___x_1353_; 
v___x_1350_ = lean_st_ref_get(v_a_1348_);
v_env_1351_ = lean_ctor_get(v___x_1350_, 0);
lean_inc_ref(v_env_1351_);
lean_dec(v___x_1350_);
v___x_1352_ = 1;
v___x_1353_ = l_Lean_Environment_contains(v_env_1351_, v_declName_1343_, v___x_1352_);
lean_dec_ref(v_env_1351_);
if (v___x_1353_ == 0)
{
lean_object* v___x_1354_; uint8_t v_tag_1355_; 
lean_dec(v_declName_1343_);
v___x_1354_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1355_ = 0;
struct lean_results_1 _res = {v___x_1354_, v_tag_1355_};
return _res;
}
else
{
uint8_t v___x_1356_; lean_object* v___y_1357_; uint8_t v___y_1358_; 
v___x_1356_ = 0;
lean_inc(v_declName_1343_);
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromDecl_declMod_x3f(v_declName_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_);
v___y_1357_ = _res.v0;
v___y_1358_ = _res.v1;
}
if (v___y_1358_ == 0)
{
if (lean_obj_tag(v___y_1357_) == 1)
{
lean_object* v_val_1359_; lean_object* v_fst_1360_; lean_object* v_snd_1361_; lean_object* v___y_1362_; uint8_t v___y_1363_; 
v_val_1359_ = lean_ctor_get(v___y_1357_, 0);
lean_inc(v_val_1359_);
lean_dec_ref_known(v___y_1357_, 1);
v_fst_1360_ = lean_ctor_get(v_val_1359_, 0);
lean_inc(v_fst_1360_);
v_snd_1361_ = lean_ctor_get(v_val_1359_, 1);
lean_inc(v_snd_1361_);
lean_dec(v_val_1359_);
lean_inc(v_declName_1343_);
{
struct lean_results_1 _res = l_Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0(v_declName_1343_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_);
v___y_1362_ = _res.v0;
v___y_1363_ = _res.v1;
}
if (v___y_1363_ == 0)
{
if (lean_obj_tag(v___y_1362_) == 1)
{
lean_object* v_val_1364_; lean_object* v___x_1366_; uint8_t v_isShared_1367_; uint8_t v_isSharedCheck_1407_; 
v_val_1364_ = lean_ctor_get(v___y_1362_, 0);
v_isSharedCheck_1407_ = !lean_is_exclusive(v___y_1362_);
if (v_isSharedCheck_1407_ == 0)
{
v___x_1366_ = v___y_1362_;
v_isShared_1367_ = v_isSharedCheck_1407_;
goto v_resetjp_1365_;
}
else
{
lean_inc(v_val_1364_);
lean_dec(v___y_1362_);
v___x_1366_ = lean_box(0);
v_isShared_1367_ = v_isSharedCheck_1407_;
goto v_resetjp_1365_;
}
v_resetjp_1365_:
{
lean_object* v___y_1369_; lean_object* v_originInfo_x3f_1391_; 
v_originInfo_x3f_1391_ = lean_ctor_get(v_a_1344_, 2);
if (!lean_is_scalar(v_originInfo_x3f_1391_))
{
lean_object* v_doc_1393_; lean_object* v_val_1394_; lean_object* v___x_1395_; 
v_doc_1393_ = lean_ctor_get(v_a_1344_, 0);
v_val_1394_ = lean_ctor_get(v_originInfo_x3f_1391_, 0);
v___x_1395_ = l_Lean_Elab_Info_range_x3f(v_val_1394_);
if (!lean_is_scalar(v___x_1395_))
{
lean_object* v_val_1397_; lean_object* v___x_1399_; uint8_t v_isShared_1400_; uint8_t v_isSharedCheck_1406_; 
v_val_1397_ = lean_ctor_get(v___x_1395_, 0);
v_isSharedCheck_1406_ = !lean_is_exclusive(v___x_1395_);
if (v_isSharedCheck_1406_ == 0)
{
v___x_1399_ = v___x_1395_;
v_isShared_1400_ = v_isSharedCheck_1406_;
goto v_resetjp_1398_;
}
else
{
lean_inc(v_val_1397_);
lean_dec(v___x_1395_);
v___x_1399_ = lean_box(0);
v_isShared_1400_ = v_isSharedCheck_1406_;
goto v_resetjp_1398_;
}
v_resetjp_1398_:
{
lean_object* v_text_1401_; lean_object* v___x_1402_; lean_object* v___x_1404_; 
v_text_1401_ = lean_ctor_get(v_doc_1393_, 3);
lean_inc_ref(v_text_1401_);
v___x_1402_ = l_Lean_Syntax_Range_toLspRange(v_text_1401_, v_val_1397_);
if (v_isShared_1400_ == 0)
{
lean_ctor_set(v___x_1399_, 0, v___x_1402_);
v___x_1404_ = v___x_1399_;
goto v_reusejp_1403_;
}
else
{
lean_object* v_reuseFailAlloc_1405_; 
v_reuseFailAlloc_1405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1405_, 0, v___x_1402_);
v___x_1404_ = v_reuseFailAlloc_1405_;
goto v_reusejp_1403_;
}
v_reusejp_1403_:
{
v___y_1369_ = v___x_1404_;
goto v___jp_1368_;
}
}
}
else
{
lean_object* v___x_1396_; 
v___x_1396_ = lean_box(0);
v___y_1369_ = v___x_1396_;
goto v___jp_1368_;
}
}
else
{
lean_object* v___x_1392_; 
v___x_1392_ = lean_box(0);
v___y_1369_ = v___x_1392_;
goto v___jp_1368_;
}
v___jp_1368_:
{
lean_object* v_range_1370_; lean_object* v_selectionRange_1371_; lean_object* v___x_1373_; uint8_t v_isShared_1374_; uint8_t v_isSharedCheck_1390_; 
v_range_1370_ = lean_ctor_get(v_val_1364_, 0);
v_selectionRange_1371_ = lean_ctor_get(v_val_1364_, 1);
v_isSharedCheck_1390_ = !lean_is_exclusive(v_val_1364_);
if (v_isSharedCheck_1390_ == 0)
{
v___x_1373_ = v_val_1364_;
v_isShared_1374_ = v_isSharedCheck_1390_;
goto v_resetjp_1372_;
}
else
{
lean_inc(v_selectionRange_1371_);
lean_inc(v_range_1370_);
lean_dec(v_val_1364_);
v___x_1373_ = lean_box(0);
v_isShared_1374_ = v_isSharedCheck_1390_;
goto v_resetjp_1372_;
}
v_resetjp_1372_:
{
lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1380_; 
v___x_1375_ = l_Lean_DeclarationRange_toLspRange(v_range_1370_);
v___x_1376_ = l_Lean_DeclarationRange_toLspRange(v_selectionRange_1371_);
v___x_1377_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1377_, 0, v___y_1369_);
lean_ctor_set(v___x_1377_, 1, v_snd_1361_);
lean_ctor_set(v___x_1377_, 2, v___x_1375_);
lean_ctor_set(v___x_1377_, 3, v___x_1376_);
v___x_1378_ = l_Lean_Name_eraseMacroScopes(v_declName_1343_);
lean_dec(v_declName_1343_);
if (v_isShared_1374_ == 0)
{
lean_ctor_set(v___x_1373_, 1, v___x_1378_);
lean_ctor_set(v___x_1373_, 0, v_fst_1360_);
v___x_1380_ = v___x_1373_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1389_; 
v_reuseFailAlloc_1389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1389_, 0, v_fst_1360_);
lean_ctor_set(v_reuseFailAlloc_1389_, 1, v___x_1378_);
v___x_1380_ = v_reuseFailAlloc_1389_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
lean_object* v___x_1382_; 
if (v_isShared_1367_ == 0)
{
lean_ctor_set(v___x_1366_, 0, v___x_1380_);
v___x_1382_ = v___x_1366_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v___x_1380_);
v___x_1382_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; uint8_t v_tag_1387_; 
v___x_1383_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1383_, 0, v___x_1377_);
lean_ctor_set(v___x_1383_, 1, v___x_1382_);
lean_ctor_set_uint8(v___x_1383_, sizeof(void*)*2, v___x_1356_);
v___x_1384_ = lean_unsigned_to_nat(1u);
v___x_1385_ = lean_mk_empty_array_with_capacity(v___x_1384_);
v___x_1386_ = lean_array_push(v___x_1385_, v___x_1383_);
v_tag_1387_ = 0;
struct lean_results_1 _res = {v___x_1386_, v_tag_1387_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_1408_; uint8_t v_tag_1409_; 
lean_dec(v___y_1362_);
lean_dec(v_snd_1361_);
lean_dec(v_fst_1360_);
lean_dec(v_declName_1343_);
v___x_1408_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1409_ = 0;
struct lean_results_1 _res = {v___x_1408_, v_tag_1409_};
return _res;
}
}
else
{
uint8_t v_tag_1410_; 
lean_dec(v_snd_1361_);
lean_dec(v_fst_1360_);
lean_dec(v_declName_1343_);
v_tag_1410_ = 1;
struct lean_results_1 _res = {v___y_1362_, v_tag_1410_};
return _res;
}
}
else
{
lean_object* v___x_1411_; uint8_t v_tag_1412_; 
lean_dec(v___y_1357_);
lean_dec(v_declName_1343_);
v___x_1411_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1412_ = 0;
struct lean_results_1 _res = {v___x_1411_, v_tag_1412_};
return _res;
}
}
else
{
uint8_t v_tag_1413_; 
lean_dec(v_declName_1343_);
v_tag_1413_ = 1;
struct lean_results_1 _res = {v___y_1357_, v_tag_1413_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromDecl___boxed(lean_object* v_declName_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_){
_start:
{
lean_object* v_res_1421_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromDecl(v_declName_1414_, v_a_1415_, v_a_1416_, v_a_1417_, v_a_1418_, v_a_1419_);
v_res_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1421_, 0, _res.v0);
}
lean_dec(v_a_1419_);
lean_dec_ref(v_a_1418_);
lean_dec(v_a_1417_);
lean_dec_ref(v_a_1416_);
lean_dec_ref(v_a_1415_);
return v_res_1421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0(lean_object* v_declName_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_){
_start:
{
return l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0___redArg(v_declName_1422_, v___y_1427_);
}
}
LEAN_EXPORT lean_object* l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0___boxed(lean_object* v_declName_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_){
_start:
{
lean_object* v_res_1438_; 
{
struct lean_results_1 _res = l_Lean_isRec___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__0(v_declName_1431_, v___y_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_);
v_res_1438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1438_, 0, _res.v0);
}
lean_dec(v___y_1436_);
lean_dec_ref(v___y_1435_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec_ref(v___y_1432_);
lean_dec(v_declName_1431_);
return v_res_1438_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1(lean_object* v_declName_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_){
_start:
{
return l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1___redArg(v_declName_1439_, v___y_1444_);
}
}
LEAN_EXPORT lean_object* l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1___boxed(lean_object* v_declName_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_){
_start:
{
lean_object* v_res_1455_; 
{
struct lean_results_1 _res = l_Lean_findDeclarationRangesCore_x3f___at___00Lean_findDeclarationRanges_x3f___at___00Lean_Server_locationLinksFromDecl_spec__0_spec__1(v_declName_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_);
v_res_1455_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1455_, 0, _res.v0);
}
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
lean_dec_ref(v___y_1449_);
return v_res_1455_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg___lam__0(lean_object* v_id_1456_, lean_object* v_x_1457_){
_start:
{
if (lean_ptr_tag(v_x_1457_) == 1)
{
lean_object* v_i_1458_; lean_object* v_expr_1459_; 
v_i_1458_ = lean_ctor_get(v_x_1457_, 0);
v_expr_1459_ = lean_ctor_get(v_i_1458_, 3);
if (lean_ptr_tag(v_expr_1459_) == 1)
{
uint8_t v_isBinder_1460_; 
v_isBinder_1460_ = lean_ctor_get_uint8(v_i_1458_, sizeof(void*)*4);
if (v_isBinder_1460_ == 1)
{
lean_object* v_fvarId_1461_; uint8_t v___x_1462_; 
v_fvarId_1461_ = lean_ctor_get(v_expr_1459_, 0);
v___x_1462_ = l_Lean_instBEqFVarId_beq(v_fvarId_1461_, v_id_1456_);
return v___x_1462_;
}
else
{
uint8_t v___x_1463_; 
v___x_1463_ = 0;
return v___x_1463_;
}
}
else
{
uint8_t v___x_1464_; 
v___x_1464_ = 0;
return v___x_1464_;
}
}
else
{
uint8_t v___x_1465_; 
v___x_1465_ = 0;
return v___x_1465_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg___lam__0___boxed(lean_object* v_id_1466_, lean_object* v_x_1467_){
_start:
{
uint8_t v_res_1468_; lean_object* v_r_1469_; 
v_res_1468_ = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg___lam__0(v_id_1466_, v_x_1467_);
lean_dec_ref(v_x_1467_);
lean_dec(v_id_1466_);
v_r_1469_ = lean_box(v_res_1468_);
return v_r_1469_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg(lean_object* v_id_1470_, lean_object* v_a_1471_){
_start:
{
lean_object* v_infoTree_x3f_1473_; 
v_infoTree_x3f_1473_ = lean_ctor_get(v_a_1471_, 1);
if (lean_obj_tag(v_infoTree_x3f_1473_) == 1)
{
lean_object* v_val_1474_; lean_object* v___f_1475_; lean_object* v___x_1476_; uint8_t v_tag_1477_; 
v_val_1474_ = lean_ctor_get(v_infoTree_x3f_1473_, 0);
v___f_1475_ = lean_alloc_closure((void*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1475_, 0, v_id_1470_);
lean_inc(v_val_1474_);
v___x_1476_ = l_Lean_Elab_InfoTree_findInfo_x3f(v___f_1475_, v_val_1474_);
v_tag_1477_ = 0;
struct lean_results_1 _res = {v___x_1476_, v_tag_1477_};
return _res;
}
else
{
lean_object* v___x_1478_; uint8_t v_tag_1479_; 
lean_dec(v_id_1470_);
v___x_1478_ = lean_box(0);
v_tag_1479_ = 0;
struct lean_results_1 _res = {v___x_1478_, v_tag_1479_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg___boxed(lean_object* v_id_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_){
_start:
{
lean_object* v_res_1483_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg(v_id_1480_, v_a_1481_);
v_res_1483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1483_, 0, _res.v0);
}
lean_dec_ref(v_a_1481_);
return v_res_1483_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f(lean_object* v_id_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_, lean_object* v_a_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_){
_start:
{
return l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg(v_id_1484_, v_a_1485_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___boxed(lean_object* v_id_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_){
_start:
{
lean_object* v_res_1500_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f(v_id_1493_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_);
v_res_1500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1500_, 0, _res.v0);
}
lean_dec(v_a_1498_);
lean_dec_ref(v_a_1497_);
lean_dec(v_a_1496_);
lean_dec_ref(v_a_1495_);
lean_dec_ref(v_a_1494_);
return v_res_1500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromBinder___redArg(lean_object* v_id_1501_, lean_object* v_a_1502_){
_start:
{
lean_object* v_doc_1504_; lean_object* v_originInfo_x3f_1505_; lean_object* v___y_1506_; uint8_t v___y_1507_; 
v_doc_1504_ = lean_ctor_get(v_a_1502_, 0);
v_originInfo_x3f_1505_ = lean_ctor_get(v_a_1502_, 2);
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromBinder_binderInfo_x3f___redArg(v_id_1501_, v_a_1502_);
v___y_1506_ = _res.v0;
v___y_1507_ = _res.v1;
}
if (lean_obj_tag(v___y_1506_) == 1)
{
lean_object* v_val_1508_; lean_object* v___x_1509_; 
v_val_1508_ = lean_ctor_get(v___y_1506_, 0);
lean_inc(v_val_1508_);
lean_dec_ref_known(v___y_1506_, 1);
v___x_1509_ = l_Lean_Elab_Info_range_x3f(v_val_1508_);
lean_dec(v_val_1508_);
if (lean_obj_tag(v___x_1509_) == 1)
{
lean_object* v_val_1510_; lean_object* v_uri_1511_; lean_object* v_text_1512_; lean_object* v___x_1513_; lean_object* v___y_1515_; 
v_val_1510_ = lean_ctor_get(v___x_1509_, 0);
lean_inc(v_val_1510_);
lean_dec_ref_known(v___x_1509_, 1);
v_uri_1511_ = lean_ctor_get(v_doc_1504_, 0);
v_text_1512_ = lean_ctor_get(v_doc_1504_, 3);
lean_inc_ref(v_text_1512_);
v___x_1513_ = l_Lean_Syntax_Range_toLspRange(v_text_1512_, v_val_1510_);
if (!lean_is_scalar(v_originInfo_x3f_1505_))
{
lean_object* v_val_1525_; lean_object* v___x_1526_; 
v_val_1525_ = lean_ctor_get(v_originInfo_x3f_1505_, 0);
v___x_1526_ = l_Lean_Elab_Info_range_x3f(v_val_1525_);
if (!lean_is_scalar(v___x_1526_))
{
lean_object* v_val_1528_; lean_object* v___x_1530_; uint8_t v_isShared_1531_; uint8_t v_isSharedCheck_1536_; 
v_val_1528_ = lean_ctor_get(v___x_1526_, 0);
v_isSharedCheck_1536_ = !lean_is_exclusive(v___x_1526_);
if (v_isSharedCheck_1536_ == 0)
{
v___x_1530_ = v___x_1526_;
v_isShared_1531_ = v_isSharedCheck_1536_;
goto v_resetjp_1529_;
}
else
{
lean_inc(v_val_1528_);
lean_dec(v___x_1526_);
v___x_1530_ = lean_box(0);
v_isShared_1531_ = v_isSharedCheck_1536_;
goto v_resetjp_1529_;
}
v_resetjp_1529_:
{
lean_object* v___x_1532_; lean_object* v___x_1534_; 
lean_inc_ref(v_text_1512_);
v___x_1532_ = l_Lean_Syntax_Range_toLspRange(v_text_1512_, v_val_1528_);
if (v_isShared_1531_ == 0)
{
lean_ctor_set(v___x_1530_, 0, v___x_1532_);
v___x_1534_ = v___x_1530_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1535_; 
v_reuseFailAlloc_1535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1535_, 0, v___x_1532_);
v___x_1534_ = v_reuseFailAlloc_1535_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
v___y_1515_ = v___x_1534_;
goto v___jp_1514_;
}
}
}
else
{
lean_object* v___x_1527_; 
v___x_1527_ = lean_box(0);
v___y_1515_ = v___x_1527_;
goto v___jp_1514_;
}
}
else
{
lean_object* v___x_1524_; 
v___x_1524_ = lean_box(0);
v___y_1515_ = v___x_1524_;
goto v___jp_1514_;
}
v___jp_1514_:
{
lean_object* v___x_1516_; lean_object* v___x_1517_; uint8_t v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; uint8_t v_tag_1523_; 
lean_inc_ref(v___x_1513_);
lean_inc_ref(v_uri_1511_);
v___x_1516_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1516_, 0, v___y_1515_);
lean_ctor_set(v___x_1516_, 1, v_uri_1511_);
lean_ctor_set(v___x_1516_, 2, v___x_1513_);
lean_ctor_set(v___x_1516_, 3, v___x_1513_);
v___x_1517_ = lean_box(0);
v___x_1518_ = 0;
v___x_1519_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1519_, 0, v___x_1516_);
lean_ctor_set(v___x_1519_, 1, v___x_1517_);
lean_ctor_set_uint8(v___x_1519_, sizeof(void*)*2, v___x_1518_);
v___x_1520_ = lean_unsigned_to_nat(1u);
v___x_1521_ = lean_mk_empty_array_with_capacity(v___x_1520_);
v___x_1522_ = lean_array_push(v___x_1521_, v___x_1519_);
v_tag_1523_ = 0;
struct lean_results_1 _res = {v___x_1522_, v_tag_1523_};
return _res;
}
}
else
{
lean_object* v___x_1537_; uint8_t v_tag_1538_; 
lean_dec(v___x_1509_);
v___x_1537_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1538_ = 0;
struct lean_results_1 _res = {v___x_1537_, v_tag_1538_};
return _res;
}
}
else
{
lean_object* v___x_1539_; uint8_t v_tag_1540_; 
lean_dec(v___y_1506_);
v___x_1539_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1540_ = 0;
struct lean_results_1 _res = {v___x_1539_, v_tag_1540_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromBinder___redArg___boxed(lean_object* v_id_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_){
_start:
{
lean_object* v_res_1544_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromBinder___redArg(v_id_1541_, v_a_1542_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
lean_dec_ref(v_a_1542_);
return v_res_1544_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromBinder(lean_object* v_id_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_, lean_object* v_a_1550_){
_start:
{
return l_Lean_Server_locationLinksFromBinder___redArg(v_id_1545_, v_a_1546_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromBinder___boxed(lean_object* v_id_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_, lean_object* v_a_1559_, lean_object* v_a_1560_){
_start:
{
lean_object* v_res_1561_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromBinder(v_id_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_, v_a_1559_);
v_res_1561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1561_, 0, _res.v0);
}
lean_dec(v_a_1559_);
lean_dec_ref(v_a_1558_);
lean_dec(v_a_1557_);
lean_dec_ref(v_a_1556_);
lean_dec_ref(v_a_1555_);
return v_res_1561_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromImport___redArg(lean_object* v_i_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_){
_start:
{
lean_object* v___y_1598_; lean_object* v___y_1599_; lean_object* v___y_1600_; lean_object* v_stx_1609_; lean_object* v___x_1611_; uint8_t v_isShared_1612_; uint8_t v_isSharedCheck_1693_; 
v_stx_1609_ = lean_ctor_get(v_i_1593_, 1);
v_isSharedCheck_1693_ = !lean_is_exclusive(v_i_1593_);
if (v_isSharedCheck_1693_ == 0)
{
lean_object* v_unused_1694_; 
v_unused_1694_ = lean_ctor_get(v_i_1593_, 0);
lean_dec(v_unused_1694_);
v___x_1611_ = v_i_1593_;
v_isShared_1612_ = v_isSharedCheck_1693_;
goto v_resetjp_1610_;
}
else
{
lean_inc(v_stx_1609_);
lean_dec(v_i_1593_);
v___x_1611_ = lean_box(0);
v_isShared_1612_ = v_isSharedCheck_1693_;
goto v_resetjp_1610_;
}
v___jp_1597_:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; uint8_t v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; uint8_t v_tag_1608_; 
lean_inc_ref_n(v___y_1598_, 2);
v___x_1601_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1601_, 0, v___y_1600_);
lean_ctor_set(v___x_1601_, 1, v___y_1599_);
lean_ctor_set(v___x_1601_, 2, v___y_1598_);
lean_ctor_set(v___x_1601_, 3, v___y_1598_);
v___x_1602_ = lean_box(0);
v___x_1603_ = 0;
v___x_1604_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1604_, 0, v___x_1601_);
lean_ctor_set(v___x_1604_, 1, v___x_1602_);
lean_ctor_set_uint8(v___x_1604_, sizeof(void*)*2, v___x_1603_);
v___x_1605_ = lean_unsigned_to_nat(1u);
v___x_1606_ = lean_mk_empty_array_with_capacity(v___x_1605_);
v___x_1607_ = lean_array_push(v___x_1606_, v___x_1604_);
v_tag_1608_ = 0;
struct lean_results_1 _res = {v___x_1607_, v_tag_1608_};
return _res;
}
v_resetjp_1610_:
{
lean_object* v___x_1613_; uint8_t v___x_1614_; 
v___x_1613_ = ((lean_object*)(l_Lean_Server_locationLinksFromImport___redArg___closed__4));
lean_inc(v_stx_1609_);
v___x_1614_ = l_Lean_Syntax_isOfKind(v_stx_1609_, v___x_1613_);
if (v___x_1614_ == 0)
{
lean_object* v___x_1615_; uint8_t v_tag_1616_; 
lean_del_object(v___x_1611_);
lean_dec(v_stx_1609_);
v___x_1615_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1616_ = 0;
struct lean_results_1 _res = {v___x_1615_, v_tag_1616_};
return _res;
}
else
{
lean_object* v___x_1617_; lean_object* v___y_1619_; lean_object* v___y_1656_; lean_object* v___y_1657_; lean_object* v___y_1670_; lean_object* v___x_1682_; uint8_t v___x_1683_; 
v___x_1617_ = lean_unsigned_to_nat(0u);
v___x_1682_ = l_Lean_Syntax_getArg(v_stx_1609_, v___x_1617_);
v___x_1683_ = l_Lean_Syntax_isNone(v___x_1682_);
if (v___x_1683_ == 0)
{
lean_object* v___x_1684_; uint8_t v___x_1685_; 
v___x_1684_ = lean_unsigned_to_nat(1u);
lean_inc(v___x_1682_);
v___x_1685_ = l_Lean_Syntax_matchesNull(v___x_1682_, v___x_1684_);
if (v___x_1685_ == 0)
{
lean_object* v___x_1686_; uint8_t v_tag_1687_; 
lean_dec(v___x_1682_);
lean_del_object(v___x_1611_);
lean_dec(v_stx_1609_);
v___x_1686_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1687_ = 0;
struct lean_results_1 _res = {v___x_1686_, v_tag_1687_};
return _res;
}
else
{
lean_object* v___x_1688_; lean_object* v___x_1689_; uint8_t v___x_1690_; 
v___x_1688_ = l_Lean_Syntax_getArg(v___x_1682_, v___x_1617_);
lean_dec(v___x_1682_);
v___x_1689_ = ((lean_object*)(l_Lean_Server_locationLinksFromImport___redArg___closed__12));
v___x_1690_ = l_Lean_Syntax_isOfKind(v___x_1688_, v___x_1689_);
if (v___x_1690_ == 0)
{
lean_object* v___x_1691_; uint8_t v_tag_1692_; 
lean_del_object(v___x_1611_);
lean_dec(v_stx_1609_);
v___x_1691_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1692_ = 0;
struct lean_results_1 _res = {v___x_1691_, v_tag_1692_};
return _res;
}
else
{
v___y_1670_ = v_a_1595_;
goto v___jp_1669_;
}
}
}
else
{
lean_dec(v___x_1682_);
v___y_1670_ = v_a_1595_;
goto v___jp_1669_;
}
v___jp_1618_:
{
lean_object* v___x_1620_; lean_object* v___x_1621_; uint8_t v___x_1622_; 
v___x_1620_ = lean_unsigned_to_nat(5u);
v___x_1621_ = l_Lean_Syntax_getArg(v_stx_1609_, v___x_1620_);
v___x_1622_ = l_Lean_Syntax_matchesNull(v___x_1621_, v___x_1617_);
if (v___x_1622_ == 0)
{
lean_object* v___x_1623_; uint8_t v_tag_1624_; 
lean_del_object(v___x_1611_);
lean_dec(v_stx_1609_);
v___x_1623_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1624_ = 0;
struct lean_results_1 _res = {v___x_1623_, v_tag_1624_};
return _res;
}
else
{
lean_object* v_ref_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___y_1629_; uint8_t v___y_1630_; 
v_ref_1625_ = lean_ctor_get(v___y_1619_, 2);
v___x_1626_ = lean_unsigned_to_nat(4u);
v___x_1627_ = l_Lean_Syntax_getArg(v_stx_1609_, v___x_1626_);
lean_dec(v_stx_1609_);
v___x_1628_ = l_Lean_TSyntax_getId(v___x_1627_);
{
struct lean_results_1 _res = l_Lean_Server_documentUriFromModule_x3f(v___x_1628_);
v___y_1629_ = _res.v0;
v___y_1630_ = _res.v1;
}
if (v___y_1630_ == 0)
{
lean_del_object(v___x_1611_);
if (lean_obj_tag(v___y_1629_) == 1)
{
lean_object* v_val_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; 
v_val_1631_ = lean_ctor_get(v___y_1629_, 0);
lean_inc(v_val_1631_);
lean_dec_ref_known(v___y_1629_, 1);
v___x_1632_ = ((lean_object*)(l_Lean_Server_locationLinksFromImport___redArg___closed__6));
v___x_1633_ = l_Lean_Syntax_getRange_x3f(v___x_1627_, v___x_1614_);
lean_dec(v___x_1627_);
if (!lean_is_scalar(v___x_1633_))
{
lean_object* v_doc_1635_; lean_object* v_val_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1645_; 
v_doc_1635_ = lean_ctor_get(v_a_1594_, 0);
v_val_1636_ = lean_ctor_get(v___x_1633_, 0);
v_isSharedCheck_1645_ = !lean_is_exclusive(v___x_1633_);
if (v_isSharedCheck_1645_ == 0)
{
v___x_1638_ = v___x_1633_;
v_isShared_1639_ = v_isSharedCheck_1645_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_val_1636_);
lean_dec(v___x_1633_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1645_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
lean_object* v_text_1640_; lean_object* v___x_1641_; lean_object* v___x_1643_; 
v_text_1640_ = lean_ctor_get(v_doc_1635_, 3);
lean_inc_ref(v_text_1640_);
v___x_1641_ = l_Lean_Syntax_Range_toLspRange(v_text_1640_, v_val_1636_);
if (v_isShared_1639_ == 0)
{
lean_ctor_set(v___x_1638_, 0, v___x_1641_);
v___x_1643_ = v___x_1638_;
goto v_reusejp_1642_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v___x_1641_);
v___x_1643_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1642_;
}
v_reusejp_1642_:
{
v___y_1598_ = v___x_1632_;
v___y_1599_ = v_val_1631_;
v___y_1600_ = v___x_1643_;
goto v___jp_1597_;
}
}
}
else
{
lean_object* v___x_1634_; 
v___x_1634_ = lean_box(0);
v___y_1598_ = v___x_1632_;
v___y_1599_ = v_val_1631_;
v___y_1600_ = v___x_1634_;
goto v___jp_1597_;
}
}
else
{
lean_object* v___x_1646_; uint8_t v_tag_1647_; 
lean_dec(v___y_1629_);
lean_dec(v___x_1627_);
v___x_1646_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1647_ = 0;
struct lean_results_1 _res = {v___x_1646_, v_tag_1647_};
return _res;
}
}
else
{
lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1652_; 
lean_dec(v___x_1627_);
v___x_1648_ = lean_io_error_to_string(v___y_1629_);
v___x_1649_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
v___x_1650_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1649_);
lean_inc(v_ref_1625_);
if (v_isShared_1612_ == 0)
{
lean_ctor_set(v___x_1611_, 1, v___x_1650_);
lean_ctor_set(v___x_1611_, 0, v_ref_1625_);
v___x_1652_ = v___x_1611_;
goto v_reusejp_1651_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v_ref_1625_);
lean_ctor_set(v_reuseFailAlloc_1654_, 1, v___x_1650_);
v___x_1652_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1651_;
}
v_reusejp_1651_:
{
uint8_t v_tag_1653_; 
v_tag_1653_ = 1;
struct lean_results_1 _res = {v___x_1652_, v_tag_1653_};
return _res;
}
}
}
}
v___jp_1655_:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; uint8_t v___x_1660_; 
v___x_1658_ = lean_unsigned_to_nat(3u);
v___x_1659_ = l_Lean_Syntax_getArg(v_stx_1609_, v___x_1658_);
v___x_1660_ = l_Lean_Syntax_isNone(v___x_1659_);
if (v___x_1660_ == 0)
{
uint8_t v___x_1661_; 
lean_inc(v___x_1659_);
v___x_1661_ = l_Lean_Syntax_matchesNull(v___x_1659_, v___y_1656_);
if (v___x_1661_ == 0)
{
lean_object* v___x_1662_; uint8_t v_tag_1663_; 
lean_dec(v___x_1659_);
lean_del_object(v___x_1611_);
lean_dec(v_stx_1609_);
v___x_1662_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1663_ = 0;
struct lean_results_1 _res = {v___x_1662_, v_tag_1663_};
return _res;
}
else
{
lean_object* v___x_1664_; lean_object* v___x_1665_; uint8_t v___x_1666_; 
v___x_1664_ = l_Lean_Syntax_getArg(v___x_1659_, v___x_1617_);
lean_dec(v___x_1659_);
v___x_1665_ = ((lean_object*)(l_Lean_Server_locationLinksFromImport___redArg___closed__8));
v___x_1666_ = l_Lean_Syntax_isOfKind(v___x_1664_, v___x_1665_);
if (v___x_1666_ == 0)
{
lean_object* v___x_1667_; uint8_t v_tag_1668_; 
lean_del_object(v___x_1611_);
lean_dec(v_stx_1609_);
v___x_1667_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1668_ = 0;
struct lean_results_1 _res = {v___x_1667_, v_tag_1668_};
return _res;
}
else
{
v___y_1619_ = v___y_1657_;
goto v___jp_1618_;
}
}
}
else
{
lean_dec(v___x_1659_);
v___y_1619_ = v___y_1657_;
goto v___jp_1618_;
}
}
v___jp_1669_:
{
lean_object* v___x_1671_; lean_object* v___x_1672_; uint8_t v___x_1673_; 
v___x_1671_ = lean_unsigned_to_nat(1u);
v___x_1672_ = l_Lean_Syntax_getArg(v_stx_1609_, v___x_1671_);
v___x_1673_ = l_Lean_Syntax_isNone(v___x_1672_);
if (v___x_1673_ == 0)
{
uint8_t v___x_1674_; 
lean_inc(v___x_1672_);
v___x_1674_ = l_Lean_Syntax_matchesNull(v___x_1672_, v___x_1671_);
if (v___x_1674_ == 0)
{
lean_object* v___x_1675_; uint8_t v_tag_1676_; 
lean_dec(v___x_1672_);
lean_del_object(v___x_1611_);
lean_dec(v_stx_1609_);
v___x_1675_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1676_ = 0;
struct lean_results_1 _res = {v___x_1675_, v_tag_1676_};
return _res;
}
else
{
lean_object* v___x_1677_; lean_object* v___x_1678_; uint8_t v___x_1679_; 
v___x_1677_ = l_Lean_Syntax_getArg(v___x_1672_, v___x_1617_);
lean_dec(v___x_1672_);
v___x_1678_ = ((lean_object*)(l_Lean_Server_locationLinksFromImport___redArg___closed__10));
v___x_1679_ = l_Lean_Syntax_isOfKind(v___x_1677_, v___x_1678_);
if (v___x_1679_ == 0)
{
lean_object* v___x_1680_; uint8_t v_tag_1681_; 
lean_del_object(v___x_1611_);
lean_dec(v_stx_1609_);
v___x_1680_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1681_ = 0;
struct lean_results_1 _res = {v___x_1680_, v_tag_1681_};
return _res;
}
else
{
v___y_1656_ = v___x_1671_;
v___y_1657_ = v___y_1670_;
goto v___jp_1655_;
}
}
}
else
{
lean_dec(v___x_1672_);
v___y_1656_ = v___x_1671_;
v___y_1657_ = v___y_1670_;
goto v___jp_1655_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromImport___redArg___boxed(lean_object* v_i_1695_, lean_object* v_a_1696_, lean_object* v_a_1697_, lean_object* v_a_1698_){
_start:
{
lean_object* v_res_1699_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromImport___redArg(v_i_1695_, v_a_1696_, v_a_1697_);
v_res_1699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1699_, 0, _res.v0);
}
lean_dec_ref(v_a_1697_);
lean_dec_ref(v_a_1696_);
return v_res_1699_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromImport(lean_object* v_i_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_){
_start:
{
return l_Lean_Server_locationLinksFromImport___redArg(v_i_1700_, v_a_1701_, v_a_1704_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromImport___boxed(lean_object* v_i_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_){
_start:
{
lean_object* v_res_1716_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromImport(v_i_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_);
v_res_1716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1716_, 0, _res.v0);
}
lean_dec(v_a_1714_);
lean_dec_ref(v_a_1713_);
lean_dec(v_a_1712_);
lean_dec_ref(v_a_1711_);
lean_dec_ref(v_a_1710_);
return v_res_1716_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg(lean_object* v_a_1736_, lean_object* v_a_1737_){
_start:
{
lean_object* v___x_1739_; lean_object* v_originInfo_x3f_1743_; 
v___x_1739_ = lean_st_ref_get(v_a_1737_);
v_originInfo_x3f_1743_ = lean_ctor_get(v_a_1736_, 2);
if (lean_obj_tag(v_originInfo_x3f_1743_) == 1)
{
uint8_t v_kind_1744_; lean_object* v_val_1745_; lean_object* v___x_1746_; 
v_kind_1744_ = lean_ctor_get_uint8(v_a_1736_, sizeof(void*)*4);
v_val_1745_ = lean_ctor_get(v_originInfo_x3f_1743_, 0);
lean_inc(v_val_1745_);
v___x_1746_ = l_Lean_Elab_Info_toElabInfo_x3f(v_val_1745_);
if (lean_obj_tag(v___x_1746_) == 1)
{
lean_object* v_val_1747_; lean_object* v_elaborator_1748_; lean_object* v_stx_1749_; lean_object* v___x_1750_; uint8_t v___x_1751_; 
v_val_1747_ = lean_ctor_get(v___x_1746_, 0);
lean_inc(v_val_1747_);
lean_dec_ref_known(v___x_1746_, 1);
v_elaborator_1748_ = lean_ctor_get(v_val_1747_, 0);
lean_inc(v_elaborator_1748_);
v_stx_1749_ = lean_ctor_get(v_val_1747_, 1);
lean_inc(v_stx_1749_);
lean_dec(v_val_1747_);
v___x_1750_ = ((lean_object*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__2));
v___x_1751_ = lean_name_eq(v_elaborator_1748_, v___x_1750_);
if (v___x_1751_ == 0)
{
lean_object* v___x_1752_; uint8_t v___x_1753_; 
v___x_1752_ = ((lean_object*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__6));
v___x_1753_ = lean_name_eq(v_elaborator_1748_, v___x_1752_);
if (v___x_1753_ == 0)
{
lean_object* v___x_1754_; uint8_t v___x_1755_; 
v___x_1754_ = ((lean_object*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__8));
v___x_1755_ = lean_name_eq(v_elaborator_1748_, v___x_1754_);
if (v___x_1755_ == 0)
{
lean_object* v_env_1756_; uint8_t v___x_1757_; lean_object* v_names_1759_; lean_object* v___x_1768_; uint8_t v___x_1769_; 
v_env_1756_ = lean_ctor_get(v___x_1739_, 0);
lean_inc_ref(v_env_1756_);
lean_dec(v___x_1739_);
v___x_1757_ = 1;
v___x_1768_ = ((lean_object*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__0));
v___x_1769_ = l_Lean_Environment_contains(v_env_1756_, v_elaborator_1748_, v___x_1757_);
if (v___x_1769_ == 0)
{
lean_dec(v_elaborator_1748_);
v_names_1759_ = v___x_1768_;
goto v___jp_1758_;
}
else
{
lean_object* v___x_1770_; 
v___x_1770_ = lean_array_push(v___x_1768_, v_elaborator_1748_);
v_names_1759_ = v___x_1770_;
goto v___jp_1758_;
}
v___jp_1758_:
{
uint8_t v___x_1760_; uint8_t v___x_1761_; 
v___x_1760_ = 0;
v___x_1761_ = l_Lean_Server_instBEqGoToKind_beq(v_kind_1744_, v___x_1760_);
if (v___x_1761_ == 0)
{
uint8_t v_tag_1762_; 
lean_dec_ref(v_env_1756_);
lean_dec(v_stx_1749_);
v_tag_1762_ = 0;
struct lean_results_1 _res = {v_names_1759_, v_tag_1762_};
return _res;
}
else
{
lean_object* v___x_1763_; uint8_t v___x_1764_; 
v___x_1763_ = l_Lean_Syntax_getKind(v_stx_1749_);
v___x_1764_ = l_Lean_Environment_contains(v_env_1756_, v___x_1763_, v___x_1757_);
lean_dec_ref(v_env_1756_);
if (v___x_1764_ == 0)
{
uint8_t v_tag_1765_; 
lean_dec(v___x_1763_);
v_tag_1765_ = 0;
struct lean_results_1 _res = {v_names_1759_, v_tag_1765_};
return _res;
}
else
{
lean_object* v___x_1766_; uint8_t v_tag_1767_; 
v___x_1766_ = lean_array_push(v_names_1759_, v___x_1763_);
v_tag_1767_ = 0;
struct lean_results_1 _res = {v___x_1766_, v_tag_1767_};
return _res;
}
}
}
}
else
{
lean_dec(v_stx_1749_);
lean_dec(v_elaborator_1748_);
lean_dec(v___x_1739_);
goto v___jp_1740_;
}
}
else
{
lean_dec(v_stx_1749_);
lean_dec(v_elaborator_1748_);
lean_dec(v___x_1739_);
goto v___jp_1740_;
}
}
else
{
lean_object* v___x_1771_; uint8_t v_tag_1772_; 
lean_dec(v_stx_1749_);
lean_dec(v_elaborator_1748_);
lean_dec(v___x_1739_);
v___x_1771_ = ((lean_object*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__0));
v_tag_1772_ = 0;
struct lean_results_1 _res = {v___x_1771_, v_tag_1772_};
return _res;
}
}
else
{
lean_object* v___x_1773_; uint8_t v_tag_1774_; 
lean_dec(v___x_1746_);
lean_dec(v___x_1739_);
v___x_1773_ = ((lean_object*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__0));
v_tag_1774_ = 0;
struct lean_results_1 _res = {v___x_1773_, v_tag_1774_};
return _res;
}
}
else
{
lean_object* v___x_1775_; uint8_t v_tag_1776_; 
lean_dec(v___x_1739_);
v___x_1775_ = ((lean_object*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__0));
v_tag_1776_ = 0;
struct lean_results_1 _res = {v___x_1775_, v_tag_1776_};
return _res;
}
v___jp_1740_:
{
lean_object* v___x_1741_; uint8_t v_tag_1742_; 
v___x_1741_ = ((lean_object*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__0));
v_tag_1742_ = 0;
struct lean_results_1 _res = {v___x_1741_, v_tag_1742_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___boxed(lean_object* v_a_1777_, lean_object* v_a_1778_, lean_object* v_a_1779_){
_start:
{
lean_object* v_res_1780_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg(v_a_1777_, v_a_1778_);
v_res_1780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1780_, 0, _res.v0);
}
lean_dec(v_a_1778_);
lean_dec_ref(v_a_1777_);
return v_res_1780_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames(lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_){
_start:
{
return l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg(v_a_1781_, v_a_1785_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___boxed(lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_){
_start:
{
lean_object* v_res_1795_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames(v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_, v_a_1793_);
v_res_1795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1795_, 0, _res.v0);
}
lean_dec(v_a_1793_);
lean_dec_ref(v_a_1792_);
lean_dec(v_a_1791_);
lean_dec_ref(v_a_1790_);
lean_dec_ref(v_a_1789_);
return v_res_1795_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksDefault_spec__0(lean_object* v_as_1796_, size_t v_sz_1797_, size_t v_i_1798_, lean_object* v_b_1799_, lean_object* v___y_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_){
_start:
{
uint8_t v___x_1806_; 
v___x_1806_ = lean_usize_dec_lt(v_i_1798_, v_sz_1797_);
if (v___x_1806_ == 0)
{
uint8_t v_tag_1807_; 
v_tag_1807_ = 0;
struct lean_results_1 _res = {v_b_1799_, v_tag_1807_};
return _res;
}
else
{
lean_object* v_a_1808_; lean_object* v___y_1809_; uint8_t v___y_1810_; 
v_a_1808_ = lean_array_uget_borrowed(v_as_1796_, v_i_1798_);
lean_inc(v_a_1808_);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromDecl(v_a_1808_, v___y_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_);
v___y_1809_ = _res.v0;
v___y_1810_ = _res.v1;
}
if (v___y_1810_ == 0)
{
lean_object* v___x_1811_; size_t v___x_1812_; size_t v___x_1813_; 
v___x_1811_ = l_Array_append___redArg(v_b_1799_, v___y_1809_);
lean_dec(v___y_1809_);
v___x_1812_ = ((size_t)1ULL);
v___x_1813_ = lean_usize_add(v_i_1798_, v___x_1812_);
v_i_1798_ = v___x_1813_;
v_b_1799_ = v___x_1811_;
goto _start;
}
else
{
lean_dec_ref(v_b_1799_);
struct lean_results_1 _res = {v___y_1809_, v___y_1810_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksDefault_spec__0___boxed(lean_object* v_as_1816_, lean_object* v_sz_1817_, lean_object* v_i_1818_, lean_object* v_b_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_){
_start:
{
size_t v_sz_boxed_1826_; size_t v_i_boxed_1827_; lean_object* v_res_1828_; 
v_sz_boxed_1826_ = lean_unbox_usize(v_sz_1817_);
lean_dec(v_sz_1817_);
v_i_boxed_1827_ = lean_unbox_usize(v_i_1818_);
lean_dec(v_i_1818_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksDefault_spec__0(v_as_1816_, v_sz_boxed_1826_, v_i_boxed_1827_, v_b_1819_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_);
v_res_1828_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1828_, 0, _res.v0);
}
lean_dec(v___y_1824_);
lean_dec_ref(v___y_1823_);
lean_dec(v___y_1822_);
lean_dec_ref(v___y_1821_);
lean_dec_ref(v___y_1820_);
lean_dec_ref(v_as_1816_);
return v_res_1828_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_locationLinksDefault_spec__1(size_t v_sz_1829_, size_t v_i_1830_, lean_object* v_bs_1831_){
_start:
{
uint8_t v___x_1832_; 
v___x_1832_ = lean_usize_dec_lt(v_i_1830_, v_sz_1829_);
if (v___x_1832_ == 0)
{
return v_bs_1831_;
}
else
{
lean_object* v_v_1833_; lean_object* v_toLocationLink_1834_; lean_object* v_ident_x3f_1835_; lean_object* v___x_1837_; uint8_t v_isShared_1838_; uint8_t v_isSharedCheck_1848_; 
v_v_1833_ = lean_array_uget(v_bs_1831_, v_i_1830_);
v_toLocationLink_1834_ = lean_ctor_get(v_v_1833_, 0);
v_ident_x3f_1835_ = lean_ctor_get(v_v_1833_, 1);
v_isSharedCheck_1848_ = !lean_is_exclusive(v_v_1833_);
if (v_isSharedCheck_1848_ == 0)
{
v___x_1837_ = v_v_1833_;
v_isShared_1838_ = v_isSharedCheck_1848_;
goto v_resetjp_1836_;
}
else
{
lean_inc(v_ident_x3f_1835_);
lean_inc(v_toLocationLink_1834_);
lean_dec(v_v_1833_);
v___x_1837_ = lean_box(0);
v_isShared_1838_ = v_isSharedCheck_1848_;
goto v_resetjp_1836_;
}
v_resetjp_1836_:
{
lean_object* v___x_1839_; lean_object* v_bs_x27_1840_; lean_object* v___x_1842_; 
v___x_1839_ = lean_unsigned_to_nat(0u);
v_bs_x27_1840_ = lean_array_uset(v_bs_1831_, v_i_1830_, v___x_1839_);
if (v_isShared_1838_ == 0)
{
v___x_1842_ = v___x_1837_;
goto v_reusejp_1841_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v_toLocationLink_1834_);
lean_ctor_set(v_reuseFailAlloc_1847_, 1, v_ident_x3f_1835_);
v___x_1842_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1841_;
}
v_reusejp_1841_:
{
size_t v___x_1843_; size_t v___x_1844_; lean_object* v___x_1845_; 
lean_ctor_set_uint8(v___x_1842_, sizeof(void*)*2, v___x_1832_);
v___x_1843_ = ((size_t)1ULL);
v___x_1844_ = lean_usize_add(v_i_1830_, v___x_1843_);
v___x_1845_ = lean_array_uset(v_bs_x27_1840_, v_i_1830_, v___x_1842_);
v_i_1830_ = v___x_1844_;
v_bs_1831_ = v___x_1845_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_locationLinksDefault_spec__1___boxed(lean_object* v_sz_1849_, lean_object* v_i_1850_, lean_object* v_bs_1851_){
_start:
{
size_t v_sz_boxed_1852_; size_t v_i_boxed_1853_; lean_object* v_res_1854_; 
v_sz_boxed_1852_ = lean_unbox_usize(v_sz_1849_);
lean_dec(v_sz_1849_);
v_i_boxed_1853_ = lean_unbox_usize(v_i_1850_);
lean_dec(v_i_1850_);
v_res_1854_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_locationLinksDefault_spec__1(v_sz_boxed_1852_, v_i_boxed_1853_, v_bs_1851_);
return v_res_1854_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksDefault(lean_object* v_a_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_){
_start:
{
lean_object* v___y_1861_; uint8_t v___y_1862_; lean_object* v___x_1863_; size_t v_sz_1864_; size_t v___x_1865_; lean_object* v___y_1866_; uint8_t v___y_1867_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg(v_a_1855_, v_a_1859_);
v___y_1861_ = _res.v0;
v___y_1862_ = _res.v1;
}
v___x_1863_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_sz_1864_ = lean_array_size(v___y_1861_);
v___x_1865_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksDefault_spec__0(v___y_1861_, v_sz_1864_, v___x_1865_, v___x_1863_, v_a_1855_, v_a_1856_, v_a_1857_, v_a_1858_, v_a_1859_);
v___y_1866_ = _res.v0;
v___y_1867_ = _res.v1;
}
lean_dec(v___y_1861_);
if (v___y_1867_ == 0)
{
size_t v_sz_1868_; lean_object* v___x_1869_; uint8_t v_tag_1870_; 
v_sz_1868_ = lean_array_size(v___y_1866_);
v___x_1869_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Server_locationLinksDefault_spec__1(v_sz_1868_, v___x_1865_, v___y_1866_);
v_tag_1870_ = 0;
struct lean_results_1 _res = {v___x_1869_, v_tag_1870_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1866_, v___y_1867_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksDefault___boxed(lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_){
_start:
{
lean_object* v_res_1877_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksDefault(v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_);
v_res_1877_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1877_, 0, _res.v0);
}
lean_dec(v_a_1875_);
lean_dec_ref(v_a_1874_);
lean_dec(v_a_1873_);
lean_dec_ref(v_a_1872_);
lean_dec_ref(v_a_1871_);
return v_res_1877_;
}
}
static lean_object* _init_l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1878_ = lean_box(1);
v___x_1879_ = lean_thunk_pure(v___x_1878_);
return v___x_1879_;
}
}
static lean_object* _init_l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; 
v___x_1880_ = lean_obj_once(&l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__0, &l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__0_once, _init_l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__0);
v___x_1881_ = lean_box(0);
v___x_1882_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1882_, 0, v___x_1881_);
lean_ctor_set(v___x_1882_, 1, v___x_1880_);
return v___x_1882_;
}
}
static lean_object* _init_l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1883_; lean_object* v___x_1884_; 
v___x_1883_ = lean_obj_once(&l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__1, &l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__1_once, _init_l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__1);
v___x_1884_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_1883_);
return v___x_1884_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg(lean_object* v_name_1885_, lean_object* v___y_1886_){
_start:
{
lean_object* v___x_1888_; lean_object* v_env_1889_; lean_object* v___x_1890_; lean_object* v_toEnvExtension_1891_; lean_object* v_asyncMode_1892_; lean_object* v___x_1893_; uint8_t v___x_1894_; lean_object* v___x_1895_; lean_object* v___x_1896_; lean_object* v_state_1897_; lean_object* v_snd_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; uint8_t v_tag_1901_; 
v___x_1888_ = lean_st_ref_get(v___y_1886_);
v_env_1889_ = lean_ctor_get(v___x_1888_, 0);
lean_inc_ref(v_env_1889_);
lean_dec(v___x_1888_);
v___x_1890_ = l_Lean_errorExplanationExt;
v_toEnvExtension_1891_ = lean_ctor_get(v___x_1890_, 0);
v_asyncMode_1892_ = lean_ctor_get(v_toEnvExtension_1891_, 2);
v___x_1893_ = lean_box(0);
v___x_1894_ = 0;
v___x_1895_ = lean_obj_once(&l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__2, &l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__2_once, _init_l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___closed__2);
v___x_1896_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_1895_, v_toEnvExtension_1891_, v_env_1889_, v_asyncMode_1892_, v___x_1893_, v___x_1894_);
lean_dec_ref(v_env_1889_);
v_state_1897_ = lean_ctor_get(v___x_1896_, 1);
lean_inc(v_state_1897_);
lean_dec(v___x_1896_);
v_snd_1898_ = lean_ctor_get(v_state_1897_, 1);
lean_inc(v_snd_1898_);
lean_dec(v_state_1897_);
v___x_1899_ = lean_thunk_get_own(v_snd_1898_);
lean_dec(v_snd_1898_);
v___x_1900_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v___x_1899_, v_name_1885_);
lean_dec(v___x_1899_);
v_tag_1901_ = 0;
struct lean_results_1 _res = {v___x_1900_, v_tag_1901_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg___boxed(lean_object* v_name_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v_res_1905_; 
{
struct lean_results_1 _res = l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg(v_name_1902_, v___y_1903_);
v_res_1905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1905_, 0, _res.v0);
}
lean_dec(v___y_1903_);
lean_dec(v_name_1902_);
return v_res_1905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0(lean_object* v_name_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
return l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg(v_name_1906_, v___y_1911_);
}
}
LEAN_EXPORT lean_object* l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___boxed(lean_object* v_name_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_){
_start:
{
lean_object* v_res_1922_; 
{
struct lean_results_1 _res = l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0(v_name_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_);
v_res_1922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1922_, 0, _res.v0);
}
lean_dec(v___y_1920_);
lean_dec_ref(v___y_1919_);
lean_dec(v___y_1918_);
lean_dec_ref(v___y_1917_);
lean_dec_ref(v___y_1916_);
lean_dec(v_name_1915_);
return v_res_1922_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromErrorNameInfo(lean_object* v_eni_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_){
_start:
{
lean_object* v_stx_1930_; lean_object* v_errorName_1931_; lean_object* v___y_1932_; uint8_t v___y_1933_; 
v_stx_1930_ = lean_ctor_get(v_eni_1923_, 0);
v_errorName_1931_ = lean_ctor_get(v_eni_1923_, 1);
{
struct lean_results_1 _res = l_Lean_getErrorExplanation_x3f___at___00Lean_Server_locationLinksFromErrorNameInfo_spec__0___redArg(v_errorName_1931_, v_a_1928_);
v___y_1932_ = _res.v0;
v___y_1933_ = _res.v1;
}
if (lean_obj_tag(v___y_1932_) == 1)
{
lean_object* v_val_1934_; lean_object* v___x_1936_; uint8_t v_isShared_1937_; uint8_t v_isSharedCheck_1994_; 
v_val_1934_ = lean_ctor_get(v___y_1932_, 0);
v_isSharedCheck_1994_ = !lean_is_exclusive(v___y_1932_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1936_ = v___y_1932_;
v_isShared_1937_ = v_isSharedCheck_1994_;
goto v_resetjp_1935_;
}
else
{
lean_inc(v_val_1934_);
lean_dec(v___y_1932_);
v___x_1936_ = lean_box(0);
v_isShared_1937_ = v_isSharedCheck_1994_;
goto v_resetjp_1935_;
}
v_resetjp_1935_:
{
lean_object* v_declLoc_x3f_1938_; 
v_declLoc_x3f_1938_ = lean_ctor_get(v_val_1934_, 2);
lean_inc(v_declLoc_x3f_1938_);
lean_dec(v_val_1934_);
if (lean_obj_tag(v_declLoc_x3f_1938_) == 1)
{
lean_object* v_val_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1991_; 
v_val_1939_ = lean_ctor_get(v_declLoc_x3f_1938_, 0);
v_isSharedCheck_1991_ = !lean_is_exclusive(v_declLoc_x3f_1938_);
if (v_isSharedCheck_1991_ == 0)
{
v___x_1941_ = v_declLoc_x3f_1938_;
v_isShared_1942_ = v_isSharedCheck_1991_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_val_1939_);
lean_dec(v_declLoc_x3f_1938_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1991_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v_module_1943_; lean_object* v_range_1944_; lean_object* v___x_1946_; uint8_t v_isShared_1947_; uint8_t v_isSharedCheck_1990_; 
v_module_1943_ = lean_ctor_get(v_val_1939_, 0);
v_range_1944_ = lean_ctor_get(v_val_1939_, 1);
v_isSharedCheck_1990_ = !lean_is_exclusive(v_val_1939_);
if (v_isSharedCheck_1990_ == 0)
{
v___x_1946_ = v_val_1939_;
v_isShared_1947_ = v_isSharedCheck_1990_;
goto v_resetjp_1945_;
}
else
{
lean_inc(v_range_1944_);
lean_inc(v_module_1943_);
lean_dec(v_val_1939_);
v___x_1946_ = lean_box(0);
v_isShared_1947_ = v_isSharedCheck_1990_;
goto v_resetjp_1945_;
}
v_resetjp_1945_:
{
lean_object* v_ref_1948_; lean_object* v___y_1949_; uint8_t v___y_1950_; 
v_ref_1948_ = lean_ctor_get(v_a_1927_, 2);
{
struct lean_results_1 _res = l_Lean_Server_documentUriFromModule_x3f(v_module_1943_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
if (v___y_1950_ == 0)
{
lean_del_object(v___x_1946_);
lean_del_object(v___x_1941_);
lean_del_object(v___x_1936_);
if (lean_obj_tag(v___y_1949_) == 1)
{
lean_object* v_val_1951_; lean_object* v___x_1952_; lean_object* v___y_1954_; uint8_t v___x_1963_; lean_object* v___x_1964_; 
v_val_1951_ = lean_ctor_get(v___y_1949_, 0);
lean_inc(v_val_1951_);
lean_dec_ref_known(v___y_1949_, 1);
v___x_1952_ = l_Lean_DeclarationRange_toLspRange(v_range_1944_);
v___x_1963_ = 1;
v___x_1964_ = l_Lean_Syntax_getRange_x3f(v_stx_1930_, v___x_1963_);
if (!lean_is_scalar(v___x_1964_))
{
lean_object* v_doc_1966_; lean_object* v_val_1967_; lean_object* v___x_1969_; uint8_t v_isShared_1970_; uint8_t v_isSharedCheck_1976_; 
v_doc_1966_ = lean_ctor_get(v_a_1924_, 0);
v_val_1967_ = lean_ctor_get(v___x_1964_, 0);
v_isSharedCheck_1976_ = !lean_is_exclusive(v___x_1964_);
if (v_isSharedCheck_1976_ == 0)
{
v___x_1969_ = v___x_1964_;
v_isShared_1970_ = v_isSharedCheck_1976_;
goto v_resetjp_1968_;
}
else
{
lean_inc(v_val_1967_);
lean_dec(v___x_1964_);
v___x_1969_ = lean_box(0);
v_isShared_1970_ = v_isSharedCheck_1976_;
goto v_resetjp_1968_;
}
v_resetjp_1968_:
{
lean_object* v_text_1971_; lean_object* v___x_1972_; lean_object* v___x_1974_; 
v_text_1971_ = lean_ctor_get(v_doc_1966_, 3);
lean_inc_ref(v_text_1971_);
v___x_1972_ = l_Lean_Syntax_Range_toLspRange(v_text_1971_, v_val_1967_);
if (v_isShared_1970_ == 0)
{
lean_ctor_set(v___x_1969_, 0, v___x_1972_);
v___x_1974_ = v___x_1969_;
goto v_reusejp_1973_;
}
else
{
lean_object* v_reuseFailAlloc_1975_; 
v_reuseFailAlloc_1975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1975_, 0, v___x_1972_);
v___x_1974_ = v_reuseFailAlloc_1975_;
goto v_reusejp_1973_;
}
v_reusejp_1973_:
{
v___y_1954_ = v___x_1974_;
goto v___jp_1953_;
}
}
}
else
{
lean_object* v___x_1965_; 
v___x_1965_ = lean_box(0);
v___y_1954_ = v___x_1965_;
goto v___jp_1953_;
}
v___jp_1953_:
{
lean_object* v___x_1955_; lean_object* v___x_1956_; uint8_t v___x_1957_; lean_object* v___x_1958_; lean_object* v___x_1959_; lean_object* v___x_1960_; lean_object* v___x_1961_; uint8_t v_tag_1962_; 
lean_inc_ref(v___x_1952_);
v___x_1955_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1955_, 0, v___y_1954_);
lean_ctor_set(v___x_1955_, 1, v_val_1951_);
lean_ctor_set(v___x_1955_, 2, v___x_1952_);
lean_ctor_set(v___x_1955_, 3, v___x_1952_);
v___x_1956_ = lean_box(0);
v___x_1957_ = 0;
v___x_1958_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1958_, 0, v___x_1955_);
lean_ctor_set(v___x_1958_, 1, v___x_1956_);
lean_ctor_set_uint8(v___x_1958_, sizeof(void*)*2, v___x_1957_);
v___x_1959_ = lean_unsigned_to_nat(1u);
v___x_1960_ = lean_mk_empty_array_with_capacity(v___x_1959_);
v___x_1961_ = lean_array_push(v___x_1960_, v___x_1958_);
v_tag_1962_ = 0;
struct lean_results_1 _res = {v___x_1961_, v_tag_1962_};
return _res;
}
}
else
{
lean_object* v___x_1977_; uint8_t v_tag_1978_; 
lean_dec(v___y_1949_);
lean_dec_ref(v_range_1944_);
v___x_1977_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1978_ = 0;
struct lean_results_1 _res = {v___x_1977_, v_tag_1978_};
return _res;
}
}
else
{
lean_object* v___x_1979_; lean_object* v___x_1981_; 
lean_dec_ref(v_range_1944_);
v___x_1979_ = lean_io_error_to_string(v___y_1949_);
if (v_isShared_1942_ == 0)
{
lean_ctor_set_tag(v___x_1941_, 3);
lean_ctor_set(v___x_1941_, 0, v___x_1979_);
v___x_1981_ = v___x_1941_;
goto v_reusejp_1980_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v___x_1979_);
v___x_1981_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1980_;
}
v_reusejp_1980_:
{
lean_object* v___x_1983_; 
if (v_isShared_1937_ == 0)
{
lean_ctor_set_tag(v___x_1936_, 0);
lean_ctor_set(v___x_1936_, 0, v___x_1981_);
v___x_1983_ = v___x_1936_;
goto v_reusejp_1982_;
}
else
{
lean_object* v_reuseFailAlloc_1988_; 
v_reuseFailAlloc_1988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1988_, 0, v___x_1981_);
v___x_1983_ = v_reuseFailAlloc_1988_;
goto v_reusejp_1982_;
}
v_reusejp_1982_:
{
lean_object* v___x_1985_; 
lean_inc(v_ref_1948_);
if (v_isShared_1947_ == 0)
{
lean_ctor_set(v___x_1946_, 1, v___x_1983_);
lean_ctor_set(v___x_1946_, 0, v_ref_1948_);
v___x_1985_ = v___x_1946_;
goto v_reusejp_1984_;
}
else
{
lean_object* v_reuseFailAlloc_1987_; 
v_reuseFailAlloc_1987_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1987_, 0, v_ref_1948_);
lean_ctor_set(v_reuseFailAlloc_1987_, 1, v___x_1983_);
v___x_1985_ = v_reuseFailAlloc_1987_;
goto v_reusejp_1984_;
}
v_reusejp_1984_:
{
uint8_t v_tag_1986_; 
v_tag_1986_ = 1;
struct lean_results_1 _res = {v___x_1985_, v_tag_1986_};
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
lean_object* v___x_1992_; uint8_t v_tag_1993_; 
lean_dec(v_declLoc_x3f_1938_);
lean_del_object(v___x_1936_);
v___x_1992_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1993_ = 0;
struct lean_results_1 _res = {v___x_1992_, v_tag_1993_};
return _res;
}
}
}
else
{
lean_object* v___x_1995_; uint8_t v_tag_1996_; 
lean_dec(v___y_1932_);
v___x_1995_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_1996_ = 0;
struct lean_results_1 _res = {v___x_1995_, v_tag_1996_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromErrorNameInfo___boxed(lean_object* v_eni_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_){
_start:
{
lean_object* v_res_2004_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromErrorNameInfo(v_eni_1997_, v_a_1998_, v_a_1999_, v_a_2000_, v_a_2001_, v_a_2002_);
v_res_2004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2004_, 0, _res.v0);
}
lean_dec(v_a_2002_);
lean_dec_ref(v_a_2001_);
lean_dec(v_a_2000_);
lean_dec_ref(v_a_1999_);
lean_dec_ref(v_a_1998_);
lean_dec_ref(v_eni_1997_);
return v_res_2004_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___redArg(lean_object* v_e_2005_, lean_object* v_a_2006_){
_start:
{
switch(lean_ptr_tag(v_e_2005_))
{
case 4:
{
lean_object* v_declName_2008_; lean_object* v___y_2009_; uint8_t v___y_2010_; 
v_declName_2008_ = lean_ctor_get(v_e_2005_, 0);
lean_inc(v_declName_2008_);
lean_dec_ref_known(v_e_2005_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_isInstance___redArg(v_declName_2008_, v_a_2006_);
v___y_2009_ = _res.v0;
v___y_2010_ = _res.v1;
}
if (v___y_2010_ == 0)
{
uint8_t v___x_2011_; 
v___x_2011_ = lean_unbox(v___y_2009_);
lean_dec(v___y_2009_);
if (v___x_2011_ == 0)
{
lean_object* v___x_2012_; uint8_t v_tag_2013_; 
lean_dec(v_declName_2008_);
v___x_2012_ = ((lean_object*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__0));
v_tag_2013_ = 0;
struct lean_results_1 _res = {v___x_2012_, v_tag_2013_};
return _res;
}
else
{
lean_object* v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; uint8_t v_tag_2017_; 
v___x_2014_ = lean_unsigned_to_nat(1u);
v___x_2015_ = lean_mk_empty_array_with_capacity(v___x_2014_);
v___x_2016_ = lean_array_push(v___x_2015_, v_declName_2008_);
v_tag_2017_ = 0;
struct lean_results_1 _res = {v___x_2016_, v_tag_2017_};
return _res;
}
}
else
{
uint8_t v_tag_2018_; 
lean_dec(v_declName_2008_);
v_tag_2018_ = 1;
struct lean_results_1 _res = {v___y_2009_, v_tag_2018_};
return _res;
}
}
case 5:
{
lean_object* v_fn_2019_; lean_object* v_arg_2020_; lean_object* v___y_2021_; uint8_t v___y_2022_; 
v_fn_2019_ = lean_ctor_get(v_e_2005_, 0);
lean_inc_ref(v_fn_2019_);
v_arg_2020_ = lean_ctor_get(v_e_2005_, 1);
lean_inc_ref(v_arg_2020_);
lean_dec_ref_known(v_e_2005_, 2);
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___redArg(v_fn_2019_, v_a_2006_);
v___y_2021_ = _res.v0;
v___y_2022_ = _res.v1;
}
if (v___y_2022_ == 0)
{
lean_object* v___y_2023_; uint8_t v___y_2024_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___redArg(v_arg_2020_, v_a_2006_);
v___y_2023_ = _res.v0;
v___y_2024_ = _res.v1;
}
if (v___y_2024_ == 0)
{
lean_object* v___x_2025_; uint8_t v_tag_2026_; 
v___x_2025_ = l_Array_append___redArg(v___y_2023_, v___y_2021_);
lean_dec(v___y_2021_);
v_tag_2026_ = 0;
struct lean_results_1 _res = {v___x_2025_, v_tag_2026_};
return _res;
}
else
{
lean_dec(v___y_2021_);
struct lean_results_1 _res = {v___y_2023_, v___y_2024_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_2020_);
struct lean_results_1 _res = {v___y_2021_, v___y_2022_};
return _res;
}
}
case 10:
{
lean_object* v_expr_2027_; 
v_expr_2027_ = lean_ctor_get(v_e_2005_, 1);
lean_inc_ref(v_expr_2027_);
lean_dec_ref_known(v_e_2005_, 2);
v_e_2005_ = v_expr_2027_;
goto _start;
}
default: 
{
lean_object* v___x_2030_; uint8_t v_tag_2031_; 
lean_dec_ref(v_e_2005_);
v___x_2030_ = ((lean_object*)(l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksDefault_defaultDeclNames___redArg___closed__0));
v_tag_2031_ = 0;
struct lean_results_1 _res = {v___x_2030_, v_tag_2031_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___redArg___boxed(lean_object* v_e_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_){
_start:
{
lean_object* v_res_2035_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___redArg(v_e_2032_, v_a_2033_);
v_res_2035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2035_, 0, _res.v0);
}
lean_dec(v_a_2033_);
return v_res_2035_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances(lean_object* v_e_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_){
_start:
{
return l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___redArg(v_e_2036_, v_a_2041_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___boxed(lean_object* v_e_2045_, lean_object* v_a_2046_, lean_object* v_a_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_, lean_object* v_a_2050_, lean_object* v_a_2051_){
_start:
{
lean_object* v_res_2052_; 
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances(v_e_2045_, v_a_2046_, v_a_2047_, v_a_2048_, v_a_2049_, v_a_2050_);
v_res_2052_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2052_, 0, _res.v0);
}
lean_dec(v_a_2050_);
lean_dec_ref(v_a_2049_);
lean_dec(v_a_2048_);
lean_dec_ref(v_a_2047_);
lean_dec_ref(v_a_2046_);
return v_res_2052_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromInstanceProjection(lean_object* v_e_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_, lean_object* v_a_2057_, lean_object* v_a_2058_){
_start:
{
lean_object* v___x_2060_; lean_object* v___x_2061_; 
v___x_2060_ = l_Lean_Expr_getAppFn(v_e_2053_);
v___x_2061_ = l_Lean_Expr_consumeMData(v___x_2060_);
lean_dec_ref(v___x_2060_);
if (lean_ptr_tag(v___x_2061_) == 4)
{
lean_object* v_declName_2062_; lean_object* v___y_2063_; uint8_t v___y_2064_; 
v_declName_2062_ = lean_ctor_get(v___x_2061_, 0);
lean_inc(v_declName_2062_);
lean_dec_ref_known(v___x_2061_, 2);
{
struct lean_results_1 _res = l_Lean_Server_getInstanceProjectionArg_x3f(v_e_2053_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_);
v___y_2063_ = _res.v0;
v___y_2064_ = _res.v1;
}
if (v___y_2064_ == 0)
{
if (lean_obj_tag(v___y_2063_) == 1)
{
lean_object* v_val_2065_; lean_object* v___x_2066_; lean_object* v___y_2067_; uint8_t v___y_2068_; 
v_val_2065_ = lean_ctor_get(v___y_2063_, 0);
lean_inc(v_val_2065_);
lean_dec_ref_known(v___y_2063_, 1);
v___x_2066_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Server_GoTo_0__Lean_Server_locationLinksFromInstanceProjection_extractInstances___redArg(v_val_2065_, v_a_2058_);
v___y_2067_ = _res.v0;
v___y_2068_ = _res.v1;
}
if (v___y_2068_ == 0)
{
size_t v_sz_2069_; size_t v___x_2070_; lean_object* v___y_2071_; uint8_t v___y_2072_; 
v_sz_2069_ = lean_array_size(v___y_2067_);
v___x_2070_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksDefault_spec__0(v___y_2067_, v_sz_2069_, v___x_2070_, v___x_2066_, v_a_2054_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_);
v___y_2071_ = _res.v0;
v___y_2072_ = _res.v1;
}
lean_dec(v___y_2067_);
if (v___y_2072_ == 0)
{
lean_object* v___y_2073_; uint8_t v___y_2074_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromDecl(v_declName_2062_, v_a_2054_, v_a_2055_, v_a_2056_, v_a_2057_, v_a_2058_);
v___y_2073_ = _res.v0;
v___y_2074_ = _res.v1;
}
if (v___y_2074_ == 0)
{
lean_object* v___x_2075_; uint8_t v_tag_2076_; 
v___x_2075_ = l_Array_append___redArg(v___y_2071_, v___y_2073_);
lean_dec(v___y_2073_);
v_tag_2076_ = 0;
struct lean_results_1 _res = {v___x_2075_, v_tag_2076_};
return _res;
}
else
{
lean_dec(v___y_2071_);
struct lean_results_1 _res = {v___y_2073_, v___y_2074_};
return _res;
}
}
else
{
lean_dec(v_declName_2062_);
struct lean_results_1 _res = {v___y_2071_, v___y_2072_};
return _res;
}
}
else
{
uint8_t v_tag_2077_; 
lean_dec(v_declName_2062_);
v_tag_2077_ = 1;
struct lean_results_1 _res = {v___y_2067_, v_tag_2077_};
return _res;
}
}
else
{
lean_object* v___x_2078_; uint8_t v_tag_2079_; 
lean_dec(v___y_2063_);
lean_dec(v_declName_2062_);
v___x_2078_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_2079_ = 0;
struct lean_results_1 _res = {v___x_2078_, v_tag_2079_};
return _res;
}
}
else
{
uint8_t v_tag_2080_; 
lean_dec(v_declName_2062_);
v_tag_2080_ = 1;
struct lean_results_1 _res = {v___y_2063_, v_tag_2080_};
return _res;
}
}
else
{
lean_object* v___x_2081_; uint8_t v_tag_2082_; 
lean_dec_ref(v___x_2061_);
lean_dec_ref(v_e_2053_);
v___x_2081_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_2082_ = 0;
struct lean_results_1 _res = {v___x_2081_, v_tag_2082_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromInstanceProjection___boxed(lean_object* v_e_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_){
_start:
{
lean_object* v_res_2090_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromInstanceProjection(v_e_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_, v_a_2088_);
v_res_2090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2090_, 0, _res.v0);
}
lean_dec(v_a_2088_);
lean_dec_ref(v_a_2087_);
lean_dec(v_a_2086_);
lean_dec_ref(v_a_2085_);
lean_dec_ref(v_a_2084_);
return v_res_2090_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksFromTermInfo_spec__0(lean_object* v_as_2091_, size_t v_sz_2092_, size_t v_i_2093_, lean_object* v_b_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_){
_start:
{
lean_object* v_newLL_2102_; uint8_t v___x_2108_; 
v___x_2108_ = lean_usize_dec_lt(v_i_2093_, v_sz_2092_);
if (v___x_2108_ == 0)
{
uint8_t v_tag_2109_; 
v_tag_2109_ = 0;
struct lean_results_1 _res = {v_b_2094_, v_tag_2109_};
return _res;
}
else
{
lean_object* v_a_2110_; lean_object* v___x_2111_; 
v_a_2110_ = lean_array_uget_borrowed(v_as_2091_, v_i_2093_);
v___x_2111_ = l_Lean_Expr_consumeMData(v_a_2110_);
switch(lean_ptr_tag(v___x_2111_))
{
case 4:
{
lean_object* v_declName_2112_; lean_object* v___y_2113_; uint8_t v___y_2114_; 
v_declName_2112_ = lean_ctor_get(v___x_2111_, 0);
lean_inc(v_declName_2112_);
lean_dec_ref_known(v___x_2111_, 2);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromDecl(v_declName_2112_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
if (v___y_2114_ == 0)
{
v_newLL_2102_ = v___y_2113_;
goto v___jp_2101_;
}
else
{
lean_dec_ref(v_b_2094_);
struct lean_results_1 _res = {v___y_2113_, v___y_2114_};
return _res;
}
}
case 1:
{
lean_object* v_fvarId_2115_; lean_object* v___y_2116_; uint8_t v___y_2117_; 
v_fvarId_2115_ = lean_ctor_get(v___x_2111_, 0);
lean_inc(v_fvarId_2115_);
lean_dec_ref_known(v___x_2111_, 1);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromBinder___redArg(v_fvarId_2115_, v___y_2095_);
v___y_2116_ = _res.v0;
v___y_2117_ = _res.v1;
}
if (v___y_2117_ == 0)
{
v_newLL_2102_ = v___y_2116_;
goto v___jp_2101_;
}
else
{
lean_dec_ref(v_b_2094_);
struct lean_results_1 _res = {v___y_2116_, v___y_2117_};
return _res;
}
}
default: 
{
lean_object* v___y_2118_; uint8_t v___y_2119_; 
lean_dec_ref(v___x_2111_);
lean_inc(v_a_2110_);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromInstanceProjection(v_a_2110_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_);
v___y_2118_ = _res.v0;
v___y_2119_ = _res.v1;
}
if (v___y_2119_ == 0)
{
v_newLL_2102_ = v___y_2118_;
goto v___jp_2101_;
}
else
{
lean_dec_ref(v_b_2094_);
struct lean_results_1 _res = {v___y_2118_, v___y_2119_};
return _res;
}
}
}
}
v___jp_2101_:
{
lean_object* v___x_2103_; size_t v___x_2104_; size_t v___x_2105_; 
v___x_2103_ = l_Array_append___redArg(v_b_2094_, v_newLL_2102_);
lean_dec_ref(v_newLL_2102_);
v___x_2104_ = ((size_t)1ULL);
v___x_2105_ = lean_usize_add(v_i_2093_, v___x_2104_);
v_i_2093_ = v___x_2105_;
v_b_2094_ = v___x_2103_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksFromTermInfo_spec__0___boxed(lean_object* v_as_2120_, lean_object* v_sz_2121_, lean_object* v_i_2122_, lean_object* v_b_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_){
_start:
{
size_t v_sz_boxed_2130_; size_t v_i_boxed_2131_; lean_object* v_res_2132_; 
v_sz_boxed_2130_ = lean_unbox_usize(v_sz_2121_);
lean_dec(v_sz_2121_);
v_i_boxed_2131_ = lean_unbox_usize(v_i_2122_);
lean_dec(v_i_2122_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksFromTermInfo_spec__0(v_as_2120_, v_sz_boxed_2130_, v_i_boxed_2131_, v_b_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_, v___y_2128_);
v_res_2132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2132_, 0, _res.v0);
}
lean_dec(v___y_2128_);
lean_dec_ref(v___y_2127_);
lean_dec(v___y_2126_);
lean_dec_ref(v___y_2125_);
lean_dec_ref(v___y_2124_);
lean_dec_ref(v_as_2120_);
return v_res_2132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromTermInfo(lean_object* v_ti_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_){
_start:
{
uint8_t v_kind_2140_; lean_object* v___x_2141_; lean_object* v___y_2142_; uint8_t v___y_2143_; 
v_kind_2140_ = lean_ctor_get_uint8(v_a_2134_, sizeof(void*)*4);
v___x_2141_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
{
struct lean_results_1 _res = l_Lean_Server_GoToKind_determineTargetExprs(v_kind_2140_, v_ti_2133_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_);
v___y_2142_ = _res.v0;
v___y_2143_ = _res.v1;
}
if (v___y_2143_ == 0)
{
size_t v_sz_2144_; size_t v___x_2145_; lean_object* v___y_2146_; uint8_t v___y_2147_; 
v_sz_2144_ = lean_array_size(v___y_2142_);
v___x_2145_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Server_locationLinksFromTermInfo_spec__0(v___y_2142_, v_sz_2144_, v___x_2145_, v___x_2141_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_);
v___y_2146_ = _res.v0;
v___y_2147_ = _res.v1;
}
lean_dec(v___y_2142_);
struct lean_results_1 _res = {v___y_2146_, v___y_2147_};
return _res;
}
else
{
uint8_t v_tag_2148_; 
v_tag_2148_ = 1;
struct lean_results_1 _res = {v___y_2142_, v_tag_2148_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromTermInfo___boxed(lean_object* v_ti_2149_, lean_object* v_a_2150_, lean_object* v_a_2151_, lean_object* v_a_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_, lean_object* v_a_2155_){
_start:
{
lean_object* v_res_2156_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromTermInfo(v_ti_2149_, v_a_2150_, v_a_2151_, v_a_2152_, v_a_2153_, v_a_2154_);
v_res_2156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2156_, 0, _res.v0);
}
lean_dec(v_a_2154_);
lean_dec_ref(v_a_2153_);
lean_dec(v_a_2152_);
lean_dec_ref(v_a_2151_);
lean_dec_ref(v_a_2150_);
return v_res_2156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromDelabTermInfo(lean_object* v_dti_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_){
_start:
{
lean_object* v_location_x3f_2164_; 
v_location_x3f_2164_ = lean_ctor_get(v_dti_2157_, 1);
lean_inc(v_location_x3f_2164_);
if (lean_obj_tag(v_location_x3f_2164_) == 1)
{
lean_object* v_val_2165_; lean_object* v___x_2167_; uint8_t v_isShared_2168_; uint8_t v_isSharedCheck_2222_; 
v_val_2165_ = lean_ctor_get(v_location_x3f_2164_, 0);
v_isSharedCheck_2222_ = !lean_is_exclusive(v_location_x3f_2164_);
if (v_isSharedCheck_2222_ == 0)
{
v___x_2167_ = v_location_x3f_2164_;
v_isShared_2168_ = v_isSharedCheck_2222_;
goto v_resetjp_2166_;
}
else
{
lean_inc(v_val_2165_);
lean_dec(v_location_x3f_2164_);
v___x_2167_ = lean_box(0);
v_isShared_2168_ = v_isSharedCheck_2222_;
goto v_resetjp_2166_;
}
v_resetjp_2166_:
{
lean_object* v_toTermInfo_2169_; lean_object* v_module_2170_; lean_object* v_range_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2221_; 
v_toTermInfo_2169_ = lean_ctor_get(v_dti_2157_, 0);
v_module_2170_ = lean_ctor_get(v_val_2165_, 0);
v_range_2171_ = lean_ctor_get(v_val_2165_, 1);
v_isSharedCheck_2221_ = !lean_is_exclusive(v_val_2165_);
if (v_isSharedCheck_2221_ == 0)
{
v___x_2173_ = v_val_2165_;
v_isShared_2174_ = v_isSharedCheck_2221_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_range_2171_);
lean_inc(v_module_2170_);
lean_dec(v_val_2165_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2221_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v_ref_2175_; lean_object* v___y_2176_; uint8_t v___y_2177_; 
v_ref_2175_ = lean_ctor_get(v_a_2161_, 2);
{
struct lean_results_1 _res = l_Lean_Server_documentUriFromModule_x3f(v_module_2170_);
v___y_2176_ = _res.v0;
v___y_2177_ = _res.v1;
}
if (v___y_2177_ == 0)
{
lean_del_object(v___x_2173_);
lean_del_object(v___x_2167_);
if (lean_obj_tag(v___y_2176_) == 1)
{
lean_object* v_val_2178_; lean_object* v___x_2180_; uint8_t v_isShared_2181_; uint8_t v_isSharedCheck_2209_; 
v_val_2178_ = lean_ctor_get(v___y_2176_, 0);
v_isSharedCheck_2209_ = !lean_is_exclusive(v___y_2176_);
if (v_isSharedCheck_2209_ == 0)
{
v___x_2180_ = v___y_2176_;
v_isShared_2181_ = v_isSharedCheck_2209_;
goto v_resetjp_2179_;
}
else
{
lean_inc(v_val_2178_);
lean_dec(v___y_2176_);
v___x_2180_ = lean_box(0);
v_isShared_2181_ = v_isSharedCheck_2209_;
goto v_resetjp_2179_;
}
v_resetjp_2179_:
{
lean_object* v___x_2182_; lean_object* v___y_2184_; lean_object* v___x_2194_; 
v___x_2182_ = l_Lean_DeclarationRange_toLspRange(v_range_2171_);
if (v_isShared_2181_ == 0)
{
lean_ctor_set_tag(v___x_2180_, 13);
lean_ctor_set(v___x_2180_, 0, v_dti_2157_);
v___x_2194_ = v___x_2180_;
goto v_reusejp_2193_;
}
else
{
lean_object* v_reuseFailAlloc_2208_; 
v_reuseFailAlloc_2208_ = lean_alloc_ctor(13, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2208_, 0, v_dti_2157_);
v___x_2194_ = v_reuseFailAlloc_2208_;
goto v_reusejp_2193_;
}
v___jp_2183_:
{
lean_object* v___x_2185_; lean_object* v___x_2186_; uint8_t v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___x_2191_; uint8_t v_tag_2192_; 
lean_inc_ref(v___x_2182_);
v___x_2185_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2185_, 0, v___y_2184_);
lean_ctor_set(v___x_2185_, 1, v_val_2178_);
lean_ctor_set(v___x_2185_, 2, v___x_2182_);
lean_ctor_set(v___x_2185_, 3, v___x_2182_);
v___x_2186_ = lean_box(0);
v___x_2187_ = 0;
v___x_2188_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_2188_, 0, v___x_2185_);
lean_ctor_set(v___x_2188_, 1, v___x_2186_);
lean_ctor_set_uint8(v___x_2188_, sizeof(void*)*2, v___x_2187_);
v___x_2189_ = lean_unsigned_to_nat(1u);
v___x_2190_ = lean_mk_empty_array_with_capacity(v___x_2189_);
v___x_2191_ = lean_array_push(v___x_2190_, v___x_2188_);
v_tag_2192_ = 0;
struct lean_results_1 _res = {v___x_2191_, v_tag_2192_};
return _res;
}
v_reusejp_2193_:
{
lean_object* v___x_2195_; 
v___x_2195_ = l_Lean_Elab_Info_range_x3f(v___x_2194_);
lean_dec_ref(v___x_2194_);
if (!lean_is_scalar(v___x_2195_))
{
lean_object* v_doc_2197_; lean_object* v_val_2198_; lean_object* v___x_2200_; uint8_t v_isShared_2201_; uint8_t v_isSharedCheck_2207_; 
v_doc_2197_ = lean_ctor_get(v_a_2158_, 0);
v_val_2198_ = lean_ctor_get(v___x_2195_, 0);
v_isSharedCheck_2207_ = !lean_is_exclusive(v___x_2195_);
if (v_isSharedCheck_2207_ == 0)
{
v___x_2200_ = v___x_2195_;
v_isShared_2201_ = v_isSharedCheck_2207_;
goto v_resetjp_2199_;
}
else
{
lean_inc(v_val_2198_);
lean_dec(v___x_2195_);
v___x_2200_ = lean_box(0);
v_isShared_2201_ = v_isSharedCheck_2207_;
goto v_resetjp_2199_;
}
v_resetjp_2199_:
{
lean_object* v_text_2202_; lean_object* v___x_2203_; lean_object* v___x_2205_; 
v_text_2202_ = lean_ctor_get(v_doc_2197_, 3);
lean_inc_ref(v_text_2202_);
v___x_2203_ = l_Lean_Syntax_Range_toLspRange(v_text_2202_, v_val_2198_);
if (v_isShared_2201_ == 0)
{
lean_ctor_set(v___x_2200_, 0, v___x_2203_);
v___x_2205_ = v___x_2200_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v___x_2203_);
v___x_2205_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
v___y_2184_ = v___x_2205_;
goto v___jp_2183_;
}
}
}
else
{
lean_object* v___x_2196_; 
v___x_2196_ = lean_box(0);
v___y_2184_ = v___x_2196_;
goto v___jp_2183_;
}
}
}
}
else
{
lean_inc_ref(v_toTermInfo_2169_);
lean_dec(v___y_2176_);
lean_dec_ref(v_range_2171_);
lean_dec_ref(v_dti_2157_);
return l_Lean_Server_locationLinksFromTermInfo(v_toTermInfo_2169_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_);
}
}
else
{
lean_object* v___x_2212_; lean_object* v___x_2214_; 
lean_dec_ref(v_range_2171_);
lean_dec_ref(v_dti_2157_);
v___x_2212_ = lean_io_error_to_string(v___y_2176_);
if (v_isShared_2168_ == 0)
{
lean_ctor_set_tag(v___x_2167_, 3);
lean_ctor_set(v___x_2167_, 0, v___x_2212_);
v___x_2214_ = v___x_2167_;
goto v_reusejp_2213_;
}
else
{
lean_object* v_reuseFailAlloc_2220_; 
v_reuseFailAlloc_2220_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2220_, 0, v___x_2212_);
v___x_2214_ = v_reuseFailAlloc_2220_;
goto v_reusejp_2213_;
}
v_reusejp_2213_:
{
lean_object* v___x_2215_; lean_object* v___x_2217_; 
v___x_2215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2214_);
lean_inc(v_ref_2175_);
if (v_isShared_2174_ == 0)
{
lean_ctor_set(v___x_2173_, 1, v___x_2215_);
lean_ctor_set(v___x_2173_, 0, v_ref_2175_);
v___x_2217_ = v___x_2173_;
goto v_reusejp_2216_;
}
else
{
lean_object* v_reuseFailAlloc_2219_; 
v_reuseFailAlloc_2219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2219_, 0, v_ref_2175_);
lean_ctor_set(v_reuseFailAlloc_2219_, 1, v___x_2215_);
v___x_2217_ = v_reuseFailAlloc_2219_;
goto v_reusejp_2216_;
}
v_reusejp_2216_:
{
uint8_t v_tag_2218_; 
v_tag_2218_ = 1;
struct lean_results_1 _res = {v___x_2217_, v_tag_2218_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v_toTermInfo_2223_; 
lean_dec(v_location_x3f_2164_);
v_toTermInfo_2223_ = lean_ctor_get(v_dti_2157_, 0);
lean_inc_ref(v_toTermInfo_2223_);
lean_dec_ref(v_dti_2157_);
return l_Lean_Server_locationLinksFromTermInfo(v_toTermInfo_2223_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromDelabTermInfo___boxed(lean_object* v_dti_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_){
_start:
{
lean_object* v_res_2233_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromDelabTermInfo(v_dti_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_, v_a_2231_);
v_res_2233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2233_, 0, _res.v0);
}
lean_dec(v_a_2231_);
lean_dec_ref(v_a_2230_);
lean_dec(v_a_2229_);
lean_dec_ref(v_a_2228_);
lean_dec_ref(v_a_2227_);
return v_res_2233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0___redArg(lean_object* v_e_2234_, lean_object* v___y_2235_){
_start:
{
uint8_t v___x_2237_; 
v___x_2237_ = l_Lean_Expr_hasMVar(v_e_2234_);
if (v___x_2237_ == 0)
{
uint8_t v_tag_2238_; 
v_tag_2238_ = 0;
struct lean_results_1 _res = {v_e_2234_, v_tag_2238_};
return _res;
}
else
{
lean_object* v___x_2239_; lean_object* v_mctx_2240_; lean_object* v___x_2241_; lean_object* v_fst_2242_; lean_object* v_snd_2243_; lean_object* v___x_2244_; lean_object* v_cache_2245_; lean_object* v_zetaDeltaFVarIds_2246_; lean_object* v_postponed_2247_; lean_object* v_diag_2248_; lean_object* v___x_2250_; uint8_t v_isShared_2251_; uint8_t v_isSharedCheck_2257_; 
v___x_2239_ = lean_st_ref_get(v___y_2235_);
v_mctx_2240_ = lean_ctor_get(v___x_2239_, 0);
lean_inc_ref(v_mctx_2240_);
lean_dec(v___x_2239_);
v___x_2241_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2234_, v_mctx_2240_);
v_fst_2242_ = lean_ctor_get(v___x_2241_, 0);
lean_inc(v_fst_2242_);
v_snd_2243_ = lean_ctor_get(v___x_2241_, 1);
lean_inc(v_snd_2243_);
lean_dec_ref(v___x_2241_);
v___x_2244_ = lean_st_ref_take(v___y_2235_);
v_cache_2245_ = lean_ctor_get(v___x_2244_, 1);
v_zetaDeltaFVarIds_2246_ = lean_ctor_get(v___x_2244_, 2);
v_postponed_2247_ = lean_ctor_get(v___x_2244_, 3);
v_diag_2248_ = lean_ctor_get(v___x_2244_, 4);
v_isSharedCheck_2257_ = !lean_is_exclusive(v___x_2244_);
if (v_isSharedCheck_2257_ == 0)
{
lean_object* v_unused_2258_; 
v_unused_2258_ = lean_ctor_get(v___x_2244_, 0);
lean_dec(v_unused_2258_);
v___x_2250_ = v___x_2244_;
v_isShared_2251_ = v_isSharedCheck_2257_;
goto v_resetjp_2249_;
}
else
{
lean_inc(v_diag_2248_);
lean_inc(v_postponed_2247_);
lean_inc(v_zetaDeltaFVarIds_2246_);
lean_inc(v_cache_2245_);
lean_dec(v___x_2244_);
v___x_2250_ = lean_box(0);
v_isShared_2251_ = v_isSharedCheck_2257_;
goto v_resetjp_2249_;
}
v_resetjp_2249_:
{
lean_object* v___x_2253_; 
if (v_isShared_2251_ == 0)
{
lean_ctor_set(v___x_2250_, 0, v_snd_2243_);
v___x_2253_ = v___x_2250_;
goto v_reusejp_2252_;
}
else
{
lean_object* v_reuseFailAlloc_2256_; 
v_reuseFailAlloc_2256_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2256_, 0, v_snd_2243_);
lean_ctor_set(v_reuseFailAlloc_2256_, 1, v_cache_2245_);
lean_ctor_set(v_reuseFailAlloc_2256_, 2, v_zetaDeltaFVarIds_2246_);
lean_ctor_set(v_reuseFailAlloc_2256_, 3, v_postponed_2247_);
lean_ctor_set(v_reuseFailAlloc_2256_, 4, v_diag_2248_);
v___x_2253_ = v_reuseFailAlloc_2256_;
goto v_reusejp_2252_;
}
v_reusejp_2252_:
{
lean_object* v___x_2254_; uint8_t v_tag_2255_; 
v___x_2254_ = lean_st_ref_put(v___y_2235_, v___x_2253_);
v_tag_2255_ = 0;
struct lean_results_1 _res = {v_fst_2242_, v_tag_2255_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0___redArg___boxed(lean_object* v_e_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_){
_start:
{
lean_object* v_res_2262_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0___redArg(v_e_2259_, v___y_2260_);
v_res_2262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2262_, 0, _res.v0);
}
lean_dec(v___y_2260_);
return v_res_2262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0(lean_object* v_e_2263_, lean_object* v___y_2264_, lean_object* v___y_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0___redArg(v_e_2263_, v___y_2266_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0___boxed(lean_object* v_e_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_, lean_object* v___y_2276_, lean_object* v___y_2277_, lean_object* v___y_2278_){
_start:
{
lean_object* v_res_2279_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0(v_e_2272_, v___y_2273_, v___y_2274_, v___y_2275_, v___y_2276_, v___y_2277_);
v_res_2279_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2279_, 0, _res.v0);
}
lean_dec(v___y_2277_);
lean_dec_ref(v___y_2276_);
lean_dec(v___y_2275_);
lean_dec_ref(v___y_2274_);
lean_dec_ref(v___y_2273_);
return v_res_2279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromFieldInfo(lean_object* v_fi_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_){
_start:
{
uint8_t v_kind_2287_; uint8_t v___x_2288_; uint8_t v___x_2289_; 
v_kind_2287_ = lean_ctor_get_uint8(v_a_2281_, sizeof(void*)*4);
v___x_2288_ = 2;
v___x_2289_ = l_Lean_Server_instBEqGoToKind_beq(v_kind_2287_, v___x_2288_);
if (v___x_2289_ == 0)
{
lean_object* v_projName_2290_; 
v_projName_2290_ = lean_ctor_get(v_fi_2280_, 0);
lean_inc(v_projName_2290_);
lean_dec_ref(v_fi_2280_);
return l_Lean_Server_locationLinksFromDecl(v_projName_2290_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_);
}
else
{
lean_object* v_val_2293_; lean_object* v___x_2294_; 
v_val_2293_ = lean_ctor_get(v_fi_2280_, 3);
lean_inc_ref(v_val_2293_);
lean_dec_ref(v_fi_2280_);
v___x_2294_ = lean_infer_type(v_val_2293_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_);
if (lean_ptr_tag(v___x_2294_) == 0)
{
lean_object* v_a_2295_; lean_object* v___y_2296_; uint8_t v___y_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; 
v_a_2295_ = lean_ctor_get(v___x_2294_, 0);
lean_inc(v_a_2295_);
lean_dec_ref_known(v___x_2294_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Server_locationLinksFromFieldInfo_spec__0___redArg(v_a_2295_, v_a_2283_);
v___y_2296_ = _res.v0;
v___y_2297_ = _res.v1;
}
v___x_2298_ = l_Lean_Expr_getAppFn(v___y_2296_);
lean_dec(v___y_2296_);
v___x_2299_ = l_Lean_Expr_constName_x3f(v___x_2298_);
lean_dec_ref(v___x_2298_);
if (lean_obj_tag(v___x_2299_) == 1)
{
lean_object* v_val_2300_; 
v_val_2300_ = lean_ctor_get(v___x_2299_, 0);
lean_inc(v_val_2300_);
lean_dec_ref_known(v___x_2299_, 1);
return l_Lean_Server_locationLinksFromDecl(v_val_2300_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_);
}
else
{
lean_object* v___x_2303_; uint8_t v_tag_2304_; 
lean_dec(v___x_2299_);
v___x_2303_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_2304_ = 0;
struct lean_results_1 _res = {v___x_2303_, v_tag_2304_};
return _res;
}
}
else
{
lean_object* v_a_2305_; uint8_t v_tag_2306_; 
v_a_2305_ = lean_ctor_get(v___x_2294_, 0);
lean_inc(v_a_2305_);
lean_dec_ref_known(v___x_2294_, 1);
v_tag_2306_ = 1;
struct lean_results_1 _res = {v_a_2305_, v_tag_2306_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromFieldInfo___boxed(lean_object* v_fi_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_){
_start:
{
lean_object* v_res_2314_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromFieldInfo(v_fi_2307_, v_a_2308_, v_a_2309_, v_a_2310_, v_a_2311_, v_a_2312_);
v_res_2314_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2314_, 0, _res.v0);
}
lean_dec(v_a_2312_);
lean_dec_ref(v_a_2311_);
lean_dec(v_a_2310_);
lean_dec_ref(v_a_2309_);
lean_dec_ref(v_a_2308_);
return v_res_2314_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromOptionInfo(lean_object* v_i_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_){
_start:
{
lean_object* v_declName_2322_; 
v_declName_2322_ = lean_ctor_get(v_i_2315_, 2);
lean_inc(v_declName_2322_);
lean_dec_ref(v_i_2315_);
return l_Lean_Server_locationLinksFromDecl(v_declName_2322_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromOptionInfo___boxed(lean_object* v_i_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_){
_start:
{
lean_object* v_res_2332_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromOptionInfo(v_i_2325_, v_a_2326_, v_a_2327_, v_a_2328_, v_a_2329_, v_a_2330_);
v_res_2332_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2332_, 0, _res.v0);
}
lean_dec(v_a_2330_);
lean_dec_ref(v_a_2329_);
lean_dec(v_a_2328_);
lean_dec_ref(v_a_2327_);
lean_dec_ref(v_a_2326_);
return v_res_2332_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromCommandInfo___redArg(lean_object* v_i_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_){
_start:
{
lean_object* v_elaborator_2340_; 
v_elaborator_2340_ = lean_ctor_get(v_i_2333_, 0);
if (lean_obj_tag(v_elaborator_2340_) == 1)
{
lean_object* v_pre_2341_; 
v_pre_2341_ = lean_ctor_get(v_elaborator_2340_, 0);
if (lean_obj_tag(v_pre_2341_) == 0)
{
lean_object* v_str_2342_; lean_object* v___x_2343_; uint8_t v___x_2344_; 
v_str_2342_ = lean_ctor_get(v_elaborator_2340_, 1);
v___x_2343_ = ((lean_object*)(l_Lean_Server_locationLinksFromImport___redArg___closed__3));
v___x_2344_ = lean_string_dec_eq(v_str_2342_, v___x_2343_);
if (v___x_2344_ == 0)
{
lean_dec_ref(v_i_2333_);
goto v___jp_2337_;
}
else
{
uint8_t v_kind_2345_; uint8_t v___x_2346_; uint8_t v___x_2347_; 
v_kind_2345_ = lean_ctor_get_uint8(v_a_2334_, sizeof(void*)*4);
v___x_2346_ = 2;
v___x_2347_ = l_Lean_Server_instBEqGoToKind_beq(v_kind_2345_, v___x_2346_);
if (v___x_2347_ == 0)
{
return l_Lean_Server_locationLinksFromImport___redArg(v_i_2333_, v_a_2334_, v_a_2335_);
}
else
{
lean_dec_ref(v_i_2333_);
goto v___jp_2337_;
}
}
}
else
{
lean_dec_ref(v_i_2333_);
goto v___jp_2337_;
}
}
else
{
lean_dec_ref(v_i_2333_);
goto v___jp_2337_;
}
v___jp_2337_:
{
lean_object* v___x_2338_; uint8_t v_tag_2339_; 
v___x_2338_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
v_tag_2339_ = 0;
struct lean_results_1 _res = {v___x_2338_, v_tag_2339_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromCommandInfo___redArg___boxed(lean_object* v_i_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_){
_start:
{
lean_object* v_res_2354_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromCommandInfo___redArg(v_i_2350_, v_a_2351_, v_a_2352_);
v_res_2354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2354_, 0, _res.v0);
}
lean_dec_ref(v_a_2352_);
lean_dec_ref(v_a_2351_);
return v_res_2354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksFromCommandInfo(lean_object* v_i_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_, lean_object* v_a_2359_, lean_object* v_a_2360_){
_start:
{
return l_Lean_Server_locationLinksFromCommandInfo___redArg(v_i_2355_, v_a_2356_, v_a_2359_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksFromCommandInfo___boxed(lean_object* v_i_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_){
_start:
{
lean_object* v_res_2371_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromCommandInfo(v_i_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_);
v_res_2371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2371_, 0, _res.v0);
}
lean_dec(v_a_2369_);
lean_dec_ref(v_a_2368_);
lean_dec(v_a_2367_);
lean_dec_ref(v_a_2366_);
lean_dec_ref(v_a_2365_);
return v_res_2371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksOfInfo___lam__0(uint8_t v_kind_2372_, lean_object* v_ll_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_){
_start:
{
uint8_t v___x_2385_; uint8_t v___x_2386_; 
v___x_2385_ = 0;
v___x_2386_ = l_Lean_Server_instBEqGoToKind_beq(v_kind_2372_, v___x_2385_);
if (v___x_2386_ == 0)
{
lean_object* v___x_2387_; lean_object* v___x_2388_; uint8_t v___x_2389_; 
v___x_2387_ = lean_array_get_size(v_ll_2373_);
v___x_2388_ = lean_unsigned_to_nat(0u);
v___x_2389_ = lean_nat_dec_eq(v___x_2387_, v___x_2388_);
if (v___x_2389_ == 0)
{
uint8_t v_tag_2390_; 
v_tag_2390_ = 0;
struct lean_results_1 _res = {v_ll_2373_, v_tag_2390_};
return _res;
}
else
{
goto v___jp_2380_;
}
}
else
{
goto v___jp_2380_;
}
v___jp_2380_:
{
lean_object* v___y_2381_; uint8_t v___y_2382_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksDefault(v___y_2374_, v___y_2375_, v___y_2376_, v___y_2377_, v___y_2378_);
v___y_2381_ = _res.v0;
v___y_2382_ = _res.v1;
}
if (v___y_2382_ == 0)
{
lean_object* v___x_2383_; uint8_t v_tag_2384_; 
v___x_2383_ = l_Array_append___redArg(v_ll_2373_, v___y_2381_);
lean_dec(v___y_2381_);
v_tag_2384_ = 0;
struct lean_results_1 _res = {v___x_2383_, v_tag_2384_};
return _res;
}
else
{
lean_dec_ref(v_ll_2373_);
struct lean_results_1 _res = {v___y_2381_, v___y_2382_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksOfInfo___lam__0___boxed(lean_object* v_kind_2391_, lean_object* v_ll_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_){
_start:
{
uint8_t v_kind_boxed_2399_; lean_object* v_res_2400_; 
v_kind_boxed_2399_ = lean_unbox(v_kind_2391_);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksOfInfo___lam__0(v_kind_boxed_2399_, v_ll_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_);
v_res_2400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2400_, 0, _res.v0);
}
lean_dec(v___y_2397_);
lean_dec_ref(v___y_2396_);
lean_dec(v___y_2395_);
lean_dec_ref(v___y_2394_);
lean_dec_ref(v___y_2393_);
return v_res_2400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksOfInfo___lam__1(lean_object* v_info_2401_, lean_object* v___f_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_){
_start:
{
switch(lean_ptr_tag(v_info_2401_))
{
case 1:
{
lean_object* v_i_2409_; lean_object* v___y_2410_; uint8_t v___y_2411_; 
v_i_2409_ = lean_ctor_get(v_info_2401_, 0);
lean_inc_ref(v_i_2409_);
lean_dec_ref_known(v_info_2401_, 1);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromTermInfo(v_i_2409_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_);
v___y_2410_ = _res.v0;
v___y_2411_ = _res.v1;
}
if (v___y_2411_ == 0)
{
lean_object* v___x_2412_; 
lean_inc(v___y_2407_);
lean_inc_ref(v___y_2406_);
lean_inc(v___y_2405_);
lean_inc_ref(v___y_2404_);
lean_inc_ref(v___y_2403_);
v___x_2412_ = lean_apply_7(v___f_2402_, v___y_2410_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2412_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2412_);
lean_dec_ref(v___x_2412_);
return _res;
}
else
{
lean_dec_ref(v___f_2402_);
struct lean_results_1 _res = {v___y_2410_, v___y_2411_};
return _res;
}
}
case 13:
{
lean_object* v_i_2413_; lean_object* v___y_2414_; uint8_t v___y_2415_; 
v_i_2413_ = lean_ctor_get(v_info_2401_, 0);
lean_inc_ref(v_i_2413_);
lean_dec_ref_known(v_info_2401_, 1);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromDelabTermInfo(v_i_2413_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_);
v___y_2414_ = _res.v0;
v___y_2415_ = _res.v1;
}
if (v___y_2415_ == 0)
{
lean_object* v___x_2416_; 
lean_inc(v___y_2407_);
lean_inc_ref(v___y_2406_);
lean_inc(v___y_2405_);
lean_inc_ref(v___y_2404_);
lean_inc_ref(v___y_2403_);
v___x_2416_ = lean_apply_7(v___f_2402_, v___y_2414_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2416_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2416_);
lean_dec_ref(v___x_2416_);
return _res;
}
else
{
lean_dec_ref(v___f_2402_);
struct lean_results_1 _res = {v___y_2414_, v___y_2415_};
return _res;
}
}
case 7:
{
lean_object* v_i_2417_; lean_object* v___y_2418_; uint8_t v___y_2419_; 
v_i_2417_ = lean_ctor_get(v_info_2401_, 0);
lean_inc_ref(v_i_2417_);
lean_dec_ref_known(v_info_2401_, 1);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromFieldInfo(v_i_2417_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_);
v___y_2418_ = _res.v0;
v___y_2419_ = _res.v1;
}
if (v___y_2419_ == 0)
{
lean_object* v___x_2420_; 
lean_inc(v___y_2407_);
lean_inc_ref(v___y_2406_);
lean_inc(v___y_2405_);
lean_inc_ref(v___y_2404_);
lean_inc_ref(v___y_2403_);
v___x_2420_ = lean_apply_7(v___f_2402_, v___y_2418_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2420_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2420_);
lean_dec_ref(v___x_2420_);
return _res;
}
else
{
lean_dec_ref(v___f_2402_);
struct lean_results_1 _res = {v___y_2418_, v___y_2419_};
return _res;
}
}
case 5:
{
lean_object* v_i_2421_; lean_object* v___y_2422_; uint8_t v___y_2423_; 
v_i_2421_ = lean_ctor_get(v_info_2401_, 0);
lean_inc_ref(v_i_2421_);
lean_dec_ref_known(v_info_2401_, 1);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromOptionInfo(v_i_2421_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_);
v___y_2422_ = _res.v0;
v___y_2423_ = _res.v1;
}
if (v___y_2423_ == 0)
{
lean_object* v___x_2424_; 
lean_inc(v___y_2407_);
lean_inc_ref(v___y_2406_);
lean_inc(v___y_2405_);
lean_inc_ref(v___y_2404_);
lean_inc_ref(v___y_2403_);
v___x_2424_ = lean_apply_7(v___f_2402_, v___y_2422_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2424_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2424_);
lean_dec_ref(v___x_2424_);
return _res;
}
else
{
lean_dec_ref(v___f_2402_);
struct lean_results_1 _res = {v___y_2422_, v___y_2423_};
return _res;
}
}
case 3:
{
lean_object* v_i_2425_; lean_object* v___y_2426_; uint8_t v___y_2427_; 
v_i_2425_ = lean_ctor_get(v_info_2401_, 0);
lean_inc_ref(v_i_2425_);
lean_dec_ref_known(v_info_2401_, 1);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromCommandInfo___redArg(v_i_2425_, v___y_2403_, v___y_2406_);
v___y_2426_ = _res.v0;
v___y_2427_ = _res.v1;
}
if (v___y_2427_ == 0)
{
lean_object* v___x_2428_; 
lean_inc(v___y_2407_);
lean_inc_ref(v___y_2406_);
lean_inc(v___y_2405_);
lean_inc_ref(v___y_2404_);
lean_inc_ref(v___y_2403_);
v___x_2428_ = lean_apply_7(v___f_2402_, v___y_2426_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2428_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2428_);
lean_dec_ref(v___x_2428_);
return _res;
}
else
{
lean_dec_ref(v___f_2402_);
struct lean_results_1 _res = {v___y_2426_, v___y_2427_};
return _res;
}
}
case 6:
{
lean_object* v_i_2429_; lean_object* v___y_2430_; uint8_t v___y_2431_; 
v_i_2429_ = lean_ctor_get(v_info_2401_, 0);
lean_inc_ref(v_i_2429_);
lean_dec_ref_known(v_info_2401_, 1);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromErrorNameInfo(v_i_2429_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_);
v___y_2430_ = _res.v0;
v___y_2431_ = _res.v1;
}
lean_dec_ref(v_i_2429_);
if (v___y_2431_ == 0)
{
lean_object* v___x_2432_; 
lean_inc(v___y_2407_);
lean_inc_ref(v___y_2406_);
lean_inc(v___y_2405_);
lean_inc_ref(v___y_2404_);
lean_inc_ref(v___y_2403_);
v___x_2432_ = lean_apply_7(v___f_2402_, v___y_2430_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2432_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2432_);
lean_dec_ref(v___x_2432_);
return _res;
}
else
{
lean_dec_ref(v___f_2402_);
struct lean_results_1 _res = {v___y_2430_, v___y_2431_};
return _res;
}
}
case 17:
{
lean_object* v_i_2433_; lean_object* v_name_2434_; lean_object* v___y_2435_; uint8_t v___y_2436_; 
v_i_2433_ = lean_ctor_get(v_info_2401_, 0);
lean_inc_ref(v_i_2433_);
lean_dec_ref_known(v_info_2401_, 1);
v_name_2434_ = lean_ctor_get(v_i_2433_, 1);
lean_inc(v_name_2434_);
lean_dec_ref(v_i_2433_);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksFromDecl(v_name_2434_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_);
v___y_2435_ = _res.v0;
v___y_2436_ = _res.v1;
}
if (v___y_2436_ == 0)
{
lean_object* v___x_2437_; 
lean_inc(v___y_2407_);
lean_inc_ref(v___y_2406_);
lean_inc(v___y_2405_);
lean_inc_ref(v___y_2404_);
lean_inc_ref(v___y_2403_);
v___x_2437_ = lean_apply_7(v___f_2402_, v___y_2435_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2437_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2437_);
lean_dec_ref(v___x_2437_);
return _res;
}
else
{
lean_dec_ref(v___f_2402_);
struct lean_results_1 _res = {v___y_2435_, v___y_2436_};
return _res;
}
}
default: 
{
lean_object* v___x_2438_; lean_object* v___x_2439_; 
lean_dec_ref(v_info_2401_);
v___x_2438_ = ((lean_object*)(l_Lean_Server_locationLinksFromDecl___closed__0));
lean_inc(v___y_2407_);
lean_inc_ref(v___y_2406_);
lean_inc(v___y_2405_);
lean_inc_ref(v___y_2404_);
lean_inc_ref(v___y_2403_);
v___x_2439_ = lean_apply_7(v___f_2402_, v___x_2438_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2439_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2439_);
lean_dec_ref(v___x_2439_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksOfInfo___lam__1___boxed(lean_object* v_info_2440_, lean_object* v___f_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_){
_start:
{
lean_object* v_res_2448_; 
{
struct lean_results_1 _res = l_Lean_Server_locationLinksOfInfo___lam__1(v_info_2440_, v___f_2441_, v___y_2442_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_);
v_res_2448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2448_, 0, _res.v0);
}
lean_dec(v___y_2446_);
lean_dec_ref(v___y_2445_);
lean_dec(v___y_2444_);
lean_dec_ref(v___y_2443_);
lean_dec_ref(v___y_2442_);
return v_res_2448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_locationLinksOfInfo(lean_object* v_doc_2449_, uint8_t v_kind_2450_, lean_object* v_ictx_2451_, lean_object* v_infoTree_x3f_2452_){
_start:
{
lean_object* v_ctx_2454_; lean_object* v_info_2455_; lean_object* v_children_2456_; lean_object* v___x_2457_; lean_object* v___f_2458_; lean_object* v___y_2459_; lean_object* v___x_2460_; lean_object* v_ctx_2461_; lean_object* v___x_2462_; 
v_ctx_2454_ = lean_ctor_get(v_ictx_2451_, 0);
lean_inc_ref(v_ctx_2454_);
v_info_2455_ = lean_ctor_get(v_ictx_2451_, 1);
lean_inc_ref_n(v_info_2455_, 3);
v_children_2456_ = lean_ctor_get(v_ictx_2451_, 2);
lean_inc_ref(v_children_2456_);
lean_dec_ref(v_ictx_2451_);
v___x_2457_ = lean_box(v_kind_2450_);
v___f_2458_ = lean_alloc_closure((void*)(l_Lean_Server_locationLinksOfInfo___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2458_, 0, v___x_2457_);
v___y_2459_ = lean_alloc_closure((void*)(l_Lean_Server_locationLinksOfInfo___lam__1___boxed), 8, 2);
lean_closure_set(v___y_2459_, 0, v_info_2455_);
lean_closure_set(v___y_2459_, 1, v___f_2458_);
v___x_2460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2460_, 0, v_info_2455_);
v_ctx_2461_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_ctx_2461_, 0, v_doc_2449_);
lean_ctor_set(v_ctx_2461_, 1, v_infoTree_x3f_2452_);
lean_ctor_set(v_ctx_2461_, 2, v___x_2460_);
lean_ctor_set(v_ctx_2461_, 3, v_children_2456_);
lean_ctor_set_uint8(v_ctx_2461_, sizeof(void*)*4, v_kind_2450_);
v___x_2462_ = l_Lean_Elab_Info_lctx(v_info_2455_);
lean_dec_ref(v_info_2455_);
return l_Lean_Server_GoToM_run___redArg(v_ctx_2461_, v_ctx_2454_, v___x_2462_, v___y_2459_);
}
}
LEAN_EXPORT lean_object* l_Lean_Server_locationLinksOfInfo___boxed(lean_object* v_doc_2465_, lean_object* v_kind_2466_, lean_object* v_ictx_2467_, lean_object* v_infoTree_x3f_2468_, lean_object* v_a_2469_){
_start:
{
uint8_t v_kind_boxed_2470_; lean_object* v_res_2471_; 
v_kind_boxed_2470_ = lean_unbox(v_kind_2466_);
{
struct lean_results_1 _res = l_Lean_Server_locationLinksOfInfo(v_doc_2465_, v_kind_boxed_2470_, v_ictx_2467_, v_infoTree_x3f_2468_);
v_res_2471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2471_, 0, _res.v0);
}
return v_res_2471_;
}
}
lean_object* runtime_initialize_Lean_Server_Utils(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_CollectFVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_ForEachExpr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_GoTo(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Lean_Parser_Module(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_GoTo(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Server_Utils(uint8_t builtin);
lean_object* initialize_Lean_Data_Lsp_Internal(uint8_t builtin);
lean_object* initialize_Lean_Util_CollectFVars(uint8_t builtin);
lean_object* initialize_Lean_Util_ForEachExpr(uint8_t builtin);
lean_object* initialize_Lean_Parser_Module(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_GoTo(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Lsp_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Parser_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_GoTo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_GoTo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_GoTo(builtin);
}
#ifdef __cplusplus
}
#endif
