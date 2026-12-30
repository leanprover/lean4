// Lean compiler output
// Module: Lean.Compiler.LCNF.Types
// Imports: public import Lean.Compiler.BorrowedAnnotation public import Lean.Meta.InferType import Init.Omega import Lean.OriginalConstKind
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_lam___override(lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* lean_expr_instantiate_rev(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isTypeFormer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_eta(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* lean_expr_abstract(lean_object*, lean_object*);
uint8_t l_Lean_isMarkedBorrowed(lean_object*);
lean_object* l_Lean_markBorrowed(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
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
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_getOriginalConstKind_x3f(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepth;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Kernel_enableDiag(lean_object*, uint8_t);
uint16_t l_Lean_OptionFlags_ofOptions(lean_object*);
uint8_t l_Lean_Kernel_isDiagnosticsEnabled(lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
extern lean_object* l_Lean_diagnostics;
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_isClass(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_term_u25fe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Compiler_term_u25fe___closed__0 = (const lean_object*)&l_Lean_Compiler_term_u25fe___closed__0_value;
static const lean_string_object l_Lean_Compiler_term_u25fe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l_Lean_Compiler_term_u25fe___closed__1 = (const lean_object*)&l_Lean_Compiler_term_u25fe___closed__1_value;
static const lean_string_object l_Lean_Compiler_term_u25fe___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 5, .m_data = "term◾"};
static const lean_object* l_Lean_Compiler_term_u25fe___closed__2 = (const lean_object*)&l_Lean_Compiler_term_u25fe___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_term_u25fe___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_term_u25fe___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Compiler_term_u25fe___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_term_u25fe___closed__3_value_aux_0),((lean_object*)&l_Lean_Compiler_term_u25fe___closed__1_value),LEAN_SCALAR_PTR_LITERAL(68, 195, 72, 11, 109, 136, 143, 118)}};
static const lean_ctor_object l_Lean_Compiler_term_u25fe___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_term_u25fe___closed__3_value_aux_1),((lean_object*)&l_Lean_Compiler_term_u25fe___closed__2_value),LEAN_SCALAR_PTR_LITERAL(84, 129, 89, 34, 159, 17, 200, 73)}};
static const lean_object* l_Lean_Compiler_term_u25fe___closed__3 = (const lean_object*)&l_Lean_Compiler_term_u25fe___closed__3_value;
static const lean_string_object l_Lean_Compiler_term_u25fe___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 1, .m_data = "◾"};
static const lean_object* l_Lean_Compiler_term_u25fe___closed__4 = (const lean_object*)&l_Lean_Compiler_term_u25fe___closed__4_value;
static const lean_ctor_object l_Lean_Compiler_term_u25fe___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Compiler_term_u25fe___closed__4_value)}};
static const lean_object* l_Lean_Compiler_term_u25fe___closed__5 = (const lean_object*)&l_Lean_Compiler_term_u25fe___closed__5_value;
static const lean_ctor_object l_Lean_Compiler_term_u25fe___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Compiler_term_u25fe___closed__3_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&l_Lean_Compiler_term_u25fe___closed__5_value)}};
static const lean_object* l_Lean_Compiler_term_u25fe___closed__6 = (const lean_object*)&l_Lean_Compiler_term_u25fe___closed__6_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_term_u25fe = (const lean_object*)&l_Lean_Compiler_term_u25fe___closed__6_value;
static const lean_string_object l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lcErased"};
static const lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__0 = (const lean_object*)&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__0_value;
static lean_once_cell_t l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__1;
static const lean_ctor_object l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 218, 234, 194, 194, 57, 75, 5)}};
static const lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__2 = (const lean_object*)&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__2_value;
static const lean_ctor_object l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__2_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__3 = (const lean_object*)&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__3_value;
static const lean_ctor_object l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__4 = (const lean_object*)&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__4_value;
LEAN_EXPORT lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1___closed__0 = (const lean_object*)&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1___closed__0_value;
static const lean_ctor_object l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1___closed__1 = (const lean_object*)&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_erasedExpr___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_erasedExpr___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_erasedExpr;
static const lean_string_object l_Lean_Compiler_LCNF_anyExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "lcAny"};
static const lean_object* l_Lean_Compiler_LCNF_anyExpr___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_anyExpr___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_anyExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_anyExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(226, 177, 139, 0, 112, 130, 192, 131)}};
static const lean_object* l_Lean_Compiler_LCNF_anyExpr___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_anyExpr___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_anyExpr___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_anyExpr___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_anyExpr;
static const lean_string_object l_Lean_Expr_isVoid___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "lcVoid"};
static const lean_object* l_Lean_Expr_isVoid___closed__0 = (const lean_object*)&l_Lean_Expr_isVoid___closed__0_value;
static const lean_ctor_object l_Lean_Expr_isVoid___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Expr_isVoid___closed__0_value),LEAN_SCALAR_PTR_LITERAL(68, 180, 59, 167, 252, 217, 37, 174)}};
static const lean_object* l_Lean_Expr_isVoid___closed__1 = (const lean_object*)&l_Lean_Expr_isVoid___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Expr_isVoid(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isVoid___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isErased(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isErased___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Expr_isAny(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_isAny___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isPropFormerTypeQuick(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isPropFormerTypeQuick___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isPropFormerType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isPropFormerType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isPropFormer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isPropFormer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_whnfEta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_whnfEta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "internal compiler error: private in public"};
static const lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Subtype"};
static const lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__0_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ST"};
static const lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__1 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__1_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Internal"};
static const lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__2_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Void"};
static const lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__3 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__3_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "nonemptyType"};
static const lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_toLCNFType_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_toLCNFType_spec__4___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toLCNFType___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toLCNFType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg___boxed(lean_object*);
static const lean_string_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9___closed__0 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9___closed__0_value;
static const lean_ctor_object l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9___closed__1 = (const lean_object*)&l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg();
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__3;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__4;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__6;
static lean_once_cell_t l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ↦ "};
static const lean_object* l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___closed__0 = (const lean_object*)&l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___closed__0_value;
static lean_once_cell_t l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___closed__1;
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_toLCNFType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "locally inferred compilation type"};
static const lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_toLCNFType___closed__0_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toLCNFType___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__1;
static const lean_string_object l_Lean_Compiler_LCNF_toLCNFType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "\ndiffers from type"};
static const lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_toLCNFType___closed__2_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toLCNFType___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__3;
static const lean_string_object l_Lean_Compiler_LCNF_toLCNFType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 147, .m_capacity = 147, .m_length = 146, .m_data = "\nthat would be inferred in other modules. This usually means that a type `def` involved with the mentioned declarations needs to be `@[expose]`d. "};
static const lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_toLCNFType___closed__4_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toLCNFType___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__5;
static const lean_string_object l_Lean_Compiler_LCNF_toLCNFType___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Compilation failed, "};
static const lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_toLCNFType___closed__6_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toLCNFType___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__7;
static const lean_string_object l_Lean_Compiler_LCNF_toLCNFType___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 86, .m_capacity = 86, .m_length = 85, .m_data = "This is a current compiler limitation for `module`s that may be lifted in the future."};
static const lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__8 = (const lean_object*)&l_Lean_Compiler_LCNF_toLCNFType___closed__8_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toLCNFType___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__9;
static const lean_array_object l_Lean_Compiler_LCNF_toLCNFType___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__10 = (const lean_object*)&l_Lean_Compiler_LCNF_toLCNFType___closed__10_value;
static const lean_string_object l_Lean_Compiler_LCNF_toLCNFType___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 178, .m_capacity = 178, .m_length = 177, .m_data = "locally inferred compilation type differs from type that would be inferred in other modules. Some of the following definitions may need to be `@[expose]`d to fix this mismatch: "};
static const lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__11 = (const lean_object*)&l_Lean_Compiler_LCNF_toLCNFType___closed__11_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toLCNFType___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__12;
static const lean_ctor_object l_Lean_Compiler_LCNF_toLCNFType___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__13 = (const lean_object*)&l_Lean_Compiler_LCNF_toLCNFType___closed__13_value;
static const lean_string_object l_Lean_Compiler_LCNF_toLCNFType___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__14 = (const lean_object*)&l_Lean_Compiler_LCNF_toLCNFType___closed__14_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_toLCNFType___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_toLCNFType___closed__15;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toLCNFType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toLCNFType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_joinTypes_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_joinTypes_x3f___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_joinTypes_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_joinTypes(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isTypeFormerType(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isTypeFormerType___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = "invalid instantiateForall, too many parameters"};
static const lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_instantiateForall(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instantiateForall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isPredicateType(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isPredicateType___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_maybeTypeFormerType(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_maybeTypeFormerType___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isClass_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isClass_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isClass_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isClass_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isArrowClass_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isArrowClass_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getArrowArity(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getArrowArity___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isInductiveWithNoCtors___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isInductiveWithNoCtors___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isInductiveWithNoCtors(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isInductiveWithNoCtors___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_mkBoxedName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_boxed"};
static const lean_object* l_Lean_Compiler_LCNF_mkBoxedName___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_mkBoxedName___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkBoxedName(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isBoxedName(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isBoxedName___boxed(lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_ImpureType_float___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Float"};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_float___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_float___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ImpureType_float___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_ImpureType_float___closed__0_value),LEAN_SCALAR_PTR_LITERAL(56, 69, 114, 85, 163, 177, 220, 67)}};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_float___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_float___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_float___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_float___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_float;
static const lean_string_object l_Lean_Compiler_LCNF_ImpureType_float32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "Float32"};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_float32___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_float32___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ImpureType_float32___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_ImpureType_float32___closed__0_value),LEAN_SCALAR_PTR_LITERAL(246, 232, 182, 48, 64, 193, 160, 231)}};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_float32___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_float32___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_float32___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_float32___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_float32;
static const lean_string_object l_Lean_Compiler_LCNF_ImpureType_uint8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_uint8___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint8___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ImpureType_uint8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint8___closed__0_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_uint8___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint8___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_uint8___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_uint8___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_uint8;
static const lean_string_object l_Lean_Compiler_LCNF_ImpureType_uint16___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_uint16___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint16___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ImpureType_uint16___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint16___closed__0_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_uint16___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint16___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_uint16___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_uint16___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_uint16;
static const lean_string_object l_Lean_Compiler_LCNF_ImpureType_uint32___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_uint32___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint32___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ImpureType_uint32___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint32___closed__0_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_uint32___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint32___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_uint32___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_uint32___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_uint32;
static const lean_string_object l_Lean_Compiler_LCNF_ImpureType_uint64___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_uint64___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint64___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ImpureType_uint64___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint64___closed__0_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_uint64___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_uint64___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_uint64___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_uint64___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_uint64;
static const lean_string_object l_Lean_Compiler_LCNF_ImpureType_usize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "USize"};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_usize___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_usize___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ImpureType_usize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_ImpureType_usize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(109, 217, 26, 131, 232, 198, 207, 245)}};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_usize___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_usize___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_usize___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_usize___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_usize;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_erased___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_erased___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_erased;
static const lean_string_object l_Lean_Compiler_LCNF_ImpureType_object___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "obj"};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_object___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_object___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ImpureType_object___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_ImpureType_object___closed__0_value),LEAN_SCALAR_PTR_LITERAL(240, 235, 44, 74, 242, 121, 239, 90)}};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_object___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_object___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_object___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_object___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_object;
static const lean_string_object l_Lean_Compiler_LCNF_ImpureType_tobject___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "tobj"};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_tobject___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_tobject___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ImpureType_tobject___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_ImpureType_tobject___closed__0_value),LEAN_SCALAR_PTR_LITERAL(25, 168, 138, 20, 203, 141, 233, 12)}};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_tobject___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_tobject___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_tobject___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_tobject___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_tobject;
static const lean_string_object l_Lean_Compiler_LCNF_ImpureType_tagged___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tagged"};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_tagged___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_tagged___closed__0_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_ImpureType_tagged___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_ImpureType_tagged___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 57, 252, 162, 142, 133, 51, 193)}};
static const lean_object* l_Lean_Compiler_LCNF_ImpureType_tagged___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_ImpureType_tagged___closed__1_value;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_tagged___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_tagged___closed__2;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_tagged;
static lean_once_cell_t l_Lean_Compiler_LCNF_ImpureType_void___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_ImpureType_void___closed__0;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_void;
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isObj(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isObj___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed___boxed(lean_object*);
static lean_object* _init_l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__1(void){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; 
v___x_17_ = ((lean_object*)(l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__0));
v___x_18_ = l_String_toRawSubstring_x27(v___x_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1(lean_object* v_x_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
lean_object* v___x_30_; uint8_t v___x_31_; 
v___x_30_ = ((lean_object*)(l_Lean_Compiler_term_u25fe___closed__3));
v___x_31_ = l_Lean_Syntax_isOfKind(v_x_27_, v___x_30_);
if (v___x_31_ == 0)
{
lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_32_ = lean_box(1);
v___x_33_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v_a_29_);
return v___x_33_;
}
else
{
lean_object* v_quotContext_34_; lean_object* v_currMacroScope_35_; lean_object* v_ref_36_; uint8_t v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v_quotContext_34_ = lean_ctor_get(v_a_28_, 1);
v_currMacroScope_35_ = lean_ctor_get(v_a_28_, 2);
v_ref_36_ = lean_ctor_get(v_a_28_, 5);
v___x_37_ = 0;
v___x_38_ = l_Lean_SourceInfo_fromRef(v_ref_36_, v___x_37_);
v___x_39_ = lean_obj_once(&l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__1, &l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__1_once, _init_l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__1);
v___x_40_ = ((lean_object*)(l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__2));
lean_inc(v_currMacroScope_35_);
lean_inc(v_quotContext_34_);
v___x_41_ = l_Lean_addMacroScope(v_quotContext_34_, v___x_40_, v_currMacroScope_35_);
v___x_42_ = ((lean_object*)(l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__4));
v___x_43_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_43_, 0, v___x_38_);
lean_ctor_set(v___x_43_, 1, v___x_39_);
lean_ctor_set(v___x_43_, 2, v___x_41_);
lean_ctor_set(v___x_43_, 3, v___x_42_);
v___x_44_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_44_, 0, v___x_43_);
lean_ctor_set(v___x_44_, 1, v_a_29_);
return v___x_44_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___boxed(lean_object* v_x_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1(v_x_45_, v_a_46_, v_a_47_);
lean_dec_ref(v_a_46_);
return v_res_48_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1(lean_object* v_x_52_, lean_object* v_a_53_, lean_object* v_a_54_){
_start:
{
lean_object* v___x_55_; uint8_t v___x_56_; 
v___x_55_ = ((lean_object*)(l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1___closed__1));
lean_inc(v_x_52_);
v___x_56_ = l_Lean_Syntax_isOfKind(v_x_52_, v___x_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_57_; lean_object* v___x_58_; 
lean_dec(v_x_52_);
v___x_57_ = lean_box(0);
v___x_58_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_58_, 0, v___x_57_);
lean_ctor_set(v___x_58_, 1, v_a_54_);
return v___x_58_;
}
else
{
lean_object* v_ref_59_; uint8_t v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v_ref_59_ = l_Lean_replaceRef(v_x_52_, v_a_53_);
lean_dec(v_x_52_);
v___x_60_ = 0;
v___x_61_ = l_Lean_SourceInfo_fromRef(v_ref_59_, v___x_60_);
lean_dec(v_ref_59_);
v___x_62_ = ((lean_object*)(l_Lean_Compiler_term_u25fe___closed__3));
v___x_63_ = ((lean_object*)(l_Lean_Compiler_term_u25fe___closed__4));
lean_inc(v___x_61_);
v___x_64_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_61_);
lean_ctor_set(v___x_64_, 1, v___x_63_);
v___x_65_ = l_Lean_Syntax_node1(v___x_61_, v___x_62_, v___x_64_);
v___x_66_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_66_, 0, v___x_65_);
lean_ctor_set(v___x_66_, 1, v_a_54_);
return v___x_66_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1___boxed(lean_object* v_x_67_, lean_object* v_a_68_, lean_object* v_a_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______unexpand__lcErased__1(v_x_67_, v_a_68_, v_a_69_);
lean_dec(v_a_68_);
return v_res_70_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_erasedExpr___closed__0(void){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; 
v___x_71_ = lean_box(0);
v___x_72_ = ((lean_object*)(l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__2));
v___x_73_ = l_Lean_mkConst(v___x_72_, v___x_71_);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_erasedExpr(void){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = lean_obj_once(&l_Lean_Compiler_LCNF_erasedExpr___closed__0, &l_Lean_Compiler_LCNF_erasedExpr___closed__0_once, _init_l_Lean_Compiler_LCNF_erasedExpr___closed__0);
return v___x_74_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_anyExpr___closed__2(void){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_78_ = lean_box(0);
v___x_79_ = ((lean_object*)(l_Lean_Compiler_LCNF_anyExpr___closed__1));
v___x_80_ = l_Lean_mkConst(v___x_79_, v___x_78_);
return v___x_80_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_anyExpr(void){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = lean_obj_once(&l_Lean_Compiler_LCNF_anyExpr___closed__2, &l_Lean_Compiler_LCNF_anyExpr___closed__2_once, _init_l_Lean_Compiler_LCNF_anyExpr___closed__2);
return v___x_81_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isVoid(lean_object* v_e_85_){
_start:
{
lean_object* v___x_86_; uint8_t v___x_87_; 
v___x_86_ = ((lean_object*)(l_Lean_Expr_isVoid___closed__1));
v___x_87_ = l_Lean_Expr_isAppOf(v_e_85_, v___x_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isVoid___boxed(lean_object* v_e_88_){
_start:
{
uint8_t v_res_89_; lean_object* v_r_90_; 
v_res_89_ = l_Lean_Expr_isVoid(v_e_88_);
lean_dec_ref(v_e_88_);
v_r_90_ = lean_box(v_res_89_);
return v_r_90_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isErased(lean_object* v_e_91_){
_start:
{
lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_92_ = ((lean_object*)(l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__2));
v___x_93_ = l_Lean_Expr_isAppOf(v_e_91_, v___x_92_);
return v___x_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isErased___boxed(lean_object* v_e_94_){
_start:
{
uint8_t v_res_95_; lean_object* v_r_96_; 
v_res_95_ = l_Lean_Expr_isErased(v_e_94_);
lean_dec_ref(v_e_94_);
v_r_96_ = lean_box(v_res_95_);
return v_r_96_;
}
}
LEAN_EXPORT uint8_t l_Lean_Expr_isAny(lean_object* v_e_97_){
_start:
{
lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_98_ = ((lean_object*)(l_Lean_Compiler_LCNF_anyExpr___closed__1));
v___x_99_ = l_Lean_Expr_isAppOf(v_e_97_, v___x_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_isAny___boxed(lean_object* v_e_100_){
_start:
{
uint8_t v_res_101_; lean_object* v_r_102_; 
v_res_101_ = l_Lean_Expr_isAny(v_e_100_);
lean_dec_ref(v_e_100_);
v_r_102_ = lean_box(v_res_101_);
return v_r_102_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isPropFormerTypeQuick(lean_object* v_x_103_){
_start:
{
switch(lean_ptr_tag(v_x_103_))
{
case 7:
{
lean_object* v_body_104_; 
v_body_104_ = lean_ctor_get(v_x_103_, 2);
v_x_103_ = v_body_104_;
goto _start;
}
case 3:
{
lean_object* v_u_106_; 
v_u_106_ = lean_ctor_get(v_x_103_, 0);
if (lean_obj_tag(v_u_106_) == 0)
{
uint8_t v___x_107_; 
v___x_107_ = 1;
return v___x_107_;
}
else
{
uint8_t v___x_108_; 
v___x_108_ = 0;
return v___x_108_;
}
}
default: 
{
uint8_t v___x_109_; 
v___x_109_ = 0;
return v___x_109_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isPropFormerTypeQuick___boxed(lean_object* v_x_110_){
_start:
{
uint8_t v_res_111_; lean_object* v_r_112_; 
v_res_111_ = l_Lean_Compiler_LCNF_isPropFormerTypeQuick(v_x_110_);
lean_dec_ref(v_x_110_);
v_r_112_ = lean_box(v_res_111_);
return v_r_112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg___lam__0(lean_object* v_k_113_, lean_object* v_b_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_){
_start:
{
lean_object* v___x_120_; 
lean_inc(v___y_118_);
lean_inc_ref(v___y_117_);
lean_inc(v___y_116_);
lean_inc_ref(v___y_115_);
v___x_120_ = lean_apply_6(v_k_113_, v_b_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_120_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_120_);
lean_dec_ref(v___x_120_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg___lam__0___boxed(lean_object* v_k_121_, lean_object* v_b_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_){
_start:
{
lean_object* v_res_128_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg___lam__0(v_k_121_, v_b_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_);
v_res_128_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_128_, 0, _res.v0);
}
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
return v_res_128_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg(lean_object* v_name_129_, uint8_t v_bi_130_, lean_object* v_type_131_, lean_object* v_k_132_, uint8_t v_kind_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_){
_start:
{
lean_object* v___f_139_; lean_object* v___y_140_; uint8_t v___y_141_; 
v___f_139_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_139_, 0, v_k_132_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_129_, v_bi_130_, v_type_131_, v___f_139_, v_kind_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_);
v___y_140_ = _res.v0;
v___y_141_ = _res.v1;
}
if (v___y_141_ == 0)
{
uint8_t v_tag_142_; 
v_tag_142_ = 0;
struct lean_results_1 _res = {v___y_140_, v_tag_142_};
return _res;
}
else
{
uint8_t v_tag_143_; 
v_tag_143_ = 1;
struct lean_results_1 _res = {v___y_140_, v_tag_143_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg___boxed(lean_object* v_name_144_, lean_object* v_bi_145_, lean_object* v_type_146_, lean_object* v_k_147_, lean_object* v_kind_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_){
_start:
{
uint8_t v_bi_boxed_154_; uint8_t v_kind_boxed_155_; lean_object* v_res_156_; 
v_bi_boxed_154_ = lean_unbox(v_bi_145_);
v_kind_boxed_155_ = lean_unbox(v_kind_148_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg(v_name_144_, v_bi_boxed_154_, v_type_146_, v_k_147_, v_kind_boxed_155_, v___y_149_, v___y_150_, v___y_151_, v___y_152_);
v_res_156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_156_, 0, _res.v0);
}
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
lean_dec(v___y_150_);
lean_dec_ref(v___y_149_);
return v_res_156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0(lean_object* v_00_u03b1_157_, lean_object* v_name_158_, uint8_t v_bi_159_, lean_object* v_type_160_, lean_object* v_k_161_, uint8_t v_kind_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg(v_name_158_, v_bi_159_, v_type_160_, v_k_161_, v_kind_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___boxed(lean_object* v_00_u03b1_170_, lean_object* v_name_171_, lean_object* v_bi_172_, lean_object* v_type_173_, lean_object* v_k_174_, lean_object* v_kind_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_){
_start:
{
uint8_t v_bi_boxed_181_; uint8_t v_kind_boxed_182_; lean_object* v_res_183_; 
v_bi_boxed_181_ = lean_unbox(v_bi_172_);
v_kind_boxed_182_ = lean_unbox(v_kind_175_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0(v_00_u03b1_170_, v_name_171_, v_bi_boxed_181_, v_type_173_, v_k_174_, v_kind_boxed_182_, v___y_176_, v___y_177_, v___y_178_, v___y_179_);
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
lean_dec(v___y_179_);
lean_dec_ref(v___y_178_);
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
return v_res_183_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___lam__0___boxed(lean_object* v_xs_186_, lean_object* v_body_187_, lean_object* v_x_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
lean_object* v_res_194_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___lam__0(v_xs_186_, v_body_187_, v_x_188_, v___y_189_, v___y_190_, v___y_191_, v___y_192_);
v_res_194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_194_, 0, _res.v0);
}
lean_dec(v___y_192_);
lean_dec_ref(v___y_191_);
lean_dec(v___y_190_);
lean_dec_ref(v___y_189_);
return v_res_194_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go(lean_object* v_type_195_, lean_object* v_xs_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v___y_211_; lean_object* v___y_212_; lean_object* v___y_213_; lean_object* v___y_214_; 
switch(lean_ptr_tag(v_type_195_))
{
case 3:
{
lean_object* v_u_223_; 
v_u_223_ = lean_ctor_get(v_type_195_, 0);
if (lean_obj_tag(v_u_223_) == 0)
{
lean_dec_ref_known(v_type_195_, 1);
lean_dec_ref(v_xs_196_);
goto v___jp_202_;
}
else
{
v___y_211_ = v_a_197_;
v___y_212_ = v_a_198_;
v___y_213_ = v_a_199_;
v___y_214_ = v_a_200_;
goto v___jp_210_;
}
}
case 7:
{
lean_object* v_binderName_224_; lean_object* v_binderType_225_; lean_object* v_body_226_; uint8_t v_binderInfo_227_; lean_object* v___f_228_; lean_object* v___x_229_; uint8_t v___x_230_; 
v_binderName_224_ = lean_ctor_get(v_type_195_, 0);
lean_inc(v_binderName_224_);
v_binderType_225_ = lean_ctor_get(v_type_195_, 1);
lean_inc_ref(v_binderType_225_);
v_body_226_ = lean_ctor_get(v_type_195_, 2);
lean_inc_ref(v_body_226_);
v_binderInfo_227_ = lean_ctor_get_uint8(v_type_195_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_type_195_, 3);
lean_inc_ref(v_xs_196_);
v___f_228_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___lam__0___boxed), 8, 2);
lean_closure_set(v___f_228_, 0, v_xs_196_);
lean_closure_set(v___f_228_, 1, v_body_226_);
v___x_229_ = lean_expr_instantiate_rev(v_binderType_225_, v_xs_196_);
lean_dec_ref(v_xs_196_);
lean_dec_ref(v_binderType_225_);
v___x_230_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg(v_binderName_224_, v_binderInfo_227_, v___x_229_, v___f_228_, v___x_230_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
}
default: 
{
v___y_211_ = v_a_197_;
v___y_212_ = v_a_198_;
v___y_213_ = v_a_199_;
v___y_214_ = v_a_200_;
goto v___jp_210_;
}
}
v___jp_202_:
{
uint8_t v___x_203_; uint8_t v_tag_204_; lean_object* v___x_205_; 
v___x_203_ = 1;
v_tag_204_ = 0;
v___x_205_ = lean_box(v___x_203_);
struct lean_results_1 _res = {v___x_205_, v_tag_204_};
return _res;
}
v___jp_206_:
{
uint8_t v___x_207_; uint8_t v_tag_208_; lean_object* v___x_209_; 
v___x_207_ = 0;
v_tag_208_ = 0;
v___x_209_ = lean_box(v___x_207_);
struct lean_results_1 _res = {v___x_209_, v_tag_208_};
return _res;
}
v___jp_210_:
{
lean_object* v___x_215_; lean_object* v___y_216_; uint8_t v___y_217_; 
v___x_215_ = lean_expr_instantiate_rev(v_type_195_, v_xs_196_);
lean_dec_ref(v_xs_196_);
lean_dec_ref(v_type_195_);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___x_215_, v___y_211_, v___y_212_, v___y_213_, v___y_214_);
v___y_216_ = _res.v0;
v___y_217_ = _res.v1;
}
if (v___y_217_ == 0)
{
switch(lean_obj_tag(v___y_216_))
{
case 3:
{
lean_object* v_u_218_; 
v_u_218_ = lean_ctor_get(v___y_216_, 0);
lean_inc(v_u_218_);
lean_dec_ref_known(v___y_216_, 1);
if (lean_obj_tag(v_u_218_) == 0)
{
goto v___jp_202_;
}
else
{
lean_dec(v_u_218_);
goto v___jp_206_;
}
}
case 7:
{
lean_object* v___x_219_; 
v___x_219_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___closed__0));
v_type_195_ = v___y_216_;
v_xs_196_ = v___x_219_;
v_a_197_ = v___y_211_;
v_a_198_ = v___y_212_;
v_a_199_ = v___y_213_;
v_a_200_ = v___y_214_;
goto _start;
}
default: 
{
lean_dec(v___y_216_);
goto v___jp_206_;
}
}
}
else
{
uint8_t v_tag_222_; 
v_tag_222_ = 1;
struct lean_results_1 _res = {v___y_216_, v_tag_222_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___lam__0(lean_object* v_xs_233_, lean_object* v_body_234_, lean_object* v_x_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_){
_start:
{
lean_object* v___x_241_; 
v___x_241_ = lean_array_push(v_xs_233_, v_x_235_);
return l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go(v_body_234_, v___x_241_, v___y_236_, v___y_237_, v___y_238_, v___y_239_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___boxed(lean_object* v_type_244_, lean_object* v_xs_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_){
_start:
{
lean_object* v_res_251_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go(v_type_244_, v_xs_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_);
v_res_251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_251_, 0, _res.v0);
}
lean_dec(v_a_249_);
lean_dec_ref(v_a_248_);
lean_dec(v_a_247_);
lean_dec_ref(v_a_246_);
return v_res_251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isPropFormerType(lean_object* v_type_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_){
_start:
{
uint8_t v___x_258_; 
v___x_258_ = l_Lean_Compiler_LCNF_isPropFormerTypeQuick(v_type_252_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; 
v___x_259_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___closed__0));
return l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go(v_type_252_, v___x_259_, v_a_253_, v_a_254_, v_a_255_, v_a_256_);
}
else
{
uint8_t v_tag_262_; lean_object* v___x_263_; 
lean_dec_ref(v_type_252_);
v_tag_262_ = 0;
v___x_263_ = lean_box(v___x_258_);
struct lean_results_1 _res = {v___x_263_, v_tag_262_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isPropFormerType___boxed(lean_object* v_type_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_res_270_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isPropFormerType(v_type_264_, v_a_265_, v_a_266_, v_a_267_, v_a_268_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec(v_a_268_);
lean_dec_ref(v_a_267_);
lean_dec(v_a_266_);
lean_dec_ref(v_a_265_);
return v_res_270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isPropFormer(lean_object* v_e_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_){
_start:
{
lean_object* v___x_277_; 
v___x_277_ = lean_infer_type(v_e_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_);
if (lean_ptr_tag(v___x_277_) == 0)
{
lean_object* v_a_278_; 
v_a_278_ = lean_ctor_get(v___x_277_, 0);
lean_inc(v_a_278_);
lean_dec_ref_known(v___x_277_, 1);
return l_Lean_Compiler_LCNF_isPropFormerType(v_a_278_, v_a_272_, v_a_273_, v_a_274_, v_a_275_);
}
else
{
lean_object* v_a_281_; uint8_t v_tag_282_; 
v_a_281_ = lean_ctor_get(v___x_277_, 0);
lean_inc(v_a_281_);
lean_dec_ref_known(v___x_277_, 1);
v_tag_282_ = 1;
struct lean_results_1 _res = {v_a_281_, v_tag_282_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isPropFormer___boxed(lean_object* v_e_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isPropFormer(v_e_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
lean_dec(v_a_285_);
lean_dec_ref(v_a_284_);
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_whnfEta(lean_object* v_type_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
lean_object* v___y_297_; lean_object* v___x_312_; uint8_t v_transparency_313_; uint8_t v___x_314_; uint8_t v___x_315_; 
v___x_312_ = l_Lean_Meta_Context_config(v_a_291_);
v_transparency_313_ = lean_ctor_get_uint8(v___x_312_, 9);
lean_dec_ref(v___x_312_);
v___x_314_ = 0;
v___x_315_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_313_, v___x_314_);
if (v___x_315_ == 0)
{
lean_object* v_keyedConfig_316_; uint8_t v_trackZetaDelta_317_; lean_object* v_zetaDeltaSet_318_; lean_object* v_lctx_319_; lean_object* v_localInstances_320_; lean_object* v_defEqCtx_x3f_321_; lean_object* v_synthPendingDepth_322_; lean_object* v_customCanUnfoldPredicate_x3f_323_; uint8_t v_univApprox_324_; uint8_t v_inTypeClassResolution_325_; uint8_t v_cacheInferType_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v_keyedConfig_316_ = lean_ctor_get(v_a_291_, 0);
v_trackZetaDelta_317_ = lean_ctor_get_uint8(v_a_291_, sizeof(void*)*7);
v_zetaDeltaSet_318_ = lean_ctor_get(v_a_291_, 1);
v_lctx_319_ = lean_ctor_get(v_a_291_, 2);
v_localInstances_320_ = lean_ctor_get(v_a_291_, 3);
v_defEqCtx_x3f_321_ = lean_ctor_get(v_a_291_, 4);
v_synthPendingDepth_322_ = lean_ctor_get(v_a_291_, 5);
v_customCanUnfoldPredicate_x3f_323_ = lean_ctor_get(v_a_291_, 6);
v_univApprox_324_ = lean_ctor_get_uint8(v_a_291_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_325_ = lean_ctor_get_uint8(v_a_291_, sizeof(void*)*7 + 2);
v_cacheInferType_326_ = lean_ctor_get_uint8(v_a_291_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_316_);
v___x_327_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_314_, v_keyedConfig_316_);
lean_inc(v_customCanUnfoldPredicate_x3f_323_);
lean_inc(v_synthPendingDepth_322_);
lean_inc(v_defEqCtx_x3f_321_);
lean_inc_ref(v_localInstances_320_);
lean_inc_ref(v_lctx_319_);
lean_inc(v_zetaDeltaSet_318_);
v___x_328_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_328_, 0, v___x_327_);
lean_ctor_set(v___x_328_, 1, v_zetaDeltaSet_318_);
lean_ctor_set(v___x_328_, 2, v_lctx_319_);
lean_ctor_set(v___x_328_, 3, v_localInstances_320_);
lean_ctor_set(v___x_328_, 4, v_defEqCtx_x3f_321_);
lean_ctor_set(v___x_328_, 5, v_synthPendingDepth_322_);
lean_ctor_set(v___x_328_, 6, v_customCanUnfoldPredicate_x3f_323_);
lean_ctor_set_uint8(v___x_328_, sizeof(void*)*7, v_trackZetaDelta_317_);
lean_ctor_set_uint8(v___x_328_, sizeof(void*)*7 + 1, v_univApprox_324_);
lean_ctor_set_uint8(v___x_328_, sizeof(void*)*7 + 2, v_inTypeClassResolution_325_);
lean_ctor_set_uint8(v___x_328_, sizeof(void*)*7 + 3, v_cacheInferType_326_);
v___x_329_ = lean_whnf(v_type_290_, v___x_328_, v_a_292_, v_a_293_, v_a_294_);
lean_dec_ref_known(v___x_328_, 7);
v___y_297_ = v___x_329_;
goto v___jp_296_;
}
else
{
lean_object* v___x_330_; 
v___x_330_ = lean_whnf(v_type_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_);
v___y_297_ = v___x_330_;
goto v___jp_296_;
}
v___jp_296_:
{
if (lean_ptr_tag(v___y_297_) == 0)
{
lean_object* v_a_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_309_; 
v_a_298_ = lean_ctor_get(v___y_297_, 0);
v_isSharedCheck_309_ = !lean_is_exclusive(v___y_297_);
if (v_isSharedCheck_309_ == 0)
{
v___x_300_ = v___y_297_;
v_isShared_301_ = v_isSharedCheck_309_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_a_298_);
lean_dec(v___y_297_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_309_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_303_; 
lean_inc(v_a_298_);
if (v_isShared_301_ == 0)
{
v___x_303_ = v___x_300_;
goto v_reusejp_302_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v_a_298_);
v___x_303_ = v_reuseFailAlloc_308_;
goto v_reusejp_302_;
}
v_reusejp_302_:
{
lean_object* v___x_304_; uint8_t v___x_305_; 
lean_inc(v_a_298_);
v___x_304_ = l_Lean_Expr_eta(v_a_298_);
v___x_305_ = lean_expr_eqv(v___x_304_, v_a_298_);
lean_dec(v_a_298_);
if (v___x_305_ == 0)
{
lean_dec_ref(v___x_303_);
v_type_290_ = v___x_304_;
goto _start;
}
else
{
lean_dec_ref(v___x_304_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_303_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_303_);
lean_dec_ref(v___x_303_);
return _res;
}
}
}
}
else
{
lean_object* v_a_310_; uint8_t v_tag_311_; 
v_a_310_ = lean_ctor_get(v___y_297_, 0);
lean_inc(v_a_310_);
lean_dec_ref_known(v___y_297_, 1);
v_tag_311_ = 1;
struct lean_results_1 _res = {v_a_310_, v_tag_311_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_whnfEta___boxed(lean_object* v_type_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
lean_object* v_res_337_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_whnfEta(v_type_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_);
v_res_337_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_337_, 0, _res.v0);
}
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
lean_dec(v_a_333_);
lean_dec_ref(v_a_332_);
return v_res_337_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4_spec__5(lean_object* v_msgData_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
lean_object* v___x_344_; lean_object* v_env_345_; uint8_t v___x_346_; lean_object* v_env_347_; lean_object* v___x_348_; lean_object* v_toCold_349_; lean_object* v_mctx_350_; lean_object* v_lctx_351_; lean_object* v_options_352_; lean_object* v___x_353_; lean_object* v___x_354_; uint8_t v_tag_355_; 
v___x_344_ = lean_st_ref_get(v___y_342_);
v_env_345_ = lean_ctor_get(v___x_344_, 0);
lean_inc_ref(v_env_345_);
lean_dec(v___x_344_);
v___x_346_ = 0;
v_env_347_ = l_Lean_Environment_setRecordingDeps(v_env_345_, v___x_346_);
v___x_348_ = lean_st_ref_get(v___y_340_);
v_toCold_349_ = lean_ctor_get(v___y_341_, 0);
v_mctx_350_ = lean_ctor_get(v___x_348_, 0);
lean_inc_ref(v_mctx_350_);
lean_dec(v___x_348_);
v_lctx_351_ = lean_ctor_get(v___y_339_, 2);
v_options_352_ = lean_ctor_get(v_toCold_349_, 2);
lean_inc_ref(v_options_352_);
lean_inc_ref(v_lctx_351_);
v___x_353_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_353_, 0, v_env_347_);
lean_ctor_set(v___x_353_, 1, v_mctx_350_);
lean_ctor_set(v___x_353_, 2, v_lctx_351_);
lean_ctor_set(v___x_353_, 3, v_options_352_);
v___x_354_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_354_, 0, v___x_353_);
lean_ctor_set(v___x_354_, 1, v_msgData_338_);
v_tag_355_ = 0;
struct lean_results_1 _res = {v___x_354_, v_tag_355_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4_spec__5___boxed(lean_object* v_msgData_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_){
_start:
{
lean_object* v_res_362_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4_spec__5(v_msgData_356_, v___y_357_, v___y_358_, v___y_359_, v___y_360_);
v_res_362_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_362_, 0, _res.v0);
}
lean_dec(v___y_360_);
lean_dec_ref(v___y_359_);
lean_dec(v___y_358_);
lean_dec_ref(v___y_357_);
return v_res_362_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___redArg(lean_object* v_msg_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_){
_start:
{
lean_object* v_ref_369_; lean_object* v___y_370_; uint8_t v___y_371_; lean_object* v___x_372_; uint8_t v_tag_373_; 
v_ref_369_ = lean_ctor_get(v___y_366_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4_spec__5(v_msg_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_);
v___y_370_ = _res.v0;
v___y_371_ = _res.v1;
}
lean_inc(v_ref_369_);
v___x_372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_372_, 0, v_ref_369_);
lean_ctor_set(v___x_372_, 1, v___y_370_);
v_tag_373_ = 1;
struct lean_results_1 _res = {v___x_372_, v_tag_373_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___redArg___boxed(lean_object* v_msg_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_){
_start:
{
lean_object* v_res_380_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___redArg(v_msg_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_);
v_res_380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_380_, 0, _res.v0);
}
lean_dec(v___y_378_);
lean_dec_ref(v___y_377_);
lean_dec(v___y_376_);
lean_dec_ref(v___y_375_);
return v_res_380_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9___redArg(lean_object* v_ref_381_, lean_object* v_msg_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_){
_start:
{
lean_object* v_toCold_388_; lean_object* v_currRecDepth_389_; lean_object* v_ref_390_; uint16_t v_optionFlags_391_; uint8_t v_suppressElabErrors_392_; uint8_t v_checkDeprecated_393_; uint8_t v_isRecordingDeps_394_; lean_object* v_ref_395_; lean_object* v___x_396_; lean_object* v___y_397_; uint8_t v___y_398_; 
v_toCold_388_ = lean_ctor_get(v___y_385_, 0);
v_currRecDepth_389_ = lean_ctor_get(v___y_385_, 1);
v_ref_390_ = lean_ctor_get(v___y_385_, 2);
v_optionFlags_391_ = lean_ctor_get_uint16(v___y_385_, sizeof(void*)*3);
v_suppressElabErrors_392_ = lean_ctor_get_uint8(v___y_385_, sizeof(void*)*3 + 2);
v_checkDeprecated_393_ = lean_ctor_get_uint8(v___y_385_, sizeof(void*)*3 + 3);
v_isRecordingDeps_394_ = lean_ctor_get_uint8(v___y_385_, sizeof(void*)*3 + 4);
v_ref_395_ = l_Lean_replaceRef(v_ref_381_, v_ref_390_);
lean_inc(v_currRecDepth_389_);
lean_inc_ref(v_toCold_388_);
v___x_396_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_396_, 0, v_toCold_388_);
lean_ctor_set(v___x_396_, 1, v_currRecDepth_389_);
lean_ctor_set(v___x_396_, 2, v_ref_395_);
lean_ctor_set_uint16(v___x_396_, sizeof(void*)*3, v_optionFlags_391_);
lean_ctor_set_uint8(v___x_396_, sizeof(void*)*3 + 2, v_suppressElabErrors_392_);
lean_ctor_set_uint8(v___x_396_, sizeof(void*)*3 + 3, v_checkDeprecated_393_);
lean_ctor_set_uint8(v___x_396_, sizeof(void*)*3 + 4, v_isRecordingDeps_394_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___redArg(v_msg_382_, v___y_383_, v___y_384_, v___x_396_, v___y_386_);
v___y_397_ = _res.v0;
v___y_398_ = _res.v1;
}
lean_dec_ref_known(v___x_396_, 3);
struct lean_results_1 _res = {v___y_397_, v___y_398_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9___redArg___boxed(lean_object* v_ref_399_, lean_object* v_msg_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_){
_start:
{
lean_object* v_res_406_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9___redArg(v_ref_399_, v_msg_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_);
v_res_406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_406_, 0, _res.v0);
}
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
lean_dec(v___y_402_);
lean_dec_ref(v___y_401_);
lean_dec(v_ref_399_);
return v_res_406_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0(void){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_407_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__1(void){
_start:
{
lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_408_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_409_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_409_, 0, v___x_408_);
return v___x_409_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__2(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_410_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_411_ = lean_unsigned_to_nat(0u);
v___x_412_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_412_, 0, v___x_411_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
lean_ctor_set(v___x_412_, 2, v___x_411_);
lean_ctor_set(v___x_412_, 3, v___x_411_);
lean_ctor_set(v___x_412_, 4, v___x_410_);
lean_ctor_set(v___x_412_, 5, v___x_410_);
lean_ctor_set(v___x_412_, 6, v___x_410_);
lean_ctor_set(v___x_412_, 7, v___x_410_);
lean_ctor_set(v___x_412_, 8, v___x_410_);
lean_ctor_set(v___x_412_, 9, v___x_410_);
lean_ctor_set(v___x_412_, 10, v___x_410_);
return v___x_412_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__3(void){
_start:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v___x_413_ = lean_unsigned_to_nat(32u);
v___x_414_ = lean_mk_empty_array_with_capacity(v___x_413_);
v___x_415_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_415_, 0, v___x_414_);
return v___x_415_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__4(void){
_start:
{
size_t v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_416_ = ((size_t)5ULL);
v___x_417_ = lean_unsigned_to_nat(0u);
v___x_418_ = lean_unsigned_to_nat(32u);
v___x_419_ = lean_mk_empty_array_with_capacity(v___x_418_);
v___x_420_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__3);
v___x_421_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_421_, 0, v___x_420_);
lean_ctor_set(v___x_421_, 1, v___x_419_);
lean_ctor_set(v___x_421_, 2, v___x_417_);
lean_ctor_set(v___x_421_, 3, v___x_417_);
lean_ctor_set_usize(v___x_421_, 4, v___x_416_);
return v___x_421_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__5(void){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_422_ = lean_box(1);
v___x_423_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__4);
v___x_424_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__1);
v___x_425_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
lean_ctor_set(v___x_425_, 1, v___x_423_);
lean_ctor_set(v___x_425_, 2, v___x_422_);
return v___x_425_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__7(void){
_start:
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__6));
v___x_428_ = l_Lean_stringToMessageData(v___x_427_);
return v___x_428_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__9(void){
_start:
{
lean_object* v___x_430_; lean_object* v___x_431_; 
v___x_430_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__8));
v___x_431_ = l_Lean_stringToMessageData(v___x_430_);
return v___x_431_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__11(void){
_start:
{
lean_object* v___x_433_; lean_object* v___x_434_; 
v___x_433_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__10));
v___x_434_ = l_Lean_stringToMessageData(v___x_433_);
return v___x_434_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__13(void){
_start:
{
lean_object* v___x_436_; lean_object* v___x_437_; 
v___x_436_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__12));
v___x_437_ = l_Lean_stringToMessageData(v___x_436_);
return v___x_437_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__15(void){
_start:
{
lean_object* v___x_439_; lean_object* v___x_440_; 
v___x_439_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__14));
v___x_440_ = l_Lean_stringToMessageData(v___x_439_);
return v___x_440_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__17(void){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_442_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__16));
v___x_443_ = l_Lean_stringToMessageData(v___x_442_);
return v___x_443_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__19(void){
_start:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__18));
v___x_446_ = l_Lean_stringToMessageData(v___x_445_);
return v___x_446_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__21(void){
_start:
{
lean_object* v___x_448_; lean_object* v___x_449_; 
v___x_448_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__20));
v___x_449_ = l_Lean_stringToMessageData(v___x_448_);
return v___x_449_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__23(void){
_start:
{
lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_451_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__22));
v___x_452_ = l_Lean_stringToMessageData(v___x_451_);
return v___x_452_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__25(void){
_start:
{
lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_454_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__24));
v___x_455_ = l_Lean_stringToMessageData(v___x_454_);
return v___x_455_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__27(void){
_start:
{
lean_object* v___x_457_; lean_object* v___x_458_; 
v___x_457_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__26));
v___x_458_ = l_Lean_stringToMessageData(v___x_457_);
return v___x_458_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg(lean_object* v_msg_459_, lean_object* v_declHint_460_, lean_object* v___y_461_){
_start:
{
lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v_env_465_; uint8_t v___x_466_; 
v___x_463_ = lean_box(0);
v___x_464_ = lean_st_ref_get(v___y_461_);
v_env_465_ = lean_ctor_get(v___x_464_, 0);
lean_inc_ref(v_env_465_);
lean_dec(v___x_464_);
v___x_466_ = l_Lean_Name_isAnonymous(v_declHint_460_);
if (v___x_466_ == 0)
{
uint8_t v_isExporting_467_; 
v_isExporting_467_ = lean_ctor_get_uint8(v_env_465_, sizeof(void*)*13);
if (v_isExporting_467_ == 0)
{
uint8_t v_tag_468_; 
lean_dec_ref(v_env_465_);
lean_dec(v_declHint_460_);
v_tag_468_ = 0;
struct lean_results_1 _res = {v_msg_459_, v_tag_468_};
return _res;
}
else
{
lean_object* v___x_469_; uint8_t v___x_470_; 
lean_inc_ref(v_env_465_);
v___x_469_ = l_Lean_Environment_setExporting(v_env_465_, v___x_466_);
v___x_470_ = l_Lean_Environment_contains(v___x_469_, v_declHint_460_, v_isExporting_467_);
if (v___x_470_ == 0)
{
uint8_t v_tag_471_; 
lean_dec_ref(v___x_469_);
lean_dec_ref(v_env_465_);
lean_dec(v_declHint_460_);
v_tag_471_ = 0;
struct lean_results_1 _res = {v_msg_459_, v_tag_471_};
return _res;
}
else
{
lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v_c_477_; lean_object* v___x_478_; 
v___x_472_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__2);
v___x_473_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__5);
v___x_474_ = l_Lean_Options_empty;
lean_inc_ref(v___x_469_);
v___x_475_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_475_, 0, v___x_469_);
lean_ctor_set(v___x_475_, 1, v___x_472_);
lean_ctor_set(v___x_475_, 2, v___x_473_);
lean_ctor_set(v___x_475_, 3, v___x_474_);
lean_inc(v_declHint_460_);
v___x_476_ = l_Lean_MessageData_ofConstName(v_declHint_460_, v___x_466_);
v_c_477_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_477_, 0, v___x_475_);
lean_ctor_set(v_c_477_, 1, v___x_476_);
v___x_478_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_469_, v_declHint_460_);
lean_dec_ref(v___x_469_);
if (!lean_is_scalar(v___x_478_))
{
lean_object* v_val_486_; lean_object* v___x_487_; lean_object* v_modules_488_; lean_object* v_moduleNames_489_; lean_object* v_mod_490_; uint8_t v___x_503_; 
v_val_486_ = lean_ctor_get(v___x_478_, 0);
lean_inc(v_val_486_);
lean_dec_ref_known(v___x_478_, 1);
v___x_487_ = l_Lean_Environment_header(v_env_465_);
lean_dec_ref(v_env_465_);
v_modules_488_ = lean_ctor_get(v___x_487_, 3);
lean_inc_ref(v_modules_488_);
v_moduleNames_489_ = lean_ctor_get(v___x_487_, 4);
lean_inc_ref(v_moduleNames_489_);
lean_dec_ref(v___x_487_);
v_mod_490_ = lean_array_get(v___x_463_, v_moduleNames_489_, v_val_486_);
lean_dec_ref(v_moduleNames_489_);
v___x_503_ = l_Lean_isPrivateName(v_declHint_460_);
lean_dec(v_declHint_460_);
if (v___x_503_ == 0)
{
lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_504_ = lean_array_get_size(v_modules_488_);
v___x_505_ = lean_nat_dec_lt(v_val_486_, v___x_504_);
if (v___x_505_ == 0)
{
lean_dec_ref(v_modules_488_);
lean_dec(v_val_486_);
goto v___jp_491_;
}
else
{
lean_object* v___x_506_; lean_object* v_toImport_507_; uint8_t v_isExported_508_; 
v___x_506_ = lean_array_fget(v_modules_488_, v_val_486_);
lean_dec(v_val_486_);
lean_dec_ref(v_modules_488_);
v_toImport_507_ = lean_ctor_get(v___x_506_, 0);
lean_inc_ref(v_toImport_507_);
lean_dec(v___x_506_);
v_isExported_508_ = lean_ctor_get_uint8(v_toImport_507_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_507_);
if (v_isExported_508_ == 0)
{
goto v___jp_491_;
}
else
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; uint8_t v_tag_522_; 
v___x_509_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__17);
v___x_510_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_510_, 0, v___x_509_);
lean_ctor_set(v___x_510_, 1, v_c_477_);
v___x_511_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__19);
v___x_512_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_512_, 0, v___x_510_);
lean_ctor_set(v___x_512_, 1, v___x_511_);
v___x_513_ = l_Lean_MessageData_ofName(v_mod_490_);
lean_inc_ref(v___x_513_);
v___x_514_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_514_, 0, v___x_512_);
lean_ctor_set(v___x_514_, 1, v___x_513_);
v___x_515_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__21);
v___x_516_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_516_, 0, v___x_514_);
lean_ctor_set(v___x_516_, 1, v___x_515_);
v___x_517_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_517_, 0, v___x_516_);
lean_ctor_set(v___x_517_, 1, v___x_513_);
v___x_518_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__23);
v___x_519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_519_, 0, v___x_517_);
lean_ctor_set(v___x_519_, 1, v___x_518_);
v___x_520_ = l_Lean_MessageData_note(v___x_519_);
v___x_521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_521_, 0, v_msg_459_);
lean_ctor_set(v___x_521_, 1, v___x_520_);
v_tag_522_ = 0;
struct lean_results_1 _res = {v___x_521_, v_tag_522_};
return _res;
}
}
}
else
{
lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v_tag_533_; 
lean_dec_ref(v_modules_488_);
lean_dec(v_val_486_);
v___x_523_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__7);
v___x_524_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
lean_ctor_set(v___x_524_, 1, v_c_477_);
v___x_525_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__25);
v___x_526_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_526_, 0, v___x_524_);
lean_ctor_set(v___x_526_, 1, v___x_525_);
v___x_527_ = l_Lean_MessageData_ofName(v_mod_490_);
v___x_528_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_528_, 0, v___x_526_);
lean_ctor_set(v___x_528_, 1, v___x_527_);
v___x_529_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__27);
v___x_530_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_530_, 0, v___x_528_);
lean_ctor_set(v___x_530_, 1, v___x_529_);
v___x_531_ = l_Lean_MessageData_note(v___x_530_);
v___x_532_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_532_, 0, v_msg_459_);
lean_ctor_set(v___x_532_, 1, v___x_531_);
v_tag_533_ = 0;
struct lean_results_1 _res = {v___x_532_, v_tag_533_};
return _res;
}
v___jp_491_:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; uint8_t v_tag_502_; 
v___x_492_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__11);
v___x_493_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_493_, 0, v___x_492_);
lean_ctor_set(v___x_493_, 1, v_c_477_);
v___x_494_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__13);
v___x_495_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_495_, 0, v___x_493_);
lean_ctor_set(v___x_495_, 1, v___x_494_);
v___x_496_ = l_Lean_MessageData_ofName(v_mod_490_);
v___x_497_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_497_, 0, v___x_495_);
lean_ctor_set(v___x_497_, 1, v___x_496_);
v___x_498_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__15);
v___x_499_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_499_, 0, v___x_497_);
lean_ctor_set(v___x_499_, 1, v___x_498_);
v___x_500_ = l_Lean_MessageData_note(v___x_499_);
v___x_501_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_501_, 0, v_msg_459_);
lean_ctor_set(v___x_501_, 1, v___x_500_);
v_tag_502_ = 0;
struct lean_results_1 _res = {v___x_501_, v_tag_502_};
return _res;
}
}
else
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; uint8_t v_tag_485_; 
lean_dec_ref(v_env_465_);
lean_dec(v_declHint_460_);
v___x_479_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__7);
v___x_480_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_480_, 0, v___x_479_);
lean_ctor_set(v___x_480_, 1, v_c_477_);
v___x_481_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__9);
v___x_482_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_482_, 0, v___x_480_);
lean_ctor_set(v___x_482_, 1, v___x_481_);
v___x_483_ = l_Lean_MessageData_note(v___x_482_);
v___x_484_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_484_, 0, v_msg_459_);
lean_ctor_set(v___x_484_, 1, v___x_483_);
v_tag_485_ = 0;
struct lean_results_1 _res = {v___x_484_, v_tag_485_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_534_; 
lean_dec_ref(v_env_465_);
lean_dec(v_declHint_460_);
v_tag_534_ = 0;
struct lean_results_1 _res = {v_msg_459_, v_tag_534_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___boxed(lean_object* v_msg_535_, lean_object* v_declHint_536_, lean_object* v___y_537_, lean_object* v___y_538_){
_start:
{
lean_object* v_res_539_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg(v_msg_535_, v_declHint_536_, v___y_537_);
v_res_539_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_539_, 0, _res.v0);
}
lean_dec(v___y_537_);
return v_res_539_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8(lean_object* v_msg_540_, lean_object* v_declHint_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_){
_start:
{
lean_object* v___y_547_; uint8_t v___y_548_; lean_object* v___x_549_; lean_object* v___x_550_; uint8_t v_tag_551_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg(v_msg_540_, v_declHint_541_, v___y_545_);
v___y_547_ = _res.v0;
v___y_548_ = _res.v1;
}
v___x_549_ = l_Lean_unknownIdentifierMessageTag;
v___x_550_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_550_, 0, v___x_549_);
lean_ctor_set(v___x_550_, 1, v___y_547_);
v_tag_551_ = 0;
struct lean_results_1 _res = {v___x_550_, v_tag_551_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8___boxed(lean_object* v_msg_552_, lean_object* v_declHint_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
lean_object* v_res_559_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8(v_msg_552_, v_declHint_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_);
v_res_559_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_559_, 0, _res.v0);
}
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
return v_res_559_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7___redArg(lean_object* v_ref_560_, lean_object* v_msg_561_, lean_object* v_declHint_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_){
_start:
{
lean_object* v___y_568_; uint8_t v___y_569_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8(v_msg_561_, v_declHint_562_, v___y_563_, v___y_564_, v___y_565_, v___y_566_);
v___y_568_ = _res.v0;
v___y_569_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9___redArg(v_ref_560_, v___y_568_, v___y_563_, v___y_564_, v___y_565_, v___y_566_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7___redArg___boxed(lean_object* v_ref_572_, lean_object* v_msg_573_, lean_object* v_declHint_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_){
_start:
{
lean_object* v_res_580_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7___redArg(v_ref_572_, v_msg_573_, v_declHint_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
v_res_580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_580_, 0, _res.v0);
}
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
lean_dec(v_ref_572_);
return v_res_580_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_582_; lean_object* v___x_583_; 
v___x_582_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__0));
v___x_583_ = l_Lean_stringToMessageData(v___x_582_);
return v___x_583_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_585_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__2));
v___x_586_ = l_Lean_stringToMessageData(v___x_585_);
return v___x_586_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg(lean_object* v_ref_587_, lean_object* v_constName_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
lean_object* v___x_594_; uint8_t v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_594_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__1);
v___x_595_ = 0;
lean_inc(v_constName_588_);
v___x_596_ = l_Lean_MessageData_ofConstName(v_constName_588_, v___x_595_);
v___x_597_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_597_, 0, v___x_594_);
lean_ctor_set(v___x_597_, 1, v___x_596_);
v___x_598_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___closed__3);
v___x_599_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_599_, 0, v___x_597_);
lean_ctor_set(v___x_599_, 1, v___x_598_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7___redArg(v_ref_587_, v___x_599_, v_constName_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg___boxed(lean_object* v_ref_602_, lean_object* v_constName_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
lean_object* v_res_609_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg(v_ref_602_, v_constName_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v_res_609_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_609_, 0, _res.v0);
}
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
lean_dec(v_ref_602_);
return v_res_609_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3___redArg(lean_object* v_constName_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_){
_start:
{
lean_object* v_ref_616_; 
v_ref_616_ = lean_ctor_get(v___y_613_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg(v_ref_616_, v_constName_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3___redArg___boxed(lean_object* v_constName_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_){
_start:
{
lean_object* v_res_625_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3___redArg(v_constName_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_);
v_res_625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_625_, 0, _res.v0);
}
lean_dec(v___y_623_);
lean_dec_ref(v___y_622_);
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
return v_res_625_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3(lean_object* v_constName_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_){
_start:
{
lean_object* v___x_632_; lean_object* v_env_633_; uint8_t v___x_634_; lean_object* v___x_635_; 
v___x_632_ = lean_st_ref_get(v___y_630_);
v_env_633_ = lean_ctor_get(v___x_632_, 0);
lean_inc_ref(v_env_633_);
lean_dec(v___x_632_);
v___x_634_ = 0;
v___x_635_ = l_Lean_Environment_find_x3f(v_env_633_, v_constName_626_, v___x_634_);
lean_dec_ref(v_env_633_);
if (!lean_is_scalar(v___x_635_))
{
lean_object* v_val_638_; uint8_t v_tag_639_; 
lean_dec(v_constName_626_);
v_val_638_ = lean_ctor_get(v___x_635_, 0);
lean_inc(v_val_638_);
lean_dec_ref_known(v___x_635_, 1);
v_tag_639_ = 0;
struct lean_results_1 _res = {v_val_638_, v_tag_639_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3___redArg(v_constName_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3___boxed(lean_object* v_constName_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_){
_start:
{
lean_object* v_res_646_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3(v_constName_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_);
v_res_646_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_646_, 0, _res.v0);
}
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
return v_res_646_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__2(lean_object* v_as_647_, size_t v_sz_648_, size_t v_i_649_, lean_object* v_b_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_){
_start:
{
lean_object* v_a_657_; uint8_t v___x_665_; 
v___x_665_ = lean_usize_dec_lt(v_i_649_, v_sz_648_);
if (v___x_665_ == 0)
{
uint8_t v_tag_666_; 
v_tag_666_ = 0;
struct lean_results_1 _res = {v_b_650_, v_tag_666_};
return _res;
}
else
{
lean_object* v_a_667_; lean_object* v___y_668_; uint8_t v___y_669_; 
v_a_667_ = lean_array_uget_borrowed(v_as_647_, v_i_649_);
lean_inc(v_a_667_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_a_667_, v___y_651_, v___y_652_, v___y_653_, v___y_654_);
v___y_668_ = _res.v0;
v___y_669_ = _res.v1;
}
if (v___y_669_ == 0)
{
uint8_t v___x_670_; 
v___x_670_ = lean_unbox(v___y_668_);
lean_dec(v___y_668_);
if (v___x_670_ == 0)
{
lean_object* v___y_671_; uint8_t v___y_672_; 
lean_inc(v_a_667_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isPropFormer(v_a_667_, v___y_651_, v___y_652_, v___y_653_, v___y_654_);
v___y_671_ = _res.v0;
v___y_672_ = _res.v1;
}
if (v___y_672_ == 0)
{
uint8_t v___x_673_; 
v___x_673_ = lean_unbox(v___y_671_);
lean_dec(v___y_671_);
if (v___x_673_ == 0)
{
lean_object* v___y_674_; uint8_t v___y_675_; 
lean_inc(v_a_667_);
{
struct lean_results_1 _res = l_Lean_Meta_isTypeFormer(v_a_667_, v___y_651_, v___y_652_, v___y_653_, v___y_654_);
v___y_674_ = _res.v0;
v___y_675_ = _res.v1;
}
if (v___y_675_ == 0)
{
uint8_t v___x_676_; 
v___x_676_ = lean_unbox(v___y_674_);
lean_dec(v___y_674_);
if (v___x_676_ == 0)
{
lean_object* v___x_677_; lean_object* v___x_678_; 
v___x_677_ = lean_obj_once(&l_Lean_Compiler_LCNF_anyExpr___closed__2, &l_Lean_Compiler_LCNF_anyExpr___closed__2_once, _init_l_Lean_Compiler_LCNF_anyExpr___closed__2);
v___x_678_ = l_Lean_Expr_app___override(v_b_650_, v___x_677_);
v_a_657_ = v___x_678_;
goto v___jp_656_;
}
else
{
lean_object* v___y_679_; uint8_t v___y_680_; 
lean_inc(v_a_667_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go(v_a_667_, v___y_651_, v___y_652_, v___y_653_, v___y_654_);
v___y_679_ = _res.v0;
v___y_680_ = _res.v1;
}
if (v___y_680_ == 0)
{
lean_object* v___x_681_; 
v___x_681_ = l_Lean_Expr_app___override(v_b_650_, v___y_679_);
v_a_657_ = v___x_681_;
goto v___jp_656_;
}
else
{
lean_dec_ref(v_b_650_);
struct lean_results_1 _res = {v___y_679_, v___y_680_};
return _res;
}
}
}
else
{
uint8_t v_tag_682_; 
lean_dec_ref(v_b_650_);
v_tag_682_ = 1;
struct lean_results_1 _res = {v___y_674_, v_tag_682_};
return _res;
}
}
else
{
goto v___jp_662_;
}
}
else
{
uint8_t v_tag_683_; 
lean_dec_ref(v_b_650_);
v_tag_683_ = 1;
struct lean_results_1 _res = {v___y_671_, v_tag_683_};
return _res;
}
}
else
{
goto v___jp_662_;
}
}
else
{
uint8_t v_tag_684_; 
lean_dec_ref(v_b_650_);
v_tag_684_ = 1;
struct lean_results_1 _res = {v___y_668_, v_tag_684_};
return _res;
}
}
v___jp_656_:
{
size_t v___x_658_; size_t v___x_659_; 
v___x_658_ = ((size_t)1ULL);
v___x_659_ = lean_usize_add(v_i_649_, v___x_658_);
v_i_649_ = v___x_659_;
v_b_650_ = v_a_657_;
goto _start;
}
v___jp_662_:
{
lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_663_ = l_Lean_Compiler_LCNF_erasedExpr;
v___x_664_ = l_Lean_Expr_app___override(v_b_650_, v___x_663_);
v_a_657_ = v___x_664_;
goto v___jp_656_;
}
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___closed__1(void){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_686_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___closed__0));
v___x_687_ = l_Lean_stringToMessageData(v___x_686_);
return v___x_687_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp(lean_object* v_f_688_, lean_object* v_args_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_){
_start:
{
lean_object* v_fNew_696_; lean_object* v___y_697_; lean_object* v___y_698_; lean_object* v___y_699_; lean_object* v___y_700_; 
switch(lean_ptr_tag(v_f_688_))
{
case 4:
{
lean_object* v_declName_705_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v___y_709_; lean_object* v___y_710_; lean_object* v___x_716_; lean_object* v_env_717_; uint8_t v_isExporting_718_; 
v_declName_705_ = lean_ctor_get(v_f_688_, 0);
v___x_716_ = lean_st_ref_get(v_a_693_);
v_env_717_ = lean_ctor_get(v___x_716_, 0);
lean_inc_ref(v_env_717_);
lean_dec(v___x_716_);
v_isExporting_718_ = lean_ctor_get_uint8(v_env_717_, sizeof(void*)*13);
lean_dec_ref(v_env_717_);
if (v_isExporting_718_ == 0)
{
v___y_707_ = v_a_690_;
v___y_708_ = v_a_691_;
v___y_709_ = v_a_692_;
v___y_710_ = v_a_693_;
goto v___jp_706_;
}
else
{
uint8_t v___x_719_; 
v___x_719_ = l_Lean_isPrivateName(v_declName_705_);
if (v___x_719_ == 0)
{
v___y_707_ = v_a_690_;
v___y_708_ = v_a_691_;
v___y_709_ = v_a_692_;
v___y_710_ = v_a_693_;
goto v___jp_706_;
}
else
{
lean_object* v___x_720_; lean_object* v___y_721_; uint8_t v___y_722_; 
v___x_720_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___closed__1, &l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___closed__1_once, _init_l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___redArg(v___x_720_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
v___y_721_ = _res.v0;
v___y_722_ = _res.v1;
}
if (v___y_722_ == 0)
{
lean_dec(v___y_721_);
v___y_707_ = v_a_690_;
v___y_708_ = v_a_691_;
v___y_709_ = v_a_692_;
v___y_710_ = v_a_693_;
goto v___jp_706_;
}
else
{
uint8_t v_tag_723_; 
lean_dec_ref_known(v_f_688_, 2);
v_tag_723_ = 1;
struct lean_results_1 _res = {v___y_721_, v_tag_723_};
return _res;
}
}
}
v___jp_706_:
{
lean_object* v___y_711_; uint8_t v___y_712_; 
lean_inc(v_declName_705_);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3(v_declName_705_, v___y_707_, v___y_708_, v___y_709_, v___y_710_);
v___y_711_ = _res.v0;
v___y_712_ = _res.v1;
}
if (v___y_712_ == 0)
{
if (lean_obj_tag(v___y_711_) == 5)
{
lean_dec_ref_known(v___y_711_, 1);
v_fNew_696_ = v_f_688_;
v___y_697_ = v___y_707_;
v___y_698_ = v___y_708_;
v___y_699_ = v___y_709_;
v___y_700_ = v___y_710_;
goto v___jp_695_;
}
else
{
lean_object* v___x_713_; uint8_t v_tag_714_; 
lean_dec(v___y_711_);
lean_dec_ref_known(v_f_688_, 2);
v___x_713_ = l_Lean_Compiler_LCNF_anyExpr;
v_tag_714_ = 0;
struct lean_results_1 _res = {v___x_713_, v_tag_714_};
return _res;
}
}
else
{
uint8_t v_tag_715_; 
lean_dec_ref_known(v_f_688_, 2);
v_tag_715_ = 1;
struct lean_results_1 _res = {v___y_711_, v_tag_715_};
return _res;
}
}
}
case 1:
{
v_fNew_696_ = v_f_688_;
v___y_697_ = v_a_690_;
v___y_698_ = v_a_691_;
v___y_699_ = v_a_692_;
v___y_700_ = v_a_693_;
goto v___jp_695_;
}
default: 
{
lean_object* v___x_724_; uint8_t v_tag_725_; 
lean_dec_ref(v_f_688_);
v___x_724_ = l_Lean_Compiler_LCNF_anyExpr;
v_tag_725_ = 0;
struct lean_results_1 _res = {v___x_724_, v_tag_725_};
return _res;
}
}
v___jp_695_:
{
size_t v_sz_701_; size_t v___x_702_; 
v_sz_701_ = lean_array_size(v_args_689_);
v___x_702_ = ((size_t)0ULL);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__2(v_args_689_, v_sz_701_, v___x_702_, v_fNew_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_);
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___lam__0(lean_object* v_binderType_726_, lean_object* v_body_727_, lean_object* v_binderName_728_, uint8_t v_binderInfo_729_, lean_object* v_x_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_){
_start:
{
lean_object* v___y_736_; uint8_t v___y_737_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go(v_binderType_726_, v___y_731_, v___y_732_, v___y_733_, v___y_734_);
v___y_736_ = _res.v0;
v___y_737_ = _res.v1;
}
if (v___y_737_ == 0)
{
lean_object* v___x_738_; lean_object* v___y_739_; uint8_t v___y_740_; 
v___x_738_ = lean_expr_instantiate1(v_body_727_, v_x_730_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go(v___x_738_, v___y_731_, v___y_732_, v___y_733_, v___y_734_);
v___y_739_ = _res.v0;
v___y_740_ = _res.v1;
}
if (v___y_740_ == 0)
{
uint8_t v___x_741_; 
v___x_741_ = l_Lean_Expr_isErased(v___y_739_);
if (v___x_741_ == 0)
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v_tag_747_; 
v___x_742_ = lean_unsigned_to_nat(1u);
v___x_743_ = lean_mk_empty_array_with_capacity(v___x_742_);
v___x_744_ = lean_array_push(v___x_743_, v_x_730_);
v___x_745_ = lean_expr_abstract(v___y_739_, v___x_744_);
lean_dec_ref(v___x_744_);
lean_dec(v___y_739_);
v___x_746_ = l_Lean_Expr_lam___override(v_binderName_728_, v___y_736_, v___x_745_, v_binderInfo_729_);
v_tag_747_ = 0;
struct lean_results_1 _res = {v___x_746_, v_tag_747_};
return _res;
}
else
{
lean_dec(v___y_736_);
lean_dec_ref(v_x_730_);
lean_dec(v_binderName_728_);
struct lean_results_1 _res = {v___y_739_, v___y_740_};
return _res;
}
}
else
{
lean_dec(v___y_736_);
lean_dec_ref(v_x_730_);
lean_dec(v_binderName_728_);
struct lean_results_1 _res = {v___y_739_, v___y_740_};
return _res;
}
}
else
{
lean_dec_ref(v_x_730_);
lean_dec(v_binderName_728_);
struct lean_results_1 _res = {v___y_736_, v___y_737_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___lam__0___boxed(lean_object* v_binderType_748_, lean_object* v_body_749_, lean_object* v_binderName_750_, lean_object* v_binderInfo_751_, lean_object* v_x_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_){
_start:
{
uint8_t v_binderInfo_7335__boxed_758_; lean_object* v_res_759_; 
v_binderInfo_7335__boxed_758_ = lean_unbox(v_binderInfo_751_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___lam__0(v_binderType_748_, v_body_749_, v_binderName_750_, v_binderInfo_7335__boxed_758_, v_x_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_);
v_res_759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_759_, 0, _res.v0);
}
lean_dec(v___y_756_);
lean_dec_ref(v___y_755_);
lean_dec(v___y_754_);
lean_dec_ref(v___y_753_);
lean_dec_ref(v_body_749_);
return v_res_759_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go(lean_object* v_type_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_){
_start:
{
lean_object* v___y_774_; uint8_t v___y_775_; 
lean_inc_ref(v_type_765_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
v___y_774_ = _res.v0;
v___y_775_ = _res.v1;
}
if (v___y_775_ == 0)
{
uint8_t v___x_776_; 
v___x_776_ = lean_unbox(v___y_774_);
lean_dec(v___y_774_);
if (v___x_776_ == 0)
{
lean_object* v___y_777_; uint8_t v___y_778_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_whnfEta(v_type_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
v___y_777_ = _res.v0;
v___y_778_ = _res.v1;
}
if (v___y_778_ == 0)
{
switch(lean_obj_tag(v___y_777_))
{
case 3:
{
struct lean_results_1 _res = {v___y_777_, v___y_778_};
return _res;
}
case 4:
{
lean_object* v___x_779_; 
v___x_779_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___closed__0));
return l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp(v___y_777_, v___x_779_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
}
case 6:
{
lean_object* v_binderName_782_; lean_object* v_binderType_783_; lean_object* v_body_784_; uint8_t v_binderInfo_785_; lean_object* v___x_786_; lean_object* v___f_787_; uint8_t v___x_788_; 
v_binderName_782_ = lean_ctor_get(v___y_777_, 0);
lean_inc_n(v_binderName_782_, 2);
v_binderType_783_ = lean_ctor_get(v___y_777_, 1);
lean_inc_ref_n(v_binderType_783_, 2);
v_body_784_ = lean_ctor_get(v___y_777_, 2);
lean_inc_ref(v_body_784_);
v_binderInfo_785_ = lean_ctor_get_uint8(v___y_777_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v___y_777_, 3);
v___x_786_ = lean_box(v_binderInfo_785_);
v___f_787_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___lam__0___boxed), 10, 4);
lean_closure_set(v___f_787_, 0, v_binderType_783_);
lean_closure_set(v___f_787_, 1, v_body_784_);
lean_closure_set(v___f_787_, 2, v_binderName_782_);
lean_closure_set(v___f_787_, 3, v___x_786_);
v___x_788_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg(v_binderName_782_, v_binderInfo_785_, v_binderType_783_, v___f_787_, v___x_788_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
}
case 7:
{
lean_object* v___x_791_; 
v___x_791_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___closed__0));
return l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall(v___y_777_, v___x_791_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
}
case 5:
{
lean_object* v___x_794_; uint8_t v___x_795_; 
v___x_794_ = l_Lean_Expr_getAppFn(v___y_777_);
v___x_795_ = l_Lean_Expr_isApp(v___y_777_);
if (v___x_795_ == 0)
{
lean_object* v___x_796_; 
lean_dec_ref_known(v___y_777_, 2);
v___x_796_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___closed__0));
return l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp(v___x_794_, v___x_796_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
}
else
{
lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v___y_801_; uint8_t v___y_802_; 
v___x_799_ = l_Lean_Expr_getAppNumArgs(v___y_777_);
v___x_800_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_799_, v___y_777_);
lean_dec_ref_known(v___y_777_, 2);
lean_dec(v___x_799_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp(v___x_794_, v___x_800_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
v___y_801_ = _res.v0;
v___y_802_ = _res.v1;
}
lean_dec_ref(v___x_800_);
struct lean_results_1 _res = {v___y_801_, v___y_802_};
return _res;
}
}
case 1:
{
lean_object* v___x_803_; 
v___x_803_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go___closed__0));
return l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp(v___y_777_, v___x_803_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
}
case 11:
{
lean_object* v_typeName_806_; 
v_typeName_806_ = lean_ctor_get(v___y_777_, 0);
lean_inc(v_typeName_806_);
if (lean_obj_tag(v_typeName_806_) == 1)
{
lean_object* v_pre_807_; 
v_pre_807_ = lean_ctor_get(v_typeName_806_, 0);
if (lean_obj_tag(v_pre_807_) == 0)
{
lean_object* v_idx_808_; lean_object* v_struct_809_; lean_object* v_str_810_; lean_object* v___x_811_; uint8_t v___x_812_; 
v_idx_808_ = lean_ctor_get(v___y_777_, 1);
lean_inc(v_idx_808_);
v_struct_809_ = lean_ctor_get(v___y_777_, 2);
lean_inc_ref(v_struct_809_);
lean_dec_ref_known(v___y_777_, 3);
v_str_810_ = lean_ctor_get(v_typeName_806_, 1);
lean_inc_ref(v_str_810_);
lean_dec_ref_known(v_typeName_806_, 2);
v___x_811_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__0));
v___x_812_ = lean_string_dec_eq(v_str_810_, v___x_811_);
lean_dec_ref(v_str_810_);
if (v___x_812_ == 0)
{
lean_dec_ref(v_struct_809_);
lean_dec(v_idx_808_);
goto v___jp_771_;
}
else
{
lean_object* v___x_813_; uint8_t v___x_814_; 
v___x_813_ = lean_unsigned_to_nat(0u);
v___x_814_ = lean_nat_dec_eq(v_idx_808_, v___x_813_);
lean_dec(v_idx_808_);
if (v___x_814_ == 0)
{
lean_dec_ref(v_struct_809_);
goto v___jp_771_;
}
else
{
if (lean_ptr_tag(v_struct_809_) == 5)
{
lean_object* v_fn_815_; 
v_fn_815_ = lean_ctor_get(v_struct_809_, 0);
lean_inc_ref(v_fn_815_);
lean_dec_ref_known(v_struct_809_, 2);
if (lean_ptr_tag(v_fn_815_) == 4)
{
lean_object* v_declName_816_; 
v_declName_816_ = lean_ctor_get(v_fn_815_, 0);
lean_inc(v_declName_816_);
if (lean_obj_tag(v_declName_816_) == 1)
{
lean_object* v_pre_817_; 
v_pre_817_ = lean_ctor_get(v_declName_816_, 0);
lean_inc(v_pre_817_);
if (lean_obj_tag(v_pre_817_) == 1)
{
lean_object* v_pre_818_; 
v_pre_818_ = lean_ctor_get(v_pre_817_, 0);
lean_inc(v_pre_818_);
if (lean_obj_tag(v_pre_818_) == 1)
{
lean_object* v_pre_819_; 
v_pre_819_ = lean_ctor_get(v_pre_818_, 0);
lean_inc(v_pre_819_);
if (lean_obj_tag(v_pre_819_) == 1)
{
lean_object* v_pre_820_; 
v_pre_820_ = lean_ctor_get(v_pre_819_, 0);
if (lean_obj_tag(v_pre_820_) == 0)
{
lean_object* v_us_821_; lean_object* v_str_822_; lean_object* v_str_823_; lean_object* v_str_824_; lean_object* v_str_825_; lean_object* v___x_826_; uint8_t v___x_827_; 
v_us_821_ = lean_ctor_get(v_fn_815_, 1);
lean_inc(v_us_821_);
lean_dec_ref_known(v_fn_815_, 2);
v_str_822_ = lean_ctor_get(v_declName_816_, 1);
lean_inc_ref(v_str_822_);
lean_dec_ref_known(v_declName_816_, 2);
v_str_823_ = lean_ctor_get(v_pre_817_, 1);
lean_inc_ref(v_str_823_);
lean_dec_ref_known(v_pre_817_, 2);
v_str_824_ = lean_ctor_get(v_pre_818_, 1);
lean_inc_ref(v_str_824_);
lean_dec_ref_known(v_pre_818_, 2);
v_str_825_ = lean_ctor_get(v_pre_819_, 1);
lean_inc_ref(v_str_825_);
lean_dec_ref_known(v_pre_819_, 2);
v___x_826_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__1));
v___x_827_ = lean_string_dec_eq(v_str_825_, v___x_826_);
lean_dec_ref(v_str_825_);
if (v___x_827_ == 0)
{
lean_dec_ref(v_str_824_);
lean_dec_ref(v_str_823_);
lean_dec_ref(v_str_822_);
lean_dec(v_us_821_);
goto v___jp_771_;
}
else
{
lean_object* v___x_828_; uint8_t v___x_829_; 
v___x_828_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__2));
v___x_829_ = lean_string_dec_eq(v_str_824_, v___x_828_);
lean_dec_ref(v_str_824_);
if (v___x_829_ == 0)
{
lean_dec_ref(v_str_823_);
lean_dec_ref(v_str_822_);
lean_dec(v_us_821_);
goto v___jp_771_;
}
else
{
lean_object* v___x_830_; uint8_t v___x_831_; 
v___x_830_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__3));
v___x_831_ = lean_string_dec_eq(v_str_823_, v___x_830_);
lean_dec_ref(v_str_823_);
if (v___x_831_ == 0)
{
lean_dec_ref(v_str_822_);
lean_dec(v_us_821_);
goto v___jp_771_;
}
else
{
lean_object* v___x_832_; uint8_t v___x_833_; 
v___x_832_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___closed__4));
v___x_833_ = lean_string_dec_eq(v_str_822_, v___x_832_);
lean_dec_ref(v_str_822_);
if (v___x_833_ == 0)
{
lean_dec(v_us_821_);
goto v___jp_771_;
}
else
{
if (lean_obj_tag(v_us_821_) == 0)
{
lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v_tag_836_; 
v___x_834_ = ((lean_object*)(l_Lean_Expr_isVoid___closed__1));
v___x_835_ = l_Lean_mkConst(v___x_834_, v_us_821_);
v_tag_836_ = 0;
struct lean_results_1 _res = {v___x_835_, v_tag_836_};
return _res;
}
else
{
lean_dec(v_us_821_);
goto v___jp_771_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_819_, 2);
lean_dec_ref_known(v_pre_818_, 2);
lean_dec_ref_known(v_pre_817_, 2);
lean_dec_ref_known(v_declName_816_, 2);
lean_dec_ref_known(v_fn_815_, 2);
goto v___jp_771_;
}
}
else
{
lean_dec_ref_known(v_pre_818_, 2);
lean_dec(v_pre_819_);
lean_dec_ref_known(v_pre_817_, 2);
lean_dec_ref_known(v_declName_816_, 2);
lean_dec_ref_known(v_fn_815_, 2);
goto v___jp_771_;
}
}
else
{
lean_dec_ref_known(v_pre_817_, 2);
lean_dec(v_pre_818_);
lean_dec_ref_known(v_declName_816_, 2);
lean_dec_ref_known(v_fn_815_, 2);
goto v___jp_771_;
}
}
else
{
lean_dec_ref_known(v_declName_816_, 2);
lean_dec(v_pre_817_);
lean_dec_ref_known(v_fn_815_, 2);
goto v___jp_771_;
}
}
else
{
lean_dec(v_declName_816_);
lean_dec_ref_known(v_fn_815_, 2);
goto v___jp_771_;
}
}
else
{
lean_dec_ref(v_fn_815_);
goto v___jp_771_;
}
}
else
{
lean_dec_ref(v_struct_809_);
goto v___jp_771_;
}
}
}
}
else
{
lean_dec_ref_known(v_typeName_806_, 2);
lean_dec_ref_known(v___y_777_, 3);
goto v___jp_771_;
}
}
else
{
lean_dec(v_typeName_806_);
lean_dec_ref_known(v___y_777_, 3);
goto v___jp_771_;
}
}
default: 
{
lean_dec(v___y_777_);
goto v___jp_771_;
}
}
}
else
{
struct lean_results_1 _res = {v___y_777_, v___y_778_};
return _res;
}
}
else
{
lean_object* v___x_837_; uint8_t v_tag_838_; 
lean_dec_ref(v_type_765_);
v___x_837_ = l_Lean_Compiler_LCNF_erasedExpr;
v_tag_838_ = 0;
struct lean_results_1 _res = {v___x_837_, v_tag_838_};
return _res;
}
}
else
{
uint8_t v_tag_839_; 
lean_dec_ref(v_type_765_);
v_tag_839_ = 1;
struct lean_results_1 _res = {v___y_774_, v_tag_839_};
return _res;
}
v___jp_771_:
{
lean_object* v___x_772_; uint8_t v_tag_773_; 
v___x_772_ = lean_obj_once(&l_Lean_Compiler_LCNF_anyExpr___closed__2, &l_Lean_Compiler_LCNF_anyExpr___closed__2_once, _init_l_Lean_Compiler_LCNF_anyExpr___closed__2);
v_tag_773_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_773_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall___lam__0(lean_object* v_xs_840_, lean_object* v_body_841_, lean_object* v_binderName_842_, uint8_t v_binderInfo_843_, lean_object* v_d_844_, lean_object* v_x_845_, lean_object* v___y_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_){
_start:
{
lean_object* v_d_852_; uint8_t v_isBorrowed_858_; lean_object* v___y_859_; uint8_t v___y_860_; 
v_isBorrowed_858_ = l_Lean_isMarkedBorrowed(v_d_844_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go(v_d_844_, v___y_846_, v___y_847_, v___y_848_, v___y_849_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
if (v___y_860_ == 0)
{
lean_object* v___x_861_; 
v___x_861_ = lean_expr_abstract(v___y_859_, v_xs_840_);
lean_dec(v___y_859_);
if (v_isBorrowed_858_ == 0)
{
v_d_852_ = v___x_861_;
goto v___jp_851_;
}
else
{
lean_object* v___x_862_; 
v___x_862_ = l_Lean_markBorrowed(v___x_861_);
v_d_852_ = v___x_862_;
goto v___jp_851_;
}
}
else
{
lean_dec_ref(v_x_845_);
lean_dec(v_binderName_842_);
lean_dec_ref(v_body_841_);
lean_dec_ref(v_xs_840_);
struct lean_results_1 _res = {v___y_859_, v___y_860_};
return _res;
}
v___jp_851_:
{
lean_object* v___x_853_; lean_object* v___y_854_; uint8_t v___y_855_; 
v___x_853_ = lean_array_push(v_xs_840_, v_x_845_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall(v_body_841_, v___x_853_, v___y_846_, v___y_847_, v___y_848_, v___y_849_);
v___y_854_ = _res.v0;
v___y_855_ = _res.v1;
}
if (v___y_855_ == 0)
{
lean_object* v___x_856_; uint8_t v_tag_857_; 
v___x_856_ = l_Lean_Expr_forallE___override(v_binderName_842_, v_d_852_, v___y_854_, v_binderInfo_843_);
v_tag_857_ = 0;
struct lean_results_1 _res = {v___x_856_, v_tag_857_};
return _res;
}
else
{
lean_dec_ref(v_d_852_);
lean_dec(v_binderName_842_);
struct lean_results_1 _res = {v___y_854_, v___y_855_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall___lam__0___boxed(lean_object* v_xs_863_, lean_object* v_body_864_, lean_object* v_binderName_865_, lean_object* v_binderInfo_866_, lean_object* v_d_867_, lean_object* v_x_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_, lean_object* v___y_873_){
_start:
{
uint8_t v_binderInfo_7355__boxed_874_; lean_object* v_res_875_; 
v_binderInfo_7355__boxed_874_ = lean_unbox(v_binderInfo_866_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall___lam__0(v_xs_863_, v_body_864_, v_binderName_865_, v_binderInfo_7355__boxed_874_, v_d_867_, v_x_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_);
v_res_875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_875_, 0, _res.v0);
}
lean_dec(v___y_872_);
lean_dec_ref(v___y_871_);
lean_dec(v___y_870_);
lean_dec_ref(v___y_869_);
return v_res_875_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall(lean_object* v_e_876_, lean_object* v_xs_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_){
_start:
{
if (lean_ptr_tag(v_e_876_) == 7)
{
lean_object* v_binderName_883_; lean_object* v_binderType_884_; lean_object* v_body_885_; uint8_t v_binderInfo_886_; lean_object* v_d_887_; lean_object* v___x_888_; lean_object* v___f_889_; uint8_t v___x_890_; 
v_binderName_883_ = lean_ctor_get(v_e_876_, 0);
lean_inc_n(v_binderName_883_, 2);
v_binderType_884_ = lean_ctor_get(v_e_876_, 1);
lean_inc_ref(v_binderType_884_);
v_body_885_ = lean_ctor_get(v_e_876_, 2);
lean_inc_ref(v_body_885_);
v_binderInfo_886_ = lean_ctor_get_uint8(v_e_876_, sizeof(void*)*3 + 8);
lean_dec_ref_known(v_e_876_, 3);
v_d_887_ = lean_expr_instantiate_rev(v_binderType_884_, v_xs_877_);
lean_dec_ref(v_binderType_884_);
v___x_888_ = lean_box(v_binderInfo_886_);
lean_inc_ref(v_d_887_);
v___f_889_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall___lam__0___boxed), 11, 5);
lean_closure_set(v___f_889_, 0, v_xs_877_);
lean_closure_set(v___f_889_, 1, v_body_885_);
lean_closure_set(v___f_889_, 2, v_binderName_883_);
lean_closure_set(v___f_889_, 3, v___x_888_);
lean_closure_set(v___f_889_, 4, v_d_887_);
v___x_890_ = 0;
return l_Lean_Meta_withLocalDecl___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_isPropFormerType_go_spec__0___redArg(v_binderName_883_, v_binderInfo_886_, v_d_887_, v___f_889_, v___x_890_, v_a_878_, v_a_879_, v_a_880_, v_a_881_);
}
else
{
lean_object* v___x_893_; lean_object* v___y_894_; uint8_t v___y_895_; 
v___x_893_ = lean_expr_instantiate_rev(v_e_876_, v_xs_877_);
lean_dec_ref(v_e_876_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go(v___x_893_, v_a_878_, v_a_879_, v_a_880_, v_a_881_);
v___y_894_ = _res.v0;
v___y_895_ = _res.v1;
}
if (v___y_895_ == 0)
{
lean_object* v___x_896_; uint8_t v_tag_897_; 
v___x_896_ = lean_expr_abstract(v___y_894_, v_xs_877_);
lean_dec_ref(v_xs_877_);
lean_dec(v___y_894_);
v_tag_897_ = 0;
struct lean_results_1 _res = {v___x_896_, v_tag_897_};
return _res;
}
else
{
lean_dec_ref(v_xs_877_);
struct lean_results_1 _res = {v___y_894_, v___y_895_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall___boxed(lean_object* v_e_898_, lean_object* v_xs_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_){
_start:
{
lean_object* v_res_905_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitForall(v_e_898_, v_xs_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_);
v_res_905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_905_, 0, _res.v0);
}
lean_dec(v_a_903_);
lean_dec_ref(v_a_902_);
lean_dec(v_a_901_);
lean_dec_ref(v_a_900_);
return v_res_905_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp___boxed(lean_object* v_f_906_, lean_object* v_args_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_){
_start:
{
lean_object* v_res_913_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp(v_f_906_, v_args_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_);
v_res_913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_913_, 0, _res.v0);
}
lean_dec(v_a_911_);
lean_dec_ref(v_a_910_);
lean_dec(v_a_909_);
lean_dec_ref(v_a_908_);
lean_dec_ref(v_args_907_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__2___boxed(lean_object* v_as_914_, lean_object* v_sz_915_, lean_object* v_i_916_, lean_object* v_b_917_, lean_object* v___y_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_){
_start:
{
size_t v_sz_boxed_923_; size_t v_i_boxed_924_; lean_object* v_res_925_; 
v_sz_boxed_923_ = lean_unbox_usize(v_sz_915_);
lean_dec(v_sz_915_);
v_i_boxed_924_ = lean_unbox_usize(v_i_916_);
lean_dec(v_i_916_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__2(v_as_914_, v_sz_boxed_923_, v_i_boxed_924_, v_b_917_, v___y_918_, v___y_919_, v___y_920_, v___y_921_);
v_res_925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_925_, 0, _res.v0);
}
lean_dec(v___y_921_);
lean_dec_ref(v___y_920_);
lean_dec(v___y_919_);
lean_dec_ref(v___y_918_);
lean_dec_ref(v_as_914_);
return v_res_925_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___boxed(lean_object* v_type_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_){
_start:
{
lean_object* v_res_932_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go(v_type_926_, v_a_927_, v_a_928_, v_a_929_, v_a_930_);
v_res_932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_932_, 0, _res.v0);
}
lean_dec(v_a_930_);
lean_dec_ref(v_a_929_);
lean_dec(v_a_928_);
lean_dec_ref(v_a_927_);
return v_res_932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4(lean_object* v_00_u03b1_933_, lean_object* v_msg_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___redArg(v_msg_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___boxed(lean_object* v_00_u03b1_942_, lean_object* v_msg_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_){
_start:
{
lean_object* v_res_949_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4(v_00_u03b1_942_, v_msg_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_);
v_res_949_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_949_, 0, _res.v0);
}
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
return v_res_949_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3(lean_object* v_00_u03b1_950_, lean_object* v_constName_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3___redArg(v_constName_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3___boxed(lean_object* v_00_u03b1_959_, lean_object* v_constName_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_){
_start:
{
lean_object* v_res_966_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3(v_00_u03b1_959_, v_constName_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_);
v_res_966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_966_, 0, _res.v0);
}
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
lean_dec(v___y_962_);
lean_dec_ref(v___y_961_);
return v_res_966_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4(lean_object* v_00_u03b1_967_, lean_object* v_ref_968_, lean_object* v_constName_969_, lean_object* v___y_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___redArg(v_ref_968_, v_constName_969_, v___y_970_, v___y_971_, v___y_972_, v___y_973_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4___boxed(lean_object* v_00_u03b1_977_, lean_object* v_ref_978_, lean_object* v_constName_979_, lean_object* v___y_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_){
_start:
{
lean_object* v_res_985_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4(v_00_u03b1_977_, v_ref_978_, v_constName_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_);
v_res_985_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_985_, 0, _res.v0);
}
lean_dec(v___y_983_);
lean_dec_ref(v___y_982_);
lean_dec(v___y_981_);
lean_dec_ref(v___y_980_);
lean_dec(v_ref_978_);
return v_res_985_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7(lean_object* v_00_u03b1_986_, lean_object* v_ref_987_, lean_object* v_msg_988_, lean_object* v_declHint_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7___redArg(v_ref_987_, v_msg_988_, v_declHint_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7___boxed(lean_object* v_00_u03b1_997_, lean_object* v_ref_998_, lean_object* v_msg_999_, lean_object* v_declHint_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_){
_start:
{
lean_object* v_res_1006_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7(v_00_u03b1_997_, v_ref_998_, v_msg_999_, v_declHint_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
v_res_1006_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1006_, 0, _res.v0);
}
lean_dec(v___y_1004_);
lean_dec_ref(v___y_1003_);
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v_ref_998_);
return v_res_1006_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9(lean_object* v_msg_1007_, lean_object* v_declHint_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg(v_msg_1007_, v_declHint_1008_, v___y_1012_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___boxed(lean_object* v_msg_1016_, lean_object* v_declHint_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_){
_start:
{
lean_object* v_res_1023_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9(v_msg_1016_, v_declHint_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_);
v_res_1023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1023_, 0, _res.v0);
}
lean_dec(v___y_1021_);
lean_dec_ref(v___y_1020_);
lean_dec(v___y_1019_);
lean_dec_ref(v___y_1018_);
return v_res_1023_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9(lean_object* v_00_u03b1_1024_, lean_object* v_ref_1025_, lean_object* v_msg_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9___redArg(v_ref_1025_, v_msg_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9___boxed(lean_object* v_00_u03b1_1034_, lean_object* v_ref_1035_, lean_object* v_msg_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_, lean_object* v___y_1040_, lean_object* v___y_1041_){
_start:
{
lean_object* v_res_1042_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__9(v_00_u03b1_1034_, v_ref_1035_, v_msg_1036_, v___y_1037_, v___y_1038_, v___y_1039_, v___y_1040_);
v_res_1042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1042_, 0, _res.v0);
}
lean_dec(v___y_1040_);
lean_dec_ref(v___y_1039_);
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec(v_ref_1035_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_toLCNFType_spec__4(lean_object* v_opts_1043_, lean_object* v_opt_1044_){
_start:
{
lean_object* v_name_1045_; lean_object* v_defValue_1046_; lean_object* v_map_1047_; lean_object* v___x_1048_; 
v_name_1045_ = lean_ctor_get(v_opt_1044_, 0);
v_defValue_1046_ = lean_ctor_get(v_opt_1044_, 1);
v_map_1047_ = lean_ctor_get(v_opts_1043_, 0);
v___x_1048_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_1047_, v_name_1045_);
if (!lean_is_scalar(v___x_1048_))
{
lean_object* v_val_1049_; 
v_val_1049_ = lean_ctor_get(v___x_1048_, 0);
lean_inc(v_val_1049_);
lean_dec_ref_known(v___x_1048_, 1);
if (lean_obj_tag(v_val_1049_) == 3)
{
lean_object* v_v_1050_; 
v_v_1050_ = lean_ctor_get(v_val_1049_, 0);
lean_inc(v_v_1050_);
lean_dec_ref_known(v_val_1049_, 1);
return v_v_1050_;
}
else
{
lean_dec(v_val_1049_);
lean_inc(v_defValue_1046_);
return v_defValue_1046_;
}
}
else
{
lean_inc(v_defValue_1046_);
return v_defValue_1046_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Compiler_LCNF_toLCNFType_spec__4___boxed(lean_object* v_opts_1051_, lean_object* v_opt_1052_){
_start:
{
lean_object* v_res_1053_; 
v_res_1053_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_toLCNFType_spec__4(v_opts_1051_, v_opt_1052_);
lean_dec_ref(v_opt_1052_);
lean_dec_ref(v_opts_1051_);
return v_res_1053_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toLCNFType___lam__0(lean_object* v_a_1054_, lean_object* v_diag_1055_, lean_object* v_a_x3f_1056_){
_start:
{
lean_object* v___x_1058_; lean_object* v_mctx_1059_; lean_object* v_cache_1060_; lean_object* v_zetaDeltaFVarIds_1061_; lean_object* v_postponed_1062_; lean_object* v___x_1064_; uint8_t v_isShared_1065_; uint8_t v_isSharedCheck_1072_; 
v___x_1058_ = lean_st_ref_take(v_a_1054_);
v_mctx_1059_ = lean_ctor_get(v___x_1058_, 0);
v_cache_1060_ = lean_ctor_get(v___x_1058_, 1);
v_zetaDeltaFVarIds_1061_ = lean_ctor_get(v___x_1058_, 2);
v_postponed_1062_ = lean_ctor_get(v___x_1058_, 3);
v_isSharedCheck_1072_ = !lean_is_exclusive(v___x_1058_);
if (v_isSharedCheck_1072_ == 0)
{
lean_object* v_unused_1073_; 
v_unused_1073_ = lean_ctor_get(v___x_1058_, 4);
lean_dec(v_unused_1073_);
v___x_1064_ = v___x_1058_;
v_isShared_1065_ = v_isSharedCheck_1072_;
goto v_resetjp_1063_;
}
else
{
lean_inc(v_postponed_1062_);
lean_inc(v_zetaDeltaFVarIds_1061_);
lean_inc(v_cache_1060_);
lean_inc(v_mctx_1059_);
lean_dec(v___x_1058_);
v___x_1064_ = lean_box(0);
v_isShared_1065_ = v_isSharedCheck_1072_;
goto v_resetjp_1063_;
}
v_resetjp_1063_:
{
lean_object* v___x_1066_; lean_object* v___x_1068_; 
v___x_1066_ = lean_box(0);
if (v_isShared_1065_ == 0)
{
lean_ctor_set(v___x_1064_, 4, v_diag_1055_);
v___x_1068_ = v___x_1064_;
goto v_reusejp_1067_;
}
else
{
lean_object* v_reuseFailAlloc_1071_; 
v_reuseFailAlloc_1071_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1071_, 0, v_mctx_1059_);
lean_ctor_set(v_reuseFailAlloc_1071_, 1, v_cache_1060_);
lean_ctor_set(v_reuseFailAlloc_1071_, 2, v_zetaDeltaFVarIds_1061_);
lean_ctor_set(v_reuseFailAlloc_1071_, 3, v_postponed_1062_);
lean_ctor_set(v_reuseFailAlloc_1071_, 4, v_diag_1055_);
v___x_1068_ = v_reuseFailAlloc_1071_;
goto v_reusejp_1067_;
}
v_reusejp_1067_:
{
lean_object* v___x_1069_; uint8_t v_tag_1070_; 
v___x_1069_ = lean_st_ref_put(v_a_1054_, v___x_1068_);
v_tag_1070_ = 0;
struct lean_results_1 _res = {v___x_1066_, v_tag_1070_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toLCNFType___lam__0___boxed(lean_object* v_a_1074_, lean_object* v_diag_1075_, lean_object* v_a_x3f_1076_, lean_object* v___y_1077_){
_start:
{
lean_object* v_res_1078_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toLCNFType___lam__0(v_a_1074_, v_diag_1075_, v_a_x3f_1076_);
v_res_1078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1078_, 0, _res.v0);
}
lean_dec(v_a_x3f_1076_);
lean_dec(v_a_1074_);
return v_res_1078_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___redArg___lam__0(lean_object* v_f_1079_, lean_object* v_x1_1080_, lean_object* v_x2_1081_, lean_object* v_x3_1082_){
_start:
{
lean_object* v___x_1083_; 
v___x_1083_ = lean_apply_3(v_f_1079_, v_x1_1080_, v_x2_1081_, v_x3_1082_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15___redArg(lean_object* v_f_1084_, lean_object* v_keys_1085_, lean_object* v_vals_1086_, lean_object* v_i_1087_, lean_object* v_acc_1088_){
_start:
{
lean_object* v___x_1089_; uint8_t v___x_1090_; 
v___x_1089_ = lean_array_get_size(v_keys_1085_);
v___x_1090_ = lean_nat_dec_lt(v_i_1087_, v___x_1089_);
if (v___x_1090_ == 0)
{
lean_dec(v_i_1087_);
lean_dec(v_f_1084_);
return v_acc_1088_;
}
else
{
lean_object* v_k_1091_; lean_object* v_v_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; 
v_k_1091_ = lean_array_fget_borrowed(v_keys_1085_, v_i_1087_);
v_v_1092_ = lean_array_fget_borrowed(v_vals_1086_, v_i_1087_);
lean_inc(v_f_1084_);
lean_inc(v_v_1092_);
lean_inc(v_k_1091_);
v___x_1093_ = lean_apply_3(v_f_1084_, v_acc_1088_, v_k_1091_, v_v_1092_);
v___x_1094_ = lean_unsigned_to_nat(1u);
v___x_1095_ = lean_nat_add(v_i_1087_, v___x_1094_);
lean_dec(v_i_1087_);
v_i_1087_ = v___x_1095_;
v_acc_1088_ = v___x_1093_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15___redArg___boxed(lean_object* v_f_1097_, lean_object* v_keys_1098_, lean_object* v_vals_1099_, lean_object* v_i_1100_, lean_object* v_acc_1101_){
_start:
{
lean_object* v_res_1102_; 
v_res_1102_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15___redArg(v_f_1097_, v_keys_1098_, v_vals_1099_, v_i_1100_, v_acc_1101_);
lean_dec_ref(v_vals_1099_);
lean_dec_ref(v_keys_1098_);
return v_res_1102_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14___redArg(lean_object* v_f_1103_, lean_object* v_as_1104_, size_t v_i_1105_, size_t v_stop_1106_, lean_object* v_b_1107_){
_start:
{
lean_object* v___y_1109_; uint8_t v___x_1113_; 
v___x_1113_ = lean_usize_dec_eq(v_i_1105_, v_stop_1106_);
if (v___x_1113_ == 0)
{
lean_object* v___x_1114_; 
v___x_1114_ = lean_array_uget_borrowed(v_as_1104_, v_i_1105_);
switch(lean_obj_tag(v___x_1114_))
{
case 0:
{
lean_object* v_key_1115_; lean_object* v_val_1116_; lean_object* v___x_1117_; 
v_key_1115_ = lean_ctor_get(v___x_1114_, 0);
v_val_1116_ = lean_ctor_get(v___x_1114_, 1);
lean_inc(v_f_1103_);
lean_inc(v_val_1116_);
lean_inc(v_key_1115_);
v___x_1117_ = lean_apply_3(v_f_1103_, v_b_1107_, v_key_1115_, v_val_1116_);
v___y_1109_ = v___x_1117_;
goto v___jp_1108_;
}
case 1:
{
lean_object* v_node_1118_; lean_object* v___x_1119_; 
v_node_1118_ = lean_ctor_get(v___x_1114_, 0);
lean_inc(v_f_1103_);
v___x_1119_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___redArg(v_f_1103_, v_node_1118_, v_b_1107_);
v___y_1109_ = v___x_1119_;
goto v___jp_1108_;
}
case 2:
{
v___y_1109_ = v_b_1107_;
goto v___jp_1108_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_1103_);
return v_b_1107_;
}
v___jp_1108_:
{
size_t v___x_1110_; size_t v___x_1111_; 
v___x_1110_ = ((size_t)1ULL);
v___x_1111_ = lean_usize_add(v_i_1105_, v___x_1110_);
v_i_1105_ = v___x_1111_;
v_b_1107_ = v___y_1109_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___redArg(lean_object* v_f_1120_, lean_object* v_x_1121_, lean_object* v_x_1122_){
_start:
{
if (lean_ptr_tag(v_x_1121_) == 0)
{
lean_object* v_es_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; uint8_t v___x_1126_; 
v_es_1123_ = lean_ctor_get(v_x_1121_, 0);
v___x_1124_ = lean_unsigned_to_nat(0u);
v___x_1125_ = lean_array_get_size(v_es_1123_);
v___x_1126_ = lean_nat_dec_lt(v___x_1124_, v___x_1125_);
if (v___x_1126_ == 0)
{
lean_dec(v_f_1120_);
return v_x_1122_;
}
else
{
size_t v___x_1127_; size_t v___x_1128_; lean_object* v___x_1129_; 
v___x_1127_ = ((size_t)0ULL);
v___x_1128_ = lean_usize_of_nat(v___x_1125_);
v___x_1129_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14___redArg(v_f_1120_, v_es_1123_, v___x_1127_, v___x_1128_, v_x_1122_);
return v___x_1129_;
}
}
else
{
lean_object* v_ks_1130_; lean_object* v_vs_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; 
v_ks_1130_ = lean_ctor_get(v_x_1121_, 0);
v_vs_1131_ = lean_ctor_get(v_x_1121_, 1);
v___x_1132_ = lean_unsigned_to_nat(0u);
v___x_1133_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15___redArg(v_f_1120_, v_ks_1130_, v_vs_1131_, v___x_1132_, v_x_1122_);
return v___x_1133_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___redArg___boxed(lean_object* v_f_1134_, lean_object* v_x_1135_, lean_object* v_x_1136_){
_start:
{
lean_object* v_res_1137_; 
v_res_1137_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___redArg(v_f_1134_, v_x_1135_, v_x_1136_);
lean_dec_ref(v_x_1135_);
return v_res_1137_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14___redArg___boxed(lean_object* v_f_1138_, lean_object* v_as_1139_, lean_object* v_i_1140_, lean_object* v_stop_1141_, lean_object* v_b_1142_){
_start:
{
size_t v_i_boxed_1143_; size_t v_stop_boxed_1144_; lean_object* v_res_1145_; 
v_i_boxed_1143_ = lean_unbox_usize(v_i_1140_);
lean_dec(v_i_1140_);
v_stop_boxed_1144_ = lean_unbox_usize(v_stop_1141_);
lean_dec(v_stop_1141_);
v_res_1145_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14___redArg(v_f_1138_, v_as_1139_, v_i_boxed_1143_, v_stop_boxed_1144_, v_b_1142_);
lean_dec_ref(v_as_1139_);
return v_res_1145_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___redArg(lean_object* v_map_1146_, lean_object* v_f_1147_, lean_object* v_init_1148_){
_start:
{
lean_object* v___f_1149_; lean_object* v___x_1150_; 
v___f_1149_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1149_, 0, v_f_1147_);
v___x_1150_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___redArg(v___f_1149_, v_map_1146_, v_init_1148_);
return v___x_1150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___redArg___boxed(lean_object* v_map_1151_, lean_object* v_f_1152_, lean_object* v_init_1153_){
_start:
{
lean_object* v_res_1154_; 
v_res_1154_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___redArg(v_map_1151_, v_f_1152_, v_init_1153_);
lean_dec_ref(v_map_1151_);
return v_res_1154_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg___lam__0(lean_object* v_ps_1155_, lean_object* v_k_1156_, lean_object* v_v_1157_){
_start:
{
lean_object* v___x_1158_; lean_object* v___x_1159_; 
v___x_1158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1158_, 0, v_k_1156_);
lean_ctor_set(v___x_1158_, 1, v_v_1157_);
v___x_1159_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1159_, 0, v___x_1158_);
lean_ctor_set(v___x_1159_, 1, v_ps_1155_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg(lean_object* v_m_1161_){
_start:
{
lean_object* v___f_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; 
v___f_1162_ = ((lean_object*)(l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg___closed__0));
v___x_1163_ = lean_box(0);
v___x_1164_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___redArg(v_m_1161_, v___f_1162_, v___x_1163_);
return v___x_1164_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg___boxed(lean_object* v_m_1165_){
_start:
{
lean_object* v_res_1166_; 
v_res_1166_ = l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg(v_m_1165_);
lean_dec_ref(v_m_1165_);
return v_res_1166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9(lean_object* v_o_1170_, lean_object* v_k_1171_, uint8_t v_v_1172_){
_start:
{
lean_object* v_map_1173_; uint8_t v_hasTrace_1174_; lean_object* v___x_1176_; uint8_t v_isShared_1177_; uint8_t v_isSharedCheck_1188_; 
v_map_1173_ = lean_ctor_get(v_o_1170_, 0);
v_hasTrace_1174_ = lean_ctor_get_uint8(v_o_1170_, sizeof(void*)*1);
v_isSharedCheck_1188_ = !lean_is_exclusive(v_o_1170_);
if (v_isSharedCheck_1188_ == 0)
{
v___x_1176_ = v_o_1170_;
v_isShared_1177_ = v_isSharedCheck_1188_;
goto v_resetjp_1175_;
}
else
{
lean_inc(v_map_1173_);
lean_dec(v_o_1170_);
v___x_1176_ = lean_box(0);
v_isShared_1177_ = v_isSharedCheck_1188_;
goto v_resetjp_1175_;
}
v_resetjp_1175_:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; 
v___x_1178_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1178_, 0, v_v_1172_);
lean_inc(v_k_1171_);
v___x_1179_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_NameMap_insert_spec__0___redArg(v_k_1171_, v___x_1178_, v_map_1173_);
if (v_hasTrace_1174_ == 0)
{
lean_object* v___x_1180_; uint8_t v___x_1181_; lean_object* v___x_1183_; 
v___x_1180_ = ((lean_object*)(l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9___closed__1));
v___x_1181_ = l_Lean_Name_isPrefixOf(v___x_1180_, v_k_1171_);
lean_dec(v_k_1171_);
if (v_isShared_1177_ == 0)
{
lean_ctor_set(v___x_1176_, 0, v___x_1179_);
v___x_1183_ = v___x_1176_;
goto v_reusejp_1182_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v___x_1179_);
v___x_1183_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1182_;
}
v_reusejp_1182_:
{
lean_ctor_set_uint8(v___x_1183_, sizeof(void*)*1, v___x_1181_);
return v___x_1183_;
}
}
else
{
lean_object* v___x_1186_; 
lean_dec(v_k_1171_);
if (v_isShared_1177_ == 0)
{
lean_ctor_set(v___x_1176_, 0, v___x_1179_);
v___x_1186_ = v___x_1176_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v___x_1179_);
lean_ctor_set_uint8(v_reuseFailAlloc_1187_, sizeof(void*)*1, v_hasTrace_1174_);
v___x_1186_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
return v___x_1186_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9___boxed(lean_object* v_o_1189_, lean_object* v_k_1190_, lean_object* v_v_1191_){
_start:
{
uint8_t v_v_boxed_1192_; lean_object* v_res_1193_; 
v_v_boxed_1192_ = lean_unbox(v_v_1191_);
v_res_1193_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9(v_o_1189_, v_k_1190_, v_v_boxed_1192_);
return v_res_1193_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5(lean_object* v_opts_1194_, lean_object* v_opt_1195_, uint8_t v_val_1196_){
_start:
{
lean_object* v_name_1197_; lean_object* v___x_1198_; 
v_name_1197_ = lean_ctor_get(v_opt_1195_, 0);
lean_inc(v_name_1197_);
lean_dec_ref(v_opt_1195_);
v___x_1198_ = l_Lean_Options_set___at___00Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5_spec__9(v_opts_1194_, v_name_1197_, v_val_1196_);
return v___x_1198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5___boxed(lean_object* v_opts_1199_, lean_object* v_opt_1200_, lean_object* v_val_1201_){
_start:
{
uint8_t v_val_boxed_1202_; lean_object* v_res_1203_; 
v_val_boxed_1202_ = lean_unbox(v_val_1201_);
v_res_1203_ = l_Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5(v_opts_1199_, v_opt_1200_, v_val_boxed_1202_);
return v_res_1203_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1204_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_1205_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1205_, 0, v___x_1204_);
return v___x_1205_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg(){
_start:
{
lean_object* v___x_1207_; 
v___x_1207_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg___closed__0);
return v___x_1207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg___boxed(lean_object* v___dummy_1208_){
_start:
{
lean_object* v_res_1209_; 
v_res_1209_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg();
return v_res_1209_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_1210_; lean_object* v___x_1211_; 
v___x_1210_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_1211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1211_, 0, v___x_1210_);
return v___x_1211_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg(){
_start:
{
lean_object* v___x_1213_; 
v___x_1213_ = lean_obj_once(&l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg___closed__0);
return v___x_1213_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v___dummy_1214_){
_start:
{
lean_object* v_res_1215_; 
v_res_1215_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg();
return v_res_1215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___lam__0(lean_object* v___y_1216_, uint8_t v_isExporting_1217_, lean_object* v___x_1218_, lean_object* v___y_1219_, lean_object* v___x_1220_, lean_object* v_a_x3f_1221_){
_start:
{
lean_object* v___x_1223_; lean_object* v_env_1224_; lean_object* v_nextMacroScope_1225_; lean_object* v_ngen_1226_; lean_object* v_auxDeclNGen_1227_; lean_object* v_traceState_1228_; lean_object* v_recordedDeps_1229_; lean_object* v_messages_1230_; lean_object* v_infoState_1231_; lean_object* v_snapshotTasks_1232_; lean_object* v___x_1234_; uint8_t v_isShared_1235_; uint8_t v_isSharedCheck_1257_; 
v___x_1223_ = lean_st_ref_take(v___y_1216_);
v_env_1224_ = lean_ctor_get(v___x_1223_, 0);
v_nextMacroScope_1225_ = lean_ctor_get(v___x_1223_, 1);
v_ngen_1226_ = lean_ctor_get(v___x_1223_, 2);
v_auxDeclNGen_1227_ = lean_ctor_get(v___x_1223_, 3);
v_traceState_1228_ = lean_ctor_get(v___x_1223_, 4);
v_recordedDeps_1229_ = lean_ctor_get(v___x_1223_, 6);
v_messages_1230_ = lean_ctor_get(v___x_1223_, 7);
v_infoState_1231_ = lean_ctor_get(v___x_1223_, 8);
v_snapshotTasks_1232_ = lean_ctor_get(v___x_1223_, 9);
v_isSharedCheck_1257_ = !lean_is_exclusive(v___x_1223_);
if (v_isSharedCheck_1257_ == 0)
{
lean_object* v_unused_1258_; 
v_unused_1258_ = lean_ctor_get(v___x_1223_, 5);
lean_dec(v_unused_1258_);
v___x_1234_ = v___x_1223_;
v_isShared_1235_ = v_isSharedCheck_1257_;
goto v_resetjp_1233_;
}
else
{
lean_inc(v_snapshotTasks_1232_);
lean_inc(v_infoState_1231_);
lean_inc(v_messages_1230_);
lean_inc(v_recordedDeps_1229_);
lean_inc(v_traceState_1228_);
lean_inc(v_auxDeclNGen_1227_);
lean_inc(v_ngen_1226_);
lean_inc(v_nextMacroScope_1225_);
lean_inc(v_env_1224_);
lean_dec(v___x_1223_);
v___x_1234_ = lean_box(0);
v_isShared_1235_ = v_isSharedCheck_1257_;
goto v_resetjp_1233_;
}
v_resetjp_1233_:
{
lean_object* v___x_1236_; lean_object* v___x_1238_; 
v___x_1236_ = l_Lean_Environment_setExporting(v_env_1224_, v_isExporting_1217_);
if (v_isShared_1235_ == 0)
{
lean_ctor_set(v___x_1234_, 5, v___x_1218_);
lean_ctor_set(v___x_1234_, 0, v___x_1236_);
v___x_1238_ = v___x_1234_;
goto v_reusejp_1237_;
}
else
{
lean_object* v_reuseFailAlloc_1256_; 
v_reuseFailAlloc_1256_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1256_, 0, v___x_1236_);
lean_ctor_set(v_reuseFailAlloc_1256_, 1, v_nextMacroScope_1225_);
lean_ctor_set(v_reuseFailAlloc_1256_, 2, v_ngen_1226_);
lean_ctor_set(v_reuseFailAlloc_1256_, 3, v_auxDeclNGen_1227_);
lean_ctor_set(v_reuseFailAlloc_1256_, 4, v_traceState_1228_);
lean_ctor_set(v_reuseFailAlloc_1256_, 5, v___x_1218_);
lean_ctor_set(v_reuseFailAlloc_1256_, 6, v_recordedDeps_1229_);
lean_ctor_set(v_reuseFailAlloc_1256_, 7, v_messages_1230_);
lean_ctor_set(v_reuseFailAlloc_1256_, 8, v_infoState_1231_);
lean_ctor_set(v_reuseFailAlloc_1256_, 9, v_snapshotTasks_1232_);
v___x_1238_ = v_reuseFailAlloc_1256_;
goto v_reusejp_1237_;
}
v_reusejp_1237_:
{
lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v_mctx_1241_; lean_object* v_zetaDeltaFVarIds_1242_; lean_object* v_postponed_1243_; lean_object* v_diag_1244_; lean_object* v___x_1246_; uint8_t v_isShared_1247_; uint8_t v_isSharedCheck_1254_; 
v___x_1239_ = lean_st_ref_put(v___y_1216_, v___x_1238_);
v___x_1240_ = lean_st_ref_take(v___y_1219_);
v_mctx_1241_ = lean_ctor_get(v___x_1240_, 0);
v_zetaDeltaFVarIds_1242_ = lean_ctor_get(v___x_1240_, 2);
v_postponed_1243_ = lean_ctor_get(v___x_1240_, 3);
v_diag_1244_ = lean_ctor_get(v___x_1240_, 4);
v_isSharedCheck_1254_ = !lean_is_exclusive(v___x_1240_);
if (v_isSharedCheck_1254_ == 0)
{
lean_object* v_unused_1255_; 
v_unused_1255_ = lean_ctor_get(v___x_1240_, 1);
lean_dec(v_unused_1255_);
v___x_1246_ = v___x_1240_;
v_isShared_1247_ = v_isSharedCheck_1254_;
goto v_resetjp_1245_;
}
else
{
lean_inc(v_diag_1244_);
lean_inc(v_postponed_1243_);
lean_inc(v_zetaDeltaFVarIds_1242_);
lean_inc(v_mctx_1241_);
lean_dec(v___x_1240_);
v___x_1246_ = lean_box(0);
v_isShared_1247_ = v_isSharedCheck_1254_;
goto v_resetjp_1245_;
}
v_resetjp_1245_:
{
lean_object* v___x_1248_; lean_object* v___x_1250_; 
v___x_1248_ = lean_box(0);
if (v_isShared_1247_ == 0)
{
lean_ctor_set(v___x_1246_, 1, v___x_1220_);
v___x_1250_ = v___x_1246_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1253_; 
v_reuseFailAlloc_1253_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1253_, 0, v_mctx_1241_);
lean_ctor_set(v_reuseFailAlloc_1253_, 1, v___x_1220_);
lean_ctor_set(v_reuseFailAlloc_1253_, 2, v_zetaDeltaFVarIds_1242_);
lean_ctor_set(v_reuseFailAlloc_1253_, 3, v_postponed_1243_);
lean_ctor_set(v_reuseFailAlloc_1253_, 4, v_diag_1244_);
v___x_1250_ = v_reuseFailAlloc_1253_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
lean_object* v___x_1251_; uint8_t v_tag_1252_; 
v___x_1251_ = lean_st_ref_put(v___y_1219_, v___x_1250_);
v_tag_1252_ = 0;
struct lean_results_1 _res = {v___x_1248_, v_tag_1252_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___lam__0___boxed(lean_object* v___y_1259_, lean_object* v_isExporting_1260_, lean_object* v___x_1261_, lean_object* v___y_1262_, lean_object* v___x_1263_, lean_object* v_a_x3f_1264_, lean_object* v___y_1265_){
_start:
{
uint8_t v_isExporting_boxed_1266_; lean_object* v_res_1267_; 
v_isExporting_boxed_1266_ = lean_unbox(v_isExporting_1260_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___lam__0(v___y_1259_, v_isExporting_boxed_1266_, v___x_1261_, v___y_1262_, v___x_1263_, v_a_x3f_1264_);
v_res_1267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1267_, 0, _res.v0);
}
lean_dec(v_a_x3f_1264_);
lean_dec(v___y_1262_);
lean_dec(v___y_1259_);
return v_res_1267_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1268_; lean_object* v___x_1269_; 
v___x_1268_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__0);
v___x_1269_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1268_);
return v___x_1269_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1270_; lean_object* v___x_1271_; 
v___x_1270_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0);
v___x_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1270_);
lean_ctor_set(v___x_1271_, 1, v___x_1270_);
return v___x_1271_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1272_; 
v___x_1272_ = l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2___redArg();
return v___x_1272_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; 
v___x_1273_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0);
v___x_1274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1274_, 0, v___x_1273_);
lean_ctor_set(v___x_1274_, 1, v___x_1273_);
return v___x_1274_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; 
v___x_1275_ = lean_unsigned_to_nat(0u);
v___x_1276_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0);
v___x_1277_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1277_, 0, v___x_1276_);
lean_ctor_set(v___x_1277_, 1, v___x_1276_);
lean_ctor_set(v___x_1277_, 2, v___x_1275_);
return v___x_1277_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_1278_; 
v___x_1278_ = l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1___redArg();
return v___x_1278_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__6(void){
_start:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; 
v___x_1279_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5);
v___x_1280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1280_, 0, v___x_1279_);
lean_ctor_set(v___x_1280_, 1, v___x_1279_);
return v___x_1280_;
}
}
static lean_object* _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__7(void){
_start:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; 
v___x_1281_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5);
v___x_1282_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__6, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__6_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__6);
v___x_1283_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__4, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__4_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__4);
v___x_1284_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__3, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__3_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__3);
v___x_1285_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__0);
v___x_1286_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2);
v___x_1287_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_1287_, 0, v___x_1286_);
lean_ctor_set(v___x_1287_, 1, v___x_1285_);
lean_ctor_set(v___x_1287_, 2, v___x_1284_);
lean_ctor_set(v___x_1287_, 3, v___x_1285_);
lean_ctor_set(v___x_1287_, 4, v___x_1285_);
lean_ctor_set(v___x_1287_, 5, v___x_1285_);
lean_ctor_set(v___x_1287_, 6, v___x_1283_);
lean_ctor_set(v___x_1287_, 7, v___x_1282_);
lean_ctor_set(v___x_1287_, 8, v___x_1281_);
return v___x_1287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg(lean_object* v_x_1288_, uint8_t v_isExporting_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_){
_start:
{
lean_object* v___x_1295_; lean_object* v_env_1296_; lean_object* v___x_1297_; uint8_t v_isModule_1298_; 
v___x_1295_ = lean_st_ref_get(v___y_1293_);
v_env_1296_ = lean_ctor_get(v___x_1295_, 0);
lean_inc_ref(v_env_1296_);
lean_dec(v___x_1295_);
v___x_1297_ = l_Lean_Environment_header(v_env_1296_);
v_isModule_1298_ = lean_ctor_get_uint8(v___x_1297_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1297_);
if (v_isModule_1298_ == 0)
{
lean_object* v___x_1299_; 
lean_dec_ref(v_env_1296_);
lean_inc(v___y_1293_);
lean_inc_ref(v___y_1292_);
lean_inc(v___y_1291_);
lean_inc_ref(v___y_1290_);
v___x_1299_ = lean_apply_5(v_x_1288_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1299_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1299_);
lean_dec_ref(v___x_1299_);
return _res;
}
else
{
uint8_t v_isExporting_1300_; 
v_isExporting_1300_ = lean_ctor_get_uint8(v_env_1296_, sizeof(void*)*13);
lean_dec_ref(v_env_1296_);
if (v_isExporting_1289_ == 0)
{
if (v_isExporting_1300_ == 0)
{
lean_object* v___x_1355_; 
lean_inc(v___y_1293_);
lean_inc_ref(v___y_1292_);
lean_inc(v___y_1291_);
lean_inc_ref(v___y_1290_);
v___x_1355_ = lean_apply_5(v_x_1288_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1355_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1355_);
lean_dec_ref(v___x_1355_);
return _res;
}
else
{
goto v___jp_1301_;
}
}
else
{
if (v_isExporting_1300_ == 0)
{
goto v___jp_1301_;
}
else
{
lean_object* v___x_1356_; 
lean_inc(v___y_1293_);
lean_inc_ref(v___y_1292_);
lean_inc(v___y_1291_);
lean_inc_ref(v___y_1290_);
v___x_1356_ = lean_apply_5(v_x_1288_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1356_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1356_);
lean_dec_ref(v___x_1356_);
return _res;
}
}
v___jp_1301_:
{
lean_object* v___x_1302_; lean_object* v_env_1303_; lean_object* v_nextMacroScope_1304_; lean_object* v_ngen_1305_; lean_object* v_auxDeclNGen_1306_; lean_object* v_traceState_1307_; lean_object* v_recordedDeps_1308_; lean_object* v_messages_1309_; lean_object* v_infoState_1310_; lean_object* v_snapshotTasks_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1353_; 
v___x_1302_ = lean_st_ref_take(v___y_1293_);
v_env_1303_ = lean_ctor_get(v___x_1302_, 0);
v_nextMacroScope_1304_ = lean_ctor_get(v___x_1302_, 1);
v_ngen_1305_ = lean_ctor_get(v___x_1302_, 2);
v_auxDeclNGen_1306_ = lean_ctor_get(v___x_1302_, 3);
v_traceState_1307_ = lean_ctor_get(v___x_1302_, 4);
v_recordedDeps_1308_ = lean_ctor_get(v___x_1302_, 6);
v_messages_1309_ = lean_ctor_get(v___x_1302_, 7);
v_infoState_1310_ = lean_ctor_get(v___x_1302_, 8);
v_snapshotTasks_1311_ = lean_ctor_get(v___x_1302_, 9);
v_isSharedCheck_1353_ = !lean_is_exclusive(v___x_1302_);
if (v_isSharedCheck_1353_ == 0)
{
lean_object* v_unused_1354_; 
v_unused_1354_ = lean_ctor_get(v___x_1302_, 5);
lean_dec(v_unused_1354_);
v___x_1313_ = v___x_1302_;
v_isShared_1314_ = v_isSharedCheck_1353_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_snapshotTasks_1311_);
lean_inc(v_infoState_1310_);
lean_inc(v_messages_1309_);
lean_inc(v_recordedDeps_1308_);
lean_inc(v_traceState_1307_);
lean_inc(v_auxDeclNGen_1306_);
lean_inc(v_ngen_1305_);
lean_inc(v_nextMacroScope_1304_);
lean_inc(v_env_1303_);
lean_dec(v___x_1302_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1353_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
lean_object* v___x_1315_; lean_object* v___x_1316_; lean_object* v___x_1318_; 
v___x_1315_ = l_Lean_Environment_setExporting(v_env_1303_, v_isExporting_1289_);
v___x_1316_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__1, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__1);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 5, v___x_1316_);
lean_ctor_set(v___x_1313_, 0, v___x_1315_);
v___x_1318_ = v___x_1313_;
goto v_reusejp_1317_;
}
else
{
lean_object* v_reuseFailAlloc_1352_; 
v_reuseFailAlloc_1352_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1352_, 0, v___x_1315_);
lean_ctor_set(v_reuseFailAlloc_1352_, 1, v_nextMacroScope_1304_);
lean_ctor_set(v_reuseFailAlloc_1352_, 2, v_ngen_1305_);
lean_ctor_set(v_reuseFailAlloc_1352_, 3, v_auxDeclNGen_1306_);
lean_ctor_set(v_reuseFailAlloc_1352_, 4, v_traceState_1307_);
lean_ctor_set(v_reuseFailAlloc_1352_, 5, v___x_1316_);
lean_ctor_set(v_reuseFailAlloc_1352_, 6, v_recordedDeps_1308_);
lean_ctor_set(v_reuseFailAlloc_1352_, 7, v_messages_1309_);
lean_ctor_set(v_reuseFailAlloc_1352_, 8, v_infoState_1310_);
lean_ctor_set(v_reuseFailAlloc_1352_, 9, v_snapshotTasks_1311_);
v___x_1318_ = v_reuseFailAlloc_1352_;
goto v_reusejp_1317_;
}
v_reusejp_1317_:
{
lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v_mctx_1321_; lean_object* v_zetaDeltaFVarIds_1322_; lean_object* v_postponed_1323_; lean_object* v_diag_1324_; lean_object* v___x_1326_; uint8_t v_isShared_1327_; uint8_t v_isSharedCheck_1350_; 
v___x_1319_ = lean_st_ref_put(v___y_1293_, v___x_1318_);
v___x_1320_ = lean_st_ref_take(v___y_1291_);
v_mctx_1321_ = lean_ctor_get(v___x_1320_, 0);
v_zetaDeltaFVarIds_1322_ = lean_ctor_get(v___x_1320_, 2);
v_postponed_1323_ = lean_ctor_get(v___x_1320_, 3);
v_diag_1324_ = lean_ctor_get(v___x_1320_, 4);
v_isSharedCheck_1350_ = !lean_is_exclusive(v___x_1320_);
if (v_isSharedCheck_1350_ == 0)
{
lean_object* v_unused_1351_; 
v_unused_1351_ = lean_ctor_get(v___x_1320_, 1);
lean_dec(v_unused_1351_);
v___x_1326_ = v___x_1320_;
v_isShared_1327_ = v_isSharedCheck_1350_;
goto v_resetjp_1325_;
}
else
{
lean_inc(v_diag_1324_);
lean_inc(v_postponed_1323_);
lean_inc(v_zetaDeltaFVarIds_1322_);
lean_inc(v_mctx_1321_);
lean_dec(v___x_1320_);
v___x_1326_ = lean_box(0);
v_isShared_1327_ = v_isSharedCheck_1350_;
goto v_resetjp_1325_;
}
v_resetjp_1325_:
{
lean_object* v___x_1328_; lean_object* v___x_1330_; 
v___x_1328_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__7, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__7_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__7);
if (v_isShared_1327_ == 0)
{
lean_ctor_set(v___x_1326_, 1, v___x_1328_);
v___x_1330_ = v___x_1326_;
goto v_reusejp_1329_;
}
else
{
lean_object* v_reuseFailAlloc_1349_; 
v_reuseFailAlloc_1349_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1349_, 0, v_mctx_1321_);
lean_ctor_set(v_reuseFailAlloc_1349_, 1, v___x_1328_);
lean_ctor_set(v_reuseFailAlloc_1349_, 2, v_zetaDeltaFVarIds_1322_);
lean_ctor_set(v_reuseFailAlloc_1349_, 3, v_postponed_1323_);
lean_ctor_set(v_reuseFailAlloc_1349_, 4, v_diag_1324_);
v___x_1330_ = v_reuseFailAlloc_1349_;
goto v_reusejp_1329_;
}
v_reusejp_1329_:
{
lean_object* v___x_1331_; lean_object* v_r_1332_; 
v___x_1331_ = lean_st_ref_put(v___y_1291_, v___x_1330_);
lean_inc(v___y_1293_);
lean_inc_ref(v___y_1292_);
lean_inc(v___y_1291_);
lean_inc_ref(v___y_1290_);
v_r_1332_ = lean_apply_5(v_x_1288_, v___y_1290_, v___y_1291_, v___y_1292_, v___y_1293_, lean_box(0));
if (lean_ptr_tag(v_r_1332_) == 0)
{
lean_object* v_a_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1343_; 
v_a_1333_ = lean_ctor_get(v_r_1332_, 0);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_r_1332_);
if (v_isSharedCheck_1343_ == 0)
{
v___x_1335_ = v_r_1332_;
v_isShared_1336_ = v_isSharedCheck_1343_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_a_1333_);
lean_dec(v_r_1332_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1343_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
lean_object* v___x_1338_; 
lean_inc(v_a_1333_);
if (v_isShared_1336_ == 0)
{
lean_ctor_set_tag(v___x_1335_, 1);
v___x_1338_ = v___x_1335_;
goto v_reusejp_1337_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v_a_1333_);
v___x_1338_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1337_;
}
v_reusejp_1337_:
{
lean_object* v___y_1339_; uint8_t v___y_1340_; uint8_t v_tag_1341_; 
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___lam__0(v___y_1293_, v_isExporting_1300_, v___x_1316_, v___y_1291_, v___x_1328_, v___x_1338_);
v___y_1339_ = _res.v0;
v___y_1340_ = _res.v1;
}
lean_dec_ref(v___x_1338_);
lean_dec(v___y_1339_);
v_tag_1341_ = 0;
struct lean_results_1 _res = {v_a_1333_, v_tag_1341_};
return _res;
}
}
}
else
{
lean_object* v_a_1344_; lean_object* v___x_1345_; lean_object* v___y_1346_; uint8_t v___y_1347_; uint8_t v_tag_1348_; 
v_a_1344_ = lean_ctor_get(v_r_1332_, 0);
lean_inc(v_a_1344_);
lean_dec_ref_known(v_r_1332_, 1);
v___x_1345_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___lam__0(v___y_1293_, v_isExporting_1300_, v___x_1316_, v___y_1291_, v___x_1328_, v___x_1345_);
v___y_1346_ = _res.v0;
v___y_1347_ = _res.v1;
}
lean_dec(v___y_1346_);
v_tag_1348_ = 1;
struct lean_results_1 _res = {v_a_1344_, v_tag_1348_};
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
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___boxed(lean_object* v_x_1357_, lean_object* v_isExporting_1358_, lean_object* v___y_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_){
_start:
{
uint8_t v_isExporting_boxed_1364_; lean_object* v_res_1365_; 
v_isExporting_boxed_1364_ = lean_unbox(v_isExporting_1358_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg(v_x_1357_, v_isExporting_boxed_1364_, v___y_1359_, v___y_1360_, v___y_1361_, v___y_1362_);
v_res_1365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1365_, 0, _res.v0);
}
lean_dec(v___y_1362_);
lean_dec_ref(v___y_1361_);
lean_dec(v___y_1360_);
lean_dec_ref(v___y_1359_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6___redArg(lean_object* v_keys_1366_, lean_object* v_vals_1367_, lean_object* v_k_1368_, lean_object* v_miss_1369_, size_t v_i_1370_){
_start:
{
size_t v___x_1371_; uint8_t v___x_1372_; 
v___x_1371_ = lean_array_size(v_keys_1366_);
v___x_1372_ = lean_usize_dec_lt(v_i_1370_, v___x_1371_);
if (v___x_1372_ == 0)
{
lean_inc(v_miss_1369_);
return v_miss_1369_;
}
else
{
lean_object* v_key_1373_; uint8_t v___x_1374_; 
v_key_1373_ = lean_array_uget_borrowed(v_keys_1366_, v_i_1370_);
v___x_1374_ = lean_name_eq(v_k_1368_, v_key_1373_);
if (v___x_1374_ == 0)
{
size_t v___x_1375_; size_t v___x_1376_; 
v___x_1375_ = ((size_t)1ULL);
v___x_1376_ = lean_usize_add(v_i_1370_, v___x_1375_);
v_i_1370_ = v___x_1376_;
goto _start;
}
else
{
lean_object* v___x_1378_; lean_object* v___x_1379_; 
v___x_1378_ = lean_array_uget_borrowed(v_vals_1367_, v_i_1370_);
lean_inc(v___x_1378_);
v___x_1379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1379_, 0, v___x_1378_);
return v___x_1379_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_keys_1380_, lean_object* v_vals_1381_, lean_object* v_k_1382_, lean_object* v_miss_1383_, lean_object* v_i_1384_){
_start:
{
size_t v_i_boxed_1385_; lean_object* v_res_1386_; 
v_i_boxed_1385_ = lean_unbox_usize(v_i_1384_);
lean_dec(v_i_1384_);
v_res_1386_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6___redArg(v_keys_1380_, v_vals_1381_, v_k_1382_, v_miss_1383_, v_i_boxed_1385_);
lean_dec(v_miss_1383_);
lean_dec(v_k_1382_);
lean_dec_ref(v_vals_1381_);
lean_dec_ref(v_keys_1380_);
return v_res_1386_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3___redArg(lean_object* v_x_1387_, size_t v_x_1388_, lean_object* v_x_1389_){
_start:
{
if (lean_ptr_tag(v_x_1387_) == 0)
{
lean_object* v_es_1390_; lean_object* v___x_1391_; size_t v___x_1392_; size_t v___x_1393_; lean_object* v_j_1394_; lean_object* v___x_1395_; 
v_es_1390_ = lean_ctor_get(v_x_1387_, 0);
v___x_1391_ = lean_box(2);
v___x_1392_ = ((size_t)31ULL);
v___x_1393_ = lean_usize_land(v_x_1388_, v___x_1392_);
v_j_1394_ = lean_usize_to_nat(v___x_1393_);
v___x_1395_ = lean_array_get_borrowed(v___x_1391_, v_es_1390_, v_j_1394_);
lean_dec(v_j_1394_);
switch(lean_obj_tag(v___x_1395_))
{
case 0:
{
lean_object* v_key_1396_; lean_object* v_val_1397_; uint8_t v___x_1398_; 
v_key_1396_ = lean_ctor_get(v___x_1395_, 0);
v_val_1397_ = lean_ctor_get(v___x_1395_, 1);
v___x_1398_ = lean_name_eq(v_x_1389_, v_key_1396_);
if (v___x_1398_ == 0)
{
lean_object* v___x_1399_; 
v___x_1399_ = lean_box(0);
return v___x_1399_;
}
else
{
lean_object* v___x_1400_; 
lean_inc(v_val_1397_);
v___x_1400_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1400_, 0, v_val_1397_);
return v___x_1400_;
}
}
case 1:
{
lean_object* v_node_1401_; size_t v___x_1402_; size_t v___x_1403_; 
v_node_1401_ = lean_ctor_get(v___x_1395_, 0);
v___x_1402_ = ((size_t)5ULL);
v___x_1403_ = lean_usize_shift_right(v_x_1388_, v___x_1402_);
v_x_1387_ = v_node_1401_;
v_x_1388_ = v___x_1403_;
goto _start;
}
case 2:
{
lean_object* v___x_1405_; 
v___x_1405_ = lean_box(0);
return v___x_1405_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_1406_; lean_object* v_vs_1407_; lean_object* v___x_1408_; size_t v_i_1409_; lean_object* v___x_1410_; 
v_ks_1406_ = lean_ctor_get(v_x_1387_, 0);
v_vs_1407_ = lean_ctor_get(v_x_1387_, 1);
v___x_1408_ = lean_box(0);
v_i_1409_ = ((size_t)0ULL);
v___x_1410_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6___redArg(v_ks_1406_, v_vs_1407_, v_x_1389_, v___x_1408_, v_i_1409_);
return v___x_1410_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3___redArg___boxed(lean_object* v_x_1411_, lean_object* v_x_1412_, lean_object* v_x_1413_){
_start:
{
size_t v_x_16812__boxed_1414_; lean_object* v_res_1415_; 
v_x_16812__boxed_1414_ = lean_unbox_usize(v_x_1412_);
lean_dec(v_x_1412_);
v_res_1415_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3___redArg(v_x_1411_, v_x_16812__boxed_1414_, v_x_1413_);
lean_dec(v_x_1413_);
lean_dec_ref(v_x_1411_);
return v_res_1415_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1___redArg(lean_object* v_x_1416_, lean_object* v_x_1417_){
_start:
{
uint64_t v___y_1419_; 
if (lean_obj_tag(v_x_1417_) == 0)
{
uint64_t v___x_1422_; 
v___x_1422_ = 1723ULL;
v___y_1419_ = v___x_1422_;
goto v___jp_1418_;
}
else
{
uint64_t v_hash_1423_; 
v_hash_1423_ = lean_ctor_get_uint64(v_x_1417_, sizeof(void*)*2);
v___y_1419_ = v_hash_1423_;
goto v___jp_1418_;
}
v___jp_1418_:
{
size_t v___x_1420_; lean_object* v___x_1421_; 
v___x_1420_ = lean_uint64_to_usize(v___y_1419_);
v___x_1421_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3___redArg(v_x_1416_, v___x_1420_, v_x_1417_);
return v___x_1421_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1___redArg___boxed(lean_object* v_x_1424_, lean_object* v_x_1425_){
_start:
{
lean_object* v_res_1426_; 
v_res_1426_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1___redArg(v_x_1424_, v_x_1425_);
lean_dec(v_x_1425_);
lean_dec_ref(v_x_1424_);
return v_res_1426_;
}
}
static lean_object* _init_l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___closed__1(void){
_start:
{
lean_object* v___x_1428_; lean_object* v___x_1429_; 
v___x_1428_ = ((lean_object*)(l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___closed__0));
v___x_1429_ = l_Lean_stringToMessageData(v___x_1428_);
return v___x_1429_;
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3(lean_object* v___x_1430_, lean_object* v___x_1431_, uint8_t v___x_1432_, lean_object* v_a_1433_, lean_object* v_a_1434_){
_start:
{
if (!lean_is_scalar(v_a_1433_))
{
lean_object* v_head_1436_; lean_object* v_tail_1437_; lean_object* v___x_1439_; uint8_t v_isShared_1440_; uint8_t v_isSharedCheck_1480_; 
v_head_1436_ = lean_ctor_get(v_a_1433_, 0);
v_tail_1437_ = lean_ctor_get(v_a_1433_, 1);
v_isSharedCheck_1480_ = !lean_is_exclusive(v_a_1433_);
if (v_isSharedCheck_1480_ == 0)
{
v___x_1439_ = v_a_1433_;
v_isShared_1440_ = v_isSharedCheck_1480_;
goto v_resetjp_1438_;
}
else
{
lean_inc(v_tail_1437_);
lean_inc(v_head_1436_);
lean_dec(v_a_1433_);
v___x_1439_ = lean_box(0);
v_isShared_1440_ = v_isSharedCheck_1480_;
goto v_resetjp_1438_;
}
v_resetjp_1438_:
{
lean_object* v_fst_1441_; lean_object* v_snd_1442_; lean_object* v___x_1444_; uint8_t v_isShared_1445_; uint8_t v_isSharedCheck_1479_; 
v_fst_1441_ = lean_ctor_get(v_head_1436_, 0);
v_snd_1442_ = lean_ctor_get(v_head_1436_, 1);
v_isSharedCheck_1479_ = !lean_is_exclusive(v_head_1436_);
if (v_isSharedCheck_1479_ == 0)
{
v___x_1444_ = v_head_1436_;
v_isShared_1445_ = v_isSharedCheck_1479_;
goto v_resetjp_1443_;
}
else
{
lean_inc(v_snd_1442_);
lean_inc(v_fst_1441_);
lean_dec(v_head_1436_);
v___x_1444_ = lean_box(0);
v_isShared_1445_ = v_isSharedCheck_1479_;
goto v_resetjp_1443_;
}
v_resetjp_1443_:
{
lean_object* v_unfoldAxiomCounter_1446_; lean_object* v___x_1447_; lean_object* v___y_1449_; lean_object* v___x_1477_; 
v_unfoldAxiomCounter_1446_ = lean_ctor_get(v___x_1430_, 1);
v___x_1447_ = lean_unsigned_to_nat(0u);
v___x_1477_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1___redArg(v_unfoldAxiomCounter_1446_, v_fst_1441_);
if (!lean_is_scalar(v___x_1477_))
{
lean_object* v_val_1478_; 
v_val_1478_ = lean_ctor_get(v___x_1477_, 0);
lean_inc(v_val_1478_);
lean_dec_ref_known(v___x_1477_, 1);
v___y_1449_ = v_val_1478_;
goto v___jp_1448_;
}
else
{
v___y_1449_ = v___x_1447_;
goto v___jp_1448_;
}
v___jp_1448_:
{
lean_object* v___x_1450_; uint8_t v___x_1451_; 
v___x_1450_ = lean_nat_sub(v_snd_1442_, v___y_1449_);
lean_dec(v___y_1449_);
lean_dec(v_snd_1442_);
v___x_1451_ = lean_nat_dec_lt(v___x_1447_, v___x_1450_);
if (v___x_1451_ == 0)
{
lean_dec(v___x_1450_);
lean_del_object(v___x_1444_);
lean_dec(v_fst_1441_);
lean_del_object(v___x_1439_);
v_a_1433_ = v_tail_1437_;
goto _start;
}
else
{
lean_object* v___x_1453_; 
lean_inc(v_fst_1441_);
lean_inc_ref(v___x_1431_);
v___x_1453_ = l_Lean_getOriginalConstKind_x3f(v___x_1431_, v_fst_1441_);
if (lean_obj_tag(v___x_1453_) == 1)
{
lean_object* v_val_1454_; lean_object* v___x_1456_; uint8_t v_isShared_1457_; uint8_t v_isSharedCheck_1475_; 
v_val_1454_ = lean_ctor_get(v___x_1453_, 0);
v_isSharedCheck_1475_ = !lean_is_exclusive(v___x_1453_);
if (v_isSharedCheck_1475_ == 0)
{
v___x_1456_ = v___x_1453_;
v_isShared_1457_ = v_isSharedCheck_1475_;
goto v_resetjp_1455_;
}
else
{
lean_inc(v_val_1454_);
lean_dec(v___x_1453_);
v___x_1456_ = lean_box(0);
v_isShared_1457_ = v_isSharedCheck_1475_;
goto v_resetjp_1455_;
}
v_resetjp_1455_:
{
uint8_t v___x_1458_; 
v___x_1458_ = lean_unbox(v_val_1454_);
lean_dec(v_val_1454_);
if (v___x_1458_ == 0)
{
lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1462_; 
v___x_1459_ = l_Lean_MessageData_ofConstName(v_fst_1441_, v___x_1432_);
v___x_1460_ = lean_obj_once(&l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___closed__1, &l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___closed__1_once, _init_l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___closed__1);
if (v_isShared_1445_ == 0)
{
lean_ctor_set_tag(v___x_1444_, 8);
lean_ctor_set(v___x_1444_, 1, v___x_1460_);
lean_ctor_set(v___x_1444_, 0, v___x_1459_);
v___x_1462_ = v___x_1444_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1473_; 
v_reuseFailAlloc_1473_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1473_, 0, v___x_1459_);
lean_ctor_set(v_reuseFailAlloc_1473_, 1, v___x_1460_);
v___x_1462_ = v_reuseFailAlloc_1473_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
lean_object* v___x_1463_; lean_object* v___x_1465_; 
v___x_1463_ = l_Nat_reprFast(v___x_1450_);
lean_dec(v___x_1450_);
if (v_isShared_1457_ == 0)
{
lean_ctor_set_tag(v___x_1456_, 3);
lean_ctor_set(v___x_1456_, 0, v___x_1463_);
v___x_1465_ = v___x_1456_;
goto v_reusejp_1464_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v___x_1463_);
v___x_1465_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1464_;
}
v_reusejp_1464_:
{
lean_object* v___x_1466_; lean_object* v___x_1468_; 
v___x_1466_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1466_, 0, v___x_1465_);
if (v_isShared_1440_ == 0)
{
lean_ctor_set_tag(v___x_1439_, 8);
lean_ctor_set(v___x_1439_, 1, v___x_1466_);
lean_ctor_set(v___x_1439_, 0, v___x_1462_);
v___x_1468_ = v___x_1439_;
goto v_reusejp_1467_;
}
else
{
lean_object* v_reuseFailAlloc_1471_; 
v_reuseFailAlloc_1471_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1471_, 0, v___x_1462_);
lean_ctor_set(v_reuseFailAlloc_1471_, 1, v___x_1466_);
v___x_1468_ = v_reuseFailAlloc_1471_;
goto v_reusejp_1467_;
}
v_reusejp_1467_:
{
lean_object* v___x_1469_; 
v___x_1469_ = lean_array_push(v_a_1434_, v___x_1468_);
v_a_1433_ = v_tail_1437_;
v_a_1434_ = v___x_1469_;
goto _start;
}
}
}
}
else
{
lean_del_object(v___x_1456_);
lean_dec(v___x_1450_);
lean_del_object(v___x_1444_);
lean_dec(v_fst_1441_);
lean_del_object(v___x_1439_);
v_a_1433_ = v_tail_1437_;
goto _start;
}
}
}
else
{
lean_dec(v___x_1453_);
lean_dec(v___x_1450_);
lean_del_object(v___x_1444_);
lean_dec(v_fst_1441_);
lean_del_object(v___x_1439_);
v_a_1433_ = v_tail_1437_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v___x_1435_; 
lean_dec_ref(v___x_1431_);
v___x_1435_ = lean_array_to_list(v_a_1434_);
return v___x_1435_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3___boxed(lean_object* v___x_1481_, lean_object* v___x_1482_, lean_object* v___x_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_){
_start:
{
uint8_t v___x_16882__boxed_1486_; lean_object* v_res_1487_; 
v___x_16882__boxed_1486_ = lean_unbox(v___x_1483_);
v_res_1487_ = l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3(v___x_1481_, v___x_1482_, v___x_16882__boxed_1486_, v_a_1484_, v_a_1485_);
lean_dec_ref(v___x_1481_);
return v_res_1487_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toLCNFType___closed__1(void){
_start:
{
lean_object* v___x_1489_; lean_object* v___x_1490_; 
v___x_1489_ = ((lean_object*)(l_Lean_Compiler_LCNF_toLCNFType___closed__0));
v___x_1490_ = l_Lean_stringToMessageData(v___x_1489_);
return v___x_1490_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toLCNFType___closed__3(void){
_start:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; 
v___x_1492_ = ((lean_object*)(l_Lean_Compiler_LCNF_toLCNFType___closed__2));
v___x_1493_ = l_Lean_stringToMessageData(v___x_1492_);
return v___x_1493_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toLCNFType___closed__5(void){
_start:
{
lean_object* v___x_1495_; lean_object* v___x_1496_; 
v___x_1495_ = ((lean_object*)(l_Lean_Compiler_LCNF_toLCNFType___closed__4));
v___x_1496_ = l_Lean_stringToMessageData(v___x_1495_);
return v___x_1496_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toLCNFType___closed__7(void){
_start:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; 
v___x_1498_ = ((lean_object*)(l_Lean_Compiler_LCNF_toLCNFType___closed__6));
v___x_1499_ = l_Lean_stringToMessageData(v___x_1498_);
return v___x_1499_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toLCNFType___closed__9(void){
_start:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; 
v___x_1501_ = ((lean_object*)(l_Lean_Compiler_LCNF_toLCNFType___closed__8));
v___x_1502_ = l_Lean_stringToMessageData(v___x_1501_);
return v___x_1502_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toLCNFType___closed__12(void){
_start:
{
lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1506_ = ((lean_object*)(l_Lean_Compiler_LCNF_toLCNFType___closed__11));
v___x_1507_ = l_Lean_stringToMessageData(v___x_1506_);
return v___x_1507_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_toLCNFType___closed__15(void){
_start:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; 
v___x_1511_ = ((lean_object*)(l_Lean_Compiler_LCNF_toLCNFType___closed__14));
v___x_1512_ = l_Lean_stringToMessageData(v___x_1511_);
return v___x_1512_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_toLCNFType(lean_object* v_type_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_){
_start:
{
lean_object* v___x_1519_; lean_object* v___y_1520_; uint8_t v___y_1521_; 
lean_inc_ref(v_type_1513_);
v___x_1519_ = lean_alloc_closure((void*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go___boxed), 6, 1);
lean_closure_set(v___x_1519_, 0, v_type_1513_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_go(v_type_1513_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_);
v___y_1520_ = _res.v0;
v___y_1521_ = _res.v1;
}
if (v___y_1521_ == 0)
{
lean_object* v___x_1522_; lean_object* v_env_1523_; lean_object* v___x_1524_; uint8_t v_isModule_1525_; 
v___x_1522_ = lean_st_ref_get(v_a_1517_);
v_env_1523_ = lean_ctor_get(v___x_1522_, 0);
lean_inc_ref(v_env_1523_);
lean_dec(v___x_1522_);
v___x_1524_ = l_Lean_Environment_header(v_env_1523_);
lean_dec_ref(v_env_1523_);
v_isModule_1525_ = lean_ctor_get_uint8(v___x_1524_, sizeof(void*)*8 + 4);
lean_dec_ref(v___x_1524_);
if (v_isModule_1525_ == 0)
{
uint8_t v_tag_1526_; 
lean_dec_ref(v___x_1519_);
v_tag_1526_ = 0;
struct lean_results_1 _res = {v___y_1520_, v_tag_1526_};
return _res;
}
else
{
lean_object* v___y_1527_; uint8_t v___y_1528_; 
lean_inc_ref(v___x_1519_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg(v___x_1519_, v_isModule_1525_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_);
v___y_1527_ = _res.v0;
v___y_1528_ = _res.v1;
}
if (v___y_1528_ == 0)
{
uint8_t v___x_1529_; 
v___x_1529_ = lean_expr_eqv(v___y_1520_, v___y_1527_);
if (v___x_1529_ == 0)
{
lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; lean_object* v_toCold_1542_; lean_object* v_diag_1543_; lean_object* v_currRecDepth_1544_; lean_object* v_ref_1545_; uint8_t v_suppressElabErrors_1546_; uint8_t v_checkDeprecated_1547_; uint8_t v_isRecordingDeps_1548_; lean_object* v_fileName_1549_; lean_object* v_fileMap_1550_; lean_object* v_options_1551_; lean_object* v_currNamespace_1552_; lean_object* v_openDecls_1553_; lean_object* v_initHeartbeats_1554_; lean_object* v_maxHeartbeats_1555_; lean_object* v_quotContext_1556_; lean_object* v_currMacroScope_1557_; lean_object* v_cancelTk_x3f_1558_; lean_object* v_inheritedTraceOptions_1559_; lean_object* v_a_1561_; lean_object* v_a_1602_; lean_object* v___y_1608_; uint16_t v___y_1609_; lean_object* v_fileName_1610_; lean_object* v_fileMap_1611_; lean_object* v_currNamespace_1612_; lean_object* v_openDecls_1613_; lean_object* v_initHeartbeats_1614_; lean_object* v_maxHeartbeats_1615_; lean_object* v_quotContext_1616_; lean_object* v_currMacroScope_1617_; lean_object* v_cancelTk_x3f_1618_; lean_object* v_inheritedTraceOptions_1619_; lean_object* v_currRecDepth_1620_; lean_object* v_ref_1621_; uint8_t v_suppressElabErrors_1622_; uint8_t v_checkDeprecated_1623_; uint8_t v_isRecordingDeps_1624_; lean_object* v___y_1625_; lean_object* v___y_1635_; uint16_t v___y_1636_; uint8_t v___y_1637_; lean_object* v___y_1660_; 
v___x_1530_ = lean_obj_once(&l_Lean_Compiler_LCNF_toLCNFType___closed__1, &l_Lean_Compiler_LCNF_toLCNFType___closed__1_once, _init_l_Lean_Compiler_LCNF_toLCNFType___closed__1);
v___x_1531_ = l_Lean_MessageData_ofExpr(v___y_1520_);
v___x_1532_ = l_Lean_indentD(v___x_1531_);
v___x_1533_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1530_);
lean_ctor_set(v___x_1533_, 1, v___x_1532_);
v___x_1534_ = lean_obj_once(&l_Lean_Compiler_LCNF_toLCNFType___closed__3, &l_Lean_Compiler_LCNF_toLCNFType___closed__3_once, _init_l_Lean_Compiler_LCNF_toLCNFType___closed__3);
v___x_1535_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1533_);
lean_ctor_set(v___x_1535_, 1, v___x_1534_);
v___x_1536_ = l_Lean_MessageData_ofExpr(v___y_1527_);
v___x_1537_ = l_Lean_indentD(v___x_1536_);
v___x_1538_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1538_, 0, v___x_1535_);
lean_ctor_set(v___x_1538_, 1, v___x_1537_);
v___x_1539_ = lean_obj_once(&l_Lean_Compiler_LCNF_toLCNFType___closed__5, &l_Lean_Compiler_LCNF_toLCNFType___closed__5_once, _init_l_Lean_Compiler_LCNF_toLCNFType___closed__5);
v___x_1540_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1540_, 0, v___x_1538_);
lean_ctor_set(v___x_1540_, 1, v___x_1539_);
v___x_1541_ = lean_st_ref_get(v_a_1515_);
v_toCold_1542_ = lean_ctor_get(v_a_1516_, 0);
v_diag_1543_ = lean_ctor_get(v___x_1541_, 4);
lean_inc_ref(v_diag_1543_);
lean_dec(v___x_1541_);
v_currRecDepth_1544_ = lean_ctor_get(v_a_1516_, 1);
v_ref_1545_ = lean_ctor_get(v_a_1516_, 2);
v_suppressElabErrors_1546_ = lean_ctor_get_uint8(v_a_1516_, sizeof(void*)*3 + 2);
v_checkDeprecated_1547_ = lean_ctor_get_uint8(v_a_1516_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1548_ = lean_ctor_get_uint8(v_a_1516_, sizeof(void*)*3 + 4);
v_fileName_1549_ = lean_ctor_get(v_toCold_1542_, 0);
v_fileMap_1550_ = lean_ctor_get(v_toCold_1542_, 1);
v_options_1551_ = lean_ctor_get(v_toCold_1542_, 2);
v_currNamespace_1552_ = lean_ctor_get(v_toCold_1542_, 4);
v_openDecls_1553_ = lean_ctor_get(v_toCold_1542_, 5);
v_initHeartbeats_1554_ = lean_ctor_get(v_toCold_1542_, 6);
v_maxHeartbeats_1555_ = lean_ctor_get(v_toCold_1542_, 7);
v_quotContext_1556_ = lean_ctor_get(v_toCold_1542_, 8);
v_currMacroScope_1557_ = lean_ctor_get(v_toCold_1542_, 9);
v_cancelTk_x3f_1558_ = lean_ctor_get(v_toCold_1542_, 10);
v_inheritedTraceOptions_1559_ = lean_ctor_get(v_toCold_1542_, 11);
if (v_isRecordingDeps_1548_ == 0)
{
lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1669_ = l_Lean_diagnostics;
lean_inc_ref(v_options_1551_);
v___x_1670_ = l_Lean_Option_set___at___00Lean_Compiler_LCNF_toLCNFType_spec__5(v_options_1551_, v___x_1669_, v_isModule_1525_);
v___y_1660_ = v___x_1670_;
goto v___jp_1659_;
}
else
{
lean_object* v___x_1671_; 
lean_inc_ref(v_options_1551_);
v___x_1671_ = l_Lean_Core_instMonadWithOptionsCoreM_reportViolation(v_options_1551_);
v___y_1660_ = v___x_1671_;
goto v___jp_1659_;
}
v___jp_1560_:
{
lean_object* v___x_1562_; lean_object* v___y_1563_; uint8_t v___y_1564_; lean_object* v_snd_1565_; lean_object* v___x_1567_; uint8_t v_isShared_1568_; uint8_t v_isSharedCheck_1578_; 
lean_inc_ref(v_a_1561_);
v___x_1562_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1562_, 0, v_a_1561_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toLCNFType___lam__0(v_a_1515_, v_diag_1543_, v___x_1562_);
v___y_1563_ = _res.v0;
v___y_1564_ = _res.v1;
}
lean_dec_ref_known(v___x_1562_, 1);
lean_dec(v___y_1563_);
v_snd_1565_ = lean_ctor_get(v_a_1561_, 1);
v_isSharedCheck_1578_ = !lean_is_exclusive(v_a_1561_);
if (v_isSharedCheck_1578_ == 0)
{
lean_object* v_unused_1579_; 
v_unused_1579_ = lean_ctor_get(v_a_1561_, 0);
lean_dec(v_unused_1579_);
v___x_1567_ = v_a_1561_;
v_isShared_1568_ = v_isSharedCheck_1578_;
goto v_resetjp_1566_;
}
else
{
lean_inc(v_snd_1565_);
lean_dec(v_a_1561_);
v___x_1567_ = lean_box(0);
v_isShared_1568_ = v_isSharedCheck_1578_;
goto v_resetjp_1566_;
}
v_resetjp_1566_:
{
lean_object* v___x_1569_; lean_object* v___x_1571_; 
v___x_1569_ = lean_obj_once(&l_Lean_Compiler_LCNF_toLCNFType___closed__7, &l_Lean_Compiler_LCNF_toLCNFType___closed__7_once, _init_l_Lean_Compiler_LCNF_toLCNFType___closed__7);
if (v_isShared_1568_ == 0)
{
lean_ctor_set_tag(v___x_1567_, 8);
lean_ctor_set(v___x_1567_, 0, v___x_1569_);
v___x_1571_ = v___x_1567_;
goto v_reusejp_1570_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v___x_1569_);
lean_ctor_set(v_reuseFailAlloc_1577_, 1, v_snd_1565_);
v___x_1571_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1570_;
}
v_reusejp_1570_:
{
lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___y_1574_; uint8_t v___y_1575_; uint8_t v_tag_1576_; 
v___x_1572_ = lean_obj_once(&l_Lean_Compiler_LCNF_toLCNFType___closed__9, &l_Lean_Compiler_LCNF_toLCNFType___closed__9_once, _init_l_Lean_Compiler_LCNF_toLCNFType___closed__9);
v___x_1573_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1571_);
lean_ctor_set(v___x_1573_, 1, v___x_1572_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__4___redArg(v___x_1573_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_);
v___y_1574_ = _res.v0;
v___y_1575_ = _res.v1;
}
v_tag_1576_ = 1;
struct lean_results_1 _res = {v___y_1574_, v_tag_1576_};
return _res;
}
}
}
v___jp_1580_:
{
lean_object* v___x_1581_; lean_object* v_env_1582_; lean_object* v___x_1583_; lean_object* v_diag_1584_; lean_object* v_unfoldAxiomCounter_1585_; lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; uint8_t v___x_1589_; 
v___x_1581_ = lean_st_ref_get(v_a_1517_);
v_env_1582_ = lean_ctor_get(v___x_1581_, 0);
lean_inc_ref(v_env_1582_);
lean_dec(v___x_1581_);
v___x_1583_ = lean_st_ref_get(v_a_1515_);
v_diag_1584_ = lean_ctor_get(v___x_1583_, 4);
lean_inc_ref(v_diag_1584_);
lean_dec(v___x_1583_);
v_unfoldAxiomCounter_1585_ = lean_ctor_get(v_diag_1584_, 1);
lean_inc_ref(v_unfoldAxiomCounter_1585_);
lean_dec_ref(v_diag_1584_);
v___x_1586_ = l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg(v_unfoldAxiomCounter_1585_);
lean_dec_ref(v_unfoldAxiomCounter_1585_);
v___x_1587_ = ((lean_object*)(l_Lean_Compiler_LCNF_toLCNFType___closed__10));
v___x_1588_ = l_List_filterMapTR_go___at___00Lean_Compiler_LCNF_toLCNFType_spec__3(v_diag_1543_, v_env_1582_, v___x_1529_, v___x_1586_, v___x_1587_);
v___x_1589_ = l_List_isEmpty___redArg(v___x_1588_);
if (v___x_1589_ == 0)
{
lean_object* v___x_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
lean_dec_ref_known(v___x_1540_, 2);
v___x_1590_ = lean_obj_once(&l_Lean_Compiler_LCNF_toLCNFType___closed__12, &l_Lean_Compiler_LCNF_toLCNFType___closed__12_once, _init_l_Lean_Compiler_LCNF_toLCNFType___closed__12);
v___x_1591_ = ((lean_object*)(l_Lean_Compiler_LCNF_toLCNFType___closed__13));
v___x_1592_ = l_Lean_MessageData_joinSep(v___x_1588_, v___x_1591_);
v___x_1593_ = l_Lean_indentD(v___x_1592_);
v___x_1594_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1590_);
lean_ctor_set(v___x_1594_, 1, v___x_1593_);
v___x_1595_ = lean_obj_once(&l_Lean_Compiler_LCNF_toLCNFType___closed__15, &l_Lean_Compiler_LCNF_toLCNFType___closed__15_once, _init_l_Lean_Compiler_LCNF_toLCNFType___closed__15);
v___x_1596_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1596_, 0, v___x_1594_);
lean_ctor_set(v___x_1596_, 1, v___x_1595_);
v___x_1597_ = lean_box(0);
v___x_1598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1598_, 0, v___x_1597_);
lean_ctor_set(v___x_1598_, 1, v___x_1596_);
v_a_1561_ = v___x_1598_;
goto v___jp_1560_;
}
else
{
lean_object* v___x_1599_; lean_object* v___x_1600_; 
lean_dec(v___x_1588_);
v___x_1599_ = lean_box(0);
v___x_1600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1600_, 0, v___x_1599_);
lean_ctor_set(v___x_1600_, 1, v___x_1540_);
v_a_1561_ = v___x_1600_;
goto v___jp_1560_;
}
}
v___jp_1601_:
{
lean_object* v___x_1603_; lean_object* v___y_1604_; uint8_t v___y_1605_; uint8_t v_tag_1606_; 
v___x_1603_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toLCNFType___lam__0(v_a_1515_, v_diag_1543_, v___x_1603_);
v___y_1604_ = _res.v0;
v___y_1605_ = _res.v1;
}
lean_dec(v___y_1604_);
v_tag_1606_ = 1;
struct lean_results_1 _res = {v_a_1602_, v_tag_1606_};
return _res;
}
v___jp_1607_:
{
lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___y_1630_; uint8_t v___y_1631_; 
v___x_1626_ = l_Lean_maxRecDepth;
v___x_1627_ = l_Lean_Option_get___at___00Lean_Compiler_LCNF_toLCNFType_spec__4(v___y_1608_, v___x_1626_);
v___x_1628_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1628_, 0, v_fileName_1610_);
lean_ctor_set(v___x_1628_, 1, v_fileMap_1611_);
lean_ctor_set(v___x_1628_, 2, v___y_1608_);
lean_ctor_set(v___x_1628_, 3, v___x_1627_);
lean_ctor_set(v___x_1628_, 4, v_currNamespace_1612_);
lean_ctor_set(v___x_1628_, 5, v_openDecls_1613_);
lean_ctor_set(v___x_1628_, 6, v_initHeartbeats_1614_);
lean_ctor_set(v___x_1628_, 7, v_maxHeartbeats_1615_);
lean_ctor_set(v___x_1628_, 8, v_quotContext_1616_);
lean_ctor_set(v___x_1628_, 9, v_currMacroScope_1617_);
lean_ctor_set(v___x_1628_, 10, v_cancelTk_x3f_1618_);
lean_ctor_set(v___x_1628_, 11, v_inheritedTraceOptions_1619_);
lean_inc(v_ref_1621_);
lean_inc(v_currRecDepth_1620_);
v___x_1629_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1629_, 0, v___x_1628_);
lean_ctor_set(v___x_1629_, 1, v_currRecDepth_1620_);
lean_ctor_set(v___x_1629_, 2, v_ref_1621_);
lean_ctor_set_uint16(v___x_1629_, sizeof(void*)*3, v___y_1609_);
lean_ctor_set_uint8(v___x_1629_, sizeof(void*)*3 + 2, v_suppressElabErrors_1622_);
lean_ctor_set_uint8(v___x_1629_, sizeof(void*)*3 + 3, v_checkDeprecated_1623_);
lean_ctor_set_uint8(v___x_1629_, sizeof(void*)*3 + 4, v_isRecordingDeps_1624_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg(v___x_1519_, v_isModule_1525_, v_a_1514_, v_a_1515_, v___x_1629_, v___y_1625_);
v___y_1630_ = _res.v0;
v___y_1631_ = _res.v1;
}
lean_dec_ref_known(v___x_1629_, 3);
if (v___y_1631_ == 0)
{
lean_dec(v___y_1630_);
goto v___jp_1580_;
}
else
{
uint8_t v___x_1632_; 
v___x_1632_ = l_Lean_Exception_isInterrupt(v___y_1630_);
if (v___x_1632_ == 0)
{
uint8_t v___x_1633_; 
lean_inc(v___y_1630_);
v___x_1633_ = l_Lean_Exception_isRuntime(v___y_1630_);
if (v___x_1633_ == 0)
{
lean_dec(v___y_1630_);
goto v___jp_1580_;
}
else
{
lean_dec_ref_known(v___x_1540_, 2);
v_a_1602_ = v___y_1630_;
goto v___jp_1601_;
}
}
else
{
lean_dec_ref_known(v___x_1540_, 2);
v_a_1602_ = v___y_1630_;
goto v___jp_1601_;
}
}
}
v___jp_1634_:
{
lean_object* v___x_1638_; lean_object* v_env_1639_; lean_object* v_nextMacroScope_1640_; lean_object* v_ngen_1641_; lean_object* v_auxDeclNGen_1642_; lean_object* v_traceState_1643_; lean_object* v_recordedDeps_1644_; lean_object* v_messages_1645_; lean_object* v_infoState_1646_; lean_object* v_snapshotTasks_1647_; lean_object* v___x_1649_; uint8_t v_isShared_1650_; uint8_t v_isSharedCheck_1657_; 
v___x_1638_ = lean_st_ref_take(v_a_1517_);
v_env_1639_ = lean_ctor_get(v___x_1638_, 0);
v_nextMacroScope_1640_ = lean_ctor_get(v___x_1638_, 1);
v_ngen_1641_ = lean_ctor_get(v___x_1638_, 2);
v_auxDeclNGen_1642_ = lean_ctor_get(v___x_1638_, 3);
v_traceState_1643_ = lean_ctor_get(v___x_1638_, 4);
v_recordedDeps_1644_ = lean_ctor_get(v___x_1638_, 6);
v_messages_1645_ = lean_ctor_get(v___x_1638_, 7);
v_infoState_1646_ = lean_ctor_get(v___x_1638_, 8);
v_snapshotTasks_1647_ = lean_ctor_get(v___x_1638_, 9);
v_isSharedCheck_1657_ = !lean_is_exclusive(v___x_1638_);
if (v_isSharedCheck_1657_ == 0)
{
lean_object* v_unused_1658_; 
v_unused_1658_ = lean_ctor_get(v___x_1638_, 5);
lean_dec(v_unused_1658_);
v___x_1649_ = v___x_1638_;
v_isShared_1650_ = v_isSharedCheck_1657_;
goto v_resetjp_1648_;
}
else
{
lean_inc(v_snapshotTasks_1647_);
lean_inc(v_infoState_1646_);
lean_inc(v_messages_1645_);
lean_inc(v_recordedDeps_1644_);
lean_inc(v_traceState_1643_);
lean_inc(v_auxDeclNGen_1642_);
lean_inc(v_ngen_1641_);
lean_inc(v_nextMacroScope_1640_);
lean_inc(v_env_1639_);
lean_dec(v___x_1638_);
v___x_1649_ = lean_box(0);
v_isShared_1650_ = v_isSharedCheck_1657_;
goto v_resetjp_1648_;
}
v_resetjp_1648_:
{
lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1654_; 
v___x_1651_ = l_Lean_Kernel_enableDiag(v_env_1639_, v___y_1637_);
v___x_1652_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__1, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__1_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__1);
if (v_isShared_1650_ == 0)
{
lean_ctor_set(v___x_1649_, 5, v___x_1652_);
lean_ctor_set(v___x_1649_, 0, v___x_1651_);
v___x_1654_ = v___x_1649_;
goto v_reusejp_1653_;
}
else
{
lean_object* v_reuseFailAlloc_1656_; 
v_reuseFailAlloc_1656_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1656_, 0, v___x_1651_);
lean_ctor_set(v_reuseFailAlloc_1656_, 1, v_nextMacroScope_1640_);
lean_ctor_set(v_reuseFailAlloc_1656_, 2, v_ngen_1641_);
lean_ctor_set(v_reuseFailAlloc_1656_, 3, v_auxDeclNGen_1642_);
lean_ctor_set(v_reuseFailAlloc_1656_, 4, v_traceState_1643_);
lean_ctor_set(v_reuseFailAlloc_1656_, 5, v___x_1652_);
lean_ctor_set(v_reuseFailAlloc_1656_, 6, v_recordedDeps_1644_);
lean_ctor_set(v_reuseFailAlloc_1656_, 7, v_messages_1645_);
lean_ctor_set(v_reuseFailAlloc_1656_, 8, v_infoState_1646_);
lean_ctor_set(v_reuseFailAlloc_1656_, 9, v_snapshotTasks_1647_);
v___x_1654_ = v_reuseFailAlloc_1656_;
goto v_reusejp_1653_;
}
v_reusejp_1653_:
{
lean_object* v___x_1655_; 
v___x_1655_ = lean_st_ref_put(v_a_1517_, v___x_1654_);
lean_inc_ref(v_inheritedTraceOptions_1559_);
lean_inc(v_cancelTk_x3f_1558_);
lean_inc(v_currMacroScope_1557_);
lean_inc(v_quotContext_1556_);
lean_inc(v_maxHeartbeats_1555_);
lean_inc(v_initHeartbeats_1554_);
lean_inc(v_openDecls_1553_);
lean_inc(v_currNamespace_1552_);
lean_inc_ref(v_fileMap_1550_);
lean_inc_ref(v_fileName_1549_);
v___y_1608_ = v___y_1635_;
v___y_1609_ = v___y_1636_;
v_fileName_1610_ = v_fileName_1549_;
v_fileMap_1611_ = v_fileMap_1550_;
v_currNamespace_1612_ = v_currNamespace_1552_;
v_openDecls_1613_ = v_openDecls_1553_;
v_initHeartbeats_1614_ = v_initHeartbeats_1554_;
v_maxHeartbeats_1615_ = v_maxHeartbeats_1555_;
v_quotContext_1616_ = v_quotContext_1556_;
v_currMacroScope_1617_ = v_currMacroScope_1557_;
v_cancelTk_x3f_1618_ = v_cancelTk_x3f_1558_;
v_inheritedTraceOptions_1619_ = v_inheritedTraceOptions_1559_;
v_currRecDepth_1620_ = v_currRecDepth_1544_;
v_ref_1621_ = v_ref_1545_;
v_suppressElabErrors_1622_ = v_suppressElabErrors_1546_;
v_checkDeprecated_1623_ = v_checkDeprecated_1547_;
v_isRecordingDeps_1624_ = v_isRecordingDeps_1548_;
v___y_1625_ = v_a_1517_;
goto v___jp_1607_;
}
}
}
v___jp_1659_:
{
uint16_t v___x_1661_; lean_object* v___x_1662_; lean_object* v_env_1663_; uint8_t v___x_1664_; uint16_t v___x_1665_; uint16_t v___x_1666_; uint16_t v___x_1667_; uint8_t v___x_1668_; 
v___x_1661_ = l_Lean_OptionFlags_ofOptions(v___y_1660_);
v___x_1662_ = lean_st_ref_get(v_a_1517_);
v_env_1663_ = lean_ctor_get(v___x_1662_, 0);
lean_inc_ref(v_env_1663_);
lean_dec(v___x_1662_);
v___x_1664_ = l_Lean_Kernel_isDiagnosticsEnabled(v_env_1663_);
lean_dec_ref(v_env_1663_);
v___x_1665_ = 512;
v___x_1666_ = lean_uint16_land(v___x_1661_, v___x_1665_);
v___x_1667_ = 0;
v___x_1668_ = lean_uint16_dec_eq(v___x_1666_, v___x_1667_);
if (v___x_1668_ == 0)
{
if (v___x_1664_ == 0)
{
v___y_1635_ = v___y_1660_;
v___y_1636_ = v___x_1661_;
v___y_1637_ = v_isModule_1525_;
goto v___jp_1634_;
}
else
{
lean_inc_ref(v_inheritedTraceOptions_1559_);
lean_inc(v_cancelTk_x3f_1558_);
lean_inc(v_currMacroScope_1557_);
lean_inc(v_quotContext_1556_);
lean_inc(v_maxHeartbeats_1555_);
lean_inc(v_initHeartbeats_1554_);
lean_inc(v_openDecls_1553_);
lean_inc(v_currNamespace_1552_);
lean_inc_ref(v_fileMap_1550_);
lean_inc_ref(v_fileName_1549_);
v___y_1608_ = v___y_1660_;
v___y_1609_ = v___x_1661_;
v_fileName_1610_ = v_fileName_1549_;
v_fileMap_1611_ = v_fileMap_1550_;
v_currNamespace_1612_ = v_currNamespace_1552_;
v_openDecls_1613_ = v_openDecls_1553_;
v_initHeartbeats_1614_ = v_initHeartbeats_1554_;
v_maxHeartbeats_1615_ = v_maxHeartbeats_1555_;
v_quotContext_1616_ = v_quotContext_1556_;
v_currMacroScope_1617_ = v_currMacroScope_1557_;
v_cancelTk_x3f_1618_ = v_cancelTk_x3f_1558_;
v_inheritedTraceOptions_1619_ = v_inheritedTraceOptions_1559_;
v_currRecDepth_1620_ = v_currRecDepth_1544_;
v_ref_1621_ = v_ref_1545_;
v_suppressElabErrors_1622_ = v_suppressElabErrors_1546_;
v_checkDeprecated_1623_ = v_checkDeprecated_1547_;
v_isRecordingDeps_1624_ = v_isRecordingDeps_1548_;
v___y_1625_ = v_a_1517_;
goto v___jp_1607_;
}
}
else
{
if (v___x_1664_ == 0)
{
lean_inc_ref(v_inheritedTraceOptions_1559_);
lean_inc(v_cancelTk_x3f_1558_);
lean_inc(v_currMacroScope_1557_);
lean_inc(v_quotContext_1556_);
lean_inc(v_maxHeartbeats_1555_);
lean_inc(v_initHeartbeats_1554_);
lean_inc(v_openDecls_1553_);
lean_inc(v_currNamespace_1552_);
lean_inc_ref(v_fileMap_1550_);
lean_inc_ref(v_fileName_1549_);
v___y_1608_ = v___y_1660_;
v___y_1609_ = v___x_1661_;
v_fileName_1610_ = v_fileName_1549_;
v_fileMap_1611_ = v_fileMap_1550_;
v_currNamespace_1612_ = v_currNamespace_1552_;
v_openDecls_1613_ = v_openDecls_1553_;
v_initHeartbeats_1614_ = v_initHeartbeats_1554_;
v_maxHeartbeats_1615_ = v_maxHeartbeats_1555_;
v_quotContext_1616_ = v_quotContext_1556_;
v_currMacroScope_1617_ = v_currMacroScope_1557_;
v_cancelTk_x3f_1618_ = v_cancelTk_x3f_1558_;
v_inheritedTraceOptions_1619_ = v_inheritedTraceOptions_1559_;
v_currRecDepth_1620_ = v_currRecDepth_1544_;
v_ref_1621_ = v_ref_1545_;
v_suppressElabErrors_1622_ = v_suppressElabErrors_1546_;
v_checkDeprecated_1623_ = v_checkDeprecated_1547_;
v_isRecordingDeps_1624_ = v_isRecordingDeps_1548_;
v___y_1625_ = v_a_1517_;
goto v___jp_1607_;
}
else
{
v___y_1635_ = v___y_1660_;
v___y_1636_ = v___x_1661_;
v___y_1637_ = v___x_1529_;
goto v___jp_1634_;
}
}
}
}
else
{
uint8_t v_tag_1672_; 
lean_dec(v___y_1527_);
lean_dec_ref(v___x_1519_);
v_tag_1672_ = 0;
struct lean_results_1 _res = {v___y_1520_, v_tag_1672_};
return _res;
}
}
else
{
uint8_t v___x_1673_; 
lean_dec_ref(v___x_1519_);
v___x_1673_ = l_Lean_Exception_isInterrupt(v___y_1527_);
if (v___x_1673_ == 0)
{
uint8_t v___x_1674_; 
lean_inc(v___y_1527_);
v___x_1674_ = l_Lean_Exception_isRuntime(v___y_1527_);
if (v___x_1674_ == 0)
{
uint8_t v_tag_1675_; 
lean_dec(v___y_1527_);
v_tag_1675_ = 0;
struct lean_results_1 _res = {v___y_1520_, v_tag_1675_};
return _res;
}
else
{
lean_dec(v___y_1520_);
struct lean_results_1 _res = {v___y_1527_, v___y_1528_};
return _res;
}
}
else
{
lean_dec(v___y_1520_);
struct lean_results_1 _res = {v___y_1527_, v___y_1528_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v___x_1519_);
struct lean_results_1 _res = {v___y_1520_, v___y_1521_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_toLCNFType___boxed(lean_object* v_type_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_){
_start:
{
lean_object* v_res_1682_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_toLCNFType(v_type_1676_, v_a_1677_, v_a_1678_, v_a_1679_, v_a_1680_);
v_res_1682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1682_, 0, _res.v0);
}
lean_dec(v_a_1680_);
lean_dec_ref(v_a_1679_);
lean_dec(v_a_1678_);
lean_dec_ref(v_a_1677_);
return v_res_1682_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__1(lean_object* v_00_u03b2_1683_){
_start:
{
lean_object* v___x_1684_; 
v___x_1684_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__5);
return v___x_1684_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0(lean_object* v_00_u03b1_1685_, lean_object* v_x_1686_, uint8_t v_isExporting_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_){
_start:
{
return l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg(v_x_1686_, v_isExporting_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_);
}
}
LEAN_EXPORT lean_object* l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___boxed(lean_object* v_00_u03b1_1695_, lean_object* v_x_1696_, lean_object* v_isExporting_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_){
_start:
{
uint8_t v_isExporting_boxed_1703_; lean_object* v_res_1704_; 
v_isExporting_boxed_1703_ = lean_unbox(v_isExporting_1697_);
{
struct lean_results_1 _res = l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0(v_00_u03b1_1695_, v_x_1696_, v_isExporting_boxed_1703_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_);
v_res_1704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1704_, 0, _res.v0);
}
lean_dec(v___y_1701_);
lean_dec_ref(v___y_1700_);
lean_dec(v___y_1699_);
lean_dec_ref(v___y_1698_);
return v_res_1704_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1(lean_object* v_00_u03b2_1705_, lean_object* v_x_1706_, lean_object* v_x_1707_){
_start:
{
lean_object* v___x_1708_; 
v___x_1708_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1___redArg(v_x_1706_, v_x_1707_);
return v___x_1708_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1___boxed(lean_object* v_00_u03b2_1709_, lean_object* v_x_1710_, lean_object* v_x_1711_){
_start:
{
lean_object* v_res_1712_; 
v_res_1712_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1(v_00_u03b2_1709_, v_x_1710_, v_x_1711_);
lean_dec(v_x_1711_);
lean_dec_ref(v_x_1710_);
return v_res_1712_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2(lean_object* v_00_u03b2_1713_, lean_object* v_m_1714_){
_start:
{
lean_object* v___x_1715_; 
v___x_1715_ = l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___redArg(v_m_1714_);
return v___x_1715_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2___boxed(lean_object* v_00_u03b2_1716_, lean_object* v_m_1717_){
_start:
{
lean_object* v_res_1718_; 
v_res_1718_ = l_Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2(v_00_u03b2_1716_, v_m_1717_);
lean_dec_ref(v_m_1717_);
return v_res_1718_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_empty___at___00Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1719_){
_start:
{
lean_object* v___x_1720_; 
v___x_1720_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2);
return v___x_1720_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0___redArg(){
_start:
{
lean_object* v___x_1722_; 
v___x_1722_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2);
return v___x_1722_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0___redArg___boxed(lean_object* v___dummy_1723_){
_start:
{
lean_object* v_res_1724_; 
v_res_1724_ = l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0___redArg();
return v_res_1724_;
}
}
LEAN_EXPORT lean_object* l_Lean_instInhabitedBudgetedCache_default___at___00Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0_spec__0(lean_object* v_00_u03b2_1725_){
_start:
{
lean_object* v___x_1726_; 
v___x_1726_ = lean_obj_once(&l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2, &l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2_once, _init_l_Lean_withExporting___at___00Lean_Compiler_LCNF_toLCNFType_spec__0___redArg___closed__2);
return v___x_1726_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3(lean_object* v_00_u03b2_1727_, lean_object* v_x_1728_, size_t v_x_1729_, lean_object* v_x_1730_){
_start:
{
lean_object* v___x_1731_; 
v___x_1731_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3___redArg(v_x_1728_, v_x_1729_, v_x_1730_);
return v___x_1731_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1732_, lean_object* v_x_1733_, lean_object* v_x_1734_, lean_object* v_x_1735_){
_start:
{
size_t v_x_17349__boxed_1736_; lean_object* v_res_1737_; 
v_x_17349__boxed_1736_ = lean_unbox_usize(v_x_1734_);
lean_dec(v_x_1734_);
v_res_1737_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3(v_00_u03b2_1732_, v_x_1733_, v_x_17349__boxed_1736_, v_x_1735_);
lean_dec(v_x_1735_);
lean_dec_ref(v_x_1733_);
return v_res_1737_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5(lean_object* v_00_u03c3_1738_, lean_object* v_00_u03b2_1739_, lean_object* v_map_1740_, lean_object* v_f_1741_, lean_object* v_init_1742_){
_start:
{
lean_object* v___x_1743_; 
v___x_1743_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___redArg(v_map_1740_, v_f_1741_, v_init_1742_);
return v___x_1743_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5___boxed(lean_object* v_00_u03c3_1744_, lean_object* v_00_u03b2_1745_, lean_object* v_map_1746_, lean_object* v_f_1747_, lean_object* v_init_1748_){
_start:
{
lean_object* v_res_1749_; 
v_res_1749_ = l_Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5(v_00_u03c3_1744_, v_00_u03b2_1745_, v_map_1746_, v_f_1747_, v_init_1748_);
lean_dec_ref(v_map_1746_);
return v_res_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_1750_, lean_object* v_keys_1751_, lean_object* v_vals_1752_, lean_object* v_heq_1753_, lean_object* v_k_1754_, lean_object* v_miss_1755_, size_t v_i_1756_){
_start:
{
lean_object* v___x_1757_; 
v___x_1757_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6___redArg(v_keys_1751_, v_vals_1752_, v_k_1754_, v_miss_1755_, v_i_1756_);
return v___x_1757_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b2_1758_, lean_object* v_keys_1759_, lean_object* v_vals_1760_, lean_object* v_heq_1761_, lean_object* v_k_1762_, lean_object* v_miss_1763_, lean_object* v_i_1764_){
_start:
{
size_t v_i_boxed_1765_; lean_object* v_res_1766_; 
v_i_boxed_1765_ = lean_unbox_usize(v_i_1764_);
lean_dec(v_i_1764_);
v_res_1766_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Compiler_LCNF_toLCNFType_spec__1_spec__3_spec__6(v_00_u03b2_1758_, v_keys_1759_, v_vals_1760_, v_heq_1761_, v_k_1762_, v_miss_1763_, v_i_boxed_1765_);
lean_dec(v_miss_1763_);
lean_dec(v_k_1762_);
lean_dec_ref(v_vals_1760_);
lean_dec_ref(v_keys_1759_);
return v_res_1766_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9___redArg(lean_object* v_map_1767_, lean_object* v_f_1768_, lean_object* v_init_1769_){
_start:
{
lean_object* v___x_1770_; 
v___x_1770_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___redArg(v_f_1768_, v_map_1767_, v_init_1769_);
return v___x_1770_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9___redArg___boxed(lean_object* v_map_1771_, lean_object* v_f_1772_, lean_object* v_init_1773_){
_start:
{
lean_object* v_res_1774_; 
v_res_1774_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9___redArg(v_map_1771_, v_f_1772_, v_init_1773_);
lean_dec_ref(v_map_1771_);
return v_res_1774_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9(lean_object* v_00_u03c3_1775_, lean_object* v_00_u03b2_1776_, lean_object* v_map_1777_, lean_object* v_f_1778_, lean_object* v_init_1779_){
_start:
{
lean_object* v___x_1780_; 
v___x_1780_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___redArg(v_f_1778_, v_map_1777_, v_init_1779_);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9___boxed(lean_object* v_00_u03c3_1781_, lean_object* v_00_u03b2_1782_, lean_object* v_map_1783_, lean_object* v_f_1784_, lean_object* v_init_1785_){
_start:
{
lean_object* v_res_1786_; 
v_res_1786_ = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9(v_00_u03c3_1781_, v_00_u03b2_1782_, v_map_1783_, v_f_1784_, v_init_1785_);
lean_dec_ref(v_map_1783_);
return v_res_1786_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13(lean_object* v_00_u03c3_1787_, lean_object* v_00_u03b1_1788_, lean_object* v_00_u03b2_1789_, lean_object* v_f_1790_, lean_object* v_x_1791_, lean_object* v_x_1792_){
_start:
{
lean_object* v___x_1793_; 
v___x_1793_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___redArg(v_f_1790_, v_x_1791_, v_x_1792_);
return v___x_1793_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13___boxed(lean_object* v_00_u03c3_1794_, lean_object* v_00_u03b1_1795_, lean_object* v_00_u03b2_1796_, lean_object* v_f_1797_, lean_object* v_x_1798_, lean_object* v_x_1799_){
_start:
{
lean_object* v_res_1800_; 
v_res_1800_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13(v_00_u03c3_1794_, v_00_u03b1_1795_, v_00_u03b2_1796_, v_f_1797_, v_x_1798_, v_x_1799_);
lean_dec_ref(v_x_1798_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14(lean_object* v_00_u03b1_1801_, lean_object* v_00_u03b2_1802_, lean_object* v_00_u03c3_1803_, lean_object* v_f_1804_, lean_object* v_as_1805_, size_t v_i_1806_, size_t v_stop_1807_, lean_object* v_b_1808_){
_start:
{
lean_object* v___x_1809_; 
v___x_1809_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14___redArg(v_f_1804_, v_as_1805_, v_i_1806_, v_stop_1807_, v_b_1808_);
return v___x_1809_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14___boxed(lean_object* v_00_u03b1_1810_, lean_object* v_00_u03b2_1811_, lean_object* v_00_u03c3_1812_, lean_object* v_f_1813_, lean_object* v_as_1814_, lean_object* v_i_1815_, lean_object* v_stop_1816_, lean_object* v_b_1817_){
_start:
{
size_t v_i_boxed_1818_; size_t v_stop_boxed_1819_; lean_object* v_res_1820_; 
v_i_boxed_1818_ = lean_unbox_usize(v_i_1815_);
lean_dec(v_i_1815_);
v_stop_boxed_1819_ = lean_unbox_usize(v_stop_1816_);
lean_dec(v_stop_1816_);
v_res_1820_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__14(v_00_u03b1_1810_, v_00_u03b2_1811_, v_00_u03c3_1812_, v_f_1813_, v_as_1814_, v_i_boxed_1818_, v_stop_boxed_1819_, v_b_1817_);
lean_dec_ref(v_as_1814_);
return v_res_1820_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15(lean_object* v_00_u03c3_1821_, lean_object* v_00_u03b1_1822_, lean_object* v_00_u03b2_1823_, lean_object* v_f_1824_, lean_object* v_keys_1825_, lean_object* v_vals_1826_, lean_object* v_heq_1827_, lean_object* v_i_1828_, lean_object* v_acc_1829_){
_start:
{
lean_object* v___x_1830_; 
v___x_1830_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15___redArg(v_f_1824_, v_keys_1825_, v_vals_1826_, v_i_1828_, v_acc_1829_);
return v___x_1830_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15___boxed(lean_object* v_00_u03c3_1831_, lean_object* v_00_u03b1_1832_, lean_object* v_00_u03b2_1833_, lean_object* v_f_1834_, lean_object* v_keys_1835_, lean_object* v_vals_1836_, lean_object* v_heq_1837_, lean_object* v_i_1838_, lean_object* v_acc_1839_){
_start:
{
lean_object* v_res_1840_; 
v_res_1840_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_foldl___at___00Lean_PersistentHashMap_toList___at___00Lean_Compiler_LCNF_toLCNFType_spec__2_spec__5_spec__9_spec__13_spec__15(v_00_u03c3_1831_, v_00_u03b1_1832_, v_00_u03b2_1833_, v_f_1834_, v_keys_1835_, v_vals_1836_, v_heq_1837_, v_i_1838_, v_acc_1839_);
lean_dec_ref(v_vals_1836_);
lean_dec_ref(v_keys_1835_);
return v_res_1840_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_joinTypes_x3f___closed__0(void){
_start:
{
lean_object* v___x_1841_; lean_object* v___x_1842_; 
v___x_1841_ = l_Lean_Compiler_LCNF_erasedExpr;
v___x_1842_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1842_, 0, v___x_1841_);
return v___x_1842_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1(void){
_start:
{
lean_object* v___x_1843_; lean_object* v___x_1844_; 
v___x_1843_ = lean_obj_once(&l_Lean_Compiler_LCNF_anyExpr___closed__2, &l_Lean_Compiler_LCNF_anyExpr___closed__2_once, _init_l_Lean_Compiler_LCNF_anyExpr___closed__2);
v___x_1844_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1844_, 0, v___x_1843_);
return v___x_1844_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_joinTypes_x3f(lean_object* v_a_1845_, lean_object* v_b_1846_){
_start:
{
uint8_t v___x_1853_; 
v___x_1853_ = l_Lean_Expr_isErased(v_a_1845_);
if (v___x_1853_ == 0)
{
uint8_t v___x_1854_; 
v___x_1854_ = l_Lean_Expr_isErased(v_b_1846_);
if (v___x_1854_ == 0)
{
uint8_t v___x_1855_; 
v___x_1855_ = lean_expr_eqv(v_a_1845_, v_b_1846_);
if (v___x_1855_ == 0)
{
lean_object* v_a_x27_1856_; lean_object* v_b_x27_1857_; uint8_t v___x_1858_; 
v_a_x27_1856_ = l_Lean_Expr_headBeta(v_a_1845_);
v_b_x27_1857_ = l_Lean_Expr_headBeta(v_b_1846_);
v___x_1858_ = lean_expr_eqv(v_a_1845_, v_a_x27_1856_);
if (v___x_1858_ == 0)
{
lean_dec_ref(v_b_1846_);
lean_dec_ref(v_a_1845_);
v_a_1845_ = v_a_x27_1856_;
v_b_1846_ = v_b_x27_1857_;
goto _start;
}
else
{
uint8_t v___x_1860_; 
v___x_1860_ = lean_expr_eqv(v_b_1846_, v_b_x27_1857_);
if (v___x_1860_ == 0)
{
lean_dec_ref(v_b_1846_);
lean_dec_ref(v_a_1845_);
v_a_1845_ = v_a_x27_1856_;
v_b_1846_ = v_b_x27_1857_;
goto _start;
}
else
{
lean_dec_ref(v_b_x27_1857_);
lean_dec_ref(v_a_x27_1856_);
switch(lean_ptr_tag(v_a_1845_))
{
case 10:
{
lean_object* v_expr_1862_; 
v_expr_1862_ = lean_ctor_get(v_a_1845_, 1);
lean_inc_ref(v_expr_1862_);
lean_dec_ref_known(v_a_1845_, 2);
v_a_1845_ = v_expr_1862_;
goto _start;
}
case 5:
{
switch(lean_ptr_tag(v_b_1846_))
{
case 10:
{
lean_object* v_expr_1864_; 
v_expr_1864_ = lean_ctor_get(v_b_1846_, 1);
lean_inc_ref(v_expr_1864_);
lean_dec_ref_known(v_b_1846_, 2);
v_b_1846_ = v_expr_1864_;
goto _start;
}
case 5:
{
lean_object* v_fn_1866_; lean_object* v_arg_1867_; lean_object* v_fn_1868_; lean_object* v_arg_1869_; lean_object* v___x_1870_; 
v_fn_1866_ = lean_ctor_get(v_a_1845_, 0);
lean_inc_ref(v_fn_1866_);
v_arg_1867_ = lean_ctor_get(v_a_1845_, 1);
lean_inc_ref(v_arg_1867_);
lean_dec_ref_known(v_a_1845_, 2);
v_fn_1868_ = lean_ctor_get(v_b_1846_, 0);
lean_inc_ref(v_fn_1868_);
v_arg_1869_ = lean_ctor_get(v_b_1846_, 1);
lean_inc_ref(v_arg_1869_);
lean_dec_ref_known(v_b_1846_, 2);
v___x_1870_ = l_Lean_Compiler_LCNF_joinTypes_x3f(v_fn_1866_, v_fn_1868_);
if (!lean_is_scalar(v___x_1870_))
{
lean_object* v_val_1871_; lean_object* v___x_1872_; 
v_val_1871_ = lean_ctor_get(v___x_1870_, 0);
lean_inc(v_val_1871_);
lean_dec_ref_known(v___x_1870_, 1);
v___x_1872_ = l_Lean_Compiler_LCNF_joinTypes_x3f(v_arg_1867_, v_arg_1869_);
if (!lean_is_scalar(v___x_1872_))
{
lean_object* v_val_1873_; lean_object* v___x_1875_; uint8_t v_isShared_1876_; uint8_t v_isSharedCheck_1881_; 
v_val_1873_ = lean_ctor_get(v___x_1872_, 0);
v_isSharedCheck_1881_ = !lean_is_exclusive(v___x_1872_);
if (v_isSharedCheck_1881_ == 0)
{
v___x_1875_ = v___x_1872_;
v_isShared_1876_ = v_isSharedCheck_1881_;
goto v_resetjp_1874_;
}
else
{
lean_inc(v_val_1873_);
lean_dec(v___x_1872_);
v___x_1875_ = lean_box(0);
v_isShared_1876_ = v_isSharedCheck_1881_;
goto v_resetjp_1874_;
}
v_resetjp_1874_:
{
lean_object* v___x_1877_; lean_object* v___x_1879_; 
v___x_1877_ = l_Lean_Expr_app___override(v_val_1871_, v_val_1873_);
if (v_isShared_1876_ == 0)
{
lean_ctor_set(v___x_1875_, 0, v___x_1877_);
v___x_1879_ = v___x_1875_;
goto v_reusejp_1878_;
}
else
{
lean_object* v_reuseFailAlloc_1880_; 
v_reuseFailAlloc_1880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1880_, 0, v___x_1877_);
v___x_1879_ = v_reuseFailAlloc_1880_;
goto v_reusejp_1878_;
}
v_reusejp_1878_:
{
return v___x_1879_;
}
}
}
else
{
lean_dec(v_val_1871_);
goto v___jp_1851_;
}
}
else
{
lean_dec_ref(v_arg_1869_);
lean_dec_ref(v_arg_1867_);
goto v___jp_1851_;
}
}
default: 
{
lean_dec_ref_known(v_a_1845_, 2);
lean_dec_ref(v_b_1846_);
goto v___jp_1849_;
}
}
}
case 7:
{
switch(lean_ptr_tag(v_b_1846_))
{
case 10:
{
lean_object* v_expr_1882_; 
v_expr_1882_ = lean_ctor_get(v_b_1846_, 1);
lean_inc_ref(v_expr_1882_);
lean_dec_ref_known(v_b_1846_, 2);
v_b_1846_ = v_expr_1882_;
goto _start;
}
case 7:
{
lean_object* v_binderName_1884_; lean_object* v_binderType_1885_; lean_object* v_body_1886_; lean_object* v_binderType_1887_; lean_object* v_body_1888_; lean_object* v___x_1889_; 
v_binderName_1884_ = lean_ctor_get(v_a_1845_, 0);
lean_inc(v_binderName_1884_);
v_binderType_1885_ = lean_ctor_get(v_a_1845_, 1);
lean_inc_ref(v_binderType_1885_);
v_body_1886_ = lean_ctor_get(v_a_1845_, 2);
lean_inc_ref(v_body_1886_);
lean_dec_ref_known(v_a_1845_, 3);
v_binderType_1887_ = lean_ctor_get(v_b_1846_, 1);
lean_inc_ref(v_binderType_1887_);
v_body_1888_ = lean_ctor_get(v_b_1846_, 2);
lean_inc_ref(v_body_1888_);
lean_dec_ref_known(v_b_1846_, 3);
v___x_1889_ = l_Lean_Compiler_LCNF_joinTypes_x3f(v_binderType_1885_, v_binderType_1887_);
if (!lean_is_scalar(v___x_1889_))
{
lean_object* v_val_1891_; lean_object* v___x_1893_; uint8_t v_isShared_1894_; uint8_t v_isSharedCheck_1901_; 
v_val_1891_ = lean_ctor_get(v___x_1889_, 0);
v_isSharedCheck_1901_ = !lean_is_exclusive(v___x_1889_);
if (v_isSharedCheck_1901_ == 0)
{
v___x_1893_ = v___x_1889_;
v_isShared_1894_ = v_isSharedCheck_1901_;
goto v_resetjp_1892_;
}
else
{
lean_inc(v_val_1891_);
lean_dec(v___x_1889_);
v___x_1893_ = lean_box(0);
v_isShared_1894_ = v_isSharedCheck_1901_;
goto v_resetjp_1892_;
}
v_resetjp_1892_:
{
lean_object* v___x_1895_; uint8_t v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1899_; 
v___x_1895_ = l_Lean_Compiler_LCNF_joinTypes(v_body_1886_, v_body_1888_);
v___x_1896_ = 0;
v___x_1897_ = l_Lean_Expr_forallE___override(v_binderName_1884_, v_val_1891_, v___x_1895_, v___x_1896_);
if (v_isShared_1894_ == 0)
{
lean_ctor_set(v___x_1893_, 0, v___x_1897_);
v___x_1899_ = v___x_1893_;
goto v_reusejp_1898_;
}
else
{
lean_object* v_reuseFailAlloc_1900_; 
v_reuseFailAlloc_1900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1900_, 0, v___x_1897_);
v___x_1899_ = v_reuseFailAlloc_1900_;
goto v_reusejp_1898_;
}
v_reusejp_1898_:
{
return v___x_1899_;
}
}
}
else
{
lean_object* v___x_1890_; 
lean_dec_ref(v_body_1888_);
lean_dec_ref(v_body_1886_);
lean_dec(v_binderName_1884_);
v___x_1890_ = lean_obj_once(&l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1, &l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1_once, _init_l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1);
return v___x_1890_;
}
}
default: 
{
lean_dec_ref_known(v_a_1845_, 3);
lean_dec_ref(v_b_1846_);
goto v___jp_1849_;
}
}
}
case 6:
{
switch(lean_ptr_tag(v_b_1846_))
{
case 10:
{
lean_object* v_expr_1902_; 
v_expr_1902_ = lean_ctor_get(v_b_1846_, 1);
lean_inc_ref(v_expr_1902_);
lean_dec_ref_known(v_b_1846_, 2);
v_b_1846_ = v_expr_1902_;
goto _start;
}
case 6:
{
lean_object* v_binderName_1904_; lean_object* v_binderType_1905_; lean_object* v_body_1906_; lean_object* v_binderType_1907_; lean_object* v_body_1908_; lean_object* v___x_1909_; 
v_binderName_1904_ = lean_ctor_get(v_a_1845_, 0);
lean_inc(v_binderName_1904_);
v_binderType_1905_ = lean_ctor_get(v_a_1845_, 1);
lean_inc_ref(v_binderType_1905_);
v_body_1906_ = lean_ctor_get(v_a_1845_, 2);
lean_inc_ref(v_body_1906_);
lean_dec_ref_known(v_a_1845_, 3);
v_binderType_1907_ = lean_ctor_get(v_b_1846_, 1);
lean_inc_ref(v_binderType_1907_);
v_body_1908_ = lean_ctor_get(v_b_1846_, 2);
lean_inc_ref(v_body_1908_);
lean_dec_ref_known(v_b_1846_, 3);
v___x_1909_ = l_Lean_Compiler_LCNF_joinTypes_x3f(v_binderType_1905_, v_binderType_1907_);
if (!lean_is_scalar(v___x_1909_))
{
lean_object* v_val_1911_; lean_object* v___x_1913_; uint8_t v_isShared_1914_; uint8_t v_isSharedCheck_1921_; 
v_val_1911_ = lean_ctor_get(v___x_1909_, 0);
v_isSharedCheck_1921_ = !lean_is_exclusive(v___x_1909_);
if (v_isSharedCheck_1921_ == 0)
{
v___x_1913_ = v___x_1909_;
v_isShared_1914_ = v_isSharedCheck_1921_;
goto v_resetjp_1912_;
}
else
{
lean_inc(v_val_1911_);
lean_dec(v___x_1909_);
v___x_1913_ = lean_box(0);
v_isShared_1914_ = v_isSharedCheck_1921_;
goto v_resetjp_1912_;
}
v_resetjp_1912_:
{
lean_object* v___x_1915_; uint8_t v___x_1916_; lean_object* v___x_1917_; lean_object* v___x_1919_; 
v___x_1915_ = l_Lean_Compiler_LCNF_joinTypes(v_body_1906_, v_body_1908_);
v___x_1916_ = 0;
v___x_1917_ = l_Lean_Expr_lam___override(v_binderName_1904_, v_val_1911_, v___x_1915_, v___x_1916_);
if (v_isShared_1914_ == 0)
{
lean_ctor_set(v___x_1913_, 0, v___x_1917_);
v___x_1919_ = v___x_1913_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1920_; 
v_reuseFailAlloc_1920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1920_, 0, v___x_1917_);
v___x_1919_ = v_reuseFailAlloc_1920_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
return v___x_1919_;
}
}
}
else
{
lean_object* v___x_1910_; 
lean_dec_ref(v_body_1908_);
lean_dec_ref(v_body_1906_);
lean_dec(v_binderName_1904_);
v___x_1910_ = lean_obj_once(&l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1, &l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1_once, _init_l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1);
return v___x_1910_;
}
}
default: 
{
lean_dec_ref_known(v_a_1845_, 3);
lean_dec_ref(v_b_1846_);
goto v___jp_1849_;
}
}
}
default: 
{
if (lean_ptr_tag(v_b_1846_) == 10)
{
lean_object* v_expr_1922_; 
v_expr_1922_ = lean_ctor_get(v_b_1846_, 1);
lean_inc_ref(v_expr_1922_);
lean_dec_ref_known(v_b_1846_, 2);
v_b_1846_ = v_expr_1922_;
goto _start;
}
else
{
lean_dec_ref(v_b_1846_);
lean_dec_ref(v_a_1845_);
goto v___jp_1849_;
}
}
}
}
}
}
else
{
lean_object* v___x_1924_; 
lean_dec_ref(v_b_1846_);
v___x_1924_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1924_, 0, v_a_1845_);
return v___x_1924_;
}
}
else
{
lean_dec_ref(v_b_1846_);
lean_dec_ref(v_a_1845_);
goto v___jp_1847_;
}
}
else
{
lean_dec_ref(v_b_1846_);
lean_dec_ref(v_a_1845_);
goto v___jp_1847_;
}
v___jp_1847_:
{
lean_object* v___x_1848_; 
v___x_1848_ = lean_obj_once(&l_Lean_Compiler_LCNF_joinTypes_x3f___closed__0, &l_Lean_Compiler_LCNF_joinTypes_x3f___closed__0_once, _init_l_Lean_Compiler_LCNF_joinTypes_x3f___closed__0);
return v___x_1848_;
}
v___jp_1849_:
{
lean_object* v___x_1850_; 
v___x_1850_ = lean_obj_once(&l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1, &l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1_once, _init_l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1);
return v___x_1850_;
}
v___jp_1851_:
{
lean_object* v___x_1852_; 
v___x_1852_ = lean_obj_once(&l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1, &l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1_once, _init_l_Lean_Compiler_LCNF_joinTypes_x3f___closed__1);
return v___x_1852_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_joinTypes(lean_object* v_a_1925_, lean_object* v_b_1926_){
_start:
{
lean_object* v___x_1927_; 
v___x_1927_ = l_Lean_Compiler_LCNF_joinTypes_x3f(v_a_1925_, v_b_1926_);
if (!lean_is_scalar(v___x_1927_))
{
lean_object* v_val_1929_; 
v_val_1929_ = lean_ctor_get(v___x_1927_, 0);
lean_inc(v_val_1929_);
lean_dec_ref_known(v___x_1927_, 1);
return v_val_1929_;
}
else
{
lean_object* v___x_1928_; 
v___x_1928_ = lean_obj_once(&l_Lean_Compiler_LCNF_anyExpr___closed__2, &l_Lean_Compiler_LCNF_anyExpr___closed__2_once, _init_l_Lean_Compiler_LCNF_anyExpr___closed__2);
return v___x_1928_;
}
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isTypeFormerType(lean_object* v_type_1930_){
_start:
{
lean_object* v___x_1931_; 
v___x_1931_ = l_Lean_Expr_headBeta(v_type_1930_);
lean_dec_ref(v_type_1930_);
switch(lean_ptr_tag(v___x_1931_))
{
case 3:
{
uint8_t v___x_1932_; 
lean_dec_ref_known(v___x_1931_, 1);
v___x_1932_ = 1;
return v___x_1932_;
}
case 7:
{
lean_object* v_body_1933_; 
v_body_1933_ = lean_ctor_get(v___x_1931_, 2);
lean_inc_ref(v_body_1933_);
lean_dec_ref_known(v___x_1931_, 3);
v_type_1930_ = v_body_1933_;
goto _start;
}
default: 
{
uint8_t v___x_1935_; 
lean_dec_ref(v___x_1931_);
v___x_1935_ = 0;
return v___x_1935_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isTypeFormerType___boxed(lean_object* v_type_1936_){
_start:
{
uint8_t v_res_1937_; lean_object* v_r_1938_; 
v_res_1937_ = l_Lean_Compiler_LCNF_isTypeFormerType(v_type_1936_);
v_r_1938_ = lean_box(v_res_1937_);
return v_r_1938_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0_spec__0(lean_object* v_msgData_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_){
_start:
{
lean_object* v___x_1943_; lean_object* v_toCold_1944_; lean_object* v_env_1945_; lean_object* v_options_1946_; uint8_t v___x_1947_; lean_object* v_env_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; lean_object* v___x_1952_; lean_object* v___x_1953_; lean_object* v___x_1954_; uint8_t v_tag_1955_; 
v___x_1943_ = lean_st_ref_get(v___y_1941_);
v_toCold_1944_ = lean_ctor_get(v___y_1940_, 0);
v_env_1945_ = lean_ctor_get(v___x_1943_, 0);
lean_inc_ref(v_env_1945_);
lean_dec(v___x_1943_);
v_options_1946_ = lean_ctor_get(v_toCold_1944_, 2);
v___x_1947_ = 0;
v_env_1948_ = l_Lean_Environment_setRecordingDeps(v_env_1945_, v___x_1947_);
v___x_1949_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__2);
v___x_1950_ = lean_unsigned_to_nat(32u);
v___x_1951_ = lean_mk_empty_array_with_capacity(v___x_1950_);
lean_dec_ref(v___x_1951_);
v___x_1952_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_toLCNFType_visitApp_spec__3_spec__3_spec__4_spec__7_spec__8_spec__9___redArg___closed__5);
lean_inc_ref(v_options_1946_);
v___x_1953_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1953_, 0, v_env_1948_);
lean_ctor_set(v___x_1953_, 1, v___x_1949_);
lean_ctor_set(v___x_1953_, 2, v___x_1952_);
lean_ctor_set(v___x_1953_, 3, v_options_1946_);
v___x_1954_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1954_, 0, v___x_1953_);
lean_ctor_set(v___x_1954_, 1, v_msgData_1939_);
v_tag_1955_ = 0;
struct lean_results_1 _res = {v___x_1954_, v_tag_1955_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0_spec__0___boxed(lean_object* v_msgData_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_){
_start:
{
lean_object* v_res_1960_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0_spec__0(v_msgData_1956_, v___y_1957_, v___y_1958_);
v_res_1960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1960_, 0, _res.v0);
}
lean_dec(v___y_1958_);
lean_dec_ref(v___y_1957_);
return v_res_1960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0___redArg(lean_object* v_msg_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_){
_start:
{
lean_object* v_ref_1965_; lean_object* v___y_1966_; uint8_t v___y_1967_; lean_object* v___x_1968_; uint8_t v_tag_1969_; 
v_ref_1965_ = lean_ctor_get(v___y_1962_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0_spec__0(v_msg_1961_, v___y_1962_, v___y_1963_);
v___y_1966_ = _res.v0;
v___y_1967_ = _res.v1;
}
lean_inc(v_ref_1965_);
v___x_1968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1968_, 0, v_ref_1965_);
lean_ctor_set(v___x_1968_, 1, v___y_1966_);
v_tag_1969_ = 1;
struct lean_results_1 _res = {v___x_1968_, v_tag_1969_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0___redArg___boxed(lean_object* v_msg_1970_, lean_object* v___y_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_){
_start:
{
lean_object* v_res_1974_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0___redArg(v_msg_1970_, v___y_1971_, v___y_1972_);
v_res_1974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1974_, 0, _res.v0);
}
lean_dec(v___y_1972_);
lean_dec_ref(v___y_1971_);
return v_res_1974_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___closed__1(void){
_start:
{
lean_object* v___x_1976_; lean_object* v___x_1977_; 
v___x_1976_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___closed__0));
v___x_1977_ = l_Lean_stringToMessageData(v___x_1976_);
return v___x_1977_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go(lean_object* v_ps_1978_, lean_object* v_i_1979_, lean_object* v_type_1980_, lean_object* v_a_1981_, lean_object* v_a_1982_){
_start:
{
lean_object* v___x_1984_; uint8_t v___x_1985_; 
v___x_1984_ = lean_array_get_size(v_ps_1978_);
v___x_1985_ = lean_nat_dec_lt(v_i_1979_, v___x_1984_);
if (v___x_1985_ == 0)
{
uint8_t v_tag_1986_; 
lean_dec(v_i_1979_);
v_tag_1986_ = 0;
struct lean_results_1 _res = {v_type_1980_, v_tag_1986_};
return _res;
}
else
{
lean_object* v___x_1987_; 
v___x_1987_ = l_Lean_Expr_headBeta(v_type_1980_);
lean_dec_ref(v_type_1980_);
if (lean_ptr_tag(v___x_1987_) == 7)
{
lean_object* v_body_1988_; lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; 
v_body_1988_ = lean_ctor_get(v___x_1987_, 2);
lean_inc_ref(v_body_1988_);
lean_dec_ref_known(v___x_1987_, 3);
v___x_1989_ = lean_unsigned_to_nat(1u);
v___x_1990_ = lean_nat_add(v_i_1979_, v___x_1989_);
v___x_1991_ = lean_array_fget_borrowed(v_ps_1978_, v_i_1979_);
lean_dec(v_i_1979_);
v___x_1992_ = lean_expr_instantiate1(v_body_1988_, v___x_1991_);
lean_dec_ref(v_body_1988_);
v_i_1979_ = v___x_1990_;
v_type_1980_ = v___x_1992_;
goto _start;
}
else
{
lean_object* v___x_1995_; 
lean_dec_ref(v___x_1987_);
lean_dec(v_i_1979_);
v___x_1995_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___closed__1, &l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___closed__1_once, _init_l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___closed__1);
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0___redArg(v___x_1995_, v_a_1981_, v_a_1982_);
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go___boxed(lean_object* v_ps_1998_, lean_object* v_i_1999_, lean_object* v_type_2000_, lean_object* v_a_2001_, lean_object* v_a_2002_, lean_object* v_a_2003_){
_start:
{
lean_object* v_res_2004_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go(v_ps_1998_, v_i_1999_, v_type_2000_, v_a_2001_, v_a_2002_);
v_res_2004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2004_, 0, _res.v0);
}
lean_dec(v_a_2002_);
lean_dec_ref(v_a_2001_);
lean_dec_ref(v_ps_1998_);
return v_res_2004_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0(lean_object* v_00_u03b1_2005_, lean_object* v_msg_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0___redArg(v_msg_2006_, v___y_2007_, v___y_2008_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0___boxed(lean_object* v_00_u03b1_2012_, lean_object* v_msg_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_){
_start:
{
lean_object* v_res_2017_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go_spec__0(v_00_u03b1_2012_, v_msg_2013_, v___y_2014_, v___y_2015_);
v_res_2017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2017_, 0, _res.v0);
}
lean_dec(v___y_2015_);
lean_dec_ref(v___y_2014_);
return v_res_2017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_instantiateForall(lean_object* v_type_2018_, lean_object* v_ps_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_){
_start:
{
lean_object* v___x_2023_; 
v___x_2023_ = lean_unsigned_to_nat(0u);
return l___private_Lean_Compiler_LCNF_Types_0__Lean_Compiler_LCNF_instantiateForall_go(v_ps_2019_, v___x_2023_, v_type_2018_, v_a_2020_, v_a_2021_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instantiateForall___boxed(lean_object* v_type_2026_, lean_object* v_ps_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_){
_start:
{
lean_object* v_res_2031_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_instantiateForall(v_type_2026_, v_ps_2027_, v_a_2028_, v_a_2029_);
v_res_2031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2031_, 0, _res.v0);
}
lean_dec(v_a_2029_);
lean_dec_ref(v_a_2028_);
lean_dec_ref(v_ps_2027_);
return v_res_2031_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isPredicateType(lean_object* v_type_2032_){
_start:
{
lean_object* v___x_2033_; 
v___x_2033_ = l_Lean_Expr_headBeta(v_type_2032_);
lean_dec_ref(v_type_2032_);
switch(lean_ptr_tag(v___x_2033_))
{
case 3:
{
lean_object* v_u_2034_; 
v_u_2034_ = lean_ctor_get(v___x_2033_, 0);
lean_inc(v_u_2034_);
lean_dec_ref_known(v___x_2033_, 1);
if (lean_obj_tag(v_u_2034_) == 0)
{
uint8_t v___x_2035_; 
v___x_2035_ = 1;
return v___x_2035_;
}
else
{
uint8_t v___x_2036_; 
lean_dec(v_u_2034_);
v___x_2036_ = 0;
return v___x_2036_;
}
}
case 7:
{
lean_object* v_body_2037_; 
v_body_2037_ = lean_ctor_get(v___x_2033_, 2);
lean_inc_ref(v_body_2037_);
lean_dec_ref_known(v___x_2033_, 3);
v_type_2032_ = v_body_2037_;
goto _start;
}
default: 
{
uint8_t v___x_2039_; 
lean_dec_ref(v___x_2033_);
v___x_2039_ = 0;
return v___x_2039_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isPredicateType___boxed(lean_object* v_type_2040_){
_start:
{
uint8_t v_res_2041_; lean_object* v_r_2042_; 
v_res_2041_ = l_Lean_Compiler_LCNF_isPredicateType(v_type_2040_);
v_r_2042_ = lean_box(v_res_2041_);
return v_r_2042_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_maybeTypeFormerType(lean_object* v_type_2043_){
_start:
{
lean_object* v___x_2044_; 
v___x_2044_ = l_Lean_Expr_headBeta(v_type_2043_);
switch(lean_ptr_tag(v___x_2044_))
{
case 3:
{
uint8_t v___x_2045_; 
lean_dec_ref_known(v___x_2044_, 1);
lean_dec_ref(v_type_2043_);
v___x_2045_ = 1;
return v___x_2045_;
}
case 7:
{
lean_object* v_body_2046_; 
lean_dec_ref(v_type_2043_);
v_body_2046_ = lean_ctor_get(v___x_2044_, 2);
lean_inc_ref(v_body_2046_);
lean_dec_ref_known(v___x_2044_, 3);
v_type_2043_ = v_body_2046_;
goto _start;
}
default: 
{
uint8_t v___x_2048_; 
lean_dec_ref(v___x_2044_);
v___x_2048_ = l_Lean_Expr_isErased(v_type_2043_);
lean_dec_ref(v_type_2043_);
return v___x_2048_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_maybeTypeFormerType___boxed(lean_object* v_type_2049_){
_start:
{
uint8_t v_res_2050_; lean_object* v_r_2051_; 
v_res_2050_ = l_Lean_Compiler_LCNF_maybeTypeFormerType(v_type_2049_);
v_r_2051_ = lean_box(v_res_2050_);
return v_r_2051_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isClass_x3f___redArg(lean_object* v_type_2052_, lean_object* v_a_2053_){
_start:
{
lean_object* v___x_2055_; 
v___x_2055_ = l_Lean_Expr_getAppFn(v_type_2052_);
if (lean_ptr_tag(v___x_2055_) == 4)
{
lean_object* v_declName_2056_; lean_object* v___x_2057_; lean_object* v_env_2058_; uint8_t v___x_2059_; 
v_declName_2056_ = lean_ctor_get(v___x_2055_, 0);
lean_inc(v_declName_2056_);
lean_dec_ref_known(v___x_2055_, 2);
v___x_2057_ = lean_st_ref_get(v_a_2053_);
v_env_2058_ = lean_ctor_get(v___x_2057_, 0);
lean_inc_ref(v_env_2058_);
lean_dec(v___x_2057_);
v___x_2059_ = l_Lean_isClass(v_env_2058_, v_declName_2056_);
lean_dec_ref(v_env_2058_);
if (v___x_2059_ == 0)
{
lean_object* v___x_2060_; uint8_t v_tag_2061_; 
lean_dec(v_declName_2056_);
v___x_2060_ = lean_box(0);
v_tag_2061_ = 0;
struct lean_results_1 _res = {v___x_2060_, v_tag_2061_};
return _res;
}
else
{
lean_object* v___x_2062_; uint8_t v_tag_2063_; 
v___x_2062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2062_, 0, v_declName_2056_);
v_tag_2063_ = 0;
struct lean_results_1 _res = {v___x_2062_, v_tag_2063_};
return _res;
}
}
else
{
lean_object* v___x_2064_; uint8_t v_tag_2065_; 
lean_dec_ref(v___x_2055_);
v___x_2064_ = lean_box(0);
v_tag_2065_ = 0;
struct lean_results_1 _res = {v___x_2064_, v_tag_2065_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isClass_x3f___redArg___boxed(lean_object* v_type_2066_, lean_object* v_a_2067_, lean_object* v_a_2068_){
_start:
{
lean_object* v_res_2069_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isClass_x3f___redArg(v_type_2066_, v_a_2067_);
v_res_2069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2069_, 0, _res.v0);
}
lean_dec(v_a_2067_);
lean_dec_ref(v_type_2066_);
return v_res_2069_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isClass_x3f(lean_object* v_type_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_){
_start:
{
return l_Lean_Compiler_LCNF_isClass_x3f___redArg(v_type_2070_, v_a_2072_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isClass_x3f___boxed(lean_object* v_type_2076_, lean_object* v_a_2077_, lean_object* v_a_2078_, lean_object* v_a_2079_){
_start:
{
lean_object* v_res_2080_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isClass_x3f(v_type_2076_, v_a_2077_, v_a_2078_);
v_res_2080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2080_, 0, _res.v0);
}
lean_dec(v_a_2078_);
lean_dec_ref(v_a_2077_);
lean_dec_ref(v_type_2076_);
return v_res_2080_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg(lean_object* v_type_2081_, lean_object* v_a_2082_){
_start:
{
lean_object* v___x_2084_; 
v___x_2084_ = l_Lean_Expr_headBeta(v_type_2081_);
if (lean_ptr_tag(v___x_2084_) == 7)
{
lean_object* v_body_2085_; 
lean_dec_ref(v_type_2081_);
v_body_2085_ = lean_ctor_get(v___x_2084_, 2);
lean_inc_ref(v_body_2085_);
lean_dec_ref_known(v___x_2084_, 3);
v_type_2081_ = v_body_2085_;
goto _start;
}
else
{
lean_object* v___y_2088_; uint8_t v___y_2089_; 
lean_dec_ref(v___x_2084_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isClass_x3f___redArg(v_type_2081_, v_a_2082_);
v___y_2088_ = _res.v0;
v___y_2089_ = _res.v1;
}
lean_dec_ref(v_type_2081_);
struct lean_results_1 _res = {v___y_2088_, v___y_2089_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg___boxed(lean_object* v_type_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_){
_start:
{
lean_object* v_res_2093_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg(v_type_2090_, v_a_2091_);
v_res_2093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2093_, 0, _res.v0);
}
lean_dec(v_a_2091_);
return v_res_2093_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isArrowClass_x3f(lean_object* v_type_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_){
_start:
{
return l_Lean_Compiler_LCNF_isArrowClass_x3f___redArg(v_type_2094_, v_a_2096_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isArrowClass_x3f___boxed(lean_object* v_type_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_){
_start:
{
lean_object* v_res_2104_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isArrowClass_x3f(v_type_2100_, v_a_2101_, v_a_2102_);
v_res_2104_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2104_, 0, _res.v0);
}
lean_dec(v_a_2102_);
lean_dec_ref(v_a_2101_);
return v_res_2104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getArrowArity(lean_object* v_e_2105_){
_start:
{
lean_object* v___x_2106_; 
v___x_2106_ = l_Lean_Expr_headBeta(v_e_2105_);
if (lean_ptr_tag(v___x_2106_) == 7)
{
lean_object* v_body_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; 
v_body_2107_ = lean_ctor_get(v___x_2106_, 2);
lean_inc_ref(v_body_2107_);
lean_dec_ref_known(v___x_2106_, 3);
v___x_2108_ = l_Lean_Compiler_LCNF_getArrowArity(v_body_2107_);
lean_dec_ref(v_body_2107_);
v___x_2109_ = lean_unsigned_to_nat(1u);
v___x_2110_ = lean_nat_add(v___x_2108_, v___x_2109_);
lean_dec(v___x_2108_);
return v___x_2110_;
}
else
{
lean_object* v___x_2111_; 
lean_dec_ref(v___x_2106_);
v___x_2111_ = lean_unsigned_to_nat(0u);
return v___x_2111_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_getArrowArity___boxed(lean_object* v_e_2112_){
_start:
{
lean_object* v_res_2113_; 
v_res_2113_ = l_Lean_Compiler_LCNF_getArrowArity(v_e_2112_);
lean_dec_ref(v_e_2112_);
return v_res_2113_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isInductiveWithNoCtors___redArg(lean_object* v_type_2114_, lean_object* v_a_2115_){
_start:
{
lean_object* v___x_2121_; 
v___x_2121_ = l_Lean_Expr_getAppFn(v_type_2114_);
if (lean_ptr_tag(v___x_2121_) == 4)
{
lean_object* v_declName_2122_; lean_object* v___x_2123_; lean_object* v_env_2124_; uint8_t v___x_2125_; lean_object* v___x_2126_; 
v_declName_2122_ = lean_ctor_get(v___x_2121_, 0);
lean_inc(v_declName_2122_);
lean_dec_ref_known(v___x_2121_, 2);
v___x_2123_ = lean_st_ref_get(v_a_2115_);
v_env_2124_ = lean_ctor_get(v___x_2123_, 0);
lean_inc_ref(v_env_2124_);
lean_dec(v___x_2123_);
v___x_2125_ = 0;
v___x_2126_ = l_Lean_Environment_find_x3f(v_env_2124_, v_declName_2122_, v___x_2125_);
lean_dec(v_declName_2122_);
lean_dec_ref(v_env_2124_);
if (lean_obj_tag(v___x_2126_) == 1)
{
lean_object* v_val_2127_; 
v_val_2127_ = lean_ctor_get(v___x_2126_, 0);
lean_inc(v_val_2127_);
lean_dec_ref_known(v___x_2126_, 1);
if (lean_obj_tag(v_val_2127_) == 5)
{
lean_object* v_val_2128_; lean_object* v___x_2129_; lean_object* v___x_2130_; uint8_t v___x_2131_; uint8_t v_tag_2132_; lean_object* v___x_2133_; 
v_val_2128_ = lean_ctor_get(v_val_2127_, 0);
lean_inc_ref(v_val_2128_);
lean_dec_ref_known(v_val_2127_, 1);
v___x_2129_ = l_Lean_InductiveVal_numCtors(v_val_2128_);
lean_dec_ref(v_val_2128_);
v___x_2130_ = lean_unsigned_to_nat(0u);
v___x_2131_ = lean_nat_dec_eq(v___x_2129_, v___x_2130_);
lean_dec(v___x_2129_);
v_tag_2132_ = 0;
v___x_2133_ = lean_box(v___x_2131_);
struct lean_results_1 _res = {v___x_2133_, v_tag_2132_};
return _res;
}
else
{
lean_dec(v_val_2127_);
goto v___jp_2117_;
}
}
else
{
lean_dec(v___x_2126_);
goto v___jp_2117_;
}
}
else
{
uint8_t v___x_2134_; uint8_t v_tag_2135_; lean_object* v___x_2136_; 
lean_dec_ref(v___x_2121_);
v___x_2134_ = 0;
v_tag_2135_ = 0;
v___x_2136_ = lean_box(v___x_2134_);
struct lean_results_1 _res = {v___x_2136_, v_tag_2135_};
return _res;
}
v___jp_2117_:
{
uint8_t v___x_2118_; uint8_t v_tag_2119_; lean_object* v___x_2120_; 
v___x_2118_ = 0;
v_tag_2119_ = 0;
v___x_2120_ = lean_box(v___x_2118_);
struct lean_results_1 _res = {v___x_2120_, v_tag_2119_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isInductiveWithNoCtors___redArg___boxed(lean_object* v_type_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_){
_start:
{
lean_object* v_res_2140_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isInductiveWithNoCtors___redArg(v_type_2137_, v_a_2138_);
v_res_2140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2140_, 0, _res.v0);
}
lean_dec(v_a_2138_);
lean_dec_ref(v_type_2137_);
return v_res_2140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_isInductiveWithNoCtors(lean_object* v_type_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_){
_start:
{
return l_Lean_Compiler_LCNF_isInductiveWithNoCtors___redArg(v_type_2141_, v_a_2143_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isInductiveWithNoCtors___boxed(lean_object* v_type_2147_, lean_object* v_a_2148_, lean_object* v_a_2149_, lean_object* v_a_2150_){
_start:
{
lean_object* v_res_2151_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_isInductiveWithNoCtors(v_type_2147_, v_a_2148_, v_a_2149_);
v_res_2151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2151_, 0, _res.v0);
}
lean_dec(v_a_2149_);
lean_dec_ref(v_a_2148_);
lean_dec_ref(v_type_2147_);
return v_res_2151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_mkBoxedName(lean_object* v_n_2153_){
_start:
{
lean_object* v___x_2154_; lean_object* v___x_2155_; 
v___x_2154_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkBoxedName___closed__0));
v___x_2155_ = l_Lean_Name_str___override(v_n_2153_, v___x_2154_);
return v___x_2155_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_isBoxedName(lean_object* v_name_2156_){
_start:
{
if (lean_obj_tag(v_name_2156_) == 1)
{
lean_object* v_str_2157_; lean_object* v___x_2158_; uint8_t v___x_2159_; 
v_str_2157_ = lean_ctor_get(v_name_2156_, 1);
v___x_2158_ = ((lean_object*)(l_Lean_Compiler_LCNF_mkBoxedName___closed__0));
v___x_2159_ = lean_string_dec_eq(v_str_2157_, v___x_2158_);
return v___x_2159_;
}
else
{
uint8_t v___x_2160_; 
v___x_2160_ = 0;
return v___x_2160_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_isBoxedName___boxed(lean_object* v_name_2161_){
_start:
{
uint8_t v_res_2162_; lean_object* v_r_2163_; 
v_res_2162_ = l_Lean_Compiler_LCNF_isBoxedName(v_name_2161_);
lean_dec(v_name_2161_);
v_r_2163_ = lean_box(v_res_2162_);
return v_r_2163_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_float___closed__2(void){
_start:
{
lean_object* v___x_2167_; lean_object* v___x_2168_; lean_object* v___x_2169_; 
v___x_2167_ = lean_box(0);
v___x_2168_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_float___closed__1));
v___x_2169_ = l_Lean_Expr_const___override(v___x_2168_, v___x_2167_);
return v___x_2169_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_float(void){
_start:
{
lean_object* v___x_2170_; 
v___x_2170_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_float___closed__2, &l_Lean_Compiler_LCNF_ImpureType_float___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_float___closed__2);
return v___x_2170_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_float32___closed__2(void){
_start:
{
lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; 
v___x_2174_ = lean_box(0);
v___x_2175_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_float32___closed__1));
v___x_2176_ = l_Lean_Expr_const___override(v___x_2175_, v___x_2174_);
return v___x_2176_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_float32(void){
_start:
{
lean_object* v___x_2177_; 
v___x_2177_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_float32___closed__2, &l_Lean_Compiler_LCNF_ImpureType_float32___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_float32___closed__2);
return v___x_2177_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_uint8___closed__2(void){
_start:
{
lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; 
v___x_2181_ = lean_box(0);
v___x_2182_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint8___closed__1));
v___x_2183_ = l_Lean_Expr_const___override(v___x_2182_, v___x_2181_);
return v___x_2183_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_uint8(void){
_start:
{
lean_object* v___x_2184_; 
v___x_2184_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_uint8___closed__2, &l_Lean_Compiler_LCNF_ImpureType_uint8___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_uint8___closed__2);
return v___x_2184_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_uint16___closed__2(void){
_start:
{
lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; 
v___x_2188_ = lean_box(0);
v___x_2189_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint16___closed__1));
v___x_2190_ = l_Lean_Expr_const___override(v___x_2189_, v___x_2188_);
return v___x_2190_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_uint16(void){
_start:
{
lean_object* v___x_2191_; 
v___x_2191_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_uint16___closed__2, &l_Lean_Compiler_LCNF_ImpureType_uint16___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_uint16___closed__2);
return v___x_2191_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_uint32___closed__2(void){
_start:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; lean_object* v___x_2197_; 
v___x_2195_ = lean_box(0);
v___x_2196_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint32___closed__1));
v___x_2197_ = l_Lean_Expr_const___override(v___x_2196_, v___x_2195_);
return v___x_2197_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_uint32(void){
_start:
{
lean_object* v___x_2198_; 
v___x_2198_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_uint32___closed__2, &l_Lean_Compiler_LCNF_ImpureType_uint32___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_uint32___closed__2);
return v___x_2198_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_uint64___closed__2(void){
_start:
{
lean_object* v___x_2202_; lean_object* v___x_2203_; lean_object* v___x_2204_; 
v___x_2202_ = lean_box(0);
v___x_2203_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint64___closed__1));
v___x_2204_ = l_Lean_Expr_const___override(v___x_2203_, v___x_2202_);
return v___x_2204_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_uint64(void){
_start:
{
lean_object* v___x_2205_; 
v___x_2205_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_uint64___closed__2, &l_Lean_Compiler_LCNF_ImpureType_uint64___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_uint64___closed__2);
return v___x_2205_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_usize___closed__2(void){
_start:
{
lean_object* v___x_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; 
v___x_2209_ = lean_box(0);
v___x_2210_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_usize___closed__1));
v___x_2211_ = l_Lean_Expr_const___override(v___x_2210_, v___x_2209_);
return v___x_2211_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_usize(void){
_start:
{
lean_object* v___x_2212_; 
v___x_2212_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_usize___closed__2, &l_Lean_Compiler_LCNF_ImpureType_usize___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_usize___closed__2);
return v___x_2212_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_erased___closed__0(void){
_start:
{
lean_object* v___x_2213_; lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2213_ = lean_box(0);
v___x_2214_ = ((lean_object*)(l_Lean_Compiler___aux__Lean__Compiler__LCNF__Types______macroRules__Lean__Compiler__term_u25fe__1___closed__2));
v___x_2215_ = l_Lean_Expr_const___override(v___x_2214_, v___x_2213_);
return v___x_2215_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_erased(void){
_start:
{
lean_object* v___x_2216_; 
v___x_2216_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_erased___closed__0, &l_Lean_Compiler_LCNF_ImpureType_erased___closed__0_once, _init_l_Lean_Compiler_LCNF_ImpureType_erased___closed__0);
return v___x_2216_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_object___closed__2(void){
_start:
{
lean_object* v___x_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; 
v___x_2220_ = lean_box(0);
v___x_2221_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_object___closed__1));
v___x_2222_ = l_Lean_Expr_const___override(v___x_2221_, v___x_2220_);
return v___x_2222_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_object(void){
_start:
{
lean_object* v___x_2223_; 
v___x_2223_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_object___closed__2, &l_Lean_Compiler_LCNF_ImpureType_object___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_object___closed__2);
return v___x_2223_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_tobject___closed__2(void){
_start:
{
lean_object* v___x_2227_; lean_object* v___x_2228_; lean_object* v___x_2229_; 
v___x_2227_ = lean_box(0);
v___x_2228_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_tobject___closed__1));
v___x_2229_ = l_Lean_Expr_const___override(v___x_2228_, v___x_2227_);
return v___x_2229_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_tobject(void){
_start:
{
lean_object* v___x_2230_; 
v___x_2230_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_tobject___closed__2, &l_Lean_Compiler_LCNF_ImpureType_tobject___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_tobject___closed__2);
return v___x_2230_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_tagged___closed__2(void){
_start:
{
lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2234_ = lean_box(0);
v___x_2235_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_tagged___closed__1));
v___x_2236_ = l_Lean_Expr_const___override(v___x_2235_, v___x_2234_);
return v___x_2236_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_tagged(void){
_start:
{
lean_object* v___x_2237_; 
v___x_2237_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_tagged___closed__2, &l_Lean_Compiler_LCNF_ImpureType_tagged___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_tagged___closed__2);
return v___x_2237_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_void___closed__0(void){
_start:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v___x_2238_ = lean_box(0);
v___x_2239_ = ((lean_object*)(l_Lean_Expr_isVoid___closed__1));
v___x_2240_ = l_Lean_Expr_const___override(v___x_2239_, v___x_2238_);
return v___x_2240_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_ImpureType_void(void){
_start:
{
lean_object* v___x_2241_; 
v___x_2241_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_void___closed__0, &l_Lean_Compiler_LCNF_ImpureType_void___closed__0_once, _init_l_Lean_Compiler_LCNF_ImpureType_void___closed__0);
return v___x_2241_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(lean_object* v_x_2242_){
_start:
{
if (lean_ptr_tag(v_x_2242_) == 4)
{
lean_object* v_declName_2243_; 
v_declName_2243_ = lean_ctor_get(v_x_2242_, 0);
if (lean_obj_tag(v_declName_2243_) == 1)
{
lean_object* v_pre_2244_; 
v_pre_2244_ = lean_ctor_get(v_declName_2243_, 0);
if (lean_obj_tag(v_pre_2244_) == 0)
{
lean_object* v_us_2245_; lean_object* v_str_2246_; lean_object* v___x_2247_; uint8_t v___x_2248_; 
v_us_2245_ = lean_ctor_get(v_x_2242_, 1);
v_str_2246_ = lean_ctor_get(v_declName_2243_, 1);
v___x_2247_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_float___closed__0));
v___x_2248_ = lean_string_dec_eq(v_str_2246_, v___x_2247_);
if (v___x_2248_ == 0)
{
lean_object* v___x_2249_; uint8_t v___x_2250_; 
v___x_2249_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_float32___closed__0));
v___x_2250_ = lean_string_dec_eq(v_str_2246_, v___x_2249_);
if (v___x_2250_ == 0)
{
lean_object* v___x_2251_; uint8_t v___x_2252_; 
v___x_2251_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint8___closed__0));
v___x_2252_ = lean_string_dec_eq(v_str_2246_, v___x_2251_);
if (v___x_2252_ == 0)
{
lean_object* v___x_2253_; uint8_t v___x_2254_; 
v___x_2253_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint16___closed__0));
v___x_2254_ = lean_string_dec_eq(v_str_2246_, v___x_2253_);
if (v___x_2254_ == 0)
{
lean_object* v___x_2255_; uint8_t v___x_2256_; 
v___x_2255_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint32___closed__0));
v___x_2256_ = lean_string_dec_eq(v_str_2246_, v___x_2255_);
if (v___x_2256_ == 0)
{
lean_object* v___x_2257_; uint8_t v___x_2258_; 
v___x_2257_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint64___closed__0));
v___x_2258_ = lean_string_dec_eq(v_str_2246_, v___x_2257_);
if (v___x_2258_ == 0)
{
lean_object* v___x_2259_; uint8_t v___x_2260_; 
v___x_2259_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_usize___closed__0));
v___x_2260_ = lean_string_dec_eq(v_str_2246_, v___x_2259_);
if (v___x_2260_ == 0)
{
return v___x_2260_;
}
else
{
if (lean_obj_tag(v_us_2245_) == 0)
{
return v___x_2260_;
}
else
{
return v___x_2258_;
}
}
}
else
{
if (lean_obj_tag(v_us_2245_) == 0)
{
return v___x_2258_;
}
else
{
return v___x_2256_;
}
}
}
else
{
if (lean_obj_tag(v_us_2245_) == 0)
{
return v___x_2256_;
}
else
{
return v___x_2254_;
}
}
}
else
{
if (lean_obj_tag(v_us_2245_) == 0)
{
return v___x_2254_;
}
else
{
return v___x_2252_;
}
}
}
else
{
if (lean_obj_tag(v_us_2245_) == 0)
{
return v___x_2252_;
}
else
{
return v___x_2250_;
}
}
}
else
{
if (lean_obj_tag(v_us_2245_) == 0)
{
return v___x_2250_;
}
else
{
return v___x_2248_;
}
}
}
else
{
if (lean_obj_tag(v_us_2245_) == 0)
{
return v___x_2248_;
}
else
{
uint8_t v___x_2261_; 
v___x_2261_ = 0;
return v___x_2261_;
}
}
}
else
{
uint8_t v___x_2262_; 
v___x_2262_ = 0;
return v___x_2262_;
}
}
else
{
uint8_t v___x_2263_; 
v___x_2263_ = 0;
return v___x_2263_;
}
}
else
{
uint8_t v___x_2264_; 
v___x_2264_ = 0;
return v___x_2264_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar___boxed(lean_object* v_x_2265_){
_start:
{
uint8_t v_res_2266_; lean_object* v_r_2267_; 
v_res_2266_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isScalar(v_x_2265_);
lean_dec_ref(v_x_2265_);
v_r_2267_ = lean_box(v_res_2266_);
return v_r_2267_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isObj(lean_object* v_x_2268_){
_start:
{
if (lean_ptr_tag(v_x_2268_) == 4)
{
lean_object* v_declName_2269_; 
v_declName_2269_ = lean_ctor_get(v_x_2268_, 0);
if (lean_obj_tag(v_declName_2269_) == 1)
{
lean_object* v_pre_2270_; 
v_pre_2270_ = lean_ctor_get(v_declName_2269_, 0);
if (lean_obj_tag(v_pre_2270_) == 0)
{
lean_object* v_us_2271_; lean_object* v_str_2272_; lean_object* v___x_2273_; uint8_t v___x_2274_; 
v_us_2271_ = lean_ctor_get(v_x_2268_, 1);
v_str_2272_ = lean_ctor_get(v_declName_2269_, 1);
v___x_2273_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_object___closed__0));
v___x_2274_ = lean_string_dec_eq(v_str_2272_, v___x_2273_);
if (v___x_2274_ == 0)
{
lean_object* v___x_2275_; uint8_t v___x_2276_; 
v___x_2275_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_tagged___closed__0));
v___x_2276_ = lean_string_dec_eq(v_str_2272_, v___x_2275_);
if (v___x_2276_ == 0)
{
lean_object* v___x_2277_; uint8_t v___x_2278_; 
v___x_2277_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_tobject___closed__0));
v___x_2278_ = lean_string_dec_eq(v_str_2272_, v___x_2277_);
if (v___x_2278_ == 0)
{
lean_object* v___x_2279_; uint8_t v___x_2280_; 
v___x_2279_ = ((lean_object*)(l_Lean_Expr_isVoid___closed__0));
v___x_2280_ = lean_string_dec_eq(v_str_2272_, v___x_2279_);
if (v___x_2280_ == 0)
{
return v___x_2280_;
}
else
{
if (lean_obj_tag(v_us_2271_) == 0)
{
return v___x_2280_;
}
else
{
return v___x_2278_;
}
}
}
else
{
if (lean_obj_tag(v_us_2271_) == 0)
{
return v___x_2278_;
}
else
{
return v___x_2276_;
}
}
}
else
{
if (lean_obj_tag(v_us_2271_) == 0)
{
return v___x_2276_;
}
else
{
return v___x_2274_;
}
}
}
else
{
if (lean_obj_tag(v_us_2271_) == 0)
{
return v___x_2274_;
}
else
{
uint8_t v___x_2281_; 
v___x_2281_ = 0;
return v___x_2281_;
}
}
}
else
{
uint8_t v___x_2282_; 
v___x_2282_ = 0;
return v___x_2282_;
}
}
else
{
uint8_t v___x_2283_; 
v___x_2283_ = 0;
return v___x_2283_;
}
}
else
{
uint8_t v___x_2284_; 
v___x_2284_ = 0;
return v___x_2284_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isObj___boxed(lean_object* v_x_2285_){
_start:
{
uint8_t v_res_2286_; lean_object* v_r_2287_; 
v_res_2286_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isObj(v_x_2285_);
lean_dec_ref(v_x_2285_);
v_r_2287_ = lean_box(v_res_2286_);
return v_r_2287_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(lean_object* v_x_2288_){
_start:
{
if (lean_ptr_tag(v_x_2288_) == 4)
{
lean_object* v_declName_2289_; 
v_declName_2289_ = lean_ctor_get(v_x_2288_, 0);
if (lean_obj_tag(v_declName_2289_) == 1)
{
lean_object* v_pre_2290_; 
v_pre_2290_ = lean_ctor_get(v_declName_2289_, 0);
if (lean_obj_tag(v_pre_2290_) == 0)
{
lean_object* v_us_2291_; lean_object* v_str_2292_; lean_object* v___x_2293_; uint8_t v___x_2294_; 
v_us_2291_ = lean_ctor_get(v_x_2288_, 1);
v_str_2292_ = lean_ctor_get(v_declName_2289_, 1);
v___x_2293_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_object___closed__0));
v___x_2294_ = lean_string_dec_eq(v_str_2292_, v___x_2293_);
if (v___x_2294_ == 0)
{
lean_object* v___x_2295_; uint8_t v___x_2296_; 
v___x_2295_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_tobject___closed__0));
v___x_2296_ = lean_string_dec_eq(v_str_2292_, v___x_2295_);
if (v___x_2296_ == 0)
{
return v___x_2296_;
}
else
{
if (lean_obj_tag(v_us_2291_) == 0)
{
return v___x_2296_;
}
else
{
return v___x_2294_;
}
}
}
else
{
if (lean_obj_tag(v_us_2291_) == 0)
{
return v___x_2294_;
}
else
{
uint8_t v___x_2297_; 
v___x_2297_ = 0;
return v___x_2297_;
}
}
}
else
{
uint8_t v___x_2298_; 
v___x_2298_ = 0;
return v___x_2298_;
}
}
else
{
uint8_t v___x_2299_; 
v___x_2299_ = 0;
return v___x_2299_;
}
}
else
{
uint8_t v___x_2300_; 
v___x_2300_ = 0;
return v___x_2300_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef___boxed(lean_object* v_x_2301_){
_start:
{
uint8_t v_res_2302_; lean_object* v_r_2303_; 
v_res_2302_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isPossibleRef(v_x_2301_);
lean_dec_ref(v_x_2301_);
v_r_2303_ = lean_box(v_res_2302_);
return v_r_2303_;
}
}
LEAN_EXPORT uint8_t l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(lean_object* v_x_2304_){
_start:
{
if (lean_ptr_tag(v_x_2304_) == 4)
{
lean_object* v_declName_2305_; 
v_declName_2305_ = lean_ctor_get(v_x_2304_, 0);
if (lean_obj_tag(v_declName_2305_) == 1)
{
lean_object* v_pre_2306_; 
v_pre_2306_ = lean_ctor_get(v_declName_2305_, 0);
if (lean_obj_tag(v_pre_2306_) == 0)
{
lean_object* v_us_2307_; lean_object* v_str_2308_; lean_object* v___x_2309_; uint8_t v___x_2310_; 
v_us_2307_ = lean_ctor_get(v_x_2304_, 1);
v_str_2308_ = lean_ctor_get(v_declName_2305_, 1);
v___x_2309_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_object___closed__0));
v___x_2310_ = lean_string_dec_eq(v_str_2308_, v___x_2309_);
if (v___x_2310_ == 0)
{
return v___x_2310_;
}
else
{
if (lean_obj_tag(v_us_2307_) == 0)
{
return v___x_2310_;
}
else
{
uint8_t v___x_2311_; 
v___x_2311_ = 0;
return v___x_2311_;
}
}
}
else
{
uint8_t v___x_2312_; 
v___x_2312_ = 0;
return v___x_2312_;
}
}
else
{
uint8_t v___x_2313_; 
v___x_2313_ = 0;
return v___x_2313_;
}
}
else
{
uint8_t v___x_2314_; 
v___x_2314_ = 0;
return v___x_2314_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef___boxed(lean_object* v_x_2315_){
_start:
{
uint8_t v_res_2316_; lean_object* v_r_2317_; 
v_res_2316_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_isDefiniteRef(v_x_2315_);
lean_dec_ref(v_x_2315_);
v_r_2317_ = lean_box(v_res_2316_);
return v_r_2317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(lean_object* v_x_2318_){
_start:
{
if (lean_ptr_tag(v_x_2318_) == 4)
{
lean_object* v_declName_2325_; 
v_declName_2325_ = lean_ctor_get(v_x_2318_, 0);
if (lean_obj_tag(v_declName_2325_) == 1)
{
lean_object* v_pre_2326_; 
v_pre_2326_ = lean_ctor_get(v_declName_2325_, 0);
if (lean_obj_tag(v_pre_2326_) == 0)
{
lean_object* v_us_2327_; lean_object* v_str_2328_; lean_object* v___x_2329_; uint8_t v___x_2330_; 
v_us_2327_ = lean_ctor_get(v_x_2318_, 1);
v_str_2328_ = lean_ctor_get(v_declName_2325_, 1);
v___x_2329_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_object___closed__0));
v___x_2330_ = lean_string_dec_eq(v_str_2328_, v___x_2329_);
if (v___x_2330_ == 0)
{
lean_object* v___x_2331_; uint8_t v___x_2332_; 
v___x_2331_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_float___closed__0));
v___x_2332_ = lean_string_dec_eq(v_str_2328_, v___x_2331_);
if (v___x_2332_ == 0)
{
lean_object* v___x_2333_; uint8_t v___x_2334_; 
v___x_2333_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_float32___closed__0));
v___x_2334_ = lean_string_dec_eq(v_str_2328_, v___x_2333_);
if (v___x_2334_ == 0)
{
lean_object* v___x_2335_; uint8_t v___x_2336_; 
v___x_2335_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint64___closed__0));
v___x_2336_ = lean_string_dec_eq(v_str_2328_, v___x_2335_);
if (v___x_2336_ == 0)
{
lean_object* v___x_2337_; uint8_t v___x_2338_; 
v___x_2337_ = ((lean_object*)(l_Lean_Expr_isVoid___closed__0));
v___x_2338_ = lean_string_dec_eq(v_str_2328_, v___x_2337_);
if (v___x_2338_ == 0)
{
lean_object* v___x_2339_; uint8_t v___x_2340_; 
v___x_2339_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_tagged___closed__0));
v___x_2340_ = lean_string_dec_eq(v_str_2328_, v___x_2339_);
if (v___x_2340_ == 0)
{
lean_object* v___x_2341_; uint8_t v___x_2342_; 
v___x_2341_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint8___closed__0));
v___x_2342_ = lean_string_dec_eq(v_str_2328_, v___x_2341_);
if (v___x_2342_ == 0)
{
lean_object* v___x_2343_; uint8_t v___x_2344_; 
v___x_2343_ = ((lean_object*)(l_Lean_Compiler_LCNF_ImpureType_uint16___closed__0));
v___x_2344_ = lean_string_dec_eq(v_str_2328_, v___x_2343_);
if (v___x_2344_ == 0)
{
goto v___jp_2319_;
}
else
{
if (lean_obj_tag(v_us_2327_) == 0)
{
goto v___jp_2323_;
}
else
{
goto v___jp_2319_;
}
}
}
else
{
if (lean_obj_tag(v_us_2327_) == 0)
{
goto v___jp_2323_;
}
else
{
goto v___jp_2319_;
}
}
}
else
{
if (lean_obj_tag(v_us_2327_) == 0)
{
goto v___jp_2323_;
}
else
{
goto v___jp_2319_;
}
}
}
else
{
if (lean_obj_tag(v_us_2327_) == 0)
{
goto v___jp_2323_;
}
else
{
goto v___jp_2319_;
}
}
}
else
{
if (lean_obj_tag(v_us_2327_) == 0)
{
goto v___jp_2321_;
}
else
{
goto v___jp_2319_;
}
}
}
else
{
if (lean_obj_tag(v_us_2327_) == 0)
{
goto v___jp_2321_;
}
else
{
goto v___jp_2319_;
}
}
}
else
{
if (lean_obj_tag(v_us_2327_) == 0)
{
goto v___jp_2321_;
}
else
{
goto v___jp_2319_;
}
}
}
else
{
if (lean_obj_tag(v_us_2327_) == 0)
{
goto v___jp_2321_;
}
else
{
goto v___jp_2319_;
}
}
}
else
{
goto v___jp_2319_;
}
}
else
{
goto v___jp_2319_;
}
}
else
{
goto v___jp_2319_;
}
v___jp_2319_:
{
lean_object* v___x_2320_; 
v___x_2320_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_tobject___closed__2, &l_Lean_Compiler_LCNF_ImpureType_tobject___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_tobject___closed__2);
return v___x_2320_;
}
v___jp_2321_:
{
lean_object* v___x_2322_; 
v___x_2322_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_object___closed__2, &l_Lean_Compiler_LCNF_ImpureType_object___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_object___closed__2);
return v___x_2322_;
}
v___jp_2323_:
{
lean_object* v___x_2324_; 
v___x_2324_ = lean_obj_once(&l_Lean_Compiler_LCNF_ImpureType_tagged___closed__2, &l_Lean_Compiler_LCNF_ImpureType_tagged___closed__2_once, _init_l_Lean_Compiler_LCNF_ImpureType_tagged___closed__2);
return v___x_2324_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed___boxed(lean_object* v_x_2345_){
_start:
{
lean_object* v_res_2346_; 
v_res_2346_ = l_Lean_Compiler_LCNF_ImpureType_Lean_Expr_boxed(v_x_2345_);
lean_dec_ref(v_x_2345_);
return v_res_2346_;
}
}
lean_object* runtime_initialize_Lean_Compiler_BorrowedAnnotation(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Lean_OriginalConstKind(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Types(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_BorrowedAnnotation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_OriginalConstKind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_erasedExpr = _init_l_Lean_Compiler_LCNF_erasedExpr();
lean_mark_persistent(l_Lean_Compiler_LCNF_erasedExpr);
l_Lean_Compiler_LCNF_anyExpr = _init_l_Lean_Compiler_LCNF_anyExpr();
lean_mark_persistent(l_Lean_Compiler_LCNF_anyExpr);
l_Lean_Compiler_LCNF_ImpureType_float = _init_l_Lean_Compiler_LCNF_ImpureType_float();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_float);
l_Lean_Compiler_LCNF_ImpureType_float32 = _init_l_Lean_Compiler_LCNF_ImpureType_float32();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_float32);
l_Lean_Compiler_LCNF_ImpureType_uint8 = _init_l_Lean_Compiler_LCNF_ImpureType_uint8();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_uint8);
l_Lean_Compiler_LCNF_ImpureType_uint16 = _init_l_Lean_Compiler_LCNF_ImpureType_uint16();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_uint16);
l_Lean_Compiler_LCNF_ImpureType_uint32 = _init_l_Lean_Compiler_LCNF_ImpureType_uint32();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_uint32);
l_Lean_Compiler_LCNF_ImpureType_uint64 = _init_l_Lean_Compiler_LCNF_ImpureType_uint64();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_uint64);
l_Lean_Compiler_LCNF_ImpureType_usize = _init_l_Lean_Compiler_LCNF_ImpureType_usize();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_usize);
l_Lean_Compiler_LCNF_ImpureType_erased = _init_l_Lean_Compiler_LCNF_ImpureType_erased();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_erased);
l_Lean_Compiler_LCNF_ImpureType_object = _init_l_Lean_Compiler_LCNF_ImpureType_object();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_object);
l_Lean_Compiler_LCNF_ImpureType_tobject = _init_l_Lean_Compiler_LCNF_ImpureType_tobject();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_tobject);
l_Lean_Compiler_LCNF_ImpureType_tagged = _init_l_Lean_Compiler_LCNF_ImpureType_tagged();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_tagged);
l_Lean_Compiler_LCNF_ImpureType_void = _init_l_Lean_Compiler_LCNF_ImpureType_void();
lean_mark_persistent(l_Lean_Compiler_LCNF_ImpureType_void);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Types(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_BorrowedAnnotation(uint8_t builtin);
lean_object* initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Lean_OriginalConstKind(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Types(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_BorrowedAnnotation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_OriginalConstKind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Types(builtin);
}
#ifdef __cplusplus
}
#endif
