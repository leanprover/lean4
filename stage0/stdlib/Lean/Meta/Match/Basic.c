// Lean compiler output
// Module: Lean.Meta.Match.Basic
// Imports: public import Lean.Meta.Tactic.FVarSubst public import Lean.Meta.CollectFVars public import Lean.Meta.Match.MatcherInfo import Lean.Meta.Match.Value import Lean.Meta.AppBuilder import Lean.Meta.Match.NamedPatterns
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
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Meta_FVarSubst_get(lean_object*, lean_object*);
lean_object* l_Lean_mkInaccessible(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkArrayLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Match_mkNamedPattern(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_replaceFVarId(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_inaccessible_x3f(lean_object*);
lean_object* l_Lean_Expr_arrayLit_x3f(lean_object*);
lean_object* l_Lean_Meta_Match_isNamedPattern_x3f(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isMatchValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
uint8_t l_String_Slice_isNat(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_replaceFVarId(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_insert(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_apply(lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_find_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_LocalDecl_collectFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_CollectFVars_State_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Expr_collectFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_MessageData_joinSep(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_applyFVarSubst(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_inaccessible_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_inaccessible_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_var_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_var_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctor_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctor_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_val_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_val_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_arrayLit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_arrayLit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_as_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_as_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Match_instInhabitedPattern_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_Match_instInhabitedPattern_default___closed__0 = (const lean_object*)&l_Lean_Meta_Match_instInhabitedPattern_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Match_instInhabitedPattern_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Match_instInhabitedPattern_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_Match_instInhabitedPattern_default___closed__1 = (const lean_object*)&l_Lean_Meta_Match_instInhabitedPattern_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Match_instInhabitedPattern_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_instInhabitedPattern_default___closed__2;
static lean_once_cell_t l_Lean_Meta_Match_instInhabitedPattern_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_instInhabitedPattern_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instInhabitedPattern_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instInhabitedPattern;
static const lean_string_object l_Lean_Meta_Match_Pattern_toMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ".("};
static const lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__0 = (const lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Match_Pattern_toMessageData___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__1;
static const lean_string_object l_Lean_Meta_Match_Pattern_toMessageData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__2 = (const lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Match_Pattern_toMessageData___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__3;
static const lean_string_object l_Lean_Meta_Match_Pattern_toMessageData___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__4 = (const lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Match_Pattern_toMessageData___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__5;
static const lean_ctor_object l_Lean_Meta_Match_Pattern_toMessageData___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__6 = (const lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__6_value;
static const lean_string_object l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__0_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__0_value)}};
static const lean_object* l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Match_Pattern_toMessageData___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "#["};
static const lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__7 = (const lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Match_Pattern_toMessageData___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__8;
static const lean_string_object l_Lean_Meta_Match_Pattern_toMessageData___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__9 = (const lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Match_Pattern_toMessageData___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__9_value)}};
static const lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__10 = (const lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Match_Pattern_toMessageData___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__10_value)}};
static const lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__11 = (const lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__11_value;
static const lean_string_object l_Lean_Meta_Match_Pattern_toMessageData___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__12 = (const lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__12_value;
static lean_once_cell_t l_Lean_Meta_Match_Pattern_toMessageData___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__13;
static const lean_string_object l_Lean_Meta_Match_Pattern_toMessageData___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__14 = (const lean_object*)&l_Lean_Meta_Match_Pattern_toMessageData___closed__14_value;
static lean_once_cell_t l_Lean_Meta_Match_Pattern_toMessageData___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Pattern_toMessageData___closed__15;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_toMessageData(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_toMessageData_spec__1(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Pattern_toExpr(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_toExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_applyFVarSubst_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_applyFVarSubst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_applyFVarSubst_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_replaceFVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Match_Pattern_hasExprMVar(lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__1___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_hasExprMVar___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Pattern_collectFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_collectFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_instantiatePatternMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instantiatePatternMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Match_instInhabitedAltLHS_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Match_instInhabitedAltLHS_default___closed__0 = (const lean_object*)&l_Lean_Meta_Match_instInhabitedAltLHS_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Match_instInhabitedAltLHS_default = (const lean_object*)&l_Lean_Meta_Match_instInhabitedAltLHS_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Match_instInhabitedAltLHS = (const lean_object*)&l_Lean_Meta_Match_instInhabitedAltLHS_default___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_AltLHS_collectFVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_AltLHS_collectFVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_instantiateAltLHSMVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instantiateAltLHSMVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Match_instInhabitedAlt_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Match_instInhabitedAlt_default___closed__0 = (const lean_object*)&l_Lean_Meta_Match_instInhabitedAlt_default___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Match_instInhabitedAlt_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_instInhabitedAlt_default___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instInhabitedAlt_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instInhabitedAlt;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_Meta_Match_Alt_toMessageData_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_Meta_Match_Alt_toMessageData_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "\n  | "};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__1;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ≋ "};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Alt_toMessageData___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Alt_toMessageData___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__0(lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ":("};
static const lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__0_value;
static lean_once_cell_t l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__1;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Match_Alt_toMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "|- "};
static const lean_object* l_Lean_Meta_Match_Alt_toMessageData___closed__0 = (const lean_object*)&l_Lean_Meta_Match_Alt_toMessageData___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Match_Alt_toMessageData___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Alt_toMessageData___closed__1;
static const lean_string_object l_Lean_Meta_Match_Alt_toMessageData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " => "};
static const lean_object* l_Lean_Meta_Match_Alt_toMessageData___closed__2 = (const lean_object*)&l_Lean_Meta_Match_Alt_toMessageData___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Match_Alt_toMessageData___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Alt_toMessageData___closed__3;
static const lean_string_object l_Lean_Meta_Match_Alt_toMessageData___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_Meta_Match_Alt_toMessageData___closed__4 = (const lean_object*)&l_Lean_Meta_Match_Alt_toMessageData___closed__4_value;
static lean_once_cell_t l_Lean_Meta_Match_Alt_toMessageData___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Alt_toMessageData___closed__5;
static const lean_string_object l_Lean_Meta_Match_Alt_toMessageData___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Meta_Match_Alt_toMessageData___closed__6 = (const lean_object*)&l_Lean_Meta_Match_Alt_toMessageData___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Match_Alt_toMessageData___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Alt_toMessageData___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Alt_toMessageData(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Alt_toMessageData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_applyFVarSubst_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_applyFVarSubst_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_applyFVarSubst_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Alt_applyFVarSubst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Alt_replaceFVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Match_Alt_isLocalDecl_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Match_Alt_isLocalDecl_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Match_Alt_isLocalDecl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Alt_isLocalDecl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_var_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_var_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_underscore_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_underscore_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctor_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctor_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_val_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_val_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_arrayLit_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_arrayLit_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_replaceFVarId(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_replaceFVarId_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_replaceFVarId_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_replaceFVarId___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_applyFVarSubst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_applyFVarSubst_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_applyFVarSubst_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_applyFVarSubst___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_varsToUnderscore(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_varsToUnderscore_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Match_Example_toMessageData___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Meta_Match_Example_toMessageData___closed__0 = (const lean_object*)&l_Lean_Meta_Match_Example_toMessageData___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Match_Example_toMessageData___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_Example_toMessageData___closed__0_value)}};
static const lean_object* l_Lean_Meta_Match_Example_toMessageData___closed__1 = (const lean_object*)&l_Lean_Meta_Match_Example_toMessageData___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Match_Example_toMessageData___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_Example_toMessageData___closed__1_value)}};
static const lean_object* l_Lean_Meta_Match_Example_toMessageData___closed__2 = (const lean_object*)&l_Lean_Meta_Match_Example_toMessageData___closed__2_value;
static lean_once_cell_t l_List_foldl___at___00Lean_Meta_Match_Example_toMessageData_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_foldl___at___00Lean_Meta_Match_Example_toMessageData_spec__0___closed__0;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Meta_Match_Example_toMessageData_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Match_Example_toMessageData___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "#"};
static const lean_object* l_Lean_Meta_Match_Example_toMessageData___closed__3 = (const lean_object*)&l_Lean_Meta_Match_Example_toMessageData___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Match_Example_toMessageData___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_Example_toMessageData___closed__3_value)}};
static const lean_object* l_Lean_Meta_Match_Example_toMessageData___closed__4 = (const lean_object*)&l_Lean_Meta_Match_Example_toMessageData___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Match_Example_toMessageData___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Match_Example_toMessageData___closed__4_value)}};
static const lean_object* l_Lean_Meta_Match_Example_toMessageData___closed__5 = (const lean_object*)&l_Lean_Meta_Match_Example_toMessageData___closed__5_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_toMessageData(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_toMessageData_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_examplesToMessageData_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_examplesToMessageData(lean_object*);
static const lean_ctor_object l_Lean_Meta_Match_instInhabitedProblem_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Match_instInhabitedProblem_default___closed__0 = (const lean_object*)&l_Lean_Meta_Match_instInhabitedProblem_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Match_instInhabitedProblem_default = (const lean_object*)&l_Lean_Meta_Match_instInhabitedProblem_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Match_instInhabitedProblem = (const lean_object*)&l_Lean_Meta_Match_instInhabitedProblem_default___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_withGoalOf___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_withGoalOf___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_withGoalOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_withGoalOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "remaining variables: "};
static const lean_object* l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "\nalternatives:"};
static const lean_object* l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__3;
static const lean_ctor_object l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__4 = (const lean_object*)&l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__4_value;
static const lean_string_object l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "\nexamples:"};
static const lean_object* l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Problem_toMessageData___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Problem_toMessageData___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Problem_toMessageData(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Problem_toMessageData___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_counterExampleToMessageData(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_counterExamplesToMessageData_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_counterExamplesToMessageData(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Match_toPattern___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unexpected pattern"};
static const lean_object* l_Lean_Meta_Match_toPattern___closed__0 = (const lean_object*)&l_Lean_Meta_Match_toPattern___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Match_toPattern___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_toPattern___closed__1;
static const lean_string_object l_Lean_Meta_Match_toPattern___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 62, .m_capacity = 62, .m_length = 61, .m_data = "Unexpected occurrence of auxiliary declaration 'namedPattern'"};
static const lean_object* l_Lean_Meta_Match_toPattern___closed__2 = (const lean_object*)&l_Lean_Meta_Match_toPattern___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Match_toPattern___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Match_toPattern___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Match_toPattern_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Match_toPattern___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Match_toPattern___closed__4 = (const lean_object*)&l_Lean_Meta_Match_toPattern___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_toPattern(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_toPattern_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_toPattern_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Match_toPattern_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_toPattern___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Match_congrEqnThmSuffixBase___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congr_eq"};
static const lean_object* l_Lean_Meta_Match_congrEqnThmSuffixBase___closed__0 = (const lean_object*)&l_Lean_Meta_Match_congrEqnThmSuffixBase___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Match_congrEqnThmSuffixBase = (const lean_object*)&l_Lean_Meta_Match_congrEqnThmSuffixBase___closed__0_value;
static const lean_string_object l_Lean_Meta_Match_congrEqnThmSuffixBasePrefix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "congr_eq_"};
static const lean_object* l_Lean_Meta_Match_congrEqnThmSuffixBasePrefix___closed__0 = (const lean_object*)&l_Lean_Meta_Match_congrEqnThmSuffixBasePrefix___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Match_congrEqnThmSuffixBasePrefix = (const lean_object*)&l_Lean_Meta_Match_congrEqnThmSuffixBasePrefix___closed__0_value;
static const lean_string_object l_Lean_Meta_Match_congrEqn1ThmSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "congr_eq_1"};
static const lean_object* l_Lean_Meta_Match_congrEqn1ThmSuffix___closed__0 = (const lean_object*)&l_Lean_Meta_Match_congrEqn1ThmSuffix___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Match_congrEqn1ThmSuffix = (const lean_object*)&l_Lean_Meta_Match_congrEqn1ThmSuffix___closed__0_value;
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lean_Meta_Match_isCongrEqnReservedNameSuffix_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lean_Meta_Match_isCongrEqnReservedNameSuffix_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lean_Meta_Match_isCongrEqnReservedNameSuffix_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Match_isCongrEqnReservedNameSuffix(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_isCongrEqnReservedNameSuffix___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Meta_Match_Pattern_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_ptr_tag(v_t_5_))
{
case 1:
{
lean_object* v_fvarId_7_; lean_object* v___x_8_; 
v_fvarId_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_fvarId_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_fvarId_7_);
return v___x_8_;
}
case 2:
{
lean_object* v_ctorName_9_; lean_object* v_us_10_; lean_object* v_params_11_; lean_object* v_fields_12_; lean_object* v___x_13_; 
v_ctorName_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_ctorName_9_);
v_us_10_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_us_10_);
v_params_11_ = lean_ctor_get(v_t_5_, 2);
lean_inc(v_params_11_);
v_fields_12_ = lean_ctor_get(v_t_5_, 3);
lean_inc(v_fields_12_);
lean_dec_ref_known(v_t_5_, 4);
v___x_13_ = lean_apply_4(v_k_6_, v_ctorName_9_, v_us_10_, v_params_11_, v_fields_12_);
return v___x_13_;
}
case 4:
{
lean_object* v_type_14_; lean_object* v_xs_15_; lean_object* v___x_16_; 
v_type_14_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_type_14_);
v_xs_15_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_xs_15_);
lean_dec_ref_known(v_t_5_, 2);
v___x_16_ = lean_apply_2(v_k_6_, v_type_14_, v_xs_15_);
return v___x_16_;
}
case 5:
{
lean_object* v_varId_17_; lean_object* v_p_18_; lean_object* v_hId_19_; lean_object* v___x_20_; 
v_varId_17_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_varId_17_);
v_p_18_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_p_18_);
v_hId_19_ = lean_ctor_get(v_t_5_, 2);
lean_inc(v_hId_19_);
lean_dec_ref_known(v_t_5_, 3);
v___x_20_ = lean_apply_3(v_k_6_, v_varId_17_, v_p_18_, v_hId_19_);
return v___x_20_;
}
default: 
{
lean_object* v_e_21_; lean_object* v___x_22_; 
v_e_21_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_e_21_);
lean_dec_ref(v_t_5_);
v___x_22_ = lean_apply_1(v_k_6_, v_e_21_);
return v___x_22_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctorElim(lean_object* v_motive__1_23_, lean_object* v_ctorIdx_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_k_27_){
_start:
{
lean_object* v___x_28_; 
v___x_28_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_25_, v_k_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctorElim___boxed(lean_object* v_motive__1_29_, lean_object* v_ctorIdx_30_, lean_object* v_t_31_, lean_object* v_h_32_, lean_object* v_k_33_){
_start:
{
lean_object* v_res_34_; 
v_res_34_ = l_Lean_Meta_Match_Pattern_ctorElim(v_motive__1_29_, v_ctorIdx_30_, v_t_31_, v_h_32_, v_k_33_);
lean_dec(v_ctorIdx_30_);
return v_res_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_inaccessible_elim___redArg(lean_object* v_t_35_, lean_object* v_inaccessible_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_35_, v_inaccessible_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_inaccessible_elim(lean_object* v_motive__1_38_, lean_object* v_t_39_, lean_object* v_h_40_, lean_object* v_inaccessible_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_39_, v_inaccessible_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_var_elim___redArg(lean_object* v_t_43_, lean_object* v_var_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_43_, v_var_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_var_elim(lean_object* v_motive__1_46_, lean_object* v_t_47_, lean_object* v_h_48_, lean_object* v_var_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_47_, v_var_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctor_elim___redArg(lean_object* v_t_51_, lean_object* v_ctor_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_51_, v_ctor_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_ctor_elim(lean_object* v_motive__1_54_, lean_object* v_t_55_, lean_object* v_h_56_, lean_object* v_ctor_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_55_, v_ctor_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_val_elim___redArg(lean_object* v_t_59_, lean_object* v_val_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_59_, v_val_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_val_elim(lean_object* v_motive__1_62_, lean_object* v_t_63_, lean_object* v_h_64_, lean_object* v_val_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_63_, v_val_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_arrayLit_elim___redArg(lean_object* v_t_67_, lean_object* v_arrayLit_68_){
_start:
{
lean_object* v___x_69_; 
v___x_69_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_67_, v_arrayLit_68_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_arrayLit_elim(lean_object* v_motive__1_70_, lean_object* v_t_71_, lean_object* v_h_72_, lean_object* v_arrayLit_73_){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_71_, v_arrayLit_73_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_as_elim___redArg(lean_object* v_t_75_, lean_object* v_as_76_){
_start:
{
lean_object* v___x_77_; 
v___x_77_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_75_, v_as_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_as_elim(lean_object* v_motive__1_78_, lean_object* v_t_79_, lean_object* v_h_80_, lean_object* v_as_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = l_Lean_Meta_Match_Pattern_ctorElim___redArg(v_t_79_, v_as_81_);
return v___x_82_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedPattern_default___closed__2(void){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_86_ = lean_box(0);
v___x_87_ = ((lean_object*)(l_Lean_Meta_Match_instInhabitedPattern_default___closed__1));
v___x_88_ = l_Lean_Expr_const___override(v___x_87_, v___x_86_);
return v___x_88_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedPattern_default___closed__3(void){
_start:
{
lean_object* v___x_89_; lean_object* v___x_90_; 
v___x_89_ = lean_obj_once(&l_Lean_Meta_Match_instInhabitedPattern_default___closed__2, &l_Lean_Meta_Match_instInhabitedPattern_default___closed__2_once, _init_l_Lean_Meta_Match_instInhabitedPattern_default___closed__2);
v___x_90_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
return v___x_90_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedPattern_default(void){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = lean_obj_once(&l_Lean_Meta_Match_instInhabitedPattern_default___closed__3, &l_Lean_Meta_Match_instInhabitedPattern_default___closed__3_once, _init_l_Lean_Meta_Match_instInhabitedPattern_default___closed__3);
return v___x_91_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedPattern(void){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = l_Lean_Meta_Match_instInhabitedPattern_default;
return v___x_92_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__1(void){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_94_ = ((lean_object*)(l_Lean_Meta_Match_Pattern_toMessageData___closed__0));
v___x_95_ = l_Lean_stringToMessageData(v___x_94_);
return v___x_95_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__3(void){
_start:
{
lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_97_ = ((lean_object*)(l_Lean_Meta_Match_Pattern_toMessageData___closed__2));
v___x_98_ = l_Lean_stringToMessageData(v___x_97_);
return v___x_98_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__5(void){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_100_ = ((lean_object*)(l_Lean_Meta_Match_Pattern_toMessageData___closed__4));
v___x_101_ = l_Lean_stringToMessageData(v___x_100_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0(lean_object* v_x_109_, lean_object* v_x_110_){
_start:
{
if (!lean_is_scalar(v_x_110_))
{
lean_object* v_head_111_; lean_object* v_tail_112_; lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_123_; 
v_head_111_ = lean_ctor_get(v_x_110_, 0);
v_tail_112_ = lean_ctor_get(v_x_110_, 1);
v_isSharedCheck_123_ = !lean_is_exclusive(v_x_110_);
if (v_isSharedCheck_123_ == 0)
{
v___x_114_ = v_x_110_;
v_isShared_115_ = v_isSharedCheck_123_;
goto v_resetjp_113_;
}
else
{
lean_inc(v_tail_112_);
lean_inc(v_head_111_);
lean_dec(v_x_110_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_123_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v___x_116_; lean_object* v___x_118_; 
v___x_116_ = ((lean_object*)(l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__2));
if (v_isShared_115_ == 0)
{
lean_ctor_set_tag(v___x_114_, 8);
lean_ctor_set(v___x_114_, 1, v___x_116_);
lean_ctor_set(v___x_114_, 0, v_x_109_);
v___x_118_ = v___x_114_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v_x_109_);
lean_ctor_set(v_reuseFailAlloc_122_, 1, v___x_116_);
v___x_118_ = v_reuseFailAlloc_122_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_119_ = l_Lean_Meta_Match_Pattern_toMessageData(v_head_111_);
v___x_120_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_120_, 0, v___x_118_);
lean_ctor_set(v___x_120_, 1, v___x_119_);
v_x_109_ = v___x_120_;
v_x_110_ = v_tail_112_;
goto _start;
}
}
}
else
{
return v_x_109_;
}
}
}
static lean_object* _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__8(void){
_start:
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = ((lean_object*)(l_Lean_Meta_Match_Pattern_toMessageData___closed__7));
v___x_126_ = l_Lean_stringToMessageData(v___x_125_);
return v___x_126_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__13(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = ((lean_object*)(l_Lean_Meta_Match_Pattern_toMessageData___closed__12));
v___x_134_ = l_Lean_stringToMessageData(v___x_133_);
return v___x_134_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__15(void){
_start:
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = ((lean_object*)(l_Lean_Meta_Match_Pattern_toMessageData___closed__14));
v___x_137_ = l_Lean_stringToMessageData(v___x_136_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_toMessageData(lean_object* v_x_138_){
_start:
{
switch(lean_ptr_tag(v_x_138_))
{
case 0:
{
lean_object* v_e_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v_e_139_ = lean_ctor_get(v_x_138_, 0);
lean_inc_ref(v_e_139_);
lean_dec_ref_known(v_x_138_, 1);
v___x_140_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__1, &l_Lean_Meta_Match_Pattern_toMessageData___closed__1_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__1);
v___x_141_ = l_Lean_MessageData_ofExpr(v_e_139_);
v___x_142_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_140_);
lean_ctor_set(v___x_142_, 1, v___x_141_);
v___x_143_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__3, &l_Lean_Meta_Match_Pattern_toMessageData___closed__3_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__3);
v___x_144_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_142_);
lean_ctor_set(v___x_144_, 1, v___x_143_);
return v___x_144_;
}
case 1:
{
lean_object* v_fvarId_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v_fvarId_145_ = lean_ctor_get(v_x_138_, 0);
lean_inc(v_fvarId_145_);
lean_dec_ref_known(v_x_138_, 1);
v___x_146_ = l_Lean_mkFVar(v_fvarId_145_);
v___x_147_ = l_Lean_MessageData_ofExpr(v___x_146_);
return v___x_147_;
}
case 2:
{
lean_object* v_fields_148_; 
v_fields_148_ = lean_ctor_get(v_x_138_, 3);
if (lean_obj_tag(v_fields_148_) == 0)
{
lean_object* v_ctorName_149_; lean_object* v___x_150_; 
v_ctorName_149_ = lean_ctor_get(v_x_138_, 0);
lean_inc(v_ctorName_149_);
lean_dec_ref_known(v_x_138_, 4);
v___x_150_ = l_Lean_MessageData_ofName(v_ctorName_149_);
return v___x_150_;
}
else
{
lean_object* v_ctorName_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
lean_inc(v_fields_148_);
v_ctorName_151_ = lean_ctor_get(v_x_138_, 0);
lean_inc(v_ctorName_151_);
lean_dec_ref_known(v_x_138_, 4);
v___x_152_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__5, &l_Lean_Meta_Match_Pattern_toMessageData___closed__5_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__5);
v___x_153_ = l_Lean_MessageData_ofName(v_ctorName_151_);
v___x_154_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_154_, 0, v___x_152_);
lean_ctor_set(v___x_154_, 1, v___x_153_);
v___x_155_ = ((lean_object*)(l_Lean_Meta_Match_Pattern_toMessageData___closed__6));
v___x_156_ = l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0(v___x_155_, v_fields_148_);
v___x_157_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_157_, 0, v___x_154_);
lean_ctor_set(v___x_157_, 1, v___x_156_);
v___x_158_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__3, &l_Lean_Meta_Match_Pattern_toMessageData___closed__3_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__3);
v___x_159_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_159_, 0, v___x_157_);
lean_ctor_set(v___x_159_, 1, v___x_158_);
return v___x_159_;
}
}
case 3:
{
lean_object* v_e_160_; lean_object* v___x_161_; 
v_e_160_ = lean_ctor_get(v_x_138_, 0);
lean_inc_ref(v_e_160_);
lean_dec_ref_known(v_x_138_, 1);
v___x_161_ = l_Lean_MessageData_ofExpr(v_e_160_);
return v___x_161_;
}
case 4:
{
lean_object* v_xs_162_; lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_176_; 
v_xs_162_ = lean_ctor_get(v_x_138_, 1);
v_isSharedCheck_176_ = !lean_is_exclusive(v_x_138_);
if (v_isSharedCheck_176_ == 0)
{
lean_object* v_unused_177_; 
v_unused_177_ = lean_ctor_get(v_x_138_, 0);
lean_dec(v_unused_177_);
v___x_164_ = v_x_138_;
v_isShared_165_ = v_isSharedCheck_176_;
goto v_resetjp_163_;
}
else
{
lean_inc(v_xs_162_);
lean_dec(v_x_138_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_176_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_172_; 
v___x_166_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__8, &l_Lean_Meta_Match_Pattern_toMessageData___closed__8_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__8);
v___x_167_ = lean_box(0);
v___x_168_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_toMessageData_spec__1(v_xs_162_, v___x_167_);
v___x_169_ = ((lean_object*)(l_Lean_Meta_Match_Pattern_toMessageData___closed__11));
v___x_170_ = l_Lean_MessageData_joinSep(v___x_168_, v___x_169_);
if (v_isShared_165_ == 0)
{
lean_ctor_set_tag(v___x_164_, 8);
lean_ctor_set(v___x_164_, 1, v___x_170_);
lean_ctor_set(v___x_164_, 0, v___x_166_);
v___x_172_ = v___x_164_;
goto v_reusejp_171_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v___x_170_);
v___x_172_ = v_reuseFailAlloc_175_;
goto v_reusejp_171_;
}
v_reusejp_171_:
{
lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_173_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__13, &l_Lean_Meta_Match_Pattern_toMessageData___closed__13_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__13);
v___x_174_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_174_, 0, v___x_172_);
lean_ctor_set(v___x_174_, 1, v___x_173_);
return v___x_174_;
}
}
}
case 5:
{
lean_object* v_varId_178_; lean_object* v_p_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v_varId_178_ = lean_ctor_get(v_x_138_, 0);
lean_inc(v_varId_178_);
v_p_179_ = lean_ctor_get(v_x_138_, 1);
lean_inc_ref(v_p_179_);
lean_dec_ref_known(v_x_138_, 3);
v___x_180_ = l_Lean_mkFVar(v_varId_178_);
v___x_181_ = l_Lean_MessageData_ofExpr(v___x_180_);
v___x_182_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__15, &l_Lean_Meta_Match_Pattern_toMessageData___closed__15_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__15);
v___x_183_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_183_, 0, v___x_181_);
lean_ctor_set(v___x_183_, 1, v___x_182_);
v___x_184_ = l_Lean_Meta_Match_Pattern_toMessageData(v_p_179_);
v___x_185_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_185_, 0, v___x_183_);
lean_ctor_set(v___x_185_, 1, v___x_184_);
return v___x_185_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_toMessageData_spec__1(lean_object* v_a_186_, lean_object* v_a_187_){
_start:
{
if (!lean_is_scalar(v_a_186_))
{
lean_object* v_head_189_; lean_object* v_tail_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_199_; 
v_head_189_ = lean_ctor_get(v_a_186_, 0);
v_tail_190_ = lean_ctor_get(v_a_186_, 1);
v_isSharedCheck_199_ = !lean_is_exclusive(v_a_186_);
if (v_isSharedCheck_199_ == 0)
{
v___x_192_ = v_a_186_;
v_isShared_193_ = v_isSharedCheck_199_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_tail_190_);
lean_inc(v_head_189_);
lean_dec(v_a_186_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_199_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___x_194_; lean_object* v___x_196_; 
v___x_194_ = l_Lean_Meta_Match_Pattern_toMessageData(v_head_189_);
if (v_isShared_193_ == 0)
{
lean_ctor_set(v___x_192_, 1, v_a_187_);
lean_ctor_set(v___x_192_, 0, v___x_194_);
v___x_196_ = v___x_192_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_198_, 1, v_a_187_);
v___x_196_ = v_reuseFailAlloc_198_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
v_a_186_ = v_tail_190_;
v_a_187_ = v___x_196_;
goto _start;
}
}
}
else
{
lean_object* v___x_188_; 
v___x_188_ = l_List_reverse___redArg(v_a_187_);
return v___x_188_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit(uint8_t v_annotate_200_, lean_object* v_p_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_){
_start:
{
switch(lean_ptr_tag(v_p_201_))
{
case 0:
{
if (v_annotate_200_ == 0)
{
lean_object* v_e_207_; uint8_t v_tag_208_; 
v_e_207_ = lean_ctor_get(v_p_201_, 0);
lean_inc_ref(v_e_207_);
lean_dec_ref_known(v_p_201_, 1);
v_tag_208_ = 0;
struct lean_results_1 _res = {v_e_207_, v_tag_208_};
return _res;
}
else
{
lean_object* v_e_209_; lean_object* v___x_210_; uint8_t v_tag_211_; 
v_e_209_ = lean_ctor_get(v_p_201_, 0);
lean_inc_ref(v_e_209_);
lean_dec_ref_known(v_p_201_, 1);
v___x_210_ = l_Lean_mkInaccessible(v_e_209_);
v_tag_211_ = 0;
struct lean_results_1 _res = {v___x_210_, v_tag_211_};
return _res;
}
}
case 1:
{
lean_object* v_fvarId_212_; lean_object* v___x_213_; uint8_t v_tag_214_; 
v_fvarId_212_ = lean_ctor_get(v_p_201_, 0);
lean_inc(v_fvarId_212_);
lean_dec_ref_known(v_p_201_, 1);
v___x_213_ = l_Lean_mkFVar(v_fvarId_212_);
v_tag_214_ = 0;
struct lean_results_1 _res = {v___x_213_, v_tag_214_};
return _res;
}
case 2:
{
lean_object* v_ctorName_215_; lean_object* v_us_216_; lean_object* v_params_217_; lean_object* v_fields_218_; lean_object* v___x_219_; lean_object* v___y_220_; uint8_t v___y_221_; 
v_ctorName_215_ = lean_ctor_get(v_p_201_, 0);
lean_inc(v_ctorName_215_);
v_us_216_ = lean_ctor_get(v_p_201_, 1);
lean_inc(v_us_216_);
v_params_217_ = lean_ctor_get(v_p_201_, 2);
lean_inc(v_params_217_);
v_fields_218_ = lean_ctor_get(v_p_201_, 3);
lean_inc(v_fields_218_);
lean_dec_ref_known(v_p_201_, 4);
v___x_219_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit_spec__0(v_annotate_200_, v_fields_218_, v___x_219_, v_a_202_, v_a_203_, v_a_204_, v_a_205_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; uint8_t v_tag_226_; 
v___x_222_ = l_Lean_mkConst(v_ctorName_215_, v_us_216_);
v___x_223_ = l_List_appendTR___redArg(v_params_217_, v___y_220_);
v___x_224_ = lean_array_mk(v___x_223_);
v___x_225_ = l_Lean_mkAppN(v___x_222_, v___x_224_);
lean_dec_ref(v___x_224_);
v_tag_226_ = 0;
struct lean_results_1 _res = {v___x_225_, v_tag_226_};
return _res;
}
else
{
uint8_t v_tag_227_; 
lean_dec(v_params_217_);
lean_dec(v_us_216_);
lean_dec(v_ctorName_215_);
v_tag_227_ = 1;
struct lean_results_1 _res = {v___y_220_, v_tag_227_};
return _res;
}
}
case 3:
{
lean_object* v_e_228_; uint8_t v_tag_229_; 
v_e_228_ = lean_ctor_get(v_p_201_, 0);
lean_inc_ref(v_e_228_);
lean_dec_ref_known(v_p_201_, 1);
v_tag_229_ = 0;
struct lean_results_1 _res = {v_e_228_, v_tag_229_};
return _res;
}
case 4:
{
lean_object* v_type_230_; lean_object* v_xs_231_; lean_object* v___x_232_; lean_object* v___y_233_; uint8_t v___y_234_; 
v_type_230_ = lean_ctor_get(v_p_201_, 0);
lean_inc_ref(v_type_230_);
v_xs_231_ = lean_ctor_get(v_p_201_, 1);
lean_inc(v_xs_231_);
lean_dec_ref_known(v_p_201_, 2);
v___x_232_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit_spec__0(v_annotate_200_, v_xs_231_, v___x_232_, v_a_202_, v_a_203_, v_a_204_, v_a_205_);
v___y_233_ = _res.v0;
v___y_234_ = _res.v1;
}
if (v___y_234_ == 0)
{
return l_Lean_Meta_mkArrayLit(v_type_230_, v___y_233_, v_a_202_, v_a_203_, v_a_204_, v_a_205_);
}
else
{
uint8_t v_tag_237_; 
lean_dec_ref(v_type_230_);
v_tag_237_ = 1;
struct lean_results_1 _res = {v___y_233_, v_tag_237_};
return _res;
}
}
case 5:
{
if (v_annotate_200_ == 0)
{
lean_object* v_p_238_; 
v_p_238_ = lean_ctor_get(v_p_201_, 1);
lean_inc_ref(v_p_238_);
lean_dec_ref_known(v_p_201_, 3);
v_p_201_ = v_p_238_;
goto _start;
}
else
{
lean_object* v_varId_241_; lean_object* v_p_242_; lean_object* v_hId_243_; lean_object* v___y_244_; uint8_t v___y_245_; 
v_varId_241_ = lean_ctor_get(v_p_201_, 0);
lean_inc(v_varId_241_);
v_p_242_ = lean_ctor_get(v_p_201_, 1);
lean_inc_ref(v_p_242_);
v_hId_243_ = lean_ctor_get(v_p_201_, 2);
lean_inc(v_hId_243_);
lean_dec_ref_known(v_p_201_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit(v_annotate_200_, v_p_242_, v_a_202_, v_a_203_, v_a_204_, v_a_205_);
v___y_244_ = _res.v0;
v___y_245_ = _res.v1;
}
if (v___y_245_ == 0)
{
lean_object* v___x_246_; lean_object* v___x_247_; 
v___x_246_ = l_Lean_mkFVar(v_varId_241_);
v___x_247_ = l_Lean_mkFVar(v_hId_243_);
return l_Lean_Meta_Match_mkNamedPattern(v___x_246_, v___x_247_, v___y_244_, v_a_202_, v_a_203_, v_a_204_, v_a_205_);
}
else
{
lean_dec(v_hId_243_);
lean_dec(v_varId_241_);
struct lean_results_1 _res = {v___y_244_, v___y_245_};
return _res;
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit_spec__0(uint8_t v_annotate_250_, lean_object* v_x_251_, lean_object* v_x_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
if (!lean_is_scalar(v_x_251_))
{
lean_object* v_head_260_; lean_object* v_tail_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_273_; 
v_head_260_ = lean_ctor_get(v_x_251_, 0);
v_tail_261_ = lean_ctor_get(v_x_251_, 1);
v_isSharedCheck_273_ = !lean_is_exclusive(v_x_251_);
if (v_isSharedCheck_273_ == 0)
{
v___x_263_ = v_x_251_;
v_isShared_264_ = v_isSharedCheck_273_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_tail_261_);
lean_inc(v_head_260_);
lean_dec(v_x_251_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_273_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v___y_265_; uint8_t v___y_266_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit(v_annotate_250_, v_head_260_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
lean_object* v___x_268_; 
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 1, v_x_252_);
lean_ctor_set(v___x_263_, 0, v___y_265_);
v___x_268_ = v___x_263_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v___y_265_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_x_252_);
v___x_268_ = v_reuseFailAlloc_271_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
v_x_251_ = v_tail_261_;
v_x_252_ = v___x_268_;
goto _start;
}
}
else
{
uint8_t v_tag_272_; 
lean_del_object(v___x_263_);
lean_dec(v_tail_261_);
lean_dec(v_x_252_);
v_tag_272_ = 1;
struct lean_results_1 _res = {v___y_265_, v_tag_272_};
return _res;
}
}
}
else
{
lean_object* v___x_258_; uint8_t v_tag_259_; 
v___x_258_ = l_List_reverse___redArg(v_x_252_);
v_tag_259_ = 0;
struct lean_results_1 _res = {v___x_258_, v_tag_259_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit_spec__0___boxed(lean_object* v_annotate_274_, lean_object* v_x_275_, lean_object* v_x_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
uint8_t v_annotate_boxed_282_; lean_object* v_res_283_; 
v_annotate_boxed_282_ = lean_unbox(v_annotate_274_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit_spec__0(v_annotate_boxed_282_, v_x_275_, v_x_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
v_res_283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_283_, 0, _res.v0);
}
lean_dec(v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec(v___y_278_);
lean_dec_ref(v___y_277_);
return v_res_283_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit___boxed(lean_object* v_annotate_284_, lean_object* v_p_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_){
_start:
{
uint8_t v_annotate_boxed_291_; lean_object* v_res_292_; 
v_annotate_boxed_291_ = lean_unbox(v_annotate_284_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit(v_annotate_boxed_291_, v_p_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
return v_res_292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Pattern_toExpr(lean_object* v_p_293_, uint8_t v_annotate_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_){
_start:
{
return l___private_Lean_Meta_Match_Basic_0__Lean_Meta_Match_Pattern_toExpr_visit(v_annotate_294_, v_p_293_, v_a_295_, v_a_296_, v_a_297_, v_a_298_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_toExpr___boxed(lean_object* v_p_302_, lean_object* v_annotate_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
uint8_t v_annotate_boxed_309_; lean_object* v_res_310_; 
v_annotate_boxed_309_ = lean_unbox(v_annotate_303_);
{
struct lean_results_1 _res = l_Lean_Meta_Match_Pattern_toExpr(v_p_302_, v_annotate_boxed_309_, v_a_304_, v_a_305_, v_a_306_, v_a_307_);
v_res_310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_310_, 0, _res.v0);
}
lean_dec(v_a_307_);
lean_dec_ref(v_a_306_);
lean_dec(v_a_305_);
lean_dec_ref(v_a_304_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_applyFVarSubst_spec__0(lean_object* v_s_311_, lean_object* v_a_312_, lean_object* v_a_313_){
_start:
{
if (!lean_is_scalar(v_a_312_))
{
lean_object* v_head_315_; lean_object* v_tail_316_; lean_object* v___x_318_; uint8_t v_isShared_319_; uint8_t v_isSharedCheck_325_; 
v_head_315_ = lean_ctor_get(v_a_312_, 0);
v_tail_316_ = lean_ctor_get(v_a_312_, 1);
v_isSharedCheck_325_ = !lean_is_exclusive(v_a_312_);
if (v_isSharedCheck_325_ == 0)
{
v___x_318_ = v_a_312_;
v_isShared_319_ = v_isSharedCheck_325_;
goto v_resetjp_317_;
}
else
{
lean_inc(v_tail_316_);
lean_inc(v_head_315_);
lean_dec(v_a_312_);
v___x_318_ = lean_box(0);
v_isShared_319_ = v_isSharedCheck_325_;
goto v_resetjp_317_;
}
v_resetjp_317_:
{
lean_object* v___x_320_; lean_object* v___x_322_; 
lean_inc(v_s_311_);
v___x_320_ = l_Lean_Meta_FVarSubst_apply(v_s_311_, v_head_315_);
lean_dec(v_head_315_);
if (v_isShared_319_ == 0)
{
lean_ctor_set(v___x_318_, 1, v_a_313_);
lean_ctor_set(v___x_318_, 0, v___x_320_);
v___x_322_ = v___x_318_;
goto v_reusejp_321_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___x_320_);
lean_ctor_set(v_reuseFailAlloc_324_, 1, v_a_313_);
v___x_322_ = v_reuseFailAlloc_324_;
goto v_reusejp_321_;
}
v_reusejp_321_:
{
v_a_312_ = v_tail_316_;
v_a_313_ = v___x_322_;
goto _start;
}
}
}
else
{
lean_object* v___x_314_; 
lean_dec(v_s_311_);
v___x_314_ = l_List_reverse___redArg(v_a_313_);
return v___x_314_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_applyFVarSubst(lean_object* v_s_326_, lean_object* v_x_327_){
_start:
{
switch(lean_ptr_tag(v_x_327_))
{
case 0:
{
lean_object* v_e_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_336_; 
v_e_328_ = lean_ctor_get(v_x_327_, 0);
v_isSharedCheck_336_ = !lean_is_exclusive(v_x_327_);
if (v_isSharedCheck_336_ == 0)
{
v___x_330_ = v_x_327_;
v_isShared_331_ = v_isSharedCheck_336_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_e_328_);
lean_dec(v_x_327_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_336_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_332_; lean_object* v___x_334_; 
v___x_332_ = l_Lean_Meta_FVarSubst_apply(v_s_326_, v_e_328_);
lean_dec_ref(v_e_328_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 0, v___x_332_);
v___x_334_ = v___x_330_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v___x_332_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
}
case 1:
{
lean_object* v_fvarId_337_; lean_object* v___x_338_; 
v_fvarId_337_ = lean_ctor_get(v_x_327_, 0);
v___x_338_ = l_Lean_Meta_FVarSubst_find_x3f(v_s_326_, v_fvarId_337_);
lean_dec(v_s_326_);
if (!lean_is_scalar(v___x_338_))
{
lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_346_; 
v_isSharedCheck_346_ = !lean_is_exclusive(v_x_327_);
if (v_isSharedCheck_346_ == 0)
{
lean_object* v_unused_347_; 
v_unused_347_ = lean_ctor_get(v_x_327_, 0);
lean_dec(v_unused_347_);
v___x_340_ = v_x_327_;
v_isShared_341_ = v_isSharedCheck_346_;
goto v_resetjp_339_;
}
else
{
lean_dec(v_x_327_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_346_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v_val_342_; lean_object* v___x_344_; 
v_val_342_ = lean_ctor_get(v___x_338_, 0);
lean_inc(v_val_342_);
lean_dec_ref_known(v___x_338_, 1);
if (v_isShared_341_ == 0)
{
lean_ctor_set_tag(v___x_340_, 0);
lean_ctor_set(v___x_340_, 0, v_val_342_);
v___x_344_ = v___x_340_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v_val_342_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
}
else
{
return v_x_327_;
}
}
case 2:
{
lean_object* v_ctorName_348_; lean_object* v_us_349_; lean_object* v_params_350_; lean_object* v_fields_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_361_; 
v_ctorName_348_ = lean_ctor_get(v_x_327_, 0);
v_us_349_ = lean_ctor_get(v_x_327_, 1);
v_params_350_ = lean_ctor_get(v_x_327_, 2);
v_fields_351_ = lean_ctor_get(v_x_327_, 3);
v_isSharedCheck_361_ = !lean_is_exclusive(v_x_327_);
if (v_isSharedCheck_361_ == 0)
{
v___x_353_ = v_x_327_;
v_isShared_354_ = v_isSharedCheck_361_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_fields_351_);
lean_inc(v_params_350_);
lean_inc(v_us_349_);
lean_inc(v_ctorName_348_);
lean_dec(v_x_327_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_361_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_359_; 
v___x_355_ = lean_box(0);
lean_inc(v_s_326_);
v___x_356_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_applyFVarSubst_spec__0(v_s_326_, v_params_350_, v___x_355_);
v___x_357_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_applyFVarSubst_spec__1(v_s_326_, v_fields_351_, v___x_355_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 3, v___x_357_);
lean_ctor_set(v___x_353_, 2, v___x_356_);
v___x_359_ = v___x_353_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v_ctorName_348_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v_us_349_);
lean_ctor_set(v_reuseFailAlloc_360_, 2, v___x_356_);
lean_ctor_set(v_reuseFailAlloc_360_, 3, v___x_357_);
v___x_359_ = v_reuseFailAlloc_360_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
return v___x_359_;
}
}
}
case 3:
{
lean_object* v_e_362_; lean_object* v___x_364_; uint8_t v_isShared_365_; uint8_t v_isSharedCheck_370_; 
v_e_362_ = lean_ctor_get(v_x_327_, 0);
v_isSharedCheck_370_ = !lean_is_exclusive(v_x_327_);
if (v_isSharedCheck_370_ == 0)
{
v___x_364_ = v_x_327_;
v_isShared_365_ = v_isSharedCheck_370_;
goto v_resetjp_363_;
}
else
{
lean_inc(v_e_362_);
lean_dec(v_x_327_);
v___x_364_ = lean_box(0);
v_isShared_365_ = v_isSharedCheck_370_;
goto v_resetjp_363_;
}
v_resetjp_363_:
{
lean_object* v___x_366_; lean_object* v___x_368_; 
v___x_366_ = l_Lean_Meta_FVarSubst_apply(v_s_326_, v_e_362_);
lean_dec_ref(v_e_362_);
if (v_isShared_365_ == 0)
{
lean_ctor_set(v___x_364_, 0, v___x_366_);
v___x_368_ = v___x_364_;
goto v_reusejp_367_;
}
else
{
lean_object* v_reuseFailAlloc_369_; 
v_reuseFailAlloc_369_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_369_, 0, v___x_366_);
v___x_368_ = v_reuseFailAlloc_369_;
goto v_reusejp_367_;
}
v_reusejp_367_:
{
return v___x_368_;
}
}
}
case 4:
{
lean_object* v_type_371_; lean_object* v_xs_372_; lean_object* v___x_374_; uint8_t v_isShared_375_; uint8_t v_isSharedCheck_382_; 
v_type_371_ = lean_ctor_get(v_x_327_, 0);
v_xs_372_ = lean_ctor_get(v_x_327_, 1);
v_isSharedCheck_382_ = !lean_is_exclusive(v_x_327_);
if (v_isSharedCheck_382_ == 0)
{
v___x_374_ = v_x_327_;
v_isShared_375_ = v_isSharedCheck_382_;
goto v_resetjp_373_;
}
else
{
lean_inc(v_xs_372_);
lean_inc(v_type_371_);
lean_dec(v_x_327_);
v___x_374_ = lean_box(0);
v_isShared_375_ = v_isSharedCheck_382_;
goto v_resetjp_373_;
}
v_resetjp_373_:
{
lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_380_; 
lean_inc(v_s_326_);
v___x_376_ = l_Lean_Meta_FVarSubst_apply(v_s_326_, v_type_371_);
lean_dec_ref(v_type_371_);
v___x_377_ = lean_box(0);
v___x_378_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_applyFVarSubst_spec__1(v_s_326_, v_xs_372_, v___x_377_);
if (v_isShared_375_ == 0)
{
lean_ctor_set(v___x_374_, 1, v___x_378_);
lean_ctor_set(v___x_374_, 0, v___x_376_);
v___x_380_ = v___x_374_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v___x_376_);
lean_ctor_set(v_reuseFailAlloc_381_, 1, v___x_378_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
}
case 5:
{
lean_object* v_varId_383_; lean_object* v_p_384_; lean_object* v_hId_385_; lean_object* v___x_387_; uint8_t v_isShared_388_; uint8_t v_isSharedCheck_395_; 
v_varId_383_ = lean_ctor_get(v_x_327_, 0);
v_p_384_ = lean_ctor_get(v_x_327_, 1);
v_hId_385_ = lean_ctor_get(v_x_327_, 2);
v_isSharedCheck_395_ = !lean_is_exclusive(v_x_327_);
if (v_isSharedCheck_395_ == 0)
{
v___x_387_ = v_x_327_;
v_isShared_388_ = v_isSharedCheck_395_;
goto v_resetjp_386_;
}
else
{
lean_inc(v_hId_385_);
lean_inc(v_p_384_);
lean_inc(v_varId_383_);
lean_dec(v_x_327_);
v___x_387_ = lean_box(0);
v_isShared_388_ = v_isSharedCheck_395_;
goto v_resetjp_386_;
}
v_resetjp_386_:
{
lean_object* v___x_389_; 
v___x_389_ = l_Lean_Meta_FVarSubst_find_x3f(v_s_326_, v_varId_383_);
if (!lean_is_scalar(v___x_389_))
{
lean_dec_ref_known(v___x_389_, 1);
lean_del_object(v___x_387_);
lean_dec(v_hId_385_);
lean_dec(v_varId_383_);
v_x_327_ = v_p_384_;
goto _start;
}
else
{
lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_390_ = l_Lean_Meta_Match_Pattern_applyFVarSubst(v_s_326_, v_p_384_);
if (v_isShared_388_ == 0)
{
lean_ctor_set(v___x_387_, 1, v___x_390_);
v___x_392_ = v___x_387_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_393_; 
v_reuseFailAlloc_393_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v_reuseFailAlloc_393_, 0, v_varId_383_);
lean_ctor_set(v_reuseFailAlloc_393_, 1, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_393_, 2, v_hId_385_);
v___x_392_ = v_reuseFailAlloc_393_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
return v___x_392_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_applyFVarSubst_spec__1(lean_object* v_s_396_, lean_object* v_a_397_, lean_object* v_a_398_){
_start:
{
if (!lean_is_scalar(v_a_397_))
{
lean_object* v_head_400_; lean_object* v_tail_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_410_; 
v_head_400_ = lean_ctor_get(v_a_397_, 0);
v_tail_401_ = lean_ctor_get(v_a_397_, 1);
v_isSharedCheck_410_ = !lean_is_exclusive(v_a_397_);
if (v_isSharedCheck_410_ == 0)
{
v___x_403_ = v_a_397_;
v_isShared_404_ = v_isSharedCheck_410_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_tail_401_);
lean_inc(v_head_400_);
lean_dec(v_a_397_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_410_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v___x_405_; lean_object* v___x_407_; 
lean_inc(v_s_396_);
v___x_405_ = l_Lean_Meta_Match_Pattern_applyFVarSubst(v_s_396_, v_head_400_);
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 1, v_a_398_);
lean_ctor_set(v___x_403_, 0, v___x_405_);
v___x_407_ = v___x_403_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v___x_405_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v_a_398_);
v___x_407_ = v_reuseFailAlloc_409_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
v_a_397_ = v_tail_401_;
v_a_398_ = v___x_407_;
goto _start;
}
}
}
else
{
lean_object* v___x_399_; 
lean_dec(v_s_396_);
v___x_399_ = l_List_reverse___redArg(v_a_398_);
return v___x_399_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_replaceFVarId(lean_object* v_fvarId_411_, lean_object* v_v_412_, lean_object* v_p_413_){
_start:
{
lean_object* v_s_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v_s_414_ = lean_box(0);
v___x_415_ = l_Lean_Meta_FVarSubst_insert(v_s_414_, v_fvarId_411_, v_v_412_);
v___x_416_ = l_Lean_Meta_Match_Pattern_applyFVarSubst(v___x_415_, v_p_413_);
return v___x_416_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__0(lean_object* v_x_417_){
_start:
{
if (!lean_is_scalar(v_x_417_))
{
lean_object* v_head_419_; lean_object* v_tail_420_; uint8_t v___x_421_; 
v_head_419_ = lean_ctor_get(v_x_417_, 0);
v_tail_420_ = lean_ctor_get(v_x_417_, 1);
v___x_421_ = l_Lean_Expr_hasExprMVar(v_head_419_);
if (v___x_421_ == 0)
{
v_x_417_ = v_tail_420_;
goto _start;
}
else
{
return v___x_421_;
}
}
else
{
uint8_t v___x_418_; 
v___x_418_ = 0;
return v___x_418_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__0___boxed(lean_object* v_x_423_){
_start:
{
uint8_t v_res_424_; lean_object* v_r_425_; 
v_res_424_ = l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__0(v_x_423_);
lean_dec(v_x_423_);
v_r_425_ = lean_box(v_res_424_);
return v_r_425_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Match_Pattern_hasExprMVar(lean_object* v_x_426_){
_start:
{
switch(lean_ptr_tag(v_x_426_))
{
case 0:
{
lean_object* v_e_427_; uint8_t v___x_428_; 
v_e_427_ = lean_ctor_get(v_x_426_, 0);
v___x_428_ = l_Lean_Expr_hasExprMVar(v_e_427_);
return v___x_428_;
}
case 2:
{
lean_object* v_params_429_; lean_object* v_fields_430_; uint8_t v___x_431_; 
v_params_429_ = lean_ctor_get(v_x_426_, 2);
v_fields_430_ = lean_ctor_get(v_x_426_, 3);
v___x_431_ = l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__0(v_params_429_);
if (v___x_431_ == 0)
{
uint8_t v___x_432_; 
v___x_432_ = l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__1(v_fields_430_);
return v___x_432_;
}
else
{
return v___x_431_;
}
}
case 3:
{
lean_object* v_e_433_; uint8_t v___x_434_; 
v_e_433_ = lean_ctor_get(v_x_426_, 0);
v___x_434_ = l_Lean_Expr_hasExprMVar(v_e_433_);
return v___x_434_;
}
case 5:
{
lean_object* v_p_435_; 
v_p_435_ = lean_ctor_get(v_x_426_, 1);
v_x_426_ = v_p_435_;
goto _start;
}
case 4:
{
lean_object* v_type_437_; lean_object* v_xs_438_; uint8_t v___x_439_; 
v_type_437_ = lean_ctor_get(v_x_426_, 0);
v_xs_438_ = lean_ctor_get(v_x_426_, 1);
v___x_439_ = l_Lean_Expr_hasExprMVar(v_type_437_);
if (v___x_439_ == 0)
{
uint8_t v___x_440_; 
v___x_440_ = l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__1(v_xs_438_);
return v___x_440_;
}
else
{
return v___x_439_;
}
}
default: 
{
uint8_t v___x_441_; 
v___x_441_ = 0;
return v___x_441_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__1(lean_object* v_x_442_){
_start:
{
if (!lean_is_scalar(v_x_442_))
{
lean_object* v_head_444_; lean_object* v_tail_445_; uint8_t v___x_446_; 
v_head_444_ = lean_ctor_get(v_x_442_, 0);
v_tail_445_ = lean_ctor_get(v_x_442_, 1);
v___x_446_ = l_Lean_Meta_Match_Pattern_hasExprMVar(v_head_444_);
if (v___x_446_ == 0)
{
v_x_442_ = v_tail_445_;
goto _start;
}
else
{
return v___x_446_;
}
}
else
{
uint8_t v___x_443_; 
v___x_443_ = 0;
return v___x_443_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__1___boxed(lean_object* v_x_448_){
_start:
{
uint8_t v_res_449_; lean_object* v_r_450_; 
v_res_449_ = l_List_any___at___00Lean_Meta_Match_Pattern_hasExprMVar_spec__1(v_x_448_);
lean_dec(v_x_448_);
v_r_450_ = lean_box(v_res_449_);
return v_r_450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_hasExprMVar___boxed(lean_object* v_x_451_){
_start:
{
uint8_t v_res_452_; lean_object* v_r_453_; 
v_res_452_ = l_Lean_Meta_Match_Pattern_hasExprMVar(v_x_451_);
lean_dec_ref(v_x_451_);
v_r_453_ = lean_box(v_res_452_);
return v_r_453_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__0(lean_object* v_as_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_){
_start:
{
if (!lean_is_scalar(v_as_454_))
{
lean_object* v_head_463_; lean_object* v_tail_464_; lean_object* v___y_465_; uint8_t v___y_466_; 
v_head_463_ = lean_ctor_get(v_as_454_, 0);
lean_inc(v_head_463_);
v_tail_464_ = lean_ctor_get(v_as_454_, 1);
lean_inc(v_tail_464_);
lean_dec_ref_known(v_as_454_, 2);
{
struct lean_results_1 _res = l_Lean_Expr_collectFVars(v_head_463_, v___y_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_);
v___y_465_ = _res.v0;
v___y_466_ = _res.v1;
}
if (v___y_466_ == 0)
{
lean_dec(v___y_465_);
v_as_454_ = v_tail_464_;
goto _start;
}
else
{
lean_dec(v_tail_464_);
struct lean_results_1 _res = {v___y_465_, v___y_466_};
return _res;
}
}
else
{
lean_object* v___x_461_; uint8_t v_tag_462_; 
v___x_461_ = lean_box(0);
v_tag_462_ = 0;
struct lean_results_1 _res = {v___x_461_, v_tag_462_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__0___boxed(lean_object* v_as_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_){
_start:
{
lean_object* v_res_476_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__0(v_as_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_);
v_res_476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_476_, 0, _res.v0);
}
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
lean_dec(v___y_470_);
return v_res_476_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Pattern_collectFVars(lean_object* v_p_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_){
_start:
{
switch(lean_ptr_tag(v_p_477_))
{
case 1:
{
lean_object* v_fvarId_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; uint8_t v_tag_489_; 
v_fvarId_484_ = lean_ctor_get(v_p_477_, 0);
lean_inc(v_fvarId_484_);
lean_dec_ref_known(v_p_477_, 1);
v___x_485_ = lean_st_ref_take(v_a_478_);
v___x_486_ = lean_box(0);
v___x_487_ = l_Lean_CollectFVars_State_add(v___x_485_, v_fvarId_484_);
v___x_488_ = lean_st_ref_put(v_a_478_, v___x_487_);
v_tag_489_ = 0;
struct lean_results_1 _res = {v___x_486_, v_tag_489_};
return _res;
}
case 2:
{
lean_object* v_params_490_; lean_object* v_fields_491_; lean_object* v___y_492_; uint8_t v___y_493_; 
v_params_490_ = lean_ctor_get(v_p_477_, 2);
lean_inc(v_params_490_);
v_fields_491_ = lean_ctor_get(v_p_477_, 3);
lean_inc(v_fields_491_);
lean_dec_ref_known(v_p_477_, 4);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__0(v_params_490_, v_a_478_, v_a_479_, v_a_480_, v_a_481_, v_a_482_);
v___y_492_ = _res.v0;
v___y_493_ = _res.v1;
}
if (v___y_493_ == 0)
{
lean_dec(v___y_492_);
return l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__1(v_fields_491_, v_a_478_, v_a_479_, v_a_480_, v_a_481_, v_a_482_);
}
else
{
lean_dec(v_fields_491_);
struct lean_results_1 _res = {v___y_492_, v___y_493_};
return _res;
}
}
case 4:
{
lean_object* v_type_496_; lean_object* v_xs_497_; lean_object* v___y_498_; uint8_t v___y_499_; 
v_type_496_ = lean_ctor_get(v_p_477_, 0);
lean_inc_ref(v_type_496_);
v_xs_497_ = lean_ctor_get(v_p_477_, 1);
lean_inc(v_xs_497_);
lean_dec_ref_known(v_p_477_, 2);
{
struct lean_results_1 _res = l_Lean_Expr_collectFVars(v_type_496_, v_a_478_, v_a_479_, v_a_480_, v_a_481_, v_a_482_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
lean_dec(v___y_498_);
return l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__1(v_xs_497_, v_a_478_, v_a_479_, v_a_480_, v_a_481_, v_a_482_);
}
else
{
lean_dec(v_xs_497_);
struct lean_results_1 _res = {v___y_498_, v___y_499_};
return _res;
}
}
case 5:
{
lean_object* v_varId_502_; lean_object* v_p_503_; lean_object* v_hId_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; 
v_varId_502_ = lean_ctor_get(v_p_477_, 0);
lean_inc(v_varId_502_);
v_p_503_ = lean_ctor_get(v_p_477_, 1);
lean_inc_ref(v_p_503_);
v_hId_504_ = lean_ctor_get(v_p_477_, 2);
lean_inc(v_hId_504_);
lean_dec_ref_known(v_p_477_, 3);
v___x_505_ = lean_st_ref_take(v_a_478_);
v___x_506_ = l_Lean_CollectFVars_State_add(v___x_505_, v_varId_502_);
v___x_507_ = l_Lean_CollectFVars_State_add(v___x_506_, v_hId_504_);
v___x_508_ = lean_st_ref_put(v_a_478_, v___x_507_);
v_p_477_ = v_p_503_;
goto _start;
}
default: 
{
lean_object* v_e_511_; 
v_e_511_ = lean_ctor_get(v_p_477_, 0);
lean_inc_ref(v_e_511_);
lean_dec_ref(v_p_477_);
return l_Lean_Expr_collectFVars(v_e_511_, v_a_478_, v_a_479_, v_a_480_, v_a_481_, v_a_482_);
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__1(lean_object* v_as_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_){
_start:
{
if (!lean_is_scalar(v_as_514_))
{
lean_object* v_head_523_; lean_object* v_tail_524_; lean_object* v___y_525_; uint8_t v___y_526_; 
v_head_523_ = lean_ctor_get(v_as_514_, 0);
lean_inc(v_head_523_);
v_tail_524_ = lean_ctor_get(v_as_514_, 1);
lean_inc(v_tail_524_);
lean_dec_ref_known(v_as_514_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Match_Pattern_collectFVars(v_head_523_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_);
v___y_525_ = _res.v0;
v___y_526_ = _res.v1;
}
if (v___y_526_ == 0)
{
lean_dec(v___y_525_);
v_as_514_ = v_tail_524_;
goto _start;
}
else
{
lean_dec(v_tail_524_);
struct lean_results_1 _res = {v___y_525_, v___y_526_};
return _res;
}
}
else
{
lean_object* v___x_521_; uint8_t v_tag_522_; 
v___x_521_ = lean_box(0);
v_tag_522_ = 0;
struct lean_results_1 _res = {v___x_521_, v_tag_522_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__1___boxed(lean_object* v_as_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_){
_start:
{
lean_object* v_res_536_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Meta_Match_Pattern_collectFVars_spec__1(v_as_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_, v___y_534_);
v_res_536_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_536_, 0, _res.v0);
}
lean_dec(v___y_534_);
lean_dec_ref(v___y_533_);
lean_dec(v___y_532_);
lean_dec_ref(v___y_531_);
lean_dec(v___y_530_);
return v_res_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Pattern_collectFVars___boxed(lean_object* v_p_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_){
_start:
{
lean_object* v_res_544_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_Pattern_collectFVars(v_p_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, v_a_542_);
v_res_544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_544_, 0, _res.v0);
}
lean_dec(v_a_542_);
lean_dec_ref(v_a_541_);
lean_dec(v_a_540_);
lean_dec_ref(v_a_539_);
lean_dec(v_a_538_);
return v_res_544_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(lean_object* v_e_545_, lean_object* v___y_546_){
_start:
{
uint8_t v___x_548_; 
v___x_548_ = l_Lean_Expr_hasMVar(v_e_545_);
if (v___x_548_ == 0)
{
uint8_t v_tag_549_; 
v_tag_549_ = 0;
struct lean_results_1 _res = {v_e_545_, v_tag_549_};
return _res;
}
else
{
lean_object* v___x_550_; lean_object* v_mctx_551_; lean_object* v___x_552_; lean_object* v_fst_553_; lean_object* v_snd_554_; lean_object* v___x_555_; lean_object* v_cache_556_; lean_object* v_zetaDeltaFVarIds_557_; lean_object* v_postponed_558_; lean_object* v_diag_559_; lean_object* v___x_561_; uint8_t v_isShared_562_; uint8_t v_isSharedCheck_568_; 
v___x_550_ = lean_st_ref_get(v___y_546_);
v_mctx_551_ = lean_ctor_get(v___x_550_, 0);
lean_inc_ref(v_mctx_551_);
lean_dec(v___x_550_);
v___x_552_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_545_, v_mctx_551_);
v_fst_553_ = lean_ctor_get(v___x_552_, 0);
lean_inc(v_fst_553_);
v_snd_554_ = lean_ctor_get(v___x_552_, 1);
lean_inc(v_snd_554_);
lean_dec_ref(v___x_552_);
v___x_555_ = lean_st_ref_take(v___y_546_);
v_cache_556_ = lean_ctor_get(v___x_555_, 1);
v_zetaDeltaFVarIds_557_ = lean_ctor_get(v___x_555_, 2);
v_postponed_558_ = lean_ctor_get(v___x_555_, 3);
v_diag_559_ = lean_ctor_get(v___x_555_, 4);
v_isSharedCheck_568_ = !lean_is_exclusive(v___x_555_);
if (v_isSharedCheck_568_ == 0)
{
lean_object* v_unused_569_; 
v_unused_569_ = lean_ctor_get(v___x_555_, 0);
lean_dec(v_unused_569_);
v___x_561_ = v___x_555_;
v_isShared_562_ = v_isSharedCheck_568_;
goto v_resetjp_560_;
}
else
{
lean_inc(v_diag_559_);
lean_inc(v_postponed_558_);
lean_inc(v_zetaDeltaFVarIds_557_);
lean_inc(v_cache_556_);
lean_dec(v___x_555_);
v___x_561_ = lean_box(0);
v_isShared_562_ = v_isSharedCheck_568_;
goto v_resetjp_560_;
}
v_resetjp_560_:
{
lean_object* v___x_564_; 
if (v_isShared_562_ == 0)
{
lean_ctor_set(v___x_561_, 0, v_snd_554_);
v___x_564_ = v___x_561_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v_snd_554_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v_cache_556_);
lean_ctor_set(v_reuseFailAlloc_567_, 2, v_zetaDeltaFVarIds_557_);
lean_ctor_set(v_reuseFailAlloc_567_, 3, v_postponed_558_);
lean_ctor_set(v_reuseFailAlloc_567_, 4, v_diag_559_);
v___x_564_ = v_reuseFailAlloc_567_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
lean_object* v___x_565_; uint8_t v_tag_566_; 
v___x_565_ = lean_st_ref_put(v___y_546_, v___x_564_);
v_tag_566_ = 0;
struct lean_results_1 _res = {v_fst_553_, v_tag_566_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg___boxed(lean_object* v_e_570_, lean_object* v___y_571_, lean_object* v___y_572_){
_start:
{
lean_object* v_res_573_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(v_e_570_, v___y_571_);
v_res_573_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_573_, 0, _res.v0);
}
lean_dec(v___y_571_);
return v_res_573_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0(lean_object* v_e_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(v_e_574_, v___y_576_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___boxed(lean_object* v_e_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_){
_start:
{
lean_object* v_res_588_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0(v_e_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_);
v_res_588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_588_, 0, _res.v0);
}
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec_ref(v___y_583_);
return v_res_588_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__1(lean_object* v_x_589_, lean_object* v_x_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_){
_start:
{
if (!lean_is_scalar(v_x_589_))
{
lean_object* v_head_598_; lean_object* v_tail_599_; lean_object* v___x_601_; uint8_t v_isShared_602_; uint8_t v_isSharedCheck_610_; 
v_head_598_ = lean_ctor_get(v_x_589_, 0);
v_tail_599_ = lean_ctor_get(v_x_589_, 1);
v_isSharedCheck_610_ = !lean_is_exclusive(v_x_589_);
if (v_isSharedCheck_610_ == 0)
{
v___x_601_ = v_x_589_;
v_isShared_602_ = v_isSharedCheck_610_;
goto v_resetjp_600_;
}
else
{
lean_inc(v_tail_599_);
lean_inc(v_head_598_);
lean_dec(v_x_589_);
v___x_601_ = lean_box(0);
v_isShared_602_ = v_isSharedCheck_610_;
goto v_resetjp_600_;
}
v_resetjp_600_:
{
lean_object* v___y_603_; uint8_t v___y_604_; lean_object* v___x_606_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(v_head_598_, v___y_592_);
v___y_603_ = _res.v0;
v___y_604_ = _res.v1;
}
if (v_isShared_602_ == 0)
{
lean_ctor_set(v___x_601_, 1, v_x_590_);
lean_ctor_set(v___x_601_, 0, v___y_603_);
v___x_606_ = v___x_601_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_609_; 
v_reuseFailAlloc_609_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_609_, 0, v___y_603_);
lean_ctor_set(v_reuseFailAlloc_609_, 1, v_x_590_);
v___x_606_ = v_reuseFailAlloc_609_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
v_x_589_ = v_tail_599_;
v_x_590_ = v___x_606_;
goto _start;
}
}
}
else
{
lean_object* v___x_596_; uint8_t v_tag_597_; 
v___x_596_ = l_List_reverse___redArg(v_x_590_);
v_tag_597_ = 0;
struct lean_results_1 _res = {v___x_596_, v_tag_597_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__1___boxed(lean_object* v_x_611_, lean_object* v_x_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
lean_object* v_res_618_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__1(v_x_611_, v_x_612_, v___y_613_, v___y_614_, v___y_615_, v___y_616_);
v_res_618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_618_, 0, _res.v0);
}
lean_dec(v___y_616_);
lean_dec_ref(v___y_615_);
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
return v_res_618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_instantiatePatternMVars(lean_object* v_x_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_){
_start:
{
switch(lean_ptr_tag(v_x_619_))
{
case 0:
{
lean_object* v_e_625_; lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_636_; 
v_e_625_ = lean_ctor_get(v_x_619_, 0);
v_isSharedCheck_636_ = !lean_is_exclusive(v_x_619_);
if (v_isSharedCheck_636_ == 0)
{
v___x_627_ = v_x_619_;
v_isShared_628_ = v_isSharedCheck_636_;
goto v_resetjp_626_;
}
else
{
lean_inc(v_e_625_);
lean_dec(v_x_619_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_636_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
lean_object* v___y_629_; uint8_t v___y_630_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(v_e_625_, v_a_621_);
v___y_629_ = _res.v0;
v___y_630_ = _res.v1;
}
if (v___y_630_ == 0)
{
lean_object* v___x_632_; 
if (v_isShared_628_ == 0)
{
lean_ctor_set(v___x_627_, 0, v___y_629_);
v___x_632_ = v___x_627_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v___y_629_);
v___x_632_ = v_reuseFailAlloc_634_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
uint8_t v_tag_633_; 
v_tag_633_ = 0;
struct lean_results_1 _res = {v___x_632_, v_tag_633_};
return _res;
}
}
else
{
uint8_t v_tag_635_; 
lean_del_object(v___x_627_);
v_tag_635_ = 1;
struct lean_results_1 _res = {v___y_629_, v_tag_635_};
return _res;
}
}
}
case 3:
{
lean_object* v_e_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_648_; 
v_e_637_ = lean_ctor_get(v_x_619_, 0);
v_isSharedCheck_648_ = !lean_is_exclusive(v_x_619_);
if (v_isSharedCheck_648_ == 0)
{
v___x_639_ = v_x_619_;
v_isShared_640_ = v_isSharedCheck_648_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_e_637_);
lean_dec(v_x_619_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_648_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___y_641_; uint8_t v___y_642_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(v_e_637_, v_a_621_);
v___y_641_ = _res.v0;
v___y_642_ = _res.v1;
}
if (v___y_642_ == 0)
{
lean_object* v___x_644_; 
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 0, v___y_641_);
v___x_644_ = v___x_639_;
goto v_reusejp_643_;
}
else
{
lean_object* v_reuseFailAlloc_646_; 
v_reuseFailAlloc_646_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_646_, 0, v___y_641_);
v___x_644_ = v_reuseFailAlloc_646_;
goto v_reusejp_643_;
}
v_reusejp_643_:
{
uint8_t v_tag_645_; 
v_tag_645_ = 0;
struct lean_results_1 _res = {v___x_644_, v_tag_645_};
return _res;
}
}
else
{
uint8_t v_tag_647_; 
lean_del_object(v___x_639_);
v_tag_647_ = 1;
struct lean_results_1 _res = {v___y_641_, v_tag_647_};
return _res;
}
}
}
case 2:
{
lean_object* v_ctorName_649_; lean_object* v_us_650_; lean_object* v_params_651_; lean_object* v_fields_652_; lean_object* v___x_654_; uint8_t v_isShared_655_; uint8_t v_isSharedCheck_667_; 
v_ctorName_649_ = lean_ctor_get(v_x_619_, 0);
v_us_650_ = lean_ctor_get(v_x_619_, 1);
v_params_651_ = lean_ctor_get(v_x_619_, 2);
v_fields_652_ = lean_ctor_get(v_x_619_, 3);
v_isSharedCheck_667_ = !lean_is_exclusive(v_x_619_);
if (v_isSharedCheck_667_ == 0)
{
v___x_654_ = v_x_619_;
v_isShared_655_ = v_isSharedCheck_667_;
goto v_resetjp_653_;
}
else
{
lean_inc(v_fields_652_);
lean_inc(v_params_651_);
lean_inc(v_us_650_);
lean_inc(v_ctorName_649_);
lean_dec(v_x_619_);
v___x_654_ = lean_box(0);
v_isShared_655_ = v_isSharedCheck_667_;
goto v_resetjp_653_;
}
v_resetjp_653_:
{
lean_object* v___x_656_; lean_object* v___y_657_; uint8_t v___y_658_; 
v___x_656_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__1(v_params_651_, v___x_656_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
v___y_657_ = _res.v0;
v___y_658_ = _res.v1;
}
if (v___y_658_ == 0)
{
lean_object* v___y_659_; uint8_t v___y_660_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__2(v_fields_652_, v___x_656_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
v___y_659_ = _res.v0;
v___y_660_ = _res.v1;
}
if (v___y_660_ == 0)
{
lean_object* v___x_662_; 
if (v_isShared_655_ == 0)
{
lean_ctor_set(v___x_654_, 3, v___y_659_);
lean_ctor_set(v___x_654_, 2, v___y_657_);
v___x_662_ = v___x_654_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v_ctorName_649_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v_us_650_);
lean_ctor_set(v_reuseFailAlloc_664_, 2, v___y_657_);
lean_ctor_set(v_reuseFailAlloc_664_, 3, v___y_659_);
v___x_662_ = v_reuseFailAlloc_664_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
uint8_t v_tag_663_; 
v_tag_663_ = 0;
struct lean_results_1 _res = {v___x_662_, v_tag_663_};
return _res;
}
}
else
{
uint8_t v_tag_665_; 
lean_dec(v___y_657_);
lean_del_object(v___x_654_);
lean_dec(v_us_650_);
lean_dec(v_ctorName_649_);
v_tag_665_ = 1;
struct lean_results_1 _res = {v___y_659_, v_tag_665_};
return _res;
}
}
else
{
uint8_t v_tag_666_; 
lean_del_object(v___x_654_);
lean_dec(v_fields_652_);
lean_dec(v_us_650_);
lean_dec(v_ctorName_649_);
v_tag_666_ = 1;
struct lean_results_1 _res = {v___y_657_, v_tag_666_};
return _res;
}
}
}
case 5:
{
lean_object* v_varId_668_; lean_object* v_p_669_; lean_object* v_hId_670_; lean_object* v___x_672_; uint8_t v_isShared_673_; uint8_t v_isSharedCheck_680_; 
v_varId_668_ = lean_ctor_get(v_x_619_, 0);
v_p_669_ = lean_ctor_get(v_x_619_, 1);
v_hId_670_ = lean_ctor_get(v_x_619_, 2);
v_isSharedCheck_680_ = !lean_is_exclusive(v_x_619_);
if (v_isSharedCheck_680_ == 0)
{
v___x_672_ = v_x_619_;
v_isShared_673_ = v_isSharedCheck_680_;
goto v_resetjp_671_;
}
else
{
lean_inc(v_hId_670_);
lean_inc(v_p_669_);
lean_inc(v_varId_668_);
lean_dec(v_x_619_);
v___x_672_ = lean_box(0);
v_isShared_673_ = v_isSharedCheck_680_;
goto v_resetjp_671_;
}
v_resetjp_671_:
{
lean_object* v___y_674_; uint8_t v___y_675_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_instantiatePatternMVars(v_p_669_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
v___y_674_ = _res.v0;
v___y_675_ = _res.v1;
}
if (v___y_675_ == 0)
{
lean_object* v___x_677_; 
if (v_isShared_673_ == 0)
{
lean_ctor_set(v___x_672_, 1, v___y_674_);
v___x_677_ = v___x_672_;
goto v_reusejp_676_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_varId_668_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v___y_674_);
lean_ctor_set(v_reuseFailAlloc_679_, 2, v_hId_670_);
v___x_677_ = v_reuseFailAlloc_679_;
goto v_reusejp_676_;
}
v_reusejp_676_:
{
uint8_t v_tag_678_; 
v_tag_678_ = 0;
struct lean_results_1 _res = {v___x_677_, v_tag_678_};
return _res;
}
}
else
{
lean_del_object(v___x_672_);
lean_dec(v_hId_670_);
lean_dec(v_varId_668_);
struct lean_results_1 _res = {v___y_674_, v___y_675_};
return _res;
}
}
}
case 4:
{
lean_object* v_type_681_; lean_object* v_xs_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_697_; 
v_type_681_ = lean_ctor_get(v_x_619_, 0);
v_xs_682_ = lean_ctor_get(v_x_619_, 1);
v_isSharedCheck_697_ = !lean_is_exclusive(v_x_619_);
if (v_isSharedCheck_697_ == 0)
{
v___x_684_ = v_x_619_;
v_isShared_685_ = v_isSharedCheck_697_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_xs_682_);
lean_inc(v_type_681_);
lean_dec(v_x_619_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_697_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
lean_object* v___y_686_; uint8_t v___y_687_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(v_type_681_, v_a_621_);
v___y_686_ = _res.v0;
v___y_687_ = _res.v1;
}
if (v___y_687_ == 0)
{
lean_object* v___x_688_; lean_object* v___y_689_; uint8_t v___y_690_; 
v___x_688_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__2(v_xs_682_, v___x_688_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
v___y_689_ = _res.v0;
v___y_690_ = _res.v1;
}
if (v___y_690_ == 0)
{
lean_object* v___x_692_; 
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 1, v___y_689_);
lean_ctor_set(v___x_684_, 0, v___y_686_);
v___x_692_ = v___x_684_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_694_; 
v_reuseFailAlloc_694_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_694_, 0, v___y_686_);
lean_ctor_set(v_reuseFailAlloc_694_, 1, v___y_689_);
v___x_692_ = v_reuseFailAlloc_694_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
uint8_t v_tag_693_; 
v_tag_693_ = 0;
struct lean_results_1 _res = {v___x_692_, v_tag_693_};
return _res;
}
}
else
{
uint8_t v_tag_695_; 
lean_dec(v___y_686_);
lean_del_object(v___x_684_);
v_tag_695_ = 1;
struct lean_results_1 _res = {v___y_689_, v_tag_695_};
return _res;
}
}
else
{
uint8_t v_tag_696_; 
lean_del_object(v___x_684_);
lean_dec(v_xs_682_);
v_tag_696_ = 1;
struct lean_results_1 _res = {v___y_686_, v_tag_696_};
return _res;
}
}
}
default: 
{
uint8_t v_tag_698_; 
v_tag_698_ = 0;
struct lean_results_1 _res = {v_x_619_, v_tag_698_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__2(lean_object* v_x_699_, lean_object* v_x_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_){
_start:
{
if (!lean_is_scalar(v_x_699_))
{
lean_object* v_head_708_; lean_object* v_tail_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_721_; 
v_head_708_ = lean_ctor_get(v_x_699_, 0);
v_tail_709_ = lean_ctor_get(v_x_699_, 1);
v_isSharedCheck_721_ = !lean_is_exclusive(v_x_699_);
if (v_isSharedCheck_721_ == 0)
{
v___x_711_ = v_x_699_;
v_isShared_712_ = v_isSharedCheck_721_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_tail_709_);
lean_inc(v_head_708_);
lean_dec(v_x_699_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_721_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v___y_713_; uint8_t v___y_714_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_instantiatePatternMVars(v_head_708_, v___y_701_, v___y_702_, v___y_703_, v___y_704_);
v___y_713_ = _res.v0;
v___y_714_ = _res.v1;
}
if (v___y_714_ == 0)
{
lean_object* v___x_716_; 
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 1, v_x_700_);
lean_ctor_set(v___x_711_, 0, v___y_713_);
v___x_716_ = v___x_711_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_719_; 
v_reuseFailAlloc_719_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_719_, 0, v___y_713_);
lean_ctor_set(v_reuseFailAlloc_719_, 1, v_x_700_);
v___x_716_ = v_reuseFailAlloc_719_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
v_x_699_ = v_tail_709_;
v_x_700_ = v___x_716_;
goto _start;
}
}
else
{
uint8_t v_tag_720_; 
lean_del_object(v___x_711_);
lean_dec(v_tail_709_);
lean_dec(v_x_700_);
v_tag_720_ = 1;
struct lean_results_1 _res = {v___y_713_, v_tag_720_};
return _res;
}
}
}
else
{
lean_object* v___x_706_; uint8_t v_tag_707_; 
v___x_706_ = l_List_reverse___redArg(v_x_700_);
v_tag_707_ = 0;
struct lean_results_1 _res = {v___x_706_, v_tag_707_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__2___boxed(lean_object* v_x_722_, lean_object* v_x_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
lean_object* v_res_729_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__2(v_x_722_, v_x_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v_res_729_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_729_, 0, _res.v0);
}
lean_dec(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec(v___y_725_);
lean_dec_ref(v___y_724_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instantiatePatternMVars___boxed(lean_object* v_x_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_){
_start:
{
lean_object* v_res_736_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_instantiatePatternMVars(v_x_730_, v_a_731_, v_a_732_, v_a_733_, v_a_734_);
v_res_736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_736_, 0, _res.v0);
}
lean_dec(v_a_734_);
lean_dec_ref(v_a_733_);
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
return v_res_736_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__0(lean_object* v_as_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_){
_start:
{
if (!lean_is_scalar(v_as_742_))
{
lean_object* v_head_751_; lean_object* v_tail_752_; lean_object* v___y_753_; uint8_t v___y_754_; 
v_head_751_ = lean_ctor_get(v_as_742_, 0);
lean_inc(v_head_751_);
v_tail_752_ = lean_ctor_get(v_as_742_, 1);
lean_inc(v_tail_752_);
lean_dec_ref_known(v_as_742_, 2);
{
struct lean_results_1 _res = l_Lean_LocalDecl_collectFVars(v_head_751_, v___y_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_);
v___y_753_ = _res.v0;
v___y_754_ = _res.v1;
}
if (v___y_754_ == 0)
{
lean_dec(v___y_753_);
v_as_742_ = v_tail_752_;
goto _start;
}
else
{
lean_dec(v_tail_752_);
struct lean_results_1 _res = {v___y_753_, v___y_754_};
return _res;
}
}
else
{
lean_object* v___x_749_; uint8_t v_tag_750_; 
v___x_749_ = lean_box(0);
v_tag_750_ = 0;
struct lean_results_1 _res = {v___x_749_, v_tag_750_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__0___boxed(lean_object* v_as_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
lean_object* v_res_764_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__0(v_as_757_, v___y_758_, v___y_759_, v___y_760_, v___y_761_, v___y_762_);
v_res_764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_764_, 0, _res.v0);
}
lean_dec(v___y_762_);
lean_dec_ref(v___y_761_);
lean_dec(v___y_760_);
lean_dec_ref(v___y_759_);
lean_dec(v___y_758_);
return v_res_764_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__1(lean_object* v_as_765_, lean_object* v___y_766_, lean_object* v___y_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_){
_start:
{
if (!lean_is_scalar(v_as_765_))
{
lean_object* v_head_774_; lean_object* v_tail_775_; lean_object* v___y_776_; uint8_t v___y_777_; 
v_head_774_ = lean_ctor_get(v_as_765_, 0);
lean_inc(v_head_774_);
v_tail_775_ = lean_ctor_get(v_as_765_, 1);
lean_inc(v_tail_775_);
lean_dec_ref_known(v_as_765_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Match_Pattern_collectFVars(v_head_774_, v___y_766_, v___y_767_, v___y_768_, v___y_769_, v___y_770_);
v___y_776_ = _res.v0;
v___y_777_ = _res.v1;
}
if (v___y_777_ == 0)
{
lean_dec(v___y_776_);
v_as_765_ = v_tail_775_;
goto _start;
}
else
{
lean_dec(v_tail_775_);
struct lean_results_1 _res = {v___y_776_, v___y_777_};
return _res;
}
}
else
{
lean_object* v___x_772_; uint8_t v_tag_773_; 
v___x_772_ = lean_box(0);
v_tag_773_ = 0;
struct lean_results_1 _res = {v___x_772_, v_tag_773_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__1___boxed(lean_object* v_as_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_, lean_object* v___y_785_, lean_object* v___y_786_){
_start:
{
lean_object* v_res_787_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__1(v_as_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_, v___y_785_);
v_res_787_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_787_, 0, _res.v0);
}
lean_dec(v___y_785_);
lean_dec_ref(v___y_784_);
lean_dec(v___y_783_);
lean_dec_ref(v___y_782_);
lean_dec(v___y_781_);
return v_res_787_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_AltLHS_collectFVars(lean_object* v_altLHS_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_){
_start:
{
lean_object* v_fvarDecls_795_; lean_object* v_patterns_796_; lean_object* v___y_797_; uint8_t v___y_798_; 
v_fvarDecls_795_ = lean_ctor_get(v_altLHS_788_, 1);
lean_inc(v_fvarDecls_795_);
v_patterns_796_ = lean_ctor_get(v_altLHS_788_, 2);
lean_inc(v_patterns_796_);
lean_dec_ref(v_altLHS_788_);
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__0(v_fvarDecls_795_, v_a_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_);
v___y_797_ = _res.v0;
v___y_798_ = _res.v1;
}
if (v___y_798_ == 0)
{
lean_dec(v___y_797_);
return l_List_forM___at___00Lean_Meta_Match_AltLHS_collectFVars_spec__1(v_patterns_796_, v_a_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_);
}
else
{
lean_dec(v_patterns_796_);
struct lean_results_1 _res = {v___y_797_, v___y_798_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_AltLHS_collectFVars___boxed(lean_object* v_altLHS_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_){
_start:
{
lean_object* v_res_808_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_AltLHS_collectFVars(v_altLHS_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_);
v_res_808_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_808_, 0, _res.v0);
}
lean_dec(v_a_806_);
lean_dec_ref(v_a_805_);
lean_dec(v_a_804_);
lean_dec_ref(v_a_803_);
lean_dec(v_a_802_);
return v_res_808_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0___redArg(lean_object* v_localDecl_809_, lean_object* v___y_810_){
_start:
{
if (lean_ptr_tag(v_localDecl_809_) == 0)
{
lean_object* v_index_812_; lean_object* v_fvarId_813_; lean_object* v_userName_814_; lean_object* v_type_815_; uint8_t v_bi_816_; uint8_t v_kind_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_827_; 
v_index_812_ = lean_ctor_get(v_localDecl_809_, 0);
v_fvarId_813_ = lean_ctor_get(v_localDecl_809_, 1);
v_userName_814_ = lean_ctor_get(v_localDecl_809_, 2);
v_type_815_ = lean_ctor_get(v_localDecl_809_, 3);
v_bi_816_ = lean_ctor_get_uint8(v_localDecl_809_, sizeof(void*)*4);
v_kind_817_ = lean_ctor_get_uint8(v_localDecl_809_, sizeof(void*)*4 + 1);
v_isSharedCheck_827_ = !lean_is_exclusive(v_localDecl_809_);
if (v_isSharedCheck_827_ == 0)
{
v___x_819_ = v_localDecl_809_;
v_isShared_820_ = v_isSharedCheck_827_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_type_815_);
lean_inc(v_userName_814_);
lean_inc(v_fvarId_813_);
lean_inc(v_index_812_);
lean_dec(v_localDecl_809_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_827_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
lean_object* v___y_821_; uint8_t v___y_822_; lean_object* v___x_824_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(v_type_815_, v___y_810_);
v___y_821_ = _res.v0;
v___y_822_ = _res.v1;
}
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 3, v___y_821_);
v___x_824_ = v___x_819_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v_index_812_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v_fvarId_813_);
lean_ctor_set(v_reuseFailAlloc_826_, 2, v_userName_814_);
lean_ctor_set(v_reuseFailAlloc_826_, 3, v___y_821_);
lean_ctor_set_uint8(v_reuseFailAlloc_826_, sizeof(void*)*4, v_bi_816_);
lean_ctor_set_uint8(v_reuseFailAlloc_826_, sizeof(void*)*4 + 1, v_kind_817_);
v___x_824_ = v_reuseFailAlloc_826_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
uint8_t v_tag_825_; 
v_tag_825_ = 0;
struct lean_results_1 _res = {v___x_824_, v_tag_825_};
return _res;
}
}
}
else
{
lean_object* v_index_828_; lean_object* v_fvarId_829_; lean_object* v_userName_830_; lean_object* v_type_831_; lean_object* v_value_832_; uint8_t v_nondep_833_; uint8_t v_kind_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_846_; 
v_index_828_ = lean_ctor_get(v_localDecl_809_, 0);
v_fvarId_829_ = lean_ctor_get(v_localDecl_809_, 1);
v_userName_830_ = lean_ctor_get(v_localDecl_809_, 2);
v_type_831_ = lean_ctor_get(v_localDecl_809_, 3);
v_value_832_ = lean_ctor_get(v_localDecl_809_, 4);
v_nondep_833_ = lean_ctor_get_uint8(v_localDecl_809_, sizeof(void*)*5);
v_kind_834_ = lean_ctor_get_uint8(v_localDecl_809_, sizeof(void*)*5 + 1);
v_isSharedCheck_846_ = !lean_is_exclusive(v_localDecl_809_);
if (v_isSharedCheck_846_ == 0)
{
v___x_836_ = v_localDecl_809_;
v_isShared_837_ = v_isSharedCheck_846_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_value_832_);
lean_inc(v_type_831_);
lean_inc(v_userName_830_);
lean_inc(v_fvarId_829_);
lean_inc(v_index_828_);
lean_dec(v_localDecl_809_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_846_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v___y_838_; uint8_t v___y_839_; lean_object* v___y_840_; uint8_t v___y_841_; lean_object* v___x_843_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(v_type_831_, v___y_810_);
v___y_838_ = _res.v0;
v___y_839_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Match_instantiatePatternMVars_spec__0___redArg(v_value_832_, v___y_810_);
v___y_840_ = _res.v0;
v___y_841_ = _res.v1;
}
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 4, v___y_840_);
lean_ctor_set(v___x_836_, 3, v___y_838_);
v___x_843_ = v___x_836_;
goto v_reusejp_842_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(1, 5, 2);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_index_828_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v_fvarId_829_);
lean_ctor_set(v_reuseFailAlloc_845_, 2, v_userName_830_);
lean_ctor_set(v_reuseFailAlloc_845_, 3, v___y_838_);
lean_ctor_set(v_reuseFailAlloc_845_, 4, v___y_840_);
lean_ctor_set_uint8(v_reuseFailAlloc_845_, sizeof(void*)*5, v_nondep_833_);
lean_ctor_set_uint8(v_reuseFailAlloc_845_, sizeof(void*)*5 + 1, v_kind_834_);
v___x_843_ = v_reuseFailAlloc_845_;
goto v_reusejp_842_;
}
v_reusejp_842_:
{
uint8_t v_tag_844_; 
v_tag_844_ = 0;
struct lean_results_1 _res = {v___x_843_, v_tag_844_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0___redArg___boxed(lean_object* v_localDecl_847_, lean_object* v___y_848_, lean_object* v___y_849_){
_start:
{
lean_object* v_res_850_; 
{
struct lean_results_1 _res = l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0___redArg(v_localDecl_847_, v___y_848_);
v_res_850_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_850_, 0, _res.v0);
}
lean_dec(v___y_848_);
return v_res_850_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__1(lean_object* v_x_851_, lean_object* v_x_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
if (!lean_is_scalar(v_x_851_))
{
lean_object* v_head_860_; lean_object* v_tail_861_; lean_object* v___x_863_; uint8_t v_isShared_864_; uint8_t v_isSharedCheck_873_; 
v_head_860_ = lean_ctor_get(v_x_851_, 0);
v_tail_861_ = lean_ctor_get(v_x_851_, 1);
v_isSharedCheck_873_ = !lean_is_exclusive(v_x_851_);
if (v_isSharedCheck_873_ == 0)
{
v___x_863_ = v_x_851_;
v_isShared_864_ = v_isSharedCheck_873_;
goto v_resetjp_862_;
}
else
{
lean_inc(v_tail_861_);
lean_inc(v_head_860_);
lean_dec(v_x_851_);
v___x_863_ = lean_box(0);
v_isShared_864_ = v_isSharedCheck_873_;
goto v_resetjp_862_;
}
v_resetjp_862_:
{
lean_object* v___y_865_; uint8_t v___y_866_; 
{
struct lean_results_1 _res = l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0___redArg(v_head_860_, v___y_854_);
v___y_865_ = _res.v0;
v___y_866_ = _res.v1;
}
if (v___y_866_ == 0)
{
lean_object* v___x_868_; 
if (v_isShared_864_ == 0)
{
lean_ctor_set(v___x_863_, 1, v_x_852_);
lean_ctor_set(v___x_863_, 0, v___y_865_);
v___x_868_ = v___x_863_;
goto v_reusejp_867_;
}
else
{
lean_object* v_reuseFailAlloc_871_; 
v_reuseFailAlloc_871_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_871_, 0, v___y_865_);
lean_ctor_set(v_reuseFailAlloc_871_, 1, v_x_852_);
v___x_868_ = v_reuseFailAlloc_871_;
goto v_reusejp_867_;
}
v_reusejp_867_:
{
v_x_851_ = v_tail_861_;
v_x_852_ = v___x_868_;
goto _start;
}
}
else
{
uint8_t v_tag_872_; 
lean_del_object(v___x_863_);
lean_dec(v_tail_861_);
lean_dec(v_x_852_);
v_tag_872_ = 1;
struct lean_results_1 _res = {v___y_865_, v_tag_872_};
return _res;
}
}
}
else
{
lean_object* v___x_858_; uint8_t v_tag_859_; 
v___x_858_ = l_List_reverse___redArg(v_x_852_);
v_tag_859_ = 0;
struct lean_results_1 _res = {v___x_858_, v_tag_859_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__1___boxed(lean_object* v_x_874_, lean_object* v_x_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_){
_start:
{
lean_object* v_res_881_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__1(v_x_874_, v_x_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_);
v_res_881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_881_, 0, _res.v0);
}
lean_dec(v___y_879_);
lean_dec_ref(v___y_878_);
lean_dec(v___y_877_);
lean_dec_ref(v___y_876_);
return v_res_881_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_instantiateAltLHSMVars(lean_object* v_altLHS_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_){
_start:
{
lean_object* v_ref_888_; lean_object* v_fvarDecls_889_; lean_object* v_patterns_890_; lean_object* v___x_892_; uint8_t v_isShared_893_; uint8_t v_isSharedCheck_905_; 
v_ref_888_ = lean_ctor_get(v_altLHS_882_, 0);
v_fvarDecls_889_ = lean_ctor_get(v_altLHS_882_, 1);
v_patterns_890_ = lean_ctor_get(v_altLHS_882_, 2);
v_isSharedCheck_905_ = !lean_is_exclusive(v_altLHS_882_);
if (v_isSharedCheck_905_ == 0)
{
v___x_892_ = v_altLHS_882_;
v_isShared_893_ = v_isSharedCheck_905_;
goto v_resetjp_891_;
}
else
{
lean_inc(v_patterns_890_);
lean_inc(v_fvarDecls_889_);
lean_inc(v_ref_888_);
lean_dec(v_altLHS_882_);
v___x_892_ = lean_box(0);
v_isShared_893_ = v_isSharedCheck_905_;
goto v_resetjp_891_;
}
v_resetjp_891_:
{
lean_object* v___x_894_; lean_object* v___y_895_; uint8_t v___y_896_; 
v___x_894_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__1(v_fvarDecls_889_, v___x_894_, v_a_883_, v_a_884_, v_a_885_, v_a_886_);
v___y_895_ = _res.v0;
v___y_896_ = _res.v1;
}
if (v___y_896_ == 0)
{
lean_object* v___y_897_; uint8_t v___y_898_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_instantiatePatternMVars_spec__2(v_patterns_890_, v___x_894_, v_a_883_, v_a_884_, v_a_885_, v_a_886_);
v___y_897_ = _res.v0;
v___y_898_ = _res.v1;
}
if (v___y_898_ == 0)
{
lean_object* v___x_900_; 
if (v_isShared_893_ == 0)
{
lean_ctor_set(v___x_892_, 2, v___y_897_);
lean_ctor_set(v___x_892_, 1, v___y_895_);
v___x_900_ = v___x_892_;
goto v_reusejp_899_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v_ref_888_);
lean_ctor_set(v_reuseFailAlloc_902_, 1, v___y_895_);
lean_ctor_set(v_reuseFailAlloc_902_, 2, v___y_897_);
v___x_900_ = v_reuseFailAlloc_902_;
goto v_reusejp_899_;
}
v_reusejp_899_:
{
uint8_t v_tag_901_; 
v_tag_901_ = 0;
struct lean_results_1 _res = {v___x_900_, v_tag_901_};
return _res;
}
}
else
{
uint8_t v_tag_903_; 
lean_dec(v___y_895_);
lean_del_object(v___x_892_);
lean_dec(v_ref_888_);
v_tag_903_ = 1;
struct lean_results_1 _res = {v___y_897_, v_tag_903_};
return _res;
}
}
else
{
uint8_t v_tag_904_; 
lean_del_object(v___x_892_);
lean_dec(v_patterns_890_);
lean_dec(v_ref_888_);
v_tag_904_ = 1;
struct lean_results_1 _res = {v___y_895_, v_tag_904_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_instantiateAltLHSMVars___boxed(lean_object* v_altLHS_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_){
_start:
{
lean_object* v_res_912_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_instantiateAltLHSMVars(v_altLHS_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_);
v_res_912_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_912_, 0, _res.v0);
}
lean_dec(v_a_910_);
lean_dec_ref(v_a_909_);
lean_dec(v_a_908_);
lean_dec_ref(v_a_907_);
return v_res_912_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0(lean_object* v_localDecl_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_, lean_object* v___y_917_){
_start:
{
return l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0___redArg(v_localDecl_913_, v___y_915_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0___boxed(lean_object* v_localDecl_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_){
_start:
{
lean_object* v_res_927_; 
{
struct lean_results_1 _res = l_Lean_instantiateLocalDeclMVars___at___00Lean_Meta_Match_instantiateAltLHSMVars_spec__0(v_localDecl_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_);
v_res_927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_927_, 0, _res.v0);
}
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec(v___y_923_);
lean_dec_ref(v___y_922_);
return v_res_927_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedAlt_default___closed__1(void){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_930_ = ((lean_object*)(l_Lean_Meta_Match_instInhabitedAlt_default___closed__0));
v___x_931_ = lean_box(0);
v___x_932_ = lean_obj_once(&l_Lean_Meta_Match_instInhabitedPattern_default___closed__2, &l_Lean_Meta_Match_instInhabitedPattern_default___closed__2_once, _init_l_Lean_Meta_Match_instInhabitedPattern_default___closed__2);
v___x_933_ = lean_unsigned_to_nat(0u);
v___x_934_ = lean_box(0);
v___x_935_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_935_, 0, v___x_934_);
lean_ctor_set(v___x_935_, 1, v___x_933_);
lean_ctor_set(v___x_935_, 2, v___x_932_);
lean_ctor_set(v___x_935_, 3, v___x_931_);
lean_ctor_set(v___x_935_, 4, v___x_931_);
lean_ctor_set(v___x_935_, 5, v___x_931_);
lean_ctor_set(v___x_935_, 6, v___x_930_);
return v___x_935_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedAlt_default(void){
_start:
{
lean_object* v___x_936_; 
v___x_936_ = lean_obj_once(&l_Lean_Meta_Match_instInhabitedAlt_default___closed__1, &l_Lean_Meta_Match_instInhabitedAlt_default___closed__1_once, _init_l_Lean_Meta_Match_instInhabitedAlt_default___closed__1);
return v___x_936_;
}
}
static lean_object* _init_l_Lean_Meta_Match_instInhabitedAlt(void){
_start:
{
lean_object* v___x_937_; 
v___x_937_ = l_Lean_Meta_Match_instInhabitedAlt_default;
return v___x_937_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_Meta_Match_Alt_toMessageData_spec__2(lean_object* v_msgData_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_){
_start:
{
lean_object* v___x_944_; lean_object* v_env_945_; uint8_t v___x_946_; lean_object* v_env_947_; lean_object* v___x_948_; lean_object* v_toCold_949_; lean_object* v_mctx_950_; lean_object* v_lctx_951_; lean_object* v_options_952_; lean_object* v___x_953_; lean_object* v___x_954_; uint8_t v_tag_955_; 
v___x_944_ = lean_st_ref_get(v___y_942_);
v_env_945_ = lean_ctor_get(v___x_944_, 0);
lean_inc_ref(v_env_945_);
lean_dec(v___x_944_);
v___x_946_ = 0;
v_env_947_ = l_Lean_Environment_setRecordingDeps(v_env_945_, v___x_946_);
v___x_948_ = lean_st_ref_get(v___y_940_);
v_toCold_949_ = lean_ctor_get(v___y_941_, 0);
v_mctx_950_ = lean_ctor_get(v___x_948_, 0);
lean_inc_ref(v_mctx_950_);
lean_dec(v___x_948_);
v_lctx_951_ = lean_ctor_get(v___y_939_, 2);
v_options_952_ = lean_ctor_get(v_toCold_949_, 2);
lean_inc_ref(v_options_952_);
lean_inc_ref(v_lctx_951_);
v___x_953_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_953_, 0, v_env_947_);
lean_ctor_set(v___x_953_, 1, v_mctx_950_);
lean_ctor_set(v___x_953_, 2, v_lctx_951_);
lean_ctor_set(v___x_953_, 3, v_options_952_);
v___x_954_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_954_, 0, v___x_953_);
lean_ctor_set(v___x_954_, 1, v_msgData_938_);
v_tag_955_ = 0;
struct lean_results_1 _res = {v___x_954_, v_tag_955_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_Meta_Match_Alt_toMessageData_spec__2___boxed(lean_object* v_msgData_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_){
_start:
{
lean_object* v_res_962_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Match_Alt_toMessageData_spec__2(v_msgData_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_);
v_res_962_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_962_, 0, _res.v0);
}
lean_dec(v___y_960_);
lean_dec_ref(v___y_959_);
lean_dec(v___y_958_);
lean_dec_ref(v___y_957_);
return v_res_962_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3___redArg(lean_object* v_decls_963_, lean_object* v_x_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_, lean_object* v___y_968_){
_start:
{
lean_object* v___y_970_; uint8_t v___y_971_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withExistingLocalDeclsImp(lean_box(0), v_decls_963_, v_x_964_, v___y_965_, v___y_966_, v___y_967_, v___y_968_);
v___y_970_ = _res.v0;
v___y_971_ = _res.v1;
}
if (v___y_971_ == 0)
{
uint8_t v_tag_972_; 
v_tag_972_ = 0;
struct lean_results_1 _res = {v___y_970_, v_tag_972_};
return _res;
}
else
{
uint8_t v_tag_973_; 
v_tag_973_ = 1;
struct lean_results_1 _res = {v___y_970_, v_tag_973_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3___redArg___boxed(lean_object* v_decls_974_, lean_object* v_x_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_, lean_object* v___y_980_){
_start:
{
lean_object* v_res_981_; 
{
struct lean_results_1 _res = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3___redArg(v_decls_974_, v_x_975_, v___y_976_, v___y_977_, v___y_978_, v___y_979_);
v_res_981_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_981_, 0, _res.v0);
}
lean_dec(v___y_979_);
lean_dec_ref(v___y_978_);
lean_dec(v___y_977_);
lean_dec_ref(v___y_976_);
return v_res_981_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3(lean_object* v_00_u03b1_982_, lean_object* v_decls_983_, lean_object* v_x_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_){
_start:
{
return l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3___redArg(v_decls_983_, v_x_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3___boxed(lean_object* v_00_u03b1_992_, lean_object* v_decls_993_, lean_object* v_x_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_){
_start:
{
lean_object* v_res_1000_; 
{
struct lean_results_1 _res = l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3(v_00_u03b1_992_, v_decls_993_, v_x_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
v_res_1000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1000_, 0, _res.v0);
}
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec_ref(v___y_995_);
return v_res_1000_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1002_; lean_object* v___x_1003_; 
v___x_1002_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__0));
v___x_1003_ = l_Lean_stringToMessageData(v___x_1002_);
return v___x_1003_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_1005_; lean_object* v___x_1006_; 
v___x_1005_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__2));
v___x_1006_ = l_Lean_stringToMessageData(v___x_1005_);
return v___x_1006_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg(lean_object* v_as_x27_1007_, lean_object* v_b_1008_){
_start:
{
if (!lean_is_scalar(v_as_x27_1007_))
{
lean_object* v_head_1011_; lean_object* v_tail_1012_; lean_object* v_fst_1013_; lean_object* v_snd_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; 
v_head_1011_ = lean_ctor_get(v_as_x27_1007_, 0);
v_tail_1012_ = lean_ctor_get(v_as_x27_1007_, 1);
v_fst_1013_ = lean_ctor_get(v_head_1011_, 0);
v_snd_1014_ = lean_ctor_get(v_head_1011_, 1);
v___x_1015_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__1, &l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__1);
v___x_1016_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1016_, 0, v_b_1008_);
lean_ctor_set(v___x_1016_, 1, v___x_1015_);
lean_inc(v_fst_1013_);
v___x_1017_ = l_Lean_MessageData_ofExpr(v_fst_1013_);
v___x_1018_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1018_, 0, v___x_1016_);
lean_ctor_set(v___x_1018_, 1, v___x_1017_);
v___x_1019_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__3, &l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__3_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___closed__3);
v___x_1020_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1020_, 0, v___x_1018_);
lean_ctor_set(v___x_1020_, 1, v___x_1019_);
lean_inc(v_snd_1014_);
v___x_1021_ = l_Lean_MessageData_ofExpr(v_snd_1014_);
v___x_1022_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1022_, 0, v___x_1020_);
lean_ctor_set(v___x_1022_, 1, v___x_1021_);
v_as_x27_1007_ = v_tail_1012_;
v_b_1008_ = v___x_1022_;
goto _start;
}
else
{
uint8_t v_tag_1010_; 
v_tag_1010_ = 0;
struct lean_results_1 _res = {v_b_1008_, v_tag_1010_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg___boxed(lean_object* v_as_x27_1025_, lean_object* v_b_1026_, lean_object* v___y_1027_){
_start:
{
lean_object* v_res_1028_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg(v_as_x27_1025_, v_b_1026_);
v_res_1028_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1028_, 0, _res.v0);
}
lean_dec(v_as_x27_1025_);
return v_res_1028_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Alt_toMessageData___lam__0(lean_object* v_cnstrs_1029_, lean_object* v_msg_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_){
_start:
{
lean_object* v___y_1036_; uint8_t v___y_1037_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg(v_cnstrs_1029_, v_msg_1030_);
v___y_1036_ = _res.v0;
v___y_1037_ = _res.v1;
}
return l_Lean_addMessageContextFull___at___00Lean_Meta_Match_Alt_toMessageData_spec__2(v___y_1036_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Alt_toMessageData___lam__0___boxed(lean_object* v_cnstrs_1040_, lean_object* v_msg_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
lean_object* v_res_1047_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_Alt_toMessageData___lam__0(v_cnstrs_1040_, v_msg_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
v_res_1047_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1047_, 0, _res.v0);
}
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec(v_cnstrs_1040_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__0(lean_object* v_a_1048_, lean_object* v_a_1049_){
_start:
{
if (!lean_is_scalar(v_a_1048_))
{
lean_object* v_head_1051_; lean_object* v_tail_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1060_; 
v_head_1051_ = lean_ctor_get(v_a_1048_, 0);
v_tail_1052_ = lean_ctor_get(v_a_1048_, 1);
v_isSharedCheck_1060_ = !lean_is_exclusive(v_a_1048_);
if (v_isSharedCheck_1060_ == 0)
{
v___x_1054_ = v_a_1048_;
v_isShared_1055_ = v_isSharedCheck_1060_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_tail_1052_);
lean_inc(v_head_1051_);
lean_dec(v_a_1048_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1060_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v___x_1057_; 
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 1, v_a_1049_);
v___x_1057_ = v___x_1054_;
goto v_reusejp_1056_;
}
else
{
lean_object* v_reuseFailAlloc_1059_; 
v_reuseFailAlloc_1059_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1059_, 0, v_head_1051_);
lean_ctor_set(v_reuseFailAlloc_1059_, 1, v_a_1049_);
v___x_1057_ = v_reuseFailAlloc_1059_;
goto v_reusejp_1056_;
}
v_reusejp_1056_:
{
v_a_1048_ = v_tail_1052_;
v_a_1049_ = v___x_1057_;
goto _start;
}
}
}
else
{
lean_object* v___x_1050_; 
v___x_1050_ = l_List_reverse___redArg(v_a_1049_);
return v___x_1050_;
}
}
}
static lean_object* _init_l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1062_ = ((lean_object*)(l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__0));
v___x_1063_ = l_Lean_stringToMessageData(v___x_1062_);
return v___x_1063_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4(lean_object* v_a_1064_, lean_object* v_a_1065_){
_start:
{
if (!lean_is_scalar(v_a_1064_))
{
lean_object* v_head_1067_; lean_object* v_tail_1068_; lean_object* v___x_1070_; uint8_t v_isShared_1071_; uint8_t v_isSharedCheck_1085_; 
v_head_1067_ = lean_ctor_get(v_a_1064_, 0);
v_tail_1068_ = lean_ctor_get(v_a_1064_, 1);
v_isSharedCheck_1085_ = !lean_is_exclusive(v_a_1064_);
if (v_isSharedCheck_1085_ == 0)
{
v___x_1070_ = v_a_1064_;
v_isShared_1071_ = v_isSharedCheck_1085_;
goto v_resetjp_1069_;
}
else
{
lean_inc(v_tail_1068_);
lean_inc(v_head_1067_);
lean_dec(v_a_1064_);
v___x_1070_ = lean_box(0);
v_isShared_1071_ = v_isSharedCheck_1085_;
goto v_resetjp_1069_;
}
v_resetjp_1069_:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1082_; 
lean_inc(v_head_1067_);
v___x_1072_ = l_Lean_LocalDecl_toExpr(v_head_1067_);
v___x_1073_ = l_Lean_MessageData_ofExpr(v___x_1072_);
v___x_1074_ = lean_obj_once(&l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__1, &l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__1_once, _init_l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__1);
v___x_1075_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1075_, 0, v___x_1073_);
lean_ctor_set(v___x_1075_, 1, v___x_1074_);
v___x_1076_ = l_Lean_LocalDecl_type(v_head_1067_);
lean_dec(v_head_1067_);
v___x_1077_ = l_Lean_MessageData_ofExpr(v___x_1076_);
v___x_1078_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1078_, 0, v___x_1075_);
lean_ctor_set(v___x_1078_, 1, v___x_1077_);
v___x_1079_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__3, &l_Lean_Meta_Match_Pattern_toMessageData___closed__3_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__3);
v___x_1080_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1080_, 0, v___x_1078_);
lean_ctor_set(v___x_1080_, 1, v___x_1079_);
if (v_isShared_1071_ == 0)
{
lean_ctor_set(v___x_1070_, 1, v_a_1065_);
lean_ctor_set(v___x_1070_, 0, v___x_1080_);
v___x_1082_ = v___x_1070_;
goto v_reusejp_1081_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v___x_1080_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v_a_1065_);
v___x_1082_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1081_;
}
v_reusejp_1081_:
{
v_a_1064_ = v_tail_1068_;
v_a_1065_ = v___x_1082_;
goto _start;
}
}
}
else
{
lean_object* v___x_1066_; 
v___x_1066_ = l_List_reverse___redArg(v_a_1065_);
return v___x_1066_;
}
}
}
static lean_object* _init_l_Lean_Meta_Match_Alt_toMessageData___closed__1(void){
_start:
{
lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1087_ = ((lean_object*)(l_Lean_Meta_Match_Alt_toMessageData___closed__0));
v___x_1088_ = l_Lean_stringToMessageData(v___x_1087_);
return v___x_1088_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Alt_toMessageData___closed__3(void){
_start:
{
lean_object* v___x_1090_; lean_object* v___x_1091_; 
v___x_1090_ = ((lean_object*)(l_Lean_Meta_Match_Alt_toMessageData___closed__2));
v___x_1091_ = l_Lean_stringToMessageData(v___x_1090_);
return v___x_1091_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Alt_toMessageData___closed__5(void){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; 
v___x_1093_ = ((lean_object*)(l_Lean_Meta_Match_Alt_toMessageData___closed__4));
v___x_1094_ = l_Lean_stringToMessageData(v___x_1093_);
return v___x_1094_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Alt_toMessageData___closed__7(void){
_start:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; 
v___x_1096_ = ((lean_object*)(l_Lean_Meta_Match_Alt_toMessageData___closed__6));
v___x_1097_ = l_Lean_stringToMessageData(v___x_1096_);
return v___x_1097_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Alt_toMessageData(lean_object* v_alt_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_){
_start:
{
lean_object* v_rhs_1104_; lean_object* v_fvarDecls_1105_; lean_object* v_patterns_1106_; lean_object* v_cnstrs_1107_; lean_object* v___y_1109_; uint8_t v___x_1124_; 
v_rhs_1104_ = lean_ctor_get(v_alt_1098_, 2);
lean_inc_ref(v_rhs_1104_);
v_fvarDecls_1105_ = lean_ctor_get(v_alt_1098_, 3);
lean_inc(v_fvarDecls_1105_);
v_patterns_1106_ = lean_ctor_get(v_alt_1098_, 4);
lean_inc(v_patterns_1106_);
v_cnstrs_1107_ = lean_ctor_get(v_alt_1098_, 5);
lean_inc(v_cnstrs_1107_);
lean_dec_ref(v_alt_1098_);
v___x_1124_ = l_List_isEmpty___redArg(v_fvarDecls_1105_);
if (v___x_1124_ == 0)
{
lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; 
v___x_1125_ = lean_box(0);
lean_inc(v_fvarDecls_1105_);
v___x_1126_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4(v_fvarDecls_1105_, v___x_1125_);
v___x_1127_ = l_Lean_MessageData_ofList(v___x_1126_);
v___x_1128_ = lean_obj_once(&l_Lean_Meta_Match_Alt_toMessageData___closed__5, &l_Lean_Meta_Match_Alt_toMessageData___closed__5_once, _init_l_Lean_Meta_Match_Alt_toMessageData___closed__5);
v___x_1129_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1129_, 0, v___x_1127_);
lean_ctor_set(v___x_1129_, 1, v___x_1128_);
v___y_1109_ = v___x_1129_;
goto v___jp_1108_;
}
else
{
lean_object* v___x_1130_; 
v___x_1130_ = lean_obj_once(&l_Lean_Meta_Match_Alt_toMessageData___closed__7, &l_Lean_Meta_Match_Alt_toMessageData___closed__7_once, _init_l_Lean_Meta_Match_Alt_toMessageData___closed__7);
v___y_1109_ = v___x_1130_;
goto v___jp_1108_;
}
v___jp_1108_:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v_msg_1120_; lean_object* v___f_1121_; 
v___x_1110_ = lean_obj_once(&l_Lean_Meta_Match_Alt_toMessageData___closed__1, &l_Lean_Meta_Match_Alt_toMessageData___closed__1_once, _init_l_Lean_Meta_Match_Alt_toMessageData___closed__1);
v___x_1111_ = lean_box(0);
v___x_1112_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Pattern_toMessageData_spec__1(v_patterns_1106_, v___x_1111_);
v___x_1113_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__0(v___x_1112_, v___x_1111_);
v___x_1114_ = l_Lean_MessageData_ofList(v___x_1113_);
v___x_1115_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1115_, 0, v___x_1110_);
lean_ctor_set(v___x_1115_, 1, v___x_1114_);
v___x_1116_ = lean_obj_once(&l_Lean_Meta_Match_Alt_toMessageData___closed__3, &l_Lean_Meta_Match_Alt_toMessageData___closed__3_once, _init_l_Lean_Meta_Match_Alt_toMessageData___closed__3);
v___x_1117_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1117_, 0, v___x_1115_);
lean_ctor_set(v___x_1117_, 1, v___x_1116_);
v___x_1118_ = l_Lean_MessageData_ofExpr(v_rhs_1104_);
v___x_1119_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1119_, 0, v___x_1117_);
lean_ctor_set(v___x_1119_, 1, v___x_1118_);
v_msg_1120_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msg_1120_, 0, v___y_1109_);
lean_ctor_set(v_msg_1120_, 1, v___x_1119_);
v___f_1121_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_Alt_toMessageData___lam__0___boxed), 7, 2);
lean_closure_set(v___f_1121_, 0, v_cnstrs_1107_);
lean_closure_set(v___f_1121_, 1, v_msg_1120_);
return l_Lean_Meta_withExistingLocalDecls___at___00Lean_Meta_Match_Alt_toMessageData_spec__3___redArg(v_fvarDecls_1105_, v___f_1121_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Alt_toMessageData___boxed(lean_object* v_alt_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_){
_start:
{
lean_object* v_res_1137_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_Alt_toMessageData(v_alt_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_);
v_res_1137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1137_, 0, _res.v0);
}
lean_dec(v_a_1135_);
lean_dec_ref(v_a_1134_);
lean_dec(v_a_1133_);
lean_dec_ref(v_a_1132_);
return v_res_1137_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1(lean_object* v_as_1138_, lean_object* v_as_x27_1139_, lean_object* v_b_1140_, lean_object* v_a_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___redArg(v_as_x27_1139_, v_b_1140_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1___boxed(lean_object* v_as_1149_, lean_object* v_as_x27_1150_, lean_object* v_b_1151_, lean_object* v_a_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_){
_start:
{
lean_object* v_res_1158_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__1(v_as_1149_, v_as_x27_1150_, v_b_1151_, v_a_1152_, v___y_1153_, v___y_1154_, v___y_1155_, v___y_1156_);
v_res_1158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1158_, 0, _res.v0);
}
lean_dec(v___y_1156_);
lean_dec_ref(v___y_1155_);
lean_dec(v___y_1154_);
lean_dec_ref(v___y_1153_);
lean_dec(v_as_x27_1150_);
lean_dec(v_as_1149_);
return v_res_1158_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_applyFVarSubst_spec__1(lean_object* v_s_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_){
_start:
{
if (!lean_is_scalar(v_a_1160_))
{
lean_object* v_head_1163_; lean_object* v_tail_1164_; lean_object* v___x_1166_; uint8_t v_isShared_1167_; uint8_t v_isSharedCheck_1173_; 
v_head_1163_ = lean_ctor_get(v_a_1160_, 0);
v_tail_1164_ = lean_ctor_get(v_a_1160_, 1);
v_isSharedCheck_1173_ = !lean_is_exclusive(v_a_1160_);
if (v_isSharedCheck_1173_ == 0)
{
v___x_1166_ = v_a_1160_;
v_isShared_1167_ = v_isSharedCheck_1173_;
goto v_resetjp_1165_;
}
else
{
lean_inc(v_tail_1164_);
lean_inc(v_head_1163_);
lean_dec(v_a_1160_);
v___x_1166_ = lean_box(0);
v_isShared_1167_ = v_isSharedCheck_1173_;
goto v_resetjp_1165_;
}
v_resetjp_1165_:
{
lean_object* v___x_1168_; lean_object* v___x_1170_; 
lean_inc(v_s_1159_);
v___x_1168_ = l_Lean_Meta_Match_Pattern_applyFVarSubst(v_s_1159_, v_head_1163_);
if (v_isShared_1167_ == 0)
{
lean_ctor_set(v___x_1166_, 1, v_a_1161_);
lean_ctor_set(v___x_1166_, 0, v___x_1168_);
v___x_1170_ = v___x_1166_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___x_1168_);
lean_ctor_set(v_reuseFailAlloc_1172_, 1, v_a_1161_);
v___x_1170_ = v_reuseFailAlloc_1172_;
goto v_reusejp_1169_;
}
v_reusejp_1169_:
{
v_a_1160_ = v_tail_1164_;
v_a_1161_ = v___x_1170_;
goto _start;
}
}
}
else
{
lean_object* v___x_1162_; 
lean_dec(v_s_1159_);
v___x_1162_ = l_List_reverse___redArg(v_a_1161_);
return v___x_1162_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_applyFVarSubst_spec__0(lean_object* v_s_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_){
_start:
{
if (!lean_is_scalar(v_a_1175_))
{
lean_object* v_head_1178_; lean_object* v_tail_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1188_; 
v_head_1178_ = lean_ctor_get(v_a_1175_, 0);
v_tail_1179_ = lean_ctor_get(v_a_1175_, 1);
v_isSharedCheck_1188_ = !lean_is_exclusive(v_a_1175_);
if (v_isSharedCheck_1188_ == 0)
{
v___x_1181_ = v_a_1175_;
v_isShared_1182_ = v_isSharedCheck_1188_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_tail_1179_);
lean_inc(v_head_1178_);
lean_dec(v_a_1175_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1188_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v___x_1183_; lean_object* v___x_1185_; 
lean_inc(v_s_1174_);
v___x_1183_ = l_Lean_LocalDecl_applyFVarSubst(v_s_1174_, v_head_1178_);
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 1, v_a_1176_);
lean_ctor_set(v___x_1181_, 0, v___x_1183_);
v___x_1185_ = v___x_1181_;
goto v_reusejp_1184_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v___x_1183_);
lean_ctor_set(v_reuseFailAlloc_1187_, 1, v_a_1176_);
v___x_1185_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1184_;
}
v_reusejp_1184_:
{
v_a_1175_ = v_tail_1179_;
v_a_1176_ = v___x_1185_;
goto _start;
}
}
}
else
{
lean_object* v___x_1177_; 
lean_dec(v_s_1174_);
v___x_1177_ = l_List_reverse___redArg(v_a_1176_);
return v___x_1177_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_applyFVarSubst_spec__2(lean_object* v_s_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_){
_start:
{
if (!lean_is_scalar(v_a_1190_))
{
lean_object* v_head_1193_; lean_object* v_tail_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1213_; 
v_head_1193_ = lean_ctor_get(v_a_1190_, 0);
v_tail_1194_ = lean_ctor_get(v_a_1190_, 1);
v_isSharedCheck_1213_ = !lean_is_exclusive(v_a_1190_);
if (v_isSharedCheck_1213_ == 0)
{
v___x_1196_ = v_a_1190_;
v_isShared_1197_ = v_isSharedCheck_1213_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_tail_1194_);
lean_inc(v_head_1193_);
lean_dec(v_a_1190_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1213_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
lean_object* v_fst_1198_; lean_object* v_snd_1199_; lean_object* v___x_1201_; uint8_t v_isShared_1202_; uint8_t v_isSharedCheck_1212_; 
v_fst_1198_ = lean_ctor_get(v_head_1193_, 0);
v_snd_1199_ = lean_ctor_get(v_head_1193_, 1);
v_isSharedCheck_1212_ = !lean_is_exclusive(v_head_1193_);
if (v_isSharedCheck_1212_ == 0)
{
v___x_1201_ = v_head_1193_;
v_isShared_1202_ = v_isSharedCheck_1212_;
goto v_resetjp_1200_;
}
else
{
lean_inc(v_snd_1199_);
lean_inc(v_fst_1198_);
lean_dec(v_head_1193_);
v___x_1201_ = lean_box(0);
v_isShared_1202_ = v_isSharedCheck_1212_;
goto v_resetjp_1200_;
}
v_resetjp_1200_:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1206_; 
lean_inc_n(v_s_1189_, 2);
v___x_1203_ = l_Lean_Meta_FVarSubst_apply(v_s_1189_, v_fst_1198_);
lean_dec(v_fst_1198_);
v___x_1204_ = l_Lean_Meta_FVarSubst_apply(v_s_1189_, v_snd_1199_);
lean_dec(v_snd_1199_);
if (v_isShared_1202_ == 0)
{
lean_ctor_set(v___x_1201_, 1, v___x_1204_);
lean_ctor_set(v___x_1201_, 0, v___x_1203_);
v___x_1206_ = v___x_1201_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1211_; 
v_reuseFailAlloc_1211_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1211_, 0, v___x_1203_);
lean_ctor_set(v_reuseFailAlloc_1211_, 1, v___x_1204_);
v___x_1206_ = v_reuseFailAlloc_1211_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
lean_object* v___x_1208_; 
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 1, v_a_1191_);
lean_ctor_set(v___x_1196_, 0, v___x_1206_);
v___x_1208_ = v___x_1196_;
goto v_reusejp_1207_;
}
else
{
lean_object* v_reuseFailAlloc_1210_; 
v_reuseFailAlloc_1210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1210_, 0, v___x_1206_);
lean_ctor_set(v_reuseFailAlloc_1210_, 1, v_a_1191_);
v___x_1208_ = v_reuseFailAlloc_1210_;
goto v_reusejp_1207_;
}
v_reusejp_1207_:
{
v_a_1190_ = v_tail_1194_;
v_a_1191_ = v___x_1208_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_1192_; 
lean_dec(v_s_1189_);
v___x_1192_ = l_List_reverse___redArg(v_a_1191_);
return v___x_1192_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Alt_applyFVarSubst(lean_object* v_s_1214_, lean_object* v_alt_1215_){
_start:
{
lean_object* v_ref_1216_; lean_object* v_idx_1217_; lean_object* v_rhs_1218_; lean_object* v_fvarDecls_1219_; lean_object* v_patterns_1220_; lean_object* v_cnstrs_1221_; lean_object* v_notAltIdxs_1222_; lean_object* v___x_1224_; uint8_t v_isShared_1225_; uint8_t v_isSharedCheck_1234_; 
v_ref_1216_ = lean_ctor_get(v_alt_1215_, 0);
v_idx_1217_ = lean_ctor_get(v_alt_1215_, 1);
v_rhs_1218_ = lean_ctor_get(v_alt_1215_, 2);
v_fvarDecls_1219_ = lean_ctor_get(v_alt_1215_, 3);
v_patterns_1220_ = lean_ctor_get(v_alt_1215_, 4);
v_cnstrs_1221_ = lean_ctor_get(v_alt_1215_, 5);
v_notAltIdxs_1222_ = lean_ctor_get(v_alt_1215_, 6);
v_isSharedCheck_1234_ = !lean_is_exclusive(v_alt_1215_);
if (v_isSharedCheck_1234_ == 0)
{
v___x_1224_ = v_alt_1215_;
v_isShared_1225_ = v_isSharedCheck_1234_;
goto v_resetjp_1223_;
}
else
{
lean_inc(v_notAltIdxs_1222_);
lean_inc(v_cnstrs_1221_);
lean_inc(v_patterns_1220_);
lean_inc(v_fvarDecls_1219_);
lean_inc(v_rhs_1218_);
lean_inc(v_idx_1217_);
lean_inc(v_ref_1216_);
lean_dec(v_alt_1215_);
v___x_1224_ = lean_box(0);
v_isShared_1225_ = v_isSharedCheck_1234_;
goto v_resetjp_1223_;
}
v_resetjp_1223_:
{
lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1232_; 
lean_inc_n(v_s_1214_, 3);
v___x_1226_ = l_Lean_Meta_FVarSubst_apply(v_s_1214_, v_rhs_1218_);
lean_dec_ref(v_rhs_1218_);
v___x_1227_ = lean_box(0);
v___x_1228_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_applyFVarSubst_spec__0(v_s_1214_, v_fvarDecls_1219_, v___x_1227_);
v___x_1229_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_applyFVarSubst_spec__1(v_s_1214_, v_patterns_1220_, v___x_1227_);
v___x_1230_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_applyFVarSubst_spec__2(v_s_1214_, v_cnstrs_1221_, v___x_1227_);
if (v_isShared_1225_ == 0)
{
lean_ctor_set(v___x_1224_, 5, v___x_1230_);
lean_ctor_set(v___x_1224_, 4, v___x_1229_);
lean_ctor_set(v___x_1224_, 3, v___x_1228_);
lean_ctor_set(v___x_1224_, 2, v___x_1226_);
v___x_1232_ = v___x_1224_;
goto v_reusejp_1231_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v_ref_1216_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v_idx_1217_);
lean_ctor_set(v_reuseFailAlloc_1233_, 2, v___x_1226_);
lean_ctor_set(v_reuseFailAlloc_1233_, 3, v___x_1228_);
lean_ctor_set(v_reuseFailAlloc_1233_, 4, v___x_1229_);
lean_ctor_set(v_reuseFailAlloc_1233_, 5, v___x_1230_);
lean_ctor_set(v_reuseFailAlloc_1233_, 6, v_notAltIdxs_1222_);
v___x_1232_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1231_;
}
v_reusejp_1231_:
{
return v___x_1232_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__2(lean_object* v_fvarId_1235_, lean_object* v_v_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_){
_start:
{
if (!lean_is_scalar(v_a_1237_))
{
lean_object* v_head_1240_; lean_object* v_tail_1241_; lean_object* v___x_1243_; uint8_t v_isShared_1244_; uint8_t v_isSharedCheck_1250_; 
v_head_1240_ = lean_ctor_get(v_a_1237_, 0);
v_tail_1241_ = lean_ctor_get(v_a_1237_, 1);
v_isSharedCheck_1250_ = !lean_is_exclusive(v_a_1237_);
if (v_isSharedCheck_1250_ == 0)
{
v___x_1243_ = v_a_1237_;
v_isShared_1244_ = v_isSharedCheck_1250_;
goto v_resetjp_1242_;
}
else
{
lean_inc(v_tail_1241_);
lean_inc(v_head_1240_);
lean_dec(v_a_1237_);
v___x_1243_ = lean_box(0);
v_isShared_1244_ = v_isSharedCheck_1250_;
goto v_resetjp_1242_;
}
v_resetjp_1242_:
{
lean_object* v___x_1245_; lean_object* v___x_1247_; 
lean_inc_ref(v_v_1236_);
lean_inc(v_fvarId_1235_);
v___x_1245_ = l_Lean_Meta_Match_Pattern_replaceFVarId(v_fvarId_1235_, v_v_1236_, v_head_1240_);
if (v_isShared_1244_ == 0)
{
lean_ctor_set(v___x_1243_, 1, v_a_1238_);
lean_ctor_set(v___x_1243_, 0, v___x_1245_);
v___x_1247_ = v___x_1243_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1249_; 
v_reuseFailAlloc_1249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1249_, 0, v___x_1245_);
lean_ctor_set(v_reuseFailAlloc_1249_, 1, v_a_1238_);
v___x_1247_ = v_reuseFailAlloc_1249_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
v_a_1237_ = v_tail_1241_;
v_a_1238_ = v___x_1247_;
goto _start;
}
}
}
else
{
lean_object* v___x_1239_; 
lean_dec_ref(v_v_1236_);
lean_dec(v_fvarId_1235_);
v___x_1239_ = l_List_reverse___redArg(v_a_1238_);
return v___x_1239_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__1(lean_object* v_fvarId_1251_, lean_object* v_v_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_){
_start:
{
if (!lean_is_scalar(v_a_1253_))
{
lean_object* v_head_1256_; lean_object* v_tail_1257_; lean_object* v___x_1259_; uint8_t v_isShared_1260_; uint8_t v_isSharedCheck_1266_; 
v_head_1256_ = lean_ctor_get(v_a_1253_, 0);
v_tail_1257_ = lean_ctor_get(v_a_1253_, 1);
v_isSharedCheck_1266_ = !lean_is_exclusive(v_a_1253_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1259_ = v_a_1253_;
v_isShared_1260_ = v_isSharedCheck_1266_;
goto v_resetjp_1258_;
}
else
{
lean_inc(v_tail_1257_);
lean_inc(v_head_1256_);
lean_dec(v_a_1253_);
v___x_1259_ = lean_box(0);
v_isShared_1260_ = v_isSharedCheck_1266_;
goto v_resetjp_1258_;
}
v_resetjp_1258_:
{
lean_object* v___x_1261_; lean_object* v___x_1263_; 
lean_inc(v_fvarId_1251_);
v___x_1261_ = l_Lean_LocalDecl_replaceFVarId(v_fvarId_1251_, v_v_1252_, v_head_1256_);
if (v_isShared_1260_ == 0)
{
lean_ctor_set(v___x_1259_, 1, v_a_1254_);
lean_ctor_set(v___x_1259_, 0, v___x_1261_);
v___x_1263_ = v___x_1259_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v___x_1261_);
lean_ctor_set(v_reuseFailAlloc_1265_, 1, v_a_1254_);
v___x_1263_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
v_a_1253_ = v_tail_1257_;
v_a_1254_ = v___x_1263_;
goto _start;
}
}
}
else
{
lean_object* v___x_1255_; 
lean_dec(v_fvarId_1251_);
v___x_1255_ = l_List_reverse___redArg(v_a_1254_);
return v___x_1255_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__1___boxed(lean_object* v_fvarId_1267_, lean_object* v_v_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v_res_1271_; 
v_res_1271_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__1(v_fvarId_1267_, v_v_1268_, v_a_1269_, v_a_1270_);
lean_dec_ref(v_v_1268_);
return v_res_1271_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__3(lean_object* v_fvarId_1272_, lean_object* v_v_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_){
_start:
{
if (!lean_is_scalar(v_a_1274_))
{
lean_object* v_head_1277_; lean_object* v_tail_1278_; lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1297_; 
v_head_1277_ = lean_ctor_get(v_a_1274_, 0);
v_tail_1278_ = lean_ctor_get(v_a_1274_, 1);
v_isSharedCheck_1297_ = !lean_is_exclusive(v_a_1274_);
if (v_isSharedCheck_1297_ == 0)
{
v___x_1280_ = v_a_1274_;
v_isShared_1281_ = v_isSharedCheck_1297_;
goto v_resetjp_1279_;
}
else
{
lean_inc(v_tail_1278_);
lean_inc(v_head_1277_);
lean_dec(v_a_1274_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1297_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
lean_object* v_fst_1282_; lean_object* v_snd_1283_; lean_object* v___x_1285_; uint8_t v_isShared_1286_; uint8_t v_isSharedCheck_1296_; 
v_fst_1282_ = lean_ctor_get(v_head_1277_, 0);
v_snd_1283_ = lean_ctor_get(v_head_1277_, 1);
v_isSharedCheck_1296_ = !lean_is_exclusive(v_head_1277_);
if (v_isSharedCheck_1296_ == 0)
{
v___x_1285_ = v_head_1277_;
v_isShared_1286_ = v_isSharedCheck_1296_;
goto v_resetjp_1284_;
}
else
{
lean_inc(v_snd_1283_);
lean_inc(v_fst_1282_);
lean_dec(v_head_1277_);
v___x_1285_ = lean_box(0);
v_isShared_1286_ = v_isSharedCheck_1296_;
goto v_resetjp_1284_;
}
v_resetjp_1284_:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1290_; 
lean_inc_n(v_fvarId_1272_, 2);
v___x_1287_ = l_Lean_Expr_replaceFVarId(v_fst_1282_, v_fvarId_1272_, v_v_1273_);
lean_dec(v_fst_1282_);
v___x_1288_ = l_Lean_Expr_replaceFVarId(v_snd_1283_, v_fvarId_1272_, v_v_1273_);
lean_dec(v_snd_1283_);
if (v_isShared_1286_ == 0)
{
lean_ctor_set(v___x_1285_, 1, v___x_1288_);
lean_ctor_set(v___x_1285_, 0, v___x_1287_);
v___x_1290_ = v___x_1285_;
goto v_reusejp_1289_;
}
else
{
lean_object* v_reuseFailAlloc_1295_; 
v_reuseFailAlloc_1295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1295_, 0, v___x_1287_);
lean_ctor_set(v_reuseFailAlloc_1295_, 1, v___x_1288_);
v___x_1290_ = v_reuseFailAlloc_1295_;
goto v_reusejp_1289_;
}
v_reusejp_1289_:
{
lean_object* v___x_1292_; 
if (v_isShared_1281_ == 0)
{
lean_ctor_set(v___x_1280_, 1, v_a_1275_);
lean_ctor_set(v___x_1280_, 0, v___x_1290_);
v___x_1292_ = v___x_1280_;
goto v_reusejp_1291_;
}
else
{
lean_object* v_reuseFailAlloc_1294_; 
v_reuseFailAlloc_1294_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1294_, 0, v___x_1290_);
lean_ctor_set(v_reuseFailAlloc_1294_, 1, v_a_1275_);
v___x_1292_ = v_reuseFailAlloc_1294_;
goto v_reusejp_1291_;
}
v_reusejp_1291_:
{
v_a_1274_ = v_tail_1278_;
v_a_1275_ = v___x_1292_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_1276_; 
lean_dec(v_fvarId_1272_);
v___x_1276_ = l_List_reverse___redArg(v_a_1275_);
return v___x_1276_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__3___boxed(lean_object* v_fvarId_1298_, lean_object* v_v_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_){
_start:
{
lean_object* v_res_1302_; 
v_res_1302_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__3(v_fvarId_1298_, v_v_1299_, v_a_1300_, v_a_1301_);
lean_dec_ref(v_v_1299_);
return v_res_1302_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__0(lean_object* v_fvarId_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_){
_start:
{
if (!lean_is_scalar(v_a_1304_))
{
lean_object* v_head_1307_; lean_object* v_tail_1308_; lean_object* v___x_1310_; uint8_t v_isShared_1311_; uint8_t v_isSharedCheck_1319_; 
v_head_1307_ = lean_ctor_get(v_a_1304_, 0);
v_tail_1308_ = lean_ctor_get(v_a_1304_, 1);
v_isSharedCheck_1319_ = !lean_is_exclusive(v_a_1304_);
if (v_isSharedCheck_1319_ == 0)
{
v___x_1310_ = v_a_1304_;
v_isShared_1311_ = v_isSharedCheck_1319_;
goto v_resetjp_1309_;
}
else
{
lean_inc(v_tail_1308_);
lean_inc(v_head_1307_);
lean_dec(v_a_1304_);
v___x_1310_ = lean_box(0);
v_isShared_1311_ = v_isSharedCheck_1319_;
goto v_resetjp_1309_;
}
v_resetjp_1309_:
{
lean_object* v___x_1312_; uint8_t v___x_1313_; 
v___x_1312_ = l_Lean_LocalDecl_fvarId(v_head_1307_);
v___x_1313_ = l_Lean_instBEqFVarId_beq(v___x_1312_, v_fvarId_1303_);
lean_dec(v___x_1312_);
if (v___x_1313_ == 0)
{
lean_object* v___x_1315_; 
if (v_isShared_1311_ == 0)
{
lean_ctor_set(v___x_1310_, 1, v_a_1305_);
v___x_1315_ = v___x_1310_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1317_; 
v_reuseFailAlloc_1317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1317_, 0, v_head_1307_);
lean_ctor_set(v_reuseFailAlloc_1317_, 1, v_a_1305_);
v___x_1315_ = v_reuseFailAlloc_1317_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
v_a_1304_ = v_tail_1308_;
v_a_1305_ = v___x_1315_;
goto _start;
}
}
else
{
lean_del_object(v___x_1310_);
lean_dec(v_head_1307_);
v_a_1304_ = v_tail_1308_;
goto _start;
}
}
}
else
{
lean_object* v___x_1306_; 
v___x_1306_ = l_List_reverse___redArg(v_a_1305_);
return v___x_1306_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__0___boxed(lean_object* v_fvarId_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_){
_start:
{
lean_object* v_res_1323_; 
v_res_1323_ = l_List_filterTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__0(v_fvarId_1320_, v_a_1321_, v_a_1322_);
lean_dec(v_fvarId_1320_);
return v_res_1323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Alt_replaceFVarId(lean_object* v_fvarId_1324_, lean_object* v_v_1325_, lean_object* v_alt_1326_){
_start:
{
lean_object* v_ref_1327_; lean_object* v_idx_1328_; lean_object* v_rhs_1329_; lean_object* v_fvarDecls_1330_; lean_object* v_patterns_1331_; lean_object* v_cnstrs_1332_; lean_object* v_notAltIdxs_1333_; lean_object* v___x_1335_; uint8_t v_isShared_1336_; uint8_t v_isSharedCheck_1346_; 
v_ref_1327_ = lean_ctor_get(v_alt_1326_, 0);
v_idx_1328_ = lean_ctor_get(v_alt_1326_, 1);
v_rhs_1329_ = lean_ctor_get(v_alt_1326_, 2);
v_fvarDecls_1330_ = lean_ctor_get(v_alt_1326_, 3);
v_patterns_1331_ = lean_ctor_get(v_alt_1326_, 4);
v_cnstrs_1332_ = lean_ctor_get(v_alt_1326_, 5);
v_notAltIdxs_1333_ = lean_ctor_get(v_alt_1326_, 6);
v_isSharedCheck_1346_ = !lean_is_exclusive(v_alt_1326_);
if (v_isSharedCheck_1346_ == 0)
{
v___x_1335_ = v_alt_1326_;
v_isShared_1336_ = v_isSharedCheck_1346_;
goto v_resetjp_1334_;
}
else
{
lean_inc(v_notAltIdxs_1333_);
lean_inc(v_cnstrs_1332_);
lean_inc(v_patterns_1331_);
lean_inc(v_fvarDecls_1330_);
lean_inc(v_rhs_1329_);
lean_inc(v_idx_1328_);
lean_inc(v_ref_1327_);
lean_dec(v_alt_1326_);
v___x_1335_ = lean_box(0);
v_isShared_1336_ = v_isSharedCheck_1346_;
goto v_resetjp_1334_;
}
v_resetjp_1334_:
{
lean_object* v___x_1337_; lean_object* v___x_1338_; lean_object* v_decls_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1344_; 
lean_inc_n(v_fvarId_1324_, 3);
v___x_1337_ = l_Lean_Expr_replaceFVarId(v_rhs_1329_, v_fvarId_1324_, v_v_1325_);
lean_dec_ref(v_rhs_1329_);
v___x_1338_ = lean_box(0);
v_decls_1339_ = l_List_filterTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__0(v_fvarId_1324_, v_fvarDecls_1330_, v___x_1338_);
v___x_1340_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__1(v_fvarId_1324_, v_v_1325_, v_decls_1339_, v___x_1338_);
lean_inc_ref(v_v_1325_);
v___x_1341_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__2(v_fvarId_1324_, v_v_1325_, v_patterns_1331_, v___x_1338_);
v___x_1342_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_replaceFVarId_spec__3(v_fvarId_1324_, v_v_1325_, v_cnstrs_1332_, v___x_1338_);
lean_dec_ref(v_v_1325_);
if (v_isShared_1336_ == 0)
{
lean_ctor_set(v___x_1335_, 5, v___x_1342_);
lean_ctor_set(v___x_1335_, 4, v___x_1341_);
lean_ctor_set(v___x_1335_, 3, v___x_1340_);
lean_ctor_set(v___x_1335_, 2, v___x_1337_);
v___x_1344_ = v___x_1335_;
goto v_reusejp_1343_;
}
else
{
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v_ref_1327_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v_idx_1328_);
lean_ctor_set(v_reuseFailAlloc_1345_, 2, v___x_1337_);
lean_ctor_set(v_reuseFailAlloc_1345_, 3, v___x_1340_);
lean_ctor_set(v_reuseFailAlloc_1345_, 4, v___x_1341_);
lean_ctor_set(v_reuseFailAlloc_1345_, 5, v___x_1342_);
lean_ctor_set(v_reuseFailAlloc_1345_, 6, v_notAltIdxs_1333_);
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
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_Match_Alt_isLocalDecl_spec__0(lean_object* v_fvarId_1347_, lean_object* v_x_1348_){
_start:
{
if (!lean_is_scalar(v_x_1348_))
{
lean_object* v_head_1350_; lean_object* v_tail_1351_; lean_object* v___x_1352_; uint8_t v___x_1353_; 
v_head_1350_ = lean_ctor_get(v_x_1348_, 0);
v_tail_1351_ = lean_ctor_get(v_x_1348_, 1);
v___x_1352_ = l_Lean_LocalDecl_fvarId(v_head_1350_);
v___x_1353_ = l_Lean_instBEqFVarId_beq(v___x_1352_, v_fvarId_1347_);
lean_dec(v___x_1352_);
if (v___x_1353_ == 0)
{
v_x_1348_ = v_tail_1351_;
goto _start;
}
else
{
return v___x_1353_;
}
}
else
{
uint8_t v___x_1349_; 
v___x_1349_ = 0;
return v___x_1349_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_Match_Alt_isLocalDecl_spec__0___boxed(lean_object* v_fvarId_1355_, lean_object* v_x_1356_){
_start:
{
uint8_t v_res_1357_; lean_object* v_r_1358_; 
v_res_1357_ = l_List_any___at___00Lean_Meta_Match_Alt_isLocalDecl_spec__0(v_fvarId_1355_, v_x_1356_);
lean_dec(v_x_1356_);
lean_dec(v_fvarId_1355_);
v_r_1358_ = lean_box(v_res_1357_);
return v_r_1358_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Match_Alt_isLocalDecl(lean_object* v_fvarId_1359_, lean_object* v_alt_1360_){
_start:
{
lean_object* v_fvarDecls_1361_; uint8_t v___x_1362_; 
v_fvarDecls_1361_ = lean_ctor_get(v_alt_1360_, 3);
v___x_1362_ = l_List_any___at___00Lean_Meta_Match_Alt_isLocalDecl_spec__0(v_fvarId_1359_, v_fvarDecls_1361_);
return v___x_1362_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Alt_isLocalDecl___boxed(lean_object* v_fvarId_1363_, lean_object* v_alt_1364_){
_start:
{
uint8_t v_res_1365_; lean_object* v_r_1366_; 
v_res_1365_ = l_Lean_Meta_Match_Alt_isLocalDecl(v_fvarId_1363_, v_alt_1364_);
lean_dec_ref(v_alt_1364_);
lean_dec(v_fvarId_1363_);
v_r_1366_ = lean_box(v_res_1365_);
return v_r_1366_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctorIdx___impl(lean_object* v_x_1367_){
_start:
{
lean_object* v___x_1368_; 
v___x_1368_ = lean_obj_tag_nat(v_x_1367_);
return v___x_1368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctorIdx___impl___boxed(lean_object* v_x_1369_){
_start:
{
lean_object* v_res_1370_; 
v_res_1370_ = l_Lean_Meta_Match_Example_ctorIdx___impl(v_x_1369_);
lean_dec(v_x_1369_);
return v_res_1370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctorElim___redArg(lean_object* v_t_1371_, lean_object* v_k_1372_){
_start:
{
switch(lean_obj_tag(v_t_1371_))
{
case 1:
{
return v_k_1372_;
}
case 2:
{
lean_object* v_a_1373_; lean_object* v_a_1374_; lean_object* v___x_1375_; 
v_a_1373_ = lean_ctor_get(v_t_1371_, 0);
lean_inc(v_a_1373_);
v_a_1374_ = lean_ctor_get(v_t_1371_, 1);
lean_inc(v_a_1374_);
lean_dec_ref_known(v_t_1371_, 2);
v___x_1375_ = lean_apply_2(v_k_1372_, v_a_1373_, v_a_1374_);
return v___x_1375_;
}
case 3:
{
lean_object* v_a_1376_; lean_object* v___x_1377_; 
v_a_1376_ = lean_ctor_get(v_t_1371_, 0);
lean_inc_ref(v_a_1376_);
lean_dec_ref_known(v_t_1371_, 1);
v___x_1377_ = lean_apply_1(v_k_1372_, v_a_1376_);
return v___x_1377_;
}
default: 
{
lean_object* v_a_1378_; lean_object* v___x_1379_; 
v_a_1378_ = lean_ctor_get(v_t_1371_, 0);
lean_inc(v_a_1378_);
lean_dec(v_t_1371_);
v___x_1379_ = lean_apply_1(v_k_1372_, v_a_1378_);
return v___x_1379_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctorElim(lean_object* v_motive__1_1380_, lean_object* v_ctorIdx_1381_, lean_object* v_t_1382_, lean_object* v_h_1383_, lean_object* v_k_1384_){
_start:
{
lean_object* v___x_1385_; 
v___x_1385_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1382_, v_k_1384_);
return v___x_1385_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctorElim___boxed(lean_object* v_motive__1_1386_, lean_object* v_ctorIdx_1387_, lean_object* v_t_1388_, lean_object* v_h_1389_, lean_object* v_k_1390_){
_start:
{
lean_object* v_res_1391_; 
v_res_1391_ = l_Lean_Meta_Match_Example_ctorElim(v_motive__1_1386_, v_ctorIdx_1387_, v_t_1388_, v_h_1389_, v_k_1390_);
lean_dec(v_ctorIdx_1387_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_var_elim___redArg(lean_object* v_t_1392_, lean_object* v_var_1393_){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1392_, v_var_1393_);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_var_elim(lean_object* v_motive__1_1395_, lean_object* v_t_1396_, lean_object* v_h_1397_, lean_object* v_var_1398_){
_start:
{
lean_object* v___x_1399_; 
v___x_1399_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1396_, v_var_1398_);
return v___x_1399_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_underscore_elim___redArg(lean_object* v_t_1400_, lean_object* v_underscore_1401_){
_start:
{
lean_object* v___x_1402_; 
v___x_1402_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1400_, v_underscore_1401_);
return v___x_1402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_underscore_elim(lean_object* v_motive__1_1403_, lean_object* v_t_1404_, lean_object* v_h_1405_, lean_object* v_underscore_1406_){
_start:
{
lean_object* v___x_1407_; 
v___x_1407_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1404_, v_underscore_1406_);
return v___x_1407_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctor_elim___redArg(lean_object* v_t_1408_, lean_object* v_ctor_1409_){
_start:
{
lean_object* v___x_1410_; 
v___x_1410_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1408_, v_ctor_1409_);
return v___x_1410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_ctor_elim(lean_object* v_motive__1_1411_, lean_object* v_t_1412_, lean_object* v_h_1413_, lean_object* v_ctor_1414_){
_start:
{
lean_object* v___x_1415_; 
v___x_1415_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1412_, v_ctor_1414_);
return v___x_1415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_val_elim___redArg(lean_object* v_t_1416_, lean_object* v_val_1417_){
_start:
{
lean_object* v___x_1418_; 
v___x_1418_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1416_, v_val_1417_);
return v___x_1418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_val_elim(lean_object* v_motive__1_1419_, lean_object* v_t_1420_, lean_object* v_h_1421_, lean_object* v_val_1422_){
_start:
{
lean_object* v___x_1423_; 
v___x_1423_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1420_, v_val_1422_);
return v___x_1423_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_arrayLit_elim___redArg(lean_object* v_t_1424_, lean_object* v_arrayLit_1425_){
_start:
{
lean_object* v___x_1426_; 
v___x_1426_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1424_, v_arrayLit_1425_);
return v___x_1426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_arrayLit_elim(lean_object* v_motive__1_1427_, lean_object* v_t_1428_, lean_object* v_h_1429_, lean_object* v_arrayLit_1430_){
_start:
{
lean_object* v___x_1431_; 
v___x_1431_ = l_Lean_Meta_Match_Example_ctorElim___redArg(v_t_1428_, v_arrayLit_1430_);
return v___x_1431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_replaceFVarId(lean_object* v_fvarId_1432_, lean_object* v_ex_1433_, lean_object* v_x_1434_){
_start:
{
switch(lean_obj_tag(v_x_1434_))
{
case 0:
{
lean_object* v_a_1435_; uint8_t v___x_1436_; 
v_a_1435_ = lean_ctor_get(v_x_1434_, 0);
v___x_1436_ = l_Lean_instBEqFVarId_beq(v_a_1435_, v_fvarId_1432_);
if (v___x_1436_ == 0)
{
return v_x_1434_;
}
else
{
lean_dec_ref_known(v_x_1434_, 1);
lean_inc(v_ex_1433_);
return v_ex_1433_;
}
}
case 2:
{
lean_object* v_a_1437_; lean_object* v_a_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1447_; 
v_a_1437_ = lean_ctor_get(v_x_1434_, 0);
v_a_1438_ = lean_ctor_get(v_x_1434_, 1);
v_isSharedCheck_1447_ = !lean_is_exclusive(v_x_1434_);
if (v_isSharedCheck_1447_ == 0)
{
v___x_1440_ = v_x_1434_;
v_isShared_1441_ = v_isSharedCheck_1447_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_a_1438_);
lean_inc(v_a_1437_);
lean_dec(v_x_1434_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1447_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1445_; 
v___x_1442_ = lean_box(0);
v___x_1443_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Example_replaceFVarId_spec__0(v_fvarId_1432_, v_ex_1433_, v_a_1438_, v___x_1442_);
if (v_isShared_1441_ == 0)
{
lean_ctor_set(v___x_1440_, 1, v___x_1443_);
v___x_1445_ = v___x_1440_;
goto v_reusejp_1444_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v_a_1437_);
lean_ctor_set(v_reuseFailAlloc_1446_, 1, v___x_1443_);
v___x_1445_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1444_;
}
v_reusejp_1444_:
{
return v___x_1445_;
}
}
}
case 4:
{
lean_object* v_a_1448_; lean_object* v___x_1450_; uint8_t v_isShared_1451_; uint8_t v_isSharedCheck_1457_; 
v_a_1448_ = lean_ctor_get(v_x_1434_, 0);
v_isSharedCheck_1457_ = !lean_is_exclusive(v_x_1434_);
if (v_isSharedCheck_1457_ == 0)
{
v___x_1450_ = v_x_1434_;
v_isShared_1451_ = v_isSharedCheck_1457_;
goto v_resetjp_1449_;
}
else
{
lean_inc(v_a_1448_);
lean_dec(v_x_1434_);
v___x_1450_ = lean_box(0);
v_isShared_1451_ = v_isSharedCheck_1457_;
goto v_resetjp_1449_;
}
v_resetjp_1449_:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1455_; 
v___x_1452_ = lean_box(0);
v___x_1453_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Example_replaceFVarId_spec__0(v_fvarId_1432_, v_ex_1433_, v_a_1448_, v___x_1452_);
if (v_isShared_1451_ == 0)
{
lean_ctor_set(v___x_1450_, 0, v___x_1453_);
v___x_1455_ = v___x_1450_;
goto v_reusejp_1454_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v___x_1453_);
v___x_1455_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1454_;
}
v_reusejp_1454_:
{
return v___x_1455_;
}
}
}
default: 
{
return v_x_1434_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_replaceFVarId_spec__0(lean_object* v_fvarId_1458_, lean_object* v_ex_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_){
_start:
{
if (!lean_is_scalar(v_a_1460_))
{
lean_object* v_head_1463_; lean_object* v_tail_1464_; lean_object* v___x_1466_; uint8_t v_isShared_1467_; uint8_t v_isSharedCheck_1473_; 
v_head_1463_ = lean_ctor_get(v_a_1460_, 0);
v_tail_1464_ = lean_ctor_get(v_a_1460_, 1);
v_isSharedCheck_1473_ = !lean_is_exclusive(v_a_1460_);
if (v_isSharedCheck_1473_ == 0)
{
v___x_1466_ = v_a_1460_;
v_isShared_1467_ = v_isSharedCheck_1473_;
goto v_resetjp_1465_;
}
else
{
lean_inc(v_tail_1464_);
lean_inc(v_head_1463_);
lean_dec(v_a_1460_);
v___x_1466_ = lean_box(0);
v_isShared_1467_ = v_isSharedCheck_1473_;
goto v_resetjp_1465_;
}
v_resetjp_1465_:
{
lean_object* v___x_1468_; lean_object* v___x_1470_; 
v___x_1468_ = l_Lean_Meta_Match_Example_replaceFVarId(v_fvarId_1458_, v_ex_1459_, v_head_1463_);
if (v_isShared_1467_ == 0)
{
lean_ctor_set(v___x_1466_, 1, v_a_1461_);
lean_ctor_set(v___x_1466_, 0, v___x_1468_);
v___x_1470_ = v___x_1466_;
goto v_reusejp_1469_;
}
else
{
lean_object* v_reuseFailAlloc_1472_; 
v_reuseFailAlloc_1472_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1472_, 0, v___x_1468_);
lean_ctor_set(v_reuseFailAlloc_1472_, 1, v_a_1461_);
v___x_1470_ = v_reuseFailAlloc_1472_;
goto v_reusejp_1469_;
}
v_reusejp_1469_:
{
v_a_1460_ = v_tail_1464_;
v_a_1461_ = v___x_1470_;
goto _start;
}
}
}
else
{
lean_object* v___x_1462_; 
v___x_1462_ = l_List_reverse___redArg(v_a_1461_);
return v___x_1462_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_replaceFVarId_spec__0___boxed(lean_object* v_fvarId_1474_, lean_object* v_ex_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_){
_start:
{
lean_object* v_res_1478_; 
v_res_1478_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Example_replaceFVarId_spec__0(v_fvarId_1474_, v_ex_1475_, v_a_1476_, v_a_1477_);
lean_dec(v_ex_1475_);
lean_dec(v_fvarId_1474_);
return v_res_1478_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_replaceFVarId___boxed(lean_object* v_fvarId_1479_, lean_object* v_ex_1480_, lean_object* v_x_1481_){
_start:
{
lean_object* v_res_1482_; 
v_res_1482_ = l_Lean_Meta_Match_Example_replaceFVarId(v_fvarId_1479_, v_ex_1480_, v_x_1481_);
lean_dec(v_ex_1480_);
lean_dec(v_fvarId_1479_);
return v_res_1482_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_applyFVarSubst(lean_object* v_s_1483_, lean_object* v_x_1484_){
_start:
{
switch(lean_obj_tag(v_x_1484_))
{
case 0:
{
lean_object* v_a_1485_; lean_object* v___x_1487_; uint8_t v_isShared_1488_; uint8_t v_isSharedCheck_1495_; 
v_a_1485_ = lean_ctor_get(v_x_1484_, 0);
v_isSharedCheck_1495_ = !lean_is_exclusive(v_x_1484_);
if (v_isSharedCheck_1495_ == 0)
{
v___x_1487_ = v_x_1484_;
v_isShared_1488_ = v_isSharedCheck_1495_;
goto v_resetjp_1486_;
}
else
{
lean_inc(v_a_1485_);
lean_dec(v_x_1484_);
v___x_1487_ = lean_box(0);
v_isShared_1488_ = v_isSharedCheck_1495_;
goto v_resetjp_1486_;
}
v_resetjp_1486_:
{
lean_object* v___x_1489_; 
v___x_1489_ = l_Lean_Meta_FVarSubst_get(v_s_1483_, v_a_1485_);
if (lean_ptr_tag(v___x_1489_) == 1)
{
lean_object* v_fvarId_1490_; lean_object* v___x_1492_; 
v_fvarId_1490_ = lean_ctor_get(v___x_1489_, 0);
lean_inc(v_fvarId_1490_);
lean_dec_ref_known(v___x_1489_, 1);
if (v_isShared_1488_ == 0)
{
lean_ctor_set(v___x_1487_, 0, v_fvarId_1490_);
v___x_1492_ = v___x_1487_;
goto v_reusejp_1491_;
}
else
{
lean_object* v_reuseFailAlloc_1493_; 
v_reuseFailAlloc_1493_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1493_, 0, v_fvarId_1490_);
v___x_1492_ = v_reuseFailAlloc_1493_;
goto v_reusejp_1491_;
}
v_reusejp_1491_:
{
return v___x_1492_;
}
}
else
{
lean_object* v___x_1494_; 
lean_dec_ref(v___x_1489_);
lean_del_object(v___x_1487_);
v___x_1494_ = lean_box(1);
return v___x_1494_;
}
}
}
case 2:
{
lean_object* v_a_1496_; lean_object* v_a_1497_; lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1506_; 
v_a_1496_ = lean_ctor_get(v_x_1484_, 0);
v_a_1497_ = lean_ctor_get(v_x_1484_, 1);
v_isSharedCheck_1506_ = !lean_is_exclusive(v_x_1484_);
if (v_isSharedCheck_1506_ == 0)
{
v___x_1499_ = v_x_1484_;
v_isShared_1500_ = v_isSharedCheck_1506_;
goto v_resetjp_1498_;
}
else
{
lean_inc(v_a_1497_);
lean_inc(v_a_1496_);
lean_dec(v_x_1484_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1506_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1504_; 
v___x_1501_ = lean_box(0);
v___x_1502_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Example_applyFVarSubst_spec__0(v_s_1483_, v_a_1497_, v___x_1501_);
if (v_isShared_1500_ == 0)
{
lean_ctor_set(v___x_1499_, 1, v___x_1502_);
v___x_1504_ = v___x_1499_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_a_1496_);
lean_ctor_set(v_reuseFailAlloc_1505_, 1, v___x_1502_);
v___x_1504_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
return v___x_1504_;
}
}
}
case 4:
{
lean_object* v_a_1507_; lean_object* v___x_1509_; uint8_t v_isShared_1510_; uint8_t v_isSharedCheck_1516_; 
v_a_1507_ = lean_ctor_get(v_x_1484_, 0);
v_isSharedCheck_1516_ = !lean_is_exclusive(v_x_1484_);
if (v_isSharedCheck_1516_ == 0)
{
v___x_1509_ = v_x_1484_;
v_isShared_1510_ = v_isSharedCheck_1516_;
goto v_resetjp_1508_;
}
else
{
lean_inc(v_a_1507_);
lean_dec(v_x_1484_);
v___x_1509_ = lean_box(0);
v_isShared_1510_ = v_isSharedCheck_1516_;
goto v_resetjp_1508_;
}
v_resetjp_1508_:
{
lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1514_; 
v___x_1511_ = lean_box(0);
v___x_1512_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Example_applyFVarSubst_spec__0(v_s_1483_, v_a_1507_, v___x_1511_);
if (v_isShared_1510_ == 0)
{
lean_ctor_set(v___x_1509_, 0, v___x_1512_);
v___x_1514_ = v___x_1509_;
goto v_reusejp_1513_;
}
else
{
lean_object* v_reuseFailAlloc_1515_; 
v_reuseFailAlloc_1515_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1515_, 0, v___x_1512_);
v___x_1514_ = v_reuseFailAlloc_1515_;
goto v_reusejp_1513_;
}
v_reusejp_1513_:
{
return v___x_1514_;
}
}
}
default: 
{
return v_x_1484_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_applyFVarSubst_spec__0(lean_object* v_s_1517_, lean_object* v_a_1518_, lean_object* v_a_1519_){
_start:
{
if (!lean_is_scalar(v_a_1518_))
{
lean_object* v_head_1521_; lean_object* v_tail_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1531_; 
v_head_1521_ = lean_ctor_get(v_a_1518_, 0);
v_tail_1522_ = lean_ctor_get(v_a_1518_, 1);
v_isSharedCheck_1531_ = !lean_is_exclusive(v_a_1518_);
if (v_isSharedCheck_1531_ == 0)
{
v___x_1524_ = v_a_1518_;
v_isShared_1525_ = v_isSharedCheck_1531_;
goto v_resetjp_1523_;
}
else
{
lean_inc(v_tail_1522_);
lean_inc(v_head_1521_);
lean_dec(v_a_1518_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1531_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v___x_1526_; lean_object* v___x_1528_; 
v___x_1526_ = l_Lean_Meta_Match_Example_applyFVarSubst(v_s_1517_, v_head_1521_);
if (v_isShared_1525_ == 0)
{
lean_ctor_set(v___x_1524_, 1, v_a_1519_);
lean_ctor_set(v___x_1524_, 0, v___x_1526_);
v___x_1528_ = v___x_1524_;
goto v_reusejp_1527_;
}
else
{
lean_object* v_reuseFailAlloc_1530_; 
v_reuseFailAlloc_1530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1530_, 0, v___x_1526_);
lean_ctor_set(v_reuseFailAlloc_1530_, 1, v_a_1519_);
v___x_1528_ = v_reuseFailAlloc_1530_;
goto v_reusejp_1527_;
}
v_reusejp_1527_:
{
v_a_1518_ = v_tail_1522_;
v_a_1519_ = v___x_1528_;
goto _start;
}
}
}
else
{
lean_object* v___x_1520_; 
v___x_1520_ = l_List_reverse___redArg(v_a_1519_);
return v___x_1520_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_applyFVarSubst_spec__0___boxed(lean_object* v_s_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_){
_start:
{
lean_object* v_res_1535_; 
v_res_1535_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Example_applyFVarSubst_spec__0(v_s_1532_, v_a_1533_, v_a_1534_);
lean_dec(v_s_1532_);
return v_res_1535_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_applyFVarSubst___boxed(lean_object* v_s_1536_, lean_object* v_x_1537_){
_start:
{
lean_object* v_res_1538_; 
v_res_1538_ = l_Lean_Meta_Match_Example_applyFVarSubst(v_s_1536_, v_x_1537_);
lean_dec(v_s_1536_);
return v_res_1538_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_varsToUnderscore(lean_object* v_x_1539_){
_start:
{
switch(lean_obj_tag(v_x_1539_))
{
case 0:
{
lean_object* v___x_1540_; 
lean_dec_ref_known(v_x_1539_, 1);
v___x_1540_ = lean_box(1);
return v___x_1540_;
}
case 2:
{
lean_object* v_a_1541_; lean_object* v_a_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1551_; 
v_a_1541_ = lean_ctor_get(v_x_1539_, 0);
v_a_1542_ = lean_ctor_get(v_x_1539_, 1);
v_isSharedCheck_1551_ = !lean_is_exclusive(v_x_1539_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1544_ = v_x_1539_;
v_isShared_1545_ = v_isSharedCheck_1551_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_a_1542_);
lean_inc(v_a_1541_);
lean_dec(v_x_1539_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1551_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v___x_1549_; 
v___x_1546_ = lean_box(0);
v___x_1547_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Example_varsToUnderscore_spec__0(v_a_1542_, v___x_1546_);
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 1, v___x_1547_);
v___x_1549_ = v___x_1544_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_a_1541_);
lean_ctor_set(v_reuseFailAlloc_1550_, 1, v___x_1547_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
}
case 4:
{
lean_object* v_a_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1561_; 
v_a_1552_ = lean_ctor_get(v_x_1539_, 0);
v_isSharedCheck_1561_ = !lean_is_exclusive(v_x_1539_);
if (v_isSharedCheck_1561_ == 0)
{
v___x_1554_ = v_x_1539_;
v_isShared_1555_ = v_isSharedCheck_1561_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_a_1552_);
lean_dec(v_x_1539_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1561_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1559_; 
v___x_1556_ = lean_box(0);
v___x_1557_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Example_varsToUnderscore_spec__0(v_a_1552_, v___x_1556_);
if (v_isShared_1555_ == 0)
{
lean_ctor_set(v___x_1554_, 0, v___x_1557_);
v___x_1559_ = v___x_1554_;
goto v_reusejp_1558_;
}
else
{
lean_object* v_reuseFailAlloc_1560_; 
v_reuseFailAlloc_1560_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1560_, 0, v___x_1557_);
v___x_1559_ = v_reuseFailAlloc_1560_;
goto v_reusejp_1558_;
}
v_reusejp_1558_:
{
return v___x_1559_;
}
}
}
default: 
{
return v_x_1539_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_varsToUnderscore_spec__0(lean_object* v_a_1562_, lean_object* v_a_1563_){
_start:
{
if (!lean_is_scalar(v_a_1562_))
{
lean_object* v_head_1565_; lean_object* v_tail_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1575_; 
v_head_1565_ = lean_ctor_get(v_a_1562_, 0);
v_tail_1566_ = lean_ctor_get(v_a_1562_, 1);
v_isSharedCheck_1575_ = !lean_is_exclusive(v_a_1562_);
if (v_isSharedCheck_1575_ == 0)
{
v___x_1568_ = v_a_1562_;
v_isShared_1569_ = v_isSharedCheck_1575_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_tail_1566_);
lean_inc(v_head_1565_);
lean_dec(v_a_1562_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1575_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___x_1570_; lean_object* v___x_1572_; 
v___x_1570_ = l_Lean_Meta_Match_Example_varsToUnderscore(v_head_1565_);
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 1, v_a_1563_);
lean_ctor_set(v___x_1568_, 0, v___x_1570_);
v___x_1572_ = v___x_1568_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v___x_1570_);
lean_ctor_set(v_reuseFailAlloc_1574_, 1, v_a_1563_);
v___x_1572_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
v_a_1562_ = v_tail_1566_;
v_a_1563_ = v___x_1572_;
goto _start;
}
}
}
else
{
lean_object* v___x_1564_; 
v___x_1564_ = l_List_reverse___redArg(v_a_1563_);
return v___x_1564_;
}
}
}
static lean_object* _init_l_List_foldl___at___00Lean_Meta_Match_Example_toMessageData_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1581_; lean_object* v___x_1582_; 
v___x_1581_ = ((lean_object*)(l_List_foldl___at___00Lean_Meta_Match_Pattern_toMessageData_spec__0___closed__0));
v___x_1582_ = l_Lean_stringToMessageData(v___x_1581_);
return v___x_1582_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Meta_Match_Example_toMessageData_spec__0(lean_object* v_x_1583_, lean_object* v_x_1584_){
_start:
{
if (!lean_is_scalar(v_x_1584_))
{
lean_object* v_head_1585_; lean_object* v_tail_1586_; lean_object* v___x_1588_; uint8_t v_isShared_1589_; uint8_t v_isSharedCheck_1597_; 
v_head_1585_ = lean_ctor_get(v_x_1584_, 0);
v_tail_1586_ = lean_ctor_get(v_x_1584_, 1);
v_isSharedCheck_1597_ = !lean_is_exclusive(v_x_1584_);
if (v_isSharedCheck_1597_ == 0)
{
v___x_1588_ = v_x_1584_;
v_isShared_1589_ = v_isSharedCheck_1597_;
goto v_resetjp_1587_;
}
else
{
lean_inc(v_tail_1586_);
lean_inc(v_head_1585_);
lean_dec(v_x_1584_);
v___x_1588_ = lean_box(0);
v_isShared_1589_ = v_isSharedCheck_1597_;
goto v_resetjp_1587_;
}
v_resetjp_1587_:
{
lean_object* v___x_1590_; lean_object* v___x_1592_; 
v___x_1590_ = lean_obj_once(&l_List_foldl___at___00Lean_Meta_Match_Example_toMessageData_spec__0___closed__0, &l_List_foldl___at___00Lean_Meta_Match_Example_toMessageData_spec__0___closed__0_once, _init_l_List_foldl___at___00Lean_Meta_Match_Example_toMessageData_spec__0___closed__0);
if (v_isShared_1589_ == 0)
{
lean_ctor_set_tag(v___x_1588_, 8);
lean_ctor_set(v___x_1588_, 1, v___x_1590_);
lean_ctor_set(v___x_1588_, 0, v_x_1583_);
v___x_1592_ = v___x_1588_;
goto v_reusejp_1591_;
}
else
{
lean_object* v_reuseFailAlloc_1596_; 
v_reuseFailAlloc_1596_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1596_, 0, v_x_1583_);
lean_ctor_set(v_reuseFailAlloc_1596_, 1, v___x_1590_);
v___x_1592_ = v_reuseFailAlloc_1596_;
goto v_reusejp_1591_;
}
v_reusejp_1591_:
{
lean_object* v___x_1593_; lean_object* v___x_1594_; 
v___x_1593_ = l_Lean_Meta_Match_Example_toMessageData(v_head_1585_);
v___x_1594_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1594_, 0, v___x_1592_);
lean_ctor_set(v___x_1594_, 1, v___x_1593_);
v_x_1583_ = v___x_1594_;
v_x_1584_ = v_tail_1586_;
goto _start;
}
}
}
else
{
return v_x_1583_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Example_toMessageData(lean_object* v_x_1603_){
_start:
{
switch(lean_obj_tag(v_x_1603_))
{
case 0:
{
lean_object* v_a_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; 
v_a_1604_ = lean_ctor_get(v_x_1603_, 0);
lean_inc(v_a_1604_);
lean_dec_ref_known(v_x_1603_, 1);
v___x_1605_ = l_Lean_mkFVar(v_a_1604_);
v___x_1606_ = l_Lean_MessageData_ofExpr(v___x_1605_);
return v___x_1606_;
}
case 1:
{
lean_object* v___x_1607_; 
v___x_1607_ = ((lean_object*)(l_Lean_Meta_Match_Example_toMessageData___closed__2));
return v___x_1607_;
}
case 2:
{
lean_object* v_a_1608_; 
v_a_1608_ = lean_ctor_get(v_x_1603_, 1);
if (lean_obj_tag(v_a_1608_) == 0)
{
lean_object* v_a_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; 
v_a_1609_ = lean_ctor_get(v_x_1603_, 0);
lean_inc(v_a_1609_);
lean_dec_ref_known(v_x_1603_, 2);
v___x_1610_ = lean_box(0);
v___x_1611_ = l_Lean_mkConst(v_a_1609_, v___x_1610_);
v___x_1612_ = l_Lean_MessageData_ofExpr(v___x_1611_);
return v___x_1612_;
}
else
{
lean_object* v_a_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1628_; 
lean_inc(v_a_1608_);
v_a_1613_ = lean_ctor_get(v_x_1603_, 0);
v_isSharedCheck_1628_ = !lean_is_exclusive(v_x_1603_);
if (v_isSharedCheck_1628_ == 0)
{
lean_object* v_unused_1629_; 
v_unused_1629_ = lean_ctor_get(v_x_1603_, 1);
lean_dec(v_unused_1629_);
v___x_1615_ = v_x_1603_;
v_isShared_1616_ = v_isSharedCheck_1628_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_a_1613_);
lean_dec(v_x_1603_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1628_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v___x_1617_; uint8_t v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1621_; 
v___x_1617_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__5, &l_Lean_Meta_Match_Pattern_toMessageData___closed__5_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__5);
v___x_1618_ = 0;
v___x_1619_ = l_Lean_MessageData_ofConstName(v_a_1613_, v___x_1618_);
if (v_isShared_1616_ == 0)
{
lean_ctor_set_tag(v___x_1615_, 8);
lean_ctor_set(v___x_1615_, 1, v___x_1619_);
lean_ctor_set(v___x_1615_, 0, v___x_1617_);
v___x_1621_ = v___x_1615_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1627_; 
v_reuseFailAlloc_1627_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1627_, 0, v___x_1617_);
lean_ctor_set(v_reuseFailAlloc_1627_, 1, v___x_1619_);
v___x_1621_ = v_reuseFailAlloc_1627_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; 
v___x_1622_ = ((lean_object*)(l_Lean_Meta_Match_Pattern_toMessageData___closed__6));
v___x_1623_ = l_List_foldl___at___00Lean_Meta_Match_Example_toMessageData_spec__0(v___x_1622_, v_a_1608_);
v___x_1624_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1624_, 0, v___x_1621_);
lean_ctor_set(v___x_1624_, 1, v___x_1623_);
v___x_1625_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__3, &l_Lean_Meta_Match_Pattern_toMessageData___closed__3_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__3);
v___x_1626_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1626_, 0, v___x_1624_);
lean_ctor_set(v___x_1626_, 1, v___x_1625_);
return v___x_1626_;
}
}
}
}
case 3:
{
lean_object* v_a_1630_; lean_object* v___x_1631_; 
v_a_1630_ = lean_ctor_get(v_x_1603_, 0);
lean_inc_ref(v_a_1630_);
lean_dec_ref_known(v_x_1603_, 1);
v___x_1631_ = l_Lean_MessageData_ofExpr(v_a_1630_);
return v___x_1631_;
}
case 4:
{
lean_object* v_a_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; 
v_a_1632_ = lean_ctor_get(v_x_1603_, 0);
lean_inc(v_a_1632_);
lean_dec_ref_known(v_x_1603_, 1);
v___x_1633_ = ((lean_object*)(l_Lean_Meta_Match_Example_toMessageData___closed__5));
v___x_1634_ = lean_box(0);
v___x_1635_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Example_toMessageData_spec__1(v_a_1632_, v___x_1634_);
v___x_1636_ = l_Lean_MessageData_ofList(v___x_1635_);
v___x_1637_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1637_, 0, v___x_1633_);
lean_ctor_set(v___x_1637_, 1, v___x_1636_);
return v___x_1637_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_Example_toMessageData_spec__1(lean_object* v_a_1638_, lean_object* v_a_1639_){
_start:
{
if (!lean_is_scalar(v_a_1638_))
{
lean_object* v_head_1641_; lean_object* v_tail_1642_; lean_object* v___x_1644_; uint8_t v_isShared_1645_; uint8_t v_isSharedCheck_1651_; 
v_head_1641_ = lean_ctor_get(v_a_1638_, 0);
v_tail_1642_ = lean_ctor_get(v_a_1638_, 1);
v_isSharedCheck_1651_ = !lean_is_exclusive(v_a_1638_);
if (v_isSharedCheck_1651_ == 0)
{
v___x_1644_ = v_a_1638_;
v_isShared_1645_ = v_isSharedCheck_1651_;
goto v_resetjp_1643_;
}
else
{
lean_inc(v_tail_1642_);
lean_inc(v_head_1641_);
lean_dec(v_a_1638_);
v___x_1644_ = lean_box(0);
v_isShared_1645_ = v_isSharedCheck_1651_;
goto v_resetjp_1643_;
}
v_resetjp_1643_:
{
lean_object* v___x_1646_; lean_object* v___x_1648_; 
v___x_1646_ = l_Lean_Meta_Match_Example_toMessageData(v_head_1641_);
if (v_isShared_1645_ == 0)
{
lean_ctor_set(v___x_1644_, 1, v_a_1639_);
lean_ctor_set(v___x_1644_, 0, v___x_1646_);
v___x_1648_ = v___x_1644_;
goto v_reusejp_1647_;
}
else
{
lean_object* v_reuseFailAlloc_1650_; 
v_reuseFailAlloc_1650_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1650_, 0, v___x_1646_);
lean_ctor_set(v_reuseFailAlloc_1650_, 1, v_a_1639_);
v___x_1648_ = v_reuseFailAlloc_1650_;
goto v_reusejp_1647_;
}
v_reusejp_1647_:
{
v_a_1638_ = v_tail_1642_;
v_a_1639_ = v___x_1648_;
goto _start;
}
}
}
else
{
lean_object* v___x_1640_; 
v___x_1640_ = l_List_reverse___redArg(v_a_1639_);
return v___x_1640_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_examplesToMessageData_spec__0(lean_object* v_a_1652_, lean_object* v_a_1653_){
_start:
{
if (!lean_is_scalar(v_a_1652_))
{
lean_object* v_head_1655_; lean_object* v_tail_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1666_; 
v_head_1655_ = lean_ctor_get(v_a_1652_, 0);
v_tail_1656_ = lean_ctor_get(v_a_1652_, 1);
v_isSharedCheck_1666_ = !lean_is_exclusive(v_a_1652_);
if (v_isSharedCheck_1666_ == 0)
{
v___x_1658_ = v_a_1652_;
v_isShared_1659_ = v_isSharedCheck_1666_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_tail_1656_);
lean_inc(v_head_1655_);
lean_dec(v_a_1652_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1666_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1663_; 
v___x_1660_ = l_Lean_Meta_Match_Example_varsToUnderscore(v_head_1655_);
v___x_1661_ = l_Lean_Meta_Match_Example_toMessageData(v___x_1660_);
if (v_isShared_1659_ == 0)
{
lean_ctor_set(v___x_1658_, 1, v_a_1653_);
lean_ctor_set(v___x_1658_, 0, v___x_1661_);
v___x_1663_ = v___x_1658_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v___x_1661_);
lean_ctor_set(v_reuseFailAlloc_1665_, 1, v_a_1653_);
v___x_1663_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
v_a_1652_ = v_tail_1656_;
v_a_1653_ = v___x_1663_;
goto _start;
}
}
}
else
{
lean_object* v___x_1654_; 
v___x_1654_ = l_List_reverse___redArg(v_a_1653_);
return v___x_1654_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_examplesToMessageData(lean_object* v_cex_1667_){
_start:
{
lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1668_ = lean_box(0);
v___x_1669_ = l_List_mapTR_loop___at___00Lean_Meta_Match_examplesToMessageData_spec__0(v_cex_1667_, v___x_1668_);
v___x_1670_ = ((lean_object*)(l_Lean_Meta_Match_Pattern_toMessageData___closed__11));
v___x_1671_ = l_Lean_MessageData_joinSep(v___x_1669_, v___x_1670_);
return v___x_1671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0___redArg(lean_object* v_mvarId_1677_, lean_object* v_x_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_){
_start:
{
lean_object* v___y_1684_; uint8_t v___y_1685_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1677_, v_x_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_);
v___y_1684_ = _res.v0;
v___y_1685_ = _res.v1;
}
if (v___y_1685_ == 0)
{
uint8_t v_tag_1686_; 
v_tag_1686_ = 0;
struct lean_results_1 _res = {v___y_1684_, v_tag_1686_};
return _res;
}
else
{
uint8_t v_tag_1687_; 
v_tag_1687_ = 1;
struct lean_results_1 _res = {v___y_1684_, v_tag_1687_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0___redArg___boxed(lean_object* v_mvarId_1688_, lean_object* v_x_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v_res_1695_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0___redArg(v_mvarId_1688_, v_x_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
v_res_1695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1695_, 0, _res.v0);
}
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
return v_res_1695_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0(lean_object* v_00_u03b1_1696_, lean_object* v_mvarId_1697_, lean_object* v_x_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0___redArg(v_mvarId_1697_, v_x_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0___boxed(lean_object* v_00_u03b1_1706_, lean_object* v_mvarId_1707_, lean_object* v_x_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_){
_start:
{
lean_object* v_res_1714_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0(v_00_u03b1_1706_, v_mvarId_1707_, v_x_1708_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_);
v_res_1714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1714_, 0, _res.v0);
}
lean_dec(v___y_1712_);
lean_dec_ref(v___y_1711_);
lean_dec(v___y_1710_);
lean_dec_ref(v___y_1709_);
return v_res_1714_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_withGoalOf___redArg(lean_object* v_p_1715_, lean_object* v_x_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_){
_start:
{
lean_object* v_mvarId_1722_; 
v_mvarId_1722_ = lean_ctor_get(v_p_1715_, 0);
lean_inc(v_mvarId_1722_);
lean_dec_ref(v_p_1715_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_Match_withGoalOf_spec__0___redArg(v_mvarId_1722_, v_x_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_withGoalOf___redArg___boxed(lean_object* v_p_1725_, lean_object* v_x_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_, lean_object* v_a_1731_){
_start:
{
lean_object* v_res_1732_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_withGoalOf___redArg(v_p_1725_, v_x_1726_, v_a_1727_, v_a_1728_, v_a_1729_, v_a_1730_);
v_res_1732_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1732_, 0, _res.v0);
}
lean_dec(v_a_1730_);
lean_dec_ref(v_a_1729_);
lean_dec(v_a_1728_);
lean_dec_ref(v_a_1727_);
return v_res_1732_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_withGoalOf(lean_object* v_00_u03b1_1733_, lean_object* v_p_1734_, lean_object* v_x_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_){
_start:
{
return l_Lean_Meta_Match_withGoalOf___redArg(v_p_1734_, v_x_1735_, v_a_1736_, v_a_1737_, v_a_1738_, v_a_1739_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_withGoalOf___boxed(lean_object* v_00_u03b1_1743_, lean_object* v_p_1744_, lean_object* v_x_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_){
_start:
{
lean_object* v_res_1751_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_withGoalOf(v_00_u03b1_1743_, v_p_1744_, v_x_1745_, v_a_1746_, v_a_1747_, v_a_1748_, v_a_1749_);
v_res_1751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1751_, 0, _res.v0);
}
lean_dec(v_a_1749_);
lean_dec_ref(v_a_1748_);
lean_dec(v_a_1747_);
lean_dec_ref(v_a_1746_);
return v_res_1751_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__0(lean_object* v_x_1752_, lean_object* v_x_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_){
_start:
{
if (!lean_is_scalar(v_x_1752_))
{
lean_object* v_head_1761_; lean_object* v_tail_1762_; lean_object* v___x_1764_; uint8_t v_isShared_1765_; uint8_t v_isSharedCheck_1774_; 
v_head_1761_ = lean_ctor_get(v_x_1752_, 0);
v_tail_1762_ = lean_ctor_get(v_x_1752_, 1);
v_isSharedCheck_1774_ = !lean_is_exclusive(v_x_1752_);
if (v_isSharedCheck_1774_ == 0)
{
v___x_1764_ = v_x_1752_;
v_isShared_1765_ = v_isSharedCheck_1774_;
goto v_resetjp_1763_;
}
else
{
lean_inc(v_tail_1762_);
lean_inc(v_head_1761_);
lean_dec(v_x_1752_);
v___x_1764_ = lean_box(0);
v_isShared_1765_ = v_isSharedCheck_1774_;
goto v_resetjp_1763_;
}
v_resetjp_1763_:
{
lean_object* v___y_1766_; uint8_t v___y_1767_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_Alt_toMessageData(v_head_1761_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_);
v___y_1766_ = _res.v0;
v___y_1767_ = _res.v1;
}
if (v___y_1767_ == 0)
{
lean_object* v___x_1769_; 
if (v_isShared_1765_ == 0)
{
lean_ctor_set(v___x_1764_, 1, v_x_1753_);
lean_ctor_set(v___x_1764_, 0, v___y_1766_);
v___x_1769_ = v___x_1764_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1772_; 
v_reuseFailAlloc_1772_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1772_, 0, v___y_1766_);
lean_ctor_set(v_reuseFailAlloc_1772_, 1, v_x_1753_);
v___x_1769_ = v_reuseFailAlloc_1772_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
v_x_1752_ = v_tail_1762_;
v_x_1753_ = v___x_1769_;
goto _start;
}
}
else
{
uint8_t v_tag_1773_; 
lean_del_object(v___x_1764_);
lean_dec(v_tail_1762_);
lean_dec(v_x_1753_);
v_tag_1773_ = 1;
struct lean_results_1 _res = {v___y_1766_, v_tag_1773_};
return _res;
}
}
}
else
{
lean_object* v___x_1759_; uint8_t v_tag_1760_; 
v___x_1759_ = l_List_reverse___redArg(v_x_1753_);
v_tag_1760_ = 0;
struct lean_results_1 _res = {v___x_1759_, v_tag_1760_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__0___boxed(lean_object* v_x_1775_, lean_object* v_x_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_){
_start:
{
lean_object* v_res_1782_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__0(v_x_1775_, v_x_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_);
v_res_1782_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1782_, 0, _res.v0);
}
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
lean_dec(v___y_1778_);
lean_dec_ref(v___y_1777_);
return v_res_1782_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__1(lean_object* v_x_1783_, lean_object* v_x_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
if (!lean_is_scalar(v_x_1783_))
{
lean_object* v_head_1792_; lean_object* v_tail_1793_; lean_object* v___x_1795_; uint8_t v_isShared_1796_; uint8_t v_isSharedCheck_1813_; 
v_head_1792_ = lean_ctor_get(v_x_1783_, 0);
v_tail_1793_ = lean_ctor_get(v_x_1783_, 1);
v_isSharedCheck_1813_ = !lean_is_exclusive(v_x_1783_);
if (v_isSharedCheck_1813_ == 0)
{
v___x_1795_ = v_x_1783_;
v_isShared_1796_ = v_isSharedCheck_1813_;
goto v_resetjp_1794_;
}
else
{
lean_inc(v_tail_1793_);
lean_inc(v_head_1792_);
lean_dec(v_x_1783_);
v___x_1795_ = lean_box(0);
v_isShared_1796_ = v_isSharedCheck_1813_;
goto v_resetjp_1794_;
}
v_resetjp_1794_:
{
lean_object* v___x_1797_; 
lean_inc(v_head_1792_);
v___x_1797_ = lean_infer_type(v_head_1792_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_);
if (lean_ptr_tag(v___x_1797_) == 0)
{
lean_object* v_a_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1807_; 
v_a_1798_ = lean_ctor_get(v___x_1797_, 0);
lean_inc(v_a_1798_);
lean_dec_ref_known(v___x_1797_, 1);
v___x_1799_ = l_Lean_MessageData_ofExpr(v_head_1792_);
v___x_1800_ = lean_obj_once(&l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__1, &l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__1_once, _init_l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__4___closed__1);
v___x_1801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1801_, 0, v___x_1799_);
lean_ctor_set(v___x_1801_, 1, v___x_1800_);
v___x_1802_ = l_Lean_MessageData_ofExpr(v_a_1798_);
v___x_1803_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1801_);
lean_ctor_set(v___x_1803_, 1, v___x_1802_);
v___x_1804_ = lean_obj_once(&l_Lean_Meta_Match_Pattern_toMessageData___closed__3, &l_Lean_Meta_Match_Pattern_toMessageData___closed__3_once, _init_l_Lean_Meta_Match_Pattern_toMessageData___closed__3);
v___x_1805_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1805_, 0, v___x_1803_);
lean_ctor_set(v___x_1805_, 1, v___x_1804_);
if (v_isShared_1796_ == 0)
{
lean_ctor_set(v___x_1795_, 1, v_x_1784_);
lean_ctor_set(v___x_1795_, 0, v___x_1805_);
v___x_1807_ = v___x_1795_;
goto v_reusejp_1806_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v___x_1805_);
lean_ctor_set(v_reuseFailAlloc_1810_, 1, v_x_1784_);
v___x_1807_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1806_;
}
v_reusejp_1806_:
{
v_x_1783_ = v_tail_1793_;
v_x_1784_ = v___x_1807_;
goto _start;
}
}
else
{
lean_object* v_a_1811_; uint8_t v_tag_1812_; 
lean_del_object(v___x_1795_);
lean_dec(v_tail_1793_);
lean_dec(v_head_1792_);
lean_dec(v_x_1784_);
v_a_1811_ = lean_ctor_get(v___x_1797_, 0);
lean_inc(v_a_1811_);
lean_dec_ref_known(v___x_1797_, 1);
v_tag_1812_ = 1;
struct lean_results_1 _res = {v_a_1811_, v_tag_1812_};
return _res;
}
}
}
else
{
lean_object* v___x_1790_; uint8_t v_tag_1791_; 
v___x_1790_ = l_List_reverse___redArg(v_x_1784_);
v_tag_1791_ = 0;
struct lean_results_1 _res = {v___x_1790_, v_tag_1791_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__1___boxed(lean_object* v_x_1814_, lean_object* v_x_1815_, lean_object* v___y_1816_, lean_object* v___y_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_){
_start:
{
lean_object* v_res_1821_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__1(v_x_1814_, v_x_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_);
v_res_1821_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1821_, 0, _res.v0);
}
lean_dec(v___y_1819_);
lean_dec_ref(v___y_1818_);
lean_dec(v___y_1817_);
lean_dec_ref(v___y_1816_);
return v_res_1821_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1823_; lean_object* v___x_1824_; 
v___x_1823_ = ((lean_object*)(l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__0));
v___x_1824_ = l_Lean_stringToMessageData(v___x_1823_);
return v___x_1824_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; 
v___x_1826_ = ((lean_object*)(l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__2));
v___x_1827_ = l_Lean_stringToMessageData(v___x_1826_);
return v___x_1827_;
}
}
static lean_object* _init_l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__6(void){
_start:
{
lean_object* v___x_1831_; lean_object* v___x_1832_; 
v___x_1831_ = ((lean_object*)(l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__5));
v___x_1832_ = l_Lean_stringToMessageData(v___x_1831_);
return v___x_1832_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Problem_toMessageData___lam__0(lean_object* v_alts_1833_, lean_object* v___x_1834_, lean_object* v_vars_1835_, lean_object* v_examples_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_){
_start:
{
lean_object* v___y_1842_; uint8_t v___y_1843_; 
lean_inc(v___x_1834_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__0(v_alts_1833_, v___x_1834_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v___y_1842_ = _res.v0;
v___y_1843_ = _res.v1;
}
if (v___y_1843_ == 0)
{
lean_object* v___y_1844_; uint8_t v___y_1845_; 
lean_inc(v___x_1834_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_Problem_toMessageData_spec__1(v_vars_1835_, v___x_1834_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v___y_1844_ = _res.v0;
v___y_1845_ = _res.v1;
}
if (v___y_1845_ == 0)
{
lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; uint8_t v_tag_1862_; 
v___x_1846_ = lean_obj_once(&l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__1, &l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__1_once, _init_l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__1);
v___x_1847_ = l_List_mapTR_loop___at___00Lean_Meta_Match_Alt_toMessageData_spec__0(v___y_1844_, v___x_1834_);
v___x_1848_ = l_Lean_MessageData_ofList(v___x_1847_);
v___x_1849_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1846_);
lean_ctor_set(v___x_1849_, 1, v___x_1848_);
v___x_1850_ = lean_obj_once(&l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__3, &l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__3_once, _init_l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__3);
v___x_1851_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1851_, 0, v___x_1849_);
lean_ctor_set(v___x_1851_, 1, v___x_1850_);
v___x_1852_ = ((lean_object*)(l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__4));
v___x_1853_ = l_Lean_MessageData_joinSep(v___y_1842_, v___x_1852_);
v___x_1854_ = l_Lean_indentD(v___x_1853_);
v___x_1855_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1851_);
lean_ctor_set(v___x_1855_, 1, v___x_1854_);
v___x_1856_ = lean_obj_once(&l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__6, &l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__6_once, _init_l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__6);
v___x_1857_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1855_);
lean_ctor_set(v___x_1857_, 1, v___x_1856_);
v___x_1858_ = l_Lean_Meta_Match_examplesToMessageData(v_examples_1836_);
v___x_1859_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1857_);
lean_ctor_set(v___x_1859_, 1, v___x_1858_);
v___x_1860_ = lean_obj_once(&l_Lean_Meta_Match_Alt_toMessageData___closed__5, &l_Lean_Meta_Match_Alt_toMessageData___closed__5_once, _init_l_Lean_Meta_Match_Alt_toMessageData___closed__5);
v___x_1861_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1859_);
lean_ctor_set(v___x_1861_, 1, v___x_1860_);
v_tag_1862_ = 0;
struct lean_results_1 _res = {v___x_1861_, v_tag_1862_};
return _res;
}
else
{
uint8_t v_tag_1863_; 
lean_dec(v___y_1842_);
lean_dec(v_examples_1836_);
lean_dec(v___x_1834_);
v_tag_1863_ = 1;
struct lean_results_1 _res = {v___y_1844_, v_tag_1863_};
return _res;
}
}
else
{
uint8_t v_tag_1864_; 
lean_dec(v_examples_1836_);
lean_dec(v_vars_1835_);
lean_dec(v___x_1834_);
v_tag_1864_ = 1;
struct lean_results_1 _res = {v___y_1842_, v_tag_1864_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Problem_toMessageData___lam__0___boxed(lean_object* v_alts_1865_, lean_object* v___x_1866_, lean_object* v_vars_1867_, lean_object* v_examples_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_){
_start:
{
lean_object* v_res_1874_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_Problem_toMessageData___lam__0(v_alts_1865_, v___x_1866_, v_vars_1867_, v_examples_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_);
v_res_1874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1874_, 0, _res.v0);
}
lean_dec(v___y_1872_);
lean_dec_ref(v___y_1871_);
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
return v_res_1874_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_Problem_toMessageData(lean_object* v_p_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_){
_start:
{
lean_object* v_vars_1881_; lean_object* v_alts_1882_; lean_object* v_examples_1883_; lean_object* v___x_1884_; lean_object* v___f_1885_; 
v_vars_1881_ = lean_ctor_get(v_p_1875_, 1);
v_alts_1882_ = lean_ctor_get(v_p_1875_, 2);
v_examples_1883_ = lean_ctor_get(v_p_1875_, 3);
v___x_1884_ = lean_box(0);
lean_inc(v_examples_1883_);
lean_inc(v_vars_1881_);
lean_inc(v_alts_1882_);
v___f_1885_ = lean_alloc_closure((void*)(l_Lean_Meta_Match_Problem_toMessageData___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1885_, 0, v_alts_1882_);
lean_closure_set(v___f_1885_, 1, v___x_1884_);
lean_closure_set(v___f_1885_, 2, v_vars_1881_);
lean_closure_set(v___f_1885_, 3, v_examples_1883_);
return l_Lean_Meta_Match_withGoalOf___redArg(v_p_1875_, v___f_1885_, v_a_1876_, v_a_1877_, v_a_1878_, v_a_1879_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_Problem_toMessageData___boxed(lean_object* v_p_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_){
_start:
{
lean_object* v_res_1894_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_Problem_toMessageData(v_p_1888_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_);
v_res_1894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1894_, 0, _res.v0);
}
lean_dec(v_a_1892_);
lean_dec_ref(v_a_1891_);
lean_dec(v_a_1890_);
lean_dec_ref(v_a_1889_);
return v_res_1894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_counterExampleToMessageData(lean_object* v_cex_1895_){
_start:
{
lean_object* v___x_1896_; 
v___x_1896_ = l_Lean_Meta_Match_examplesToMessageData(v_cex_1895_);
return v___x_1896_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Match_counterExamplesToMessageData_spec__0(lean_object* v_a_1897_, lean_object* v_a_1898_){
_start:
{
if (!lean_is_scalar(v_a_1897_))
{
lean_object* v_head_1900_; lean_object* v_tail_1901_; lean_object* v___x_1903_; uint8_t v_isShared_1904_; uint8_t v_isSharedCheck_1910_; 
v_head_1900_ = lean_ctor_get(v_a_1897_, 0);
v_tail_1901_ = lean_ctor_get(v_a_1897_, 1);
v_isSharedCheck_1910_ = !lean_is_exclusive(v_a_1897_);
if (v_isSharedCheck_1910_ == 0)
{
v___x_1903_ = v_a_1897_;
v_isShared_1904_ = v_isSharedCheck_1910_;
goto v_resetjp_1902_;
}
else
{
lean_inc(v_tail_1901_);
lean_inc(v_head_1900_);
lean_dec(v_a_1897_);
v___x_1903_ = lean_box(0);
v_isShared_1904_ = v_isSharedCheck_1910_;
goto v_resetjp_1902_;
}
v_resetjp_1902_:
{
lean_object* v___x_1905_; lean_object* v___x_1907_; 
v___x_1905_ = l_Lean_Meta_Match_examplesToMessageData(v_head_1900_);
if (v_isShared_1904_ == 0)
{
lean_ctor_set(v___x_1903_, 1, v_a_1898_);
lean_ctor_set(v___x_1903_, 0, v___x_1905_);
v___x_1907_ = v___x_1903_;
goto v_reusejp_1906_;
}
else
{
lean_object* v_reuseFailAlloc_1909_; 
v_reuseFailAlloc_1909_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1909_, 0, v___x_1905_);
lean_ctor_set(v_reuseFailAlloc_1909_, 1, v_a_1898_);
v___x_1907_ = v_reuseFailAlloc_1909_;
goto v_reusejp_1906_;
}
v_reusejp_1906_:
{
v_a_1897_ = v_tail_1901_;
v_a_1898_ = v___x_1907_;
goto _start;
}
}
}
else
{
lean_object* v___x_1899_; 
v___x_1899_ = l_List_reverse___redArg(v_a_1898_);
return v___x_1899_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_counterExamplesToMessageData(lean_object* v_cexs_1911_){
_start:
{
lean_object* v___x_1912_; lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1912_ = lean_array_to_list(v_cexs_1911_);
v___x_1913_ = lean_box(0);
v___x_1914_ = l_List_mapTR_loop___at___00Lean_Meta_Match_counterExamplesToMessageData_spec__0(v___x_1912_, v___x_1913_);
v___x_1915_ = ((lean_object*)(l_Lean_Meta_Match_Problem_toMessageData___lam__0___closed__4));
v___x_1916_ = l_Lean_MessageData_joinSep(v___x_1914_, v___x_1915_);
return v___x_1916_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___redArg(lean_object* v_msg_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_){
_start:
{
lean_object* v_ref_1923_; lean_object* v___y_1924_; uint8_t v___y_1925_; lean_object* v___x_1926_; uint8_t v_tag_1927_; 
v_ref_1923_ = lean_ctor_get(v___y_1920_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_Meta_Match_Alt_toMessageData_spec__2(v_msg_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
v___y_1924_ = _res.v0;
v___y_1925_ = _res.v1;
}
lean_inc(v_ref_1923_);
v___x_1926_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1926_, 0, v_ref_1923_);
lean_ctor_set(v___x_1926_, 1, v___y_1924_);
v_tag_1927_ = 1;
struct lean_results_1 _res = {v___x_1926_, v_tag_1927_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___redArg___boxed(lean_object* v_msg_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_){
_start:
{
lean_object* v_res_1934_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___redArg(v_msg_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_);
v_res_1934_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1934_, 0, _res.v0);
}
lean_dec(v___y_1932_);
lean_dec_ref(v___y_1931_);
lean_dec(v___y_1930_);
lean_dec_ref(v___y_1929_);
return v_res_1934_;
}
}
static lean_object* _init_l_Lean_Meta_Match_toPattern___closed__1(void){
_start:
{
lean_object* v___x_1936_; lean_object* v___x_1937_; 
v___x_1936_ = ((lean_object*)(l_Lean_Meta_Match_toPattern___closed__0));
v___x_1937_ = l_Lean_stringToMessageData(v___x_1936_);
return v___x_1937_;
}
}
static lean_object* _init_l_Lean_Meta_Match_toPattern___closed__3(void){
_start:
{
lean_object* v___x_1939_; lean_object* v___x_1940_; 
v___x_1939_ = ((lean_object*)(l_Lean_Meta_Match_toPattern___closed__2));
v___x_1940_ = l_Lean_stringToMessageData(v___x_1939_);
return v___x_1940_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Match_toPattern_spec__1(size_t v_sz_1941_, size_t v_i_1942_, lean_object* v_bs_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_){
_start:
{
uint8_t v___x_1949_; 
v___x_1949_ = lean_usize_dec_lt(v_i_1942_, v_sz_1941_);
if (v___x_1949_ == 0)
{
uint8_t v_tag_1950_; 
v_tag_1950_ = 0;
struct lean_results_1 _res = {v_bs_1943_, v_tag_1950_};
return _res;
}
else
{
lean_object* v_v_1951_; lean_object* v___x_1952_; lean_object* v_bs_x27_1953_; lean_object* v___y_1954_; uint8_t v___y_1955_; 
v_v_1951_ = lean_array_uget(v_bs_1943_, v_i_1942_);
v___x_1952_ = lean_unsigned_to_nat(0u);
v_bs_x27_1953_ = lean_array_uset(v_bs_1943_, v_i_1942_, v___x_1952_);
{
struct lean_results_1 _res = l_Lean_Meta_Match_toPattern(v_v_1951_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_);
v___y_1954_ = _res.v0;
v___y_1955_ = _res.v1;
}
if (v___y_1955_ == 0)
{
size_t v___x_1956_; size_t v___x_1957_; lean_object* v___x_1958_; 
v___x_1956_ = ((size_t)1ULL);
v___x_1957_ = lean_usize_add(v_i_1942_, v___x_1956_);
v___x_1958_ = lean_array_uset(v_bs_x27_1953_, v_i_1942_, v___y_1954_);
v_i_1942_ = v___x_1957_;
v_bs_1943_ = v___x_1958_;
goto _start;
}
else
{
uint8_t v_tag_1961_; 
lean_dec_ref(v_bs_x27_1953_);
v_tag_1961_ = 1;
struct lean_results_1 _res = {v___y_1954_, v_tag_1961_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Match_toPattern(lean_object* v_e_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_){
_start:
{
lean_object* v___y_1971_; lean_object* v___y_1972_; lean_object* v___y_1973_; lean_object* v___y_1974_; lean_object* v___y_1981_; lean_object* v___y_1982_; lean_object* v___y_1983_; lean_object* v___y_1984_; lean_object* v___x_1988_; 
v___x_1988_ = l_Lean_inaccessible_x3f(v_e_1964_);
if (!lean_is_scalar(v___x_1988_))
{
lean_object* v_val_2090_; lean_object* v___x_2092_; uint8_t v_isShared_2093_; uint8_t v_isSharedCheck_2098_; 
lean_dec_ref(v_e_1964_);
v_val_2090_ = lean_ctor_get(v___x_1988_, 0);
v_isSharedCheck_2098_ = !lean_is_exclusive(v___x_1988_);
if (v_isSharedCheck_2098_ == 0)
{
v___x_2092_ = v___x_1988_;
v_isShared_2093_ = v_isSharedCheck_2098_;
goto v_resetjp_2091_;
}
else
{
lean_inc(v_val_2090_);
lean_dec(v___x_1988_);
v___x_2092_ = lean_box(0);
v_isShared_2093_ = v_isSharedCheck_2098_;
goto v_resetjp_2091_;
}
v_resetjp_2091_:
{
lean_object* v___x_2095_; 
if (v_isShared_2093_ == 0)
{
lean_ctor_set_tag(v___x_2092_, 0);
v___x_2095_ = v___x_2092_;
goto v_reusejp_2094_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v_val_2090_);
v___x_2095_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2094_;
}
v_reusejp_2094_:
{
uint8_t v_tag_2096_; 
v_tag_2096_ = 0;
struct lean_results_1 _res = {v___x_2095_, v_tag_2096_};
return _res;
}
}
}
else
{
lean_object* v___x_1989_; 
v___x_1989_ = l_Lean_Expr_arrayLit_x3f(v_e_1964_);
if (!lean_is_scalar(v___x_1989_))
{
lean_object* v_val_2075_; lean_object* v_fst_2076_; lean_object* v_snd_2077_; lean_object* v___x_2079_; uint8_t v_isShared_2080_; uint8_t v_isSharedCheck_2089_; 
lean_dec_ref(v_e_1964_);
v_val_2075_ = lean_ctor_get(v___x_1989_, 0);
lean_inc(v_val_2075_);
lean_dec_ref_known(v___x_1989_, 1);
v_fst_2076_ = lean_ctor_get(v_val_2075_, 0);
v_snd_2077_ = lean_ctor_get(v_val_2075_, 1);
v_isSharedCheck_2089_ = !lean_is_exclusive(v_val_2075_);
if (v_isSharedCheck_2089_ == 0)
{
v___x_2079_ = v_val_2075_;
v_isShared_2080_ = v_isSharedCheck_2089_;
goto v_resetjp_2078_;
}
else
{
lean_inc(v_snd_2077_);
lean_inc(v_fst_2076_);
lean_dec(v_val_2075_);
v___x_2079_ = lean_box(0);
v_isShared_2080_ = v_isSharedCheck_2089_;
goto v_resetjp_2078_;
}
v_resetjp_2078_:
{
lean_object* v___x_2081_; lean_object* v___y_2082_; uint8_t v___y_2083_; 
v___x_2081_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_toPattern_spec__2(v_snd_2077_, v___x_2081_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_);
v___y_2082_ = _res.v0;
v___y_2083_ = _res.v1;
}
if (v___y_2083_ == 0)
{
lean_object* v___x_2085_; 
if (v_isShared_2080_ == 0)
{
lean_ctor_set_tag(v___x_2079_, 4);
lean_ctor_set(v___x_2079_, 1, v___y_2082_);
v___x_2085_ = v___x_2079_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2087_; 
v_reuseFailAlloc_2087_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2087_, 0, v_fst_2076_);
lean_ctor_set(v_reuseFailAlloc_2087_, 1, v___y_2082_);
v___x_2085_ = v_reuseFailAlloc_2087_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
uint8_t v_tag_2086_; 
v_tag_2086_ = 0;
struct lean_results_1 _res = {v___x_2085_, v_tag_2086_};
return _res;
}
}
else
{
uint8_t v_tag_2088_; 
lean_del_object(v___x_2079_);
lean_dec(v_fst_2076_);
v_tag_2088_ = 1;
struct lean_results_1 _res = {v___y_2082_, v_tag_2088_};
return _res;
}
}
}
else
{
lean_object* v___x_1990_; 
v___x_1990_ = l_Lean_Meta_Match_isNamedPattern_x3f(v_e_1964_);
if (lean_obj_tag(v___x_1990_) == 1)
{
lean_object* v_val_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___y_1998_; uint8_t v___y_1999_; 
lean_dec_ref(v_e_1964_);
v_val_1991_ = lean_ctor_get(v___x_1990_, 0);
lean_inc(v_val_1991_);
lean_dec_ref_known(v___x_1990_, 1);
v___x_1992_ = lean_unsigned_to_nat(2u);
v___x_1993_ = l_Lean_Expr_getAppNumArgs(v_val_1991_);
v___x_1994_ = lean_nat_sub(v___x_1993_, v___x_1992_);
v___x_1995_ = lean_unsigned_to_nat(1u);
v___x_1996_ = lean_nat_sub(v___x_1994_, v___x_1995_);
lean_dec(v___x_1994_);
v___x_1997_ = l_Lean_Expr_getRevArg_x21(v_val_1991_, v___x_1996_);
{
struct lean_results_1 _res = l_Lean_Meta_Match_toPattern(v___x_1997_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_);
v___y_1998_ = _res.v0;
v___y_1999_ = _res.v1;
}
if (v___y_1999_ == 0)
{
lean_object* v___x_2000_; lean_object* v___x_2001_; lean_object* v___x_2002_; 
v___x_2000_ = lean_nat_sub(v___x_1993_, v___x_1995_);
v___x_2001_ = lean_nat_sub(v___x_2000_, v___x_1995_);
lean_dec(v___x_2000_);
v___x_2002_ = l_Lean_Expr_getRevArg_x21(v_val_1991_, v___x_2001_);
if (lean_ptr_tag(v___x_2002_) == 1)
{
lean_object* v_fvarId_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; lean_object* v___x_2007_; 
v_fvarId_2003_ = lean_ctor_get(v___x_2002_, 0);
lean_inc(v_fvarId_2003_);
lean_dec_ref_known(v___x_2002_, 1);
v___x_2004_ = lean_unsigned_to_nat(3u);
v___x_2005_ = lean_nat_sub(v___x_1993_, v___x_2004_);
lean_dec(v___x_1993_);
v___x_2006_ = lean_nat_sub(v___x_2005_, v___x_1995_);
lean_dec(v___x_2005_);
v___x_2007_ = l_Lean_Expr_getRevArg_x21(v_val_1991_, v___x_2006_);
lean_dec(v_val_1991_);
if (lean_ptr_tag(v___x_2007_) == 1)
{
lean_object* v_fvarId_2008_; lean_object* v___x_2009_; uint8_t v_tag_2010_; 
v_fvarId_2008_ = lean_ctor_get(v___x_2007_, 0);
lean_inc(v_fvarId_2008_);
lean_dec_ref_known(v___x_2007_, 1);
v___x_2009_ = lean_alloc_ctor(5, 3, 0);
lean_ctor_set(v___x_2009_, 0, v_fvarId_2003_);
lean_ctor_set(v___x_2009_, 1, v___y_1998_);
lean_ctor_set(v___x_2009_, 2, v_fvarId_2008_);
v_tag_2010_ = 0;
struct lean_results_1 _res = {v___x_2009_, v_tag_2010_};
return _res;
}
else
{
lean_dec_ref(v___x_2007_);
lean_dec(v_fvarId_2003_);
lean_dec(v___y_1998_);
v___y_1981_ = v_a_1965_;
v___y_1982_ = v_a_1966_;
v___y_1983_ = v_a_1967_;
v___y_1984_ = v_a_1968_;
goto v___jp_1980_;
}
}
else
{
lean_dec_ref(v___x_2002_);
lean_dec(v___y_1998_);
lean_dec(v___x_1993_);
lean_dec(v_val_1991_);
v___y_1981_ = v_a_1965_;
v___y_1982_ = v_a_1966_;
v___y_1983_ = v_a_1967_;
v___y_1984_ = v_a_1968_;
goto v___jp_1980_;
}
}
else
{
lean_dec(v___x_1993_);
lean_dec(v_val_1991_);
struct lean_results_1 _res = {v___y_1998_, v___y_1999_};
return _res;
}
}
else
{
lean_object* v___y_2011_; uint8_t v___y_2012_; 
lean_dec(v___x_1990_);
lean_inc_ref(v_e_1964_);
{
struct lean_results_1 _res = l_Lean_Meta_isMatchValue(v_e_1964_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_);
v___y_2011_ = _res.v0;
v___y_2012_ = _res.v1;
}
if (v___y_2012_ == 0)
{
uint8_t v___x_2013_; 
v___x_2013_ = lean_unbox(v___y_2011_);
lean_dec(v___y_2011_);
if (v___x_2013_ == 0)
{
uint8_t v___x_2014_; 
v___x_2014_ = l_Lean_Expr_isFVar(v_e_1964_);
if (v___x_2014_ == 0)
{
lean_object* v___x_2015_; 
lean_inc_ref(v_e_1964_);
v___x_2015_ = lean_whnf(v_e_1964_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_);
if (lean_ptr_tag(v___x_2015_) == 0)
{
lean_object* v_a_2016_; uint8_t v___x_2017_; 
v_a_2016_ = lean_ctor_get(v___x_2015_, 0);
lean_inc(v_a_2016_);
lean_dec_ref_known(v___x_2015_, 1);
v___x_2017_ = lean_expr_eqv(v_a_2016_, v_e_1964_);
if (v___x_2017_ == 0)
{
lean_dec_ref(v_e_1964_);
v_e_1964_ = v_a_2016_;
goto _start;
}
else
{
lean_object* v___x_2020_; 
lean_dec(v_a_2016_);
v___x_2020_ = l_Lean_Expr_getAppFn(v_e_1964_);
if (lean_ptr_tag(v___x_2020_) == 4)
{
lean_object* v_declName_2021_; lean_object* v_us_2022_; lean_object* v___x_2023_; lean_object* v_env_2024_; lean_object* v___x_2025_; 
v_declName_2021_ = lean_ctor_get(v___x_2020_, 0);
lean_inc(v_declName_2021_);
v_us_2022_ = lean_ctor_get(v___x_2020_, 1);
lean_inc(v_us_2022_);
lean_dec_ref_known(v___x_2020_, 2);
v___x_2023_ = lean_st_ref_get(v_a_1968_);
v_env_2024_ = lean_ctor_get(v___x_2023_, 0);
lean_inc_ref(v_env_2024_);
lean_dec(v___x_2023_);
v___x_2025_ = l_Lean_Environment_find_x3f(v_env_2024_, v_declName_2021_, v___x_2014_);
lean_dec(v_declName_2021_);
lean_dec_ref(v_env_2024_);
if (!lean_is_scalar(v___x_2025_))
{
lean_object* v_val_2026_; 
v_val_2026_ = lean_ctor_get(v___x_2025_, 0);
lean_inc(v_val_2026_);
lean_dec_ref_known(v___x_2025_, 1);
if (lean_obj_tag(v_val_2026_) == 6)
{
lean_object* v_val_2027_; lean_object* v___y_2029_; lean_object* v___y_2030_; lean_object* v___y_2031_; lean_object* v___y_2032_; lean_object* v___y_2033_; lean_object* v___y_2051_; uint8_t v___x_2063_; 
v_val_2027_ = lean_ctor_get(v_val_2026_, 0);
lean_inc_ref(v_val_2027_);
lean_dec_ref_known(v_val_2026_, 1);
v___x_2063_ = l_Lean_Expr_isApp(v_e_1964_);
if (v___x_2063_ == 0)
{
lean_object* v___x_2064_; 
v___x_2064_ = ((lean_object*)(l_Lean_Meta_Match_toPattern___closed__4));
v___y_2051_ = v___x_2064_;
goto v___jp_2050_;
}
else
{
lean_object* v___x_2065_; lean_object* v___x_2066_; 
v___x_2065_ = l_Lean_Expr_getAppNumArgs(v_e_1964_);
v___x_2066_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2065_, v_e_1964_);
lean_dec(v___x_2065_);
v___y_2051_ = v___x_2066_;
goto v___jp_2050_;
}
v___jp_2028_:
{
lean_object* v_toConstantVal_2034_; lean_object* v_numParams_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; size_t v_sz_2040_; size_t v___x_2041_; lean_object* v___y_2042_; uint8_t v___y_2043_; 
v_toConstantVal_2034_ = lean_ctor_get(v_val_2027_, 0);
lean_inc_ref(v_toConstantVal_2034_);
v_numParams_2035_ = lean_ctor_get(v_val_2027_, 3);
lean_inc_n(v_numParams_2035_, 2);
lean_dec_ref(v_val_2027_);
v___x_2036_ = lean_unsigned_to_nat(0u);
v___x_2037_ = l_Array_extract___redArg(v___y_2029_, v___x_2036_, v_numParams_2035_);
v___x_2038_ = lean_array_get_size(v___y_2029_);
v___x_2039_ = l_Array_extract___redArg(v___y_2029_, v_numParams_2035_, v___x_2038_);
lean_dec_ref(v___y_2029_);
v_sz_2040_ = lean_array_size(v___x_2039_);
v___x_2041_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Match_toPattern_spec__1(v_sz_2040_, v___x_2041_, v___x_2039_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_);
v___y_2042_ = _res.v0;
v___y_2043_ = _res.v1;
}
if (v___y_2043_ == 0)
{
lean_object* v_name_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; uint8_t v_tag_2048_; 
v_name_2044_ = lean_ctor_get(v_toConstantVal_2034_, 0);
lean_inc(v_name_2044_);
lean_dec_ref(v_toConstantVal_2034_);
v___x_2045_ = lean_array_to_list(v___x_2037_);
v___x_2046_ = lean_array_to_list(v___y_2042_);
v___x_2047_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_2047_, 0, v_name_2044_);
lean_ctor_set(v___x_2047_, 1, v_us_2022_);
lean_ctor_set(v___x_2047_, 2, v___x_2045_);
lean_ctor_set(v___x_2047_, 3, v___x_2046_);
v_tag_2048_ = 0;
struct lean_results_1 _res = {v___x_2047_, v_tag_2048_};
return _res;
}
else
{
uint8_t v_tag_2049_; 
lean_dec_ref(v___x_2037_);
lean_dec_ref(v_toConstantVal_2034_);
lean_dec(v_us_2022_);
v_tag_2049_ = 1;
struct lean_results_1 _res = {v___y_2042_, v_tag_2049_};
return _res;
}
}
v___jp_2050_:
{
lean_object* v_numParams_2052_; lean_object* v_numFields_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; uint8_t v___x_2056_; 
v_numParams_2052_ = lean_ctor_get(v_val_2027_, 3);
v_numFields_2053_ = lean_ctor_get(v_val_2027_, 4);
v___x_2054_ = lean_array_get_size(v___y_2051_);
v___x_2055_ = lean_nat_add(v_numParams_2052_, v_numFields_2053_);
v___x_2056_ = lean_nat_dec_eq(v___x_2054_, v___x_2055_);
lean_dec(v___x_2055_);
if (v___x_2056_ == 0)
{
lean_object* v___x_2057_; lean_object* v___x_2058_; lean_object* v___x_2059_; lean_object* v___y_2060_; uint8_t v___y_2061_; 
v___x_2057_ = lean_obj_once(&l_Lean_Meta_Match_toPattern___closed__1, &l_Lean_Meta_Match_toPattern___closed__1_once, _init_l_Lean_Meta_Match_toPattern___closed__1);
v___x_2058_ = l_Lean_indentExpr(v_e_1964_);
v___x_2059_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2057_);
lean_ctor_set(v___x_2059_, 1, v___x_2058_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___redArg(v___x_2059_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_);
v___y_2060_ = _res.v0;
v___y_2061_ = _res.v1;
}
if (v___y_2061_ == 0)
{
lean_dec(v___y_2060_);
v___y_2029_ = v___y_2051_;
v___y_2030_ = v_a_1965_;
v___y_2031_ = v_a_1966_;
v___y_2032_ = v_a_1967_;
v___y_2033_ = v_a_1968_;
goto v___jp_2028_;
}
else
{
uint8_t v_tag_2062_; 
lean_dec_ref(v___y_2051_);
lean_dec_ref(v_val_2027_);
lean_dec(v_us_2022_);
v_tag_2062_ = 1;
struct lean_results_1 _res = {v___y_2060_, v_tag_2062_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1964_);
v___y_2029_ = v___y_2051_;
v___y_2030_ = v_a_1965_;
v___y_2031_ = v_a_1966_;
v___y_2032_ = v_a_1967_;
v___y_2033_ = v_a_1968_;
goto v___jp_2028_;
}
}
}
else
{
lean_dec(v_val_2026_);
lean_dec(v_us_2022_);
v___y_1971_ = v_a_1965_;
v___y_1972_ = v_a_1966_;
v___y_1973_ = v_a_1967_;
v___y_1974_ = v_a_1968_;
goto v___jp_1970_;
}
}
else
{
lean_dec(v_us_2022_);
v___y_1971_ = v_a_1965_;
v___y_1972_ = v_a_1966_;
v___y_1973_ = v_a_1967_;
v___y_1974_ = v_a_1968_;
goto v___jp_1970_;
}
}
else
{
lean_dec_ref(v___x_2020_);
v___y_1971_ = v_a_1965_;
v___y_1972_ = v_a_1966_;
v___y_1973_ = v_a_1967_;
v___y_1974_ = v_a_1968_;
goto v___jp_1970_;
}
}
}
else
{
lean_object* v_a_2067_; uint8_t v_tag_2068_; 
lean_dec_ref(v_e_1964_);
v_a_2067_ = lean_ctor_get(v___x_2015_, 0);
lean_inc(v_a_2067_);
lean_dec_ref_known(v___x_2015_, 1);
v_tag_2068_ = 1;
struct lean_results_1 _res = {v_a_2067_, v_tag_2068_};
return _res;
}
}
else
{
lean_object* v___x_2069_; lean_object* v___x_2070_; uint8_t v_tag_2071_; 
v___x_2069_ = l_Lean_Expr_fvarId_x21(v_e_1964_);
lean_dec_ref(v_e_1964_);
v___x_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2069_);
v_tag_2071_ = 0;
struct lean_results_1 _res = {v___x_2070_, v_tag_2071_};
return _res;
}
}
else
{
lean_object* v___x_2072_; uint8_t v_tag_2073_; 
v___x_2072_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2072_, 0, v_e_1964_);
v_tag_2073_ = 0;
struct lean_results_1 _res = {v___x_2072_, v_tag_2073_};
return _res;
}
}
else
{
uint8_t v_tag_2074_; 
lean_dec_ref(v_e_1964_);
v_tag_2074_ = 1;
struct lean_results_1 _res = {v___y_2011_, v_tag_2074_};
return _res;
}
}
}
}
v___jp_1970_:
{
lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; 
v___x_1975_ = lean_obj_once(&l_Lean_Meta_Match_toPattern___closed__1, &l_Lean_Meta_Match_toPattern___closed__1_once, _init_l_Lean_Meta_Match_toPattern___closed__1);
v___x_1976_ = l_Lean_indentExpr(v_e_1964_);
v___x_1977_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1977_, 0, v___x_1975_);
lean_ctor_set(v___x_1977_, 1, v___x_1976_);
return l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___redArg(v___x_1977_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_);
}
v___jp_1980_:
{
lean_object* v___x_1985_; 
v___x_1985_ = lean_obj_once(&l_Lean_Meta_Match_toPattern___closed__3, &l_Lean_Meta_Match_toPattern___closed__3_once, _init_l_Lean_Meta_Match_toPattern___closed__3);
return l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___redArg(v___x_1985_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_);
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Match_toPattern_spec__2(lean_object* v_x_2099_, lean_object* v_x_2100_, lean_object* v___y_2101_, lean_object* v___y_2102_, lean_object* v___y_2103_, lean_object* v___y_2104_){
_start:
{
if (!lean_is_scalar(v_x_2099_))
{
lean_object* v_head_2108_; lean_object* v_tail_2109_; lean_object* v___x_2111_; uint8_t v_isShared_2112_; uint8_t v_isSharedCheck_2121_; 
v_head_2108_ = lean_ctor_get(v_x_2099_, 0);
v_tail_2109_ = lean_ctor_get(v_x_2099_, 1);
v_isSharedCheck_2121_ = !lean_is_exclusive(v_x_2099_);
if (v_isSharedCheck_2121_ == 0)
{
v___x_2111_ = v_x_2099_;
v_isShared_2112_ = v_isSharedCheck_2121_;
goto v_resetjp_2110_;
}
else
{
lean_inc(v_tail_2109_);
lean_inc(v_head_2108_);
lean_dec(v_x_2099_);
v___x_2111_ = lean_box(0);
v_isShared_2112_ = v_isSharedCheck_2121_;
goto v_resetjp_2110_;
}
v_resetjp_2110_:
{
lean_object* v___y_2113_; uint8_t v___y_2114_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_toPattern(v_head_2108_, v___y_2101_, v___y_2102_, v___y_2103_, v___y_2104_);
v___y_2113_ = _res.v0;
v___y_2114_ = _res.v1;
}
if (v___y_2114_ == 0)
{
lean_object* v___x_2116_; 
if (v_isShared_2112_ == 0)
{
lean_ctor_set(v___x_2111_, 1, v_x_2100_);
lean_ctor_set(v___x_2111_, 0, v___y_2113_);
v___x_2116_ = v___x_2111_;
goto v_reusejp_2115_;
}
else
{
lean_object* v_reuseFailAlloc_2119_; 
v_reuseFailAlloc_2119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2119_, 0, v___y_2113_);
lean_ctor_set(v_reuseFailAlloc_2119_, 1, v_x_2100_);
v___x_2116_ = v_reuseFailAlloc_2119_;
goto v_reusejp_2115_;
}
v_reusejp_2115_:
{
v_x_2099_ = v_tail_2109_;
v_x_2100_ = v___x_2116_;
goto _start;
}
}
else
{
uint8_t v_tag_2120_; 
lean_del_object(v___x_2111_);
lean_dec(v_tail_2109_);
lean_dec(v_x_2100_);
v_tag_2120_ = 1;
struct lean_results_1 _res = {v___y_2113_, v_tag_2120_};
return _res;
}
}
}
else
{
lean_object* v___x_2106_; uint8_t v_tag_2107_; 
v___x_2106_ = l_List_reverse___redArg(v_x_2100_);
v_tag_2107_ = 0;
struct lean_results_1 _res = {v___x_2106_, v_tag_2107_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Match_toPattern_spec__2___boxed(lean_object* v_x_2122_, lean_object* v_x_2123_, lean_object* v___y_2124_, lean_object* v___y_2125_, lean_object* v___y_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_){
_start:
{
lean_object* v_res_2129_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Match_toPattern_spec__2(v_x_2122_, v_x_2123_, v___y_2124_, v___y_2125_, v___y_2126_, v___y_2127_);
v_res_2129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2129_, 0, _res.v0);
}
lean_dec(v___y_2127_);
lean_dec_ref(v___y_2126_);
lean_dec(v___y_2125_);
lean_dec_ref(v___y_2124_);
return v_res_2129_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Match_toPattern_spec__1___boxed(lean_object* v_sz_2130_, lean_object* v_i_2131_, lean_object* v_bs_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_){
_start:
{
size_t v_sz_boxed_2138_; size_t v_i_boxed_2139_; lean_object* v_res_2140_; 
v_sz_boxed_2138_ = lean_unbox_usize(v_sz_2130_);
lean_dec(v_sz_2130_);
v_i_boxed_2139_ = lean_unbox_usize(v_i_2131_);
lean_dec(v_i_2131_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Match_toPattern_spec__1(v_sz_boxed_2138_, v_i_boxed_2139_, v_bs_2132_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_);
v_res_2140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2140_, 0, _res.v0);
}
lean_dec(v___y_2136_);
lean_dec_ref(v___y_2135_);
lean_dec(v___y_2134_);
lean_dec_ref(v___y_2133_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_toPattern___boxed(lean_object* v_e_2141_, lean_object* v_a_2142_, lean_object* v_a_2143_, lean_object* v_a_2144_, lean_object* v_a_2145_, lean_object* v_a_2146_){
_start:
{
lean_object* v_res_2147_; 
{
struct lean_results_1 _res = l_Lean_Meta_Match_toPattern(v_e_2141_, v_a_2142_, v_a_2143_, v_a_2144_, v_a_2145_);
v_res_2147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2147_, 0, _res.v0);
}
lean_dec(v_a_2145_);
lean_dec_ref(v_a_2144_);
lean_dec(v_a_2143_);
lean_dec_ref(v_a_2142_);
return v_res_2147_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0(lean_object* v_00_u03b1_2148_, lean_object* v_msg_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___redArg(v_msg_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0___boxed(lean_object* v_00_u03b1_2157_, lean_object* v_msg_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_){
_start:
{
lean_object* v_res_2164_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Match_toPattern_spec__0(v_00_u03b1_2157_, v_msg_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_);
v_res_2164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2164_, 0, _res.v0);
}
lean_dec(v___y_2162_);
lean_dec_ref(v___y_2161_);
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
return v_res_2164_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lean_Meta_Match_isCongrEqnReservedNameSuffix_spec__0___redArg(lean_object* v_s_2171_){
_start:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; uint8_t v___x_2174_; 
v___x_2172_ = lean_string_utf8_byte_size(v_s_2171_);
v___x_2173_ = lean_unsigned_to_nat(9u);
v___x_2174_ = lean_nat_dec_le(v___x_2173_, v___x_2172_);
if (v___x_2174_ == 0)
{
lean_object* v___x_2175_; 
lean_dec_ref(v_s_2171_);
v___x_2175_ = lean_box(0);
return v___x_2175_;
}
else
{
lean_object* v___x_2176_; lean_object* v___x_2177_; uint8_t v___x_2178_; 
v___x_2176_ = ((lean_object*)(l_Lean_Meta_Match_congrEqnThmSuffixBasePrefix___closed__0));
v___x_2177_ = lean_unsigned_to_nat(0u);
v___x_2178_ = lean_string_memcmp(v_s_2171_, v___x_2176_, v___x_2177_, v___x_2177_, v___x_2173_);
if (v___x_2178_ == 0)
{
lean_object* v___x_2179_; 
lean_dec_ref(v_s_2171_);
v___x_2179_ = lean_box(0);
return v___x_2179_;
}
else
{
lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; 
lean_inc_ref(v_s_2171_);
v___x_2180_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2180_, 0, v_s_2171_);
lean_ctor_set(v___x_2180_, 1, v___x_2177_);
lean_ctor_set(v___x_2180_, 2, v___x_2172_);
v___x_2181_ = l_String_Slice_pos_x21(v___x_2180_, v___x_2173_);
lean_dec_ref_known(v___x_2180_, 3);
v___x_2182_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2182_, 0, v_s_2171_);
lean_ctor_set(v___x_2182_, 1, v___x_2181_);
lean_ctor_set(v___x_2182_, 2, v___x_2172_);
v___x_2183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2183_, 0, v___x_2182_);
return v___x_2183_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lean_Meta_Match_isCongrEqnReservedNameSuffix_spec__0(lean_object* v_s_2184_, lean_object* v_pat_2185_){
_start:
{
lean_object* v___x_2186_; 
v___x_2186_ = l_String_dropPrefix_x3f___at___00Lean_Meta_Match_isCongrEqnReservedNameSuffix_spec__0___redArg(v_s_2184_);
return v___x_2186_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lean_Meta_Match_isCongrEqnReservedNameSuffix_spec__0___boxed(lean_object* v_s_2187_, lean_object* v_pat_2188_){
_start:
{
lean_object* v_res_2189_; 
v_res_2189_ = l_String_dropPrefix_x3f___at___00Lean_Meta_Match_isCongrEqnReservedNameSuffix_spec__0(v_s_2187_, v_pat_2188_);
lean_dec_ref(v_pat_2188_);
return v_res_2189_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Match_isCongrEqnReservedNameSuffix(lean_object* v_s_2190_){
_start:
{
lean_object* v___x_2191_; 
v___x_2191_ = l_String_dropPrefix_x3f___at___00Lean_Meta_Match_isCongrEqnReservedNameSuffix_spec__0___redArg(v_s_2190_);
if (!lean_is_scalar(v___x_2191_))
{
lean_object* v_val_2193_; uint8_t v___x_2194_; 
v_val_2193_ = lean_ctor_get(v___x_2191_, 0);
lean_inc(v_val_2193_);
lean_dec_ref_known(v___x_2191_, 1);
v___x_2194_ = l_String_Slice_isNat(v_val_2193_);
lean_dec(v_val_2193_);
return v___x_2194_;
}
else
{
uint8_t v___x_2192_; 
v___x_2192_ = 0;
return v___x_2192_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Match_isCongrEqnReservedNameSuffix___boxed(lean_object* v_s_2195_){
_start:
{
uint8_t v_res_2196_; lean_object* v_r_2197_; 
v_res_2196_ = l_Lean_Meta_Match_isCongrEqnReservedNameSuffix(v_s_2195_);
v_r_2197_ = lean_box(v_res_2196_);
return v_r_2197_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CollectFVars(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_Value(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Match_NamedPatterns(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Match_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_NamedPatterns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Match_instInhabitedPattern_default = _init_l_Lean_Meta_Match_instInhabitedPattern_default();
lean_mark_persistent(l_Lean_Meta_Match_instInhabitedPattern_default);
l_Lean_Meta_Match_instInhabitedPattern = _init_l_Lean_Meta_Match_instInhabitedPattern();
lean_mark_persistent(l_Lean_Meta_Match_instInhabitedPattern);
l_Lean_Meta_Match_instInhabitedAlt_default = _init_l_Lean_Meta_Match_instInhabitedAlt_default();
lean_mark_persistent(l_Lean_Meta_Match_instInhabitedAlt_default);
l_Lean_Meta_Match_instInhabitedAlt = _init_l_Lean_Meta_Match_instInhabitedAlt();
lean_mark_persistent(l_Lean_Meta_Match_instInhabitedAlt);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Match_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_FVarSubst(uint8_t builtin);
lean_object* initialize_Lean_Meta_CollectFVars(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_MatcherInfo(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_Value(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Match_NamedPatterns(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Match_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_FVarSubst(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CollectFVars(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_MatcherInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_Value(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Match_NamedPatterns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Match_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Match_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Match_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
