// Lean compiler output
// Module: Lean.Meta.Sorry
// Imports: public import Lean.Data.Lsp.Utf16 public import Lean.Meta.ForEachExpr public import Lean.Meta.InferType public import Lean.Util.Recognizers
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
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Expr_isSorry(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
lean_object* l_Lean_Expr_name_x3f(lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_getBoundedAppFn(lean_object*, lean_object*);
lean_object* l_Lean_Meta_forEachExpr_x27___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_abortCommandExceptionId;
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_mkForall(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l___private_Lean_ToExpr_0__Lean_Name_toExprAux(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
lean_object* l_Lean_FileMap_utf8PosToLspPos(lean_object*, lean_object*);
lean_object* l_Lean_Declaration_foldExprM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkSorry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "sorryAx"};
static const lean_object* l_Lean_Meta_mkSorry___closed__0 = (const lean_object*)&l_Lean_Meta_mkSorry___closed__0_value;
static const lean_ctor_object l_Lean_Meta_mkSorry___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSorry___closed__0_value),LEAN_SCALAR_PTR_LITERAL(196, 190, 164, 146, 38, 179, 69, 72)}};
static const lean_object* l_Lean_Meta_mkSorry___closed__1 = (const lean_object*)&l_Lean_Meta_mkSorry___closed__1_value;
static const lean_string_object l_Lean_Meta_mkSorry___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l_Lean_Meta_mkSorry___closed__2 = (const lean_object*)&l_Lean_Meta_mkSorry___closed__2_value;
static const lean_string_object l_Lean_Meta_mkSorry___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lean_Meta_mkSorry___closed__3 = (const lean_object*)&l_Lean_Meta_mkSorry___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkSorry___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSorry___closed__2_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_mkSorry___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSorry___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_mkSorry___closed__3_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l_Lean_Meta_mkSorry___closed__4 = (const lean_object*)&l_Lean_Meta_mkSorry___closed__4_value;
static lean_once_cell_t l_Lean_Meta_mkSorry___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSorry___closed__5;
static const lean_string_object l_Lean_Meta_mkSorry___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lean_Meta_mkSorry___closed__6 = (const lean_object*)&l_Lean_Meta_mkSorry___closed__6_value;
static const lean_ctor_object l_Lean_Meta_mkSorry___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkSorry___closed__2_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l_Lean_Meta_mkSorry___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkSorry___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_mkSorry___closed__6_value),LEAN_SCALAR_PTR_LITERAL(22, 245, 194, 28, 184, 9, 113, 128)}};
static const lean_object* l_Lean_Meta_mkSorry___closed__7 = (const lean_object*)&l_Lean_Meta_mkSorry___closed__7_value;
static lean_once_cell_t l_Lean_Meta_mkSorry___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkSorry___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSorry(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkSorry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_SorryLabelView_encode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "_sorry"};
static const lean_object* l_Lean_Meta_SorryLabelView_encode___closed__0 = (const lean_object*)&l_Lean_Meta_SorryLabelView_encode___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SorryLabelView_encode(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SorryLabelView_encode___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SorryLabelView_decode_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SorryLabelView_decode_x3f___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkLabeledSorry___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__0 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__0_value;
static const lean_string_object l_Lean_Meta_mkLabeledSorry___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Name"};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__1 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__1_value;
static const lean_ctor_object l_Lean_Meta_mkLabeledSorry___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_mkLabeledSorry___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__1_value),LEAN_SCALAR_PTR_LITERAL(251, 222, 196, 1, 17, 104, 171, 184)}};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__2 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__2_value;
static const lean_string_object l_Lean_Meta_mkLabeledSorry___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "tag"};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__3 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__3_value;
static const lean_ctor_object l_Lean_Meta_mkLabeledSorry___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__3_value),LEAN_SCALAR_PTR_LITERAL(242, 132, 79, 115, 245, 174, 114, 146)}};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__4 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__4_value;
static const lean_string_object l_Lean_Meta_mkLabeledSorry___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Unit"};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__5 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__5_value;
static const lean_ctor_object l_Lean_Meta_mkLabeledSorry___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__5_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__6 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__6_value;
static lean_once_cell_t l_Lean_Meta_mkLabeledSorry___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkLabeledSorry___closed__7;
static const lean_string_object l_Lean_Meta_mkLabeledSorry___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Function"};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__8 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__8_value;
static const lean_string_object l_Lean_Meta_mkLabeledSorry___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "const"};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__9 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__9_value;
static const lean_ctor_object l_Lean_Meta_mkLabeledSorry___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__8_value),LEAN_SCALAR_PTR_LITERAL(225, 8, 186, 189, 152, 89, 197, 12)}};
static const lean_ctor_object l_Lean_Meta_mkLabeledSorry___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__9_value),LEAN_SCALAR_PTR_LITERAL(231, 33, 22, 82, 100, 121, 126, 178)}};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__10 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__10_value;
static lean_once_cell_t l_Lean_Meta_mkLabeledSorry___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkLabeledSorry___closed__11;
static lean_once_cell_t l_Lean_Meta_mkLabeledSorry___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkLabeledSorry___closed__12;
static lean_once_cell_t l_Lean_Meta_mkLabeledSorry___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkLabeledSorry___closed__13;
static lean_once_cell_t l_Lean_Meta_mkLabeledSorry___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkLabeledSorry___closed__14;
static lean_once_cell_t l_Lean_Meta_mkLabeledSorry___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkLabeledSorry___closed__15;
static const lean_string_object l_Lean_Meta_mkLabeledSorry___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "unit"};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__16 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__16_value;
static const lean_ctor_object l_Lean_Meta_mkLabeledSorry___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__5_value),LEAN_SCALAR_PTR_LITERAL(230, 84, 106, 234, 91, 210, 120, 136)}};
static const lean_ctor_object l_Lean_Meta_mkLabeledSorry___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__17_value_aux_0),((lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__16_value),LEAN_SCALAR_PTR_LITERAL(87, 186, 243, 194, 96, 12, 218, 7)}};
static const lean_object* l_Lean_Meta_mkLabeledSorry___closed__17 = (const lean_object*)&l_Lean_Meta_mkLabeledSorry___closed__17_value;
static lean_once_cell_t l_Lean_Meta_mkLabeledSorry___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkLabeledSorry___closed__18;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLabeledSorry(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkLabeledSorry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isLabeledSorry_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isLabeledSorry_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getSorry_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Expr_getSorry_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0___redArg(lean_object* v_constName_1_, uint8_t v_skipRealize_2_, lean_object* v___y_3_){
_start:
{
lean_object* v___x_5_; lean_object* v_env_6_; uint8_t v___x_7_; uint8_t v_tag_8_; lean_object* v___x_9_; 
v___x_5_ = lean_st_ref_get(v___y_3_);
v_env_6_ = lean_ctor_get(v___x_5_, 0);
lean_inc_ref(v_env_6_);
lean_dec(v___x_5_);
v___x_7_ = l_Lean_Environment_contains(v_env_6_, v_constName_1_, v_skipRealize_2_);
lean_dec_ref(v_env_6_);
v_tag_8_ = 0;
v___x_9_ = lean_box(v___x_7_);
struct lean_results_1 _res = {v___x_9_, v_tag_8_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0___redArg___boxed(lean_object* v_constName_10_, lean_object* v_skipRealize_11_, lean_object* v___y_12_, lean_object* v___y_13_){
_start:
{
uint8_t v_skipRealize_boxed_14_; lean_object* v_res_15_; 
v_skipRealize_boxed_14_ = lean_unbox(v_skipRealize_11_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0___redArg(v_constName_10_, v_skipRealize_boxed_14_, v___y_12_);
v_res_15_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_15_, 0, _res.v0);
}
lean_dec(v___y_12_);
lean_dec(v_constName_10_);
return v_res_15_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0(lean_object* v_constName_16_, uint8_t v_skipRealize_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_){
_start:
{
return l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0___redArg(v_constName_16_, v_skipRealize_17_, v___y_21_);
}
}
LEAN_EXPORT lean_object* l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0___boxed(lean_object* v_constName_25_, lean_object* v_skipRealize_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
uint8_t v_skipRealize_boxed_32_; lean_object* v_res_33_; 
v_skipRealize_boxed_32_ = lean_unbox(v_skipRealize_26_);
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0(v_constName_25_, v_skipRealize_boxed_32_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
lean_dec(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v_constName_25_);
return v_res_33_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_box(0);
v___x_35_ = l_Lean_Elab_abortCommandExceptionId;
v___x_36_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
lean_ctor_set(v___x_36_, 1, v___x_34_);
return v___x_36_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg(){
_start:
{
lean_object* v___x_38_; uint8_t v_tag_39_; 
v___x_38_ = lean_obj_once(&l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg___closed__0, &l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg___closed__0);
v_tag_39_ = 1;
struct lean_results_1 _res = {v___x_38_, v_tag_39_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg___boxed(lean_object* v___y_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg();
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
return v_res_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1(lean_object* v_00_u03b1_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
return l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___boxed(lean_object* v_00_u03b1_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1(v_00_u03b1_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec(v___y_54_);
lean_dec_ref(v___y_53_);
lean_dec(v___y_52_);
lean_dec_ref(v___y_51_);
return v_res_56_;
}
}
static lean_object* _init_l_Lean_Meta_mkSorry___closed__5(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_65_ = lean_box(0);
v___x_66_ = ((lean_object*)(l_Lean_Meta_mkSorry___closed__4));
v___x_67_ = l_Lean_mkConst(v___x_66_, v___x_65_);
return v___x_67_;
}
}
static lean_object* _init_l_Lean_Meta_mkSorry___closed__8(void){
_start:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_72_ = lean_box(0);
v___x_73_ = ((lean_object*)(l_Lean_Meta_mkSorry___closed__7));
v___x_74_ = l_Lean_mkConst(v___x_73_, v___x_72_);
return v___x_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkSorry(lean_object* v_type_75_, uint8_t v_synthetic_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_){
_start:
{
lean_object* v___y_83_; lean_object* v___y_84_; lean_object* v___x_87_; lean_object* v___y_89_; lean_object* v___y_90_; lean_object* v___y_91_; lean_object* v___y_92_; uint8_t v___x_101_; lean_object* v___y_102_; uint8_t v___y_103_; uint8_t v___x_104_; 
v___x_87_ = ((lean_object*)(l_Lean_Meta_mkSorry___closed__1));
v___x_101_ = 1;
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0___redArg(v___x_87_, v___x_101_, v_a_80_);
v___y_102_ = _res.v0;
v___y_103_ = _res.v1;
}
v___x_104_ = lean_unbox(v___y_102_);
lean_dec(v___y_102_);
if (v___x_104_ == 0)
{
lean_object* v___y_105_; uint8_t v___y_106_; uint8_t v_tag_107_; 
lean_dec_ref(v_type_75_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg();
v___y_105_ = _res.v0;
v___y_106_ = _res.v1;
}
v_tag_107_ = 1;
struct lean_results_1 _res = {v___y_105_, v_tag_107_};
return _res;
}
else
{
v___y_89_ = v_a_77_;
v___y_90_ = v_a_78_;
v___y_91_ = v_a_79_;
v___y_92_ = v_a_80_;
goto v___jp_88_;
}
v___jp_82_:
{
lean_object* v___x_85_; uint8_t v_tag_86_; 
lean_inc_ref(v___y_84_);
v___x_85_ = l_Lean_mkAppB(v___y_83_, v_type_75_, v___y_84_);
v_tag_86_ = 0;
struct lean_results_1 _res = {v___x_85_, v_tag_86_};
return _res;
}
v___jp_88_:
{
lean_object* v___y_93_; uint8_t v___y_94_; 
lean_inc_ref(v_type_75_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_type_75_, v___y_89_, v___y_90_, v___y_91_, v___y_92_);
v___y_93_ = _res.v0;
v___y_94_ = _res.v1;
}
if (v___y_94_ == 0)
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_95_ = lean_box(0);
v___x_96_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_96_, 0, v___y_93_);
lean_ctor_set(v___x_96_, 1, v___x_95_);
v___x_97_ = l_Lean_mkConst(v___x_87_, v___x_96_);
if (v_synthetic_76_ == 0)
{
lean_object* v___x_98_; 
v___x_98_ = lean_obj_once(&l_Lean_Meta_mkSorry___closed__5, &l_Lean_Meta_mkSorry___closed__5_once, _init_l_Lean_Meta_mkSorry___closed__5);
v___y_83_ = v___x_97_;
v___y_84_ = v___x_98_;
goto v___jp_82_;
}
else
{
lean_object* v___x_99_; 
v___x_99_ = lean_obj_once(&l_Lean_Meta_mkSorry___closed__8, &l_Lean_Meta_mkSorry___closed__8_once, _init_l_Lean_Meta_mkSorry___closed__8);
v___y_83_ = v___x_97_;
v___y_84_ = v___x_99_;
goto v___jp_82_;
}
}
else
{
uint8_t v_tag_100_; 
lean_dec_ref(v_type_75_);
v_tag_100_ = 1;
struct lean_results_1 _res = {v___y_93_, v_tag_100_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkSorry___boxed(lean_object* v_type_108_, lean_object* v_synthetic_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_){
_start:
{
uint8_t v_synthetic_boxed_115_; lean_object* v_res_116_; 
v_synthetic_boxed_115_ = lean_unbox(v_synthetic_109_);
{
struct lean_results_1 _res = l_Lean_Meta_mkSorry(v_type_108_, v_synthetic_boxed_115_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
v_res_116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_116_, 0, _res.v0);
}
lean_dec(v_a_113_);
lean_dec_ref(v_a_112_);
lean_dec(v_a_111_);
lean_dec_ref(v_a_110_);
return v_res_116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SorryLabelView_encode(lean_object* v_view_118_, lean_object* v_a_119_, lean_object* v_a_120_){
_start:
{
lean_object* v___y_123_; 
if (lean_obj_tag(v_view_118_) == 1)
{
lean_object* v_val_128_; lean_object* v_range_129_; lean_object* v_pos_130_; lean_object* v_endPos_131_; lean_object* v_module_132_; lean_object* v_charUtf16_133_; lean_object* v_endCharUtf16_134_; lean_object* v_line_135_; lean_object* v_column_136_; lean_object* v_line_137_; lean_object* v_column_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v_val_128_ = lean_ctor_get(v_view_118_, 0);
lean_inc(v_val_128_);
lean_dec_ref_known(v_view_118_, 1);
v_range_129_ = lean_ctor_get(v_val_128_, 1);
lean_inc_ref(v_range_129_);
v_pos_130_ = lean_ctor_get(v_range_129_, 0);
lean_inc_ref(v_pos_130_);
v_endPos_131_ = lean_ctor_get(v_range_129_, 2);
lean_inc_ref(v_endPos_131_);
v_module_132_ = lean_ctor_get(v_val_128_, 0);
lean_inc(v_module_132_);
lean_dec(v_val_128_);
v_charUtf16_133_ = lean_ctor_get(v_range_129_, 1);
lean_inc(v_charUtf16_133_);
v_endCharUtf16_134_ = lean_ctor_get(v_range_129_, 3);
lean_inc(v_endCharUtf16_134_);
lean_dec_ref(v_range_129_);
v_line_135_ = lean_ctor_get(v_pos_130_, 0);
lean_inc(v_line_135_);
v_column_136_ = lean_ctor_get(v_pos_130_, 1);
lean_inc(v_column_136_);
lean_dec_ref(v_pos_130_);
v_line_137_ = lean_ctor_get(v_endPos_131_, 0);
lean_inc(v_line_137_);
v_column_138_ = lean_ctor_get(v_endPos_131_, 1);
lean_inc(v_column_138_);
lean_dec_ref(v_endPos_131_);
v___x_139_ = l_Lean_Name_num___override(v_module_132_, v_line_135_);
v___x_140_ = l_Lean_Name_num___override(v___x_139_, v_column_136_);
v___x_141_ = l_Lean_Name_num___override(v___x_140_, v_line_137_);
v___x_142_ = l_Lean_Name_num___override(v___x_141_, v_column_138_);
v___x_143_ = l_Lean_Name_num___override(v___x_142_, v_charUtf16_133_);
v___x_144_ = l_Lean_Name_num___override(v___x_143_, v_endCharUtf16_134_);
v___y_123_ = v___x_144_;
goto v___jp_122_;
}
else
{
lean_object* v___x_145_; 
lean_dec(v_view_118_);
v___x_145_ = lean_box(0);
v___y_123_ = v___x_145_;
goto v___jp_122_;
}
v___jp_122_:
{
lean_object* v___x_124_; lean_object* v___x_125_; 
v___x_124_ = ((lean_object*)(l_Lean_Meta_SorryLabelView_encode___closed__0));
v___x_125_ = l_Lean_Name_str___override(v___y_123_, v___x_124_);
return l_Lean_Core_mkFreshUserName(v___x_125_, v_a_119_, v_a_120_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SorryLabelView_encode___boxed(lean_object* v_view_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_){
_start:
{
lean_object* v_res_150_; 
{
struct lean_results_1 _res = l_Lean_Meta_SorryLabelView_encode(v_view_146_, v_a_147_, v_a_148_);
v_res_150_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_150_, 0, _res.v0);
}
lean_dec(v_a_148_);
lean_dec_ref(v_a_147_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SorryLabelView_decode_x3f(lean_object* v_name_151_){
_start:
{
uint8_t v___x_152_; 
v___x_152_ = l_Lean_Name_hasMacroScopes(v_name_151_);
if (v___x_152_ == 0)
{
lean_object* v___x_153_; 
v___x_153_ = lean_box(0);
return v___x_153_;
}
else
{
lean_object* v___x_154_; 
v___x_154_ = l_Lean_Name_eraseMacroScopes(v_name_151_);
if (lean_obj_tag(v___x_154_) == 1)
{
lean_object* v_pre_155_; lean_object* v_str_156_; lean_object* v___x_157_; uint8_t v___x_158_; 
v_pre_155_ = lean_ctor_get(v___x_154_, 0);
lean_inc(v_pre_155_);
v_str_156_ = lean_ctor_get(v___x_154_, 1);
lean_inc_ref(v_str_156_);
lean_dec_ref_known(v___x_154_, 2);
v___x_157_ = ((lean_object*)(l_Lean_Meta_SorryLabelView_encode___closed__0));
v___x_158_ = lean_string_dec_eq(v_str_156_, v___x_157_);
lean_dec_ref(v_str_156_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; 
lean_dec(v_pre_155_);
v___x_159_ = lean_box(0);
return v___x_159_;
}
else
{
if (lean_obj_tag(v_pre_155_) == 2)
{
lean_object* v_pre_160_; 
v_pre_160_ = lean_ctor_get(v_pre_155_, 0);
lean_inc(v_pre_160_);
if (lean_obj_tag(v_pre_160_) == 2)
{
lean_object* v_pre_161_; 
v_pre_161_ = lean_ctor_get(v_pre_160_, 0);
lean_inc(v_pre_161_);
if (lean_obj_tag(v_pre_161_) == 2)
{
lean_object* v_pre_162_; 
v_pre_162_ = lean_ctor_get(v_pre_161_, 0);
lean_inc(v_pre_162_);
if (lean_obj_tag(v_pre_162_) == 2)
{
lean_object* v_pre_163_; 
v_pre_163_ = lean_ctor_get(v_pre_162_, 0);
lean_inc(v_pre_163_);
if (lean_obj_tag(v_pre_163_) == 2)
{
lean_object* v_pre_164_; 
v_pre_164_ = lean_ctor_get(v_pre_163_, 0);
lean_inc(v_pre_164_);
if (lean_obj_tag(v_pre_164_) == 2)
{
lean_object* v_i_165_; lean_object* v_i_166_; lean_object* v_i_167_; lean_object* v_i_168_; lean_object* v_i_169_; lean_object* v_pre_170_; lean_object* v_i_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; 
v_i_165_ = lean_ctor_get(v_pre_155_, 1);
lean_inc(v_i_165_);
lean_dec_ref_known(v_pre_155_, 2);
v_i_166_ = lean_ctor_get(v_pre_160_, 1);
lean_inc(v_i_166_);
lean_dec_ref_known(v_pre_160_, 2);
v_i_167_ = lean_ctor_get(v_pre_161_, 1);
lean_inc(v_i_167_);
lean_dec_ref_known(v_pre_161_, 2);
v_i_168_ = lean_ctor_get(v_pre_162_, 1);
lean_inc(v_i_168_);
lean_dec_ref_known(v_pre_162_, 2);
v_i_169_ = lean_ctor_get(v_pre_163_, 1);
lean_inc(v_i_169_);
lean_dec_ref_known(v_pre_163_, 2);
v_pre_170_ = lean_ctor_get(v_pre_164_, 0);
lean_inc(v_pre_170_);
v_i_171_ = lean_ctor_get(v_pre_164_, 1);
lean_inc(v_i_171_);
lean_dec_ref_known(v_pre_164_, 2);
v___x_172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_172_, 0, v_i_171_);
lean_ctor_set(v___x_172_, 1, v_i_169_);
v___x_173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_173_, 0, v_i_168_);
lean_ctor_set(v___x_173_, 1, v_i_167_);
v___x_174_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_174_, 0, v___x_172_);
lean_ctor_set(v___x_174_, 1, v_i_166_);
lean_ctor_set(v___x_174_, 2, v___x_173_);
lean_ctor_set(v___x_174_, 3, v_i_165_);
v___x_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_175_, 0, v_pre_170_);
lean_ctor_set(v___x_175_, 1, v___x_174_);
v___x_176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
v___x_177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_177_, 0, v___x_176_);
return v___x_177_;
}
else
{
lean_object* v___x_178_; 
lean_dec(v_pre_164_);
lean_dec_ref_known(v_pre_163_, 2);
lean_dec_ref_known(v_pre_162_, 2);
lean_dec_ref_known(v_pre_161_, 2);
lean_dec_ref_known(v_pre_160_, 2);
lean_dec_ref_known(v_pre_155_, 2);
v___x_178_ = lean_box(0);
return v___x_178_;
}
}
else
{
lean_object* v___x_179_; 
lean_dec_ref_known(v_pre_162_, 2);
lean_dec(v_pre_163_);
lean_dec_ref_known(v_pre_161_, 2);
lean_dec_ref_known(v_pre_160_, 2);
lean_dec_ref_known(v_pre_155_, 2);
v___x_179_ = lean_box(0);
return v___x_179_;
}
}
else
{
lean_object* v___x_180_; 
lean_dec_ref_known(v_pre_161_, 2);
lean_dec(v_pre_162_);
lean_dec_ref_known(v_pre_160_, 2);
lean_dec_ref_known(v_pre_155_, 2);
v___x_180_ = lean_box(0);
return v___x_180_;
}
}
else
{
lean_object* v___x_181_; 
lean_dec(v_pre_161_);
lean_dec_ref_known(v_pre_160_, 2);
lean_dec_ref_known(v_pre_155_, 2);
v___x_181_ = lean_box(0);
return v___x_181_;
}
}
else
{
lean_object* v___x_182_; 
lean_dec(v_pre_160_);
lean_dec_ref_known(v_pre_155_, 2);
v___x_182_ = lean_box(0);
return v___x_182_;
}
}
else
{
lean_object* v___x_183_; 
lean_dec(v_pre_155_);
v___x_183_ = lean_box(0);
return v___x_183_;
}
}
}
else
{
lean_object* v___x_184_; 
lean_dec(v___x_154_);
v___x_184_ = lean_box(0);
return v___x_184_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SorryLabelView_decode_x3f___boxed(lean_object* v_name_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l_Lean_Meta_SorryLabelView_decode_x3f(v_name_185_);
lean_dec(v_name_185_);
return v_res_186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0___redArg(lean_object* v___y_187_){
_start:
{
lean_object* v___x_189_; lean_object* v_env_190_; lean_object* v___x_191_; lean_object* v_mainModule_192_; uint8_t v_tag_193_; 
v___x_189_ = lean_st_ref_get(v___y_187_);
v_env_190_ = lean_ctor_get(v___x_189_, 0);
lean_inc_ref(v_env_190_);
lean_dec(v___x_189_);
v___x_191_ = l_Lean_Environment_header(v_env_190_);
lean_dec_ref(v_env_190_);
v_mainModule_192_ = lean_ctor_get(v___x_191_, 0);
lean_inc(v_mainModule_192_);
lean_dec_ref(v___x_191_);
v_tag_193_ = 0;
struct lean_results_1 _res = {v_mainModule_192_, v_tag_193_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0___redArg___boxed(lean_object* v___y_194_, lean_object* v___y_195_){
_start:
{
lean_object* v_res_196_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0___redArg(v___y_194_);
v_res_196_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_196_, 0, _res.v0);
}
lean_dec(v___y_194_);
return v_res_196_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0(lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_){
_start:
{
return l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0___redArg(v___y_200_);
}
}
LEAN_EXPORT lean_object* l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0___boxed(lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_, lean_object* v___y_208_){
_start:
{
lean_object* v_res_209_; 
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0(v___y_204_, v___y_205_, v___y_206_, v___y_207_);
v_res_209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_209_, 0, _res.v0);
}
lean_dec(v___y_207_);
lean_dec_ref(v___y_206_);
lean_dec(v___y_205_);
lean_dec_ref(v___y_204_);
return v_res_209_;
}
}
static lean_object* _init_l_Lean_Meta_mkLabeledSorry___closed__7(void){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_221_ = lean_box(0);
v___x_222_ = ((lean_object*)(l_Lean_Meta_mkLabeledSorry___closed__6));
v___x_223_ = l_Lean_mkConst(v___x_222_, v___x_221_);
return v___x_223_;
}
}
static lean_object* _init_l_Lean_Meta_mkLabeledSorry___closed__11(void){
_start:
{
lean_object* v___x_229_; lean_object* v___x_230_; 
v___x_229_ = lean_box(0);
v___x_230_ = l_Lean_Level_succ___override(v___x_229_);
return v___x_230_;
}
}
static lean_object* _init_l_Lean_Meta_mkLabeledSorry___closed__12(void){
_start:
{
lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; 
v___x_231_ = lean_box(0);
v___x_232_ = lean_obj_once(&l_Lean_Meta_mkLabeledSorry___closed__11, &l_Lean_Meta_mkLabeledSorry___closed__11_once, _init_l_Lean_Meta_mkLabeledSorry___closed__11);
v___x_233_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
lean_ctor_set(v___x_233_, 1, v___x_231_);
return v___x_233_;
}
}
static lean_object* _init_l_Lean_Meta_mkLabeledSorry___closed__13(void){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_234_ = lean_obj_once(&l_Lean_Meta_mkLabeledSorry___closed__12, &l_Lean_Meta_mkLabeledSorry___closed__12_once, _init_l_Lean_Meta_mkLabeledSorry___closed__12);
v___x_235_ = lean_obj_once(&l_Lean_Meta_mkLabeledSorry___closed__11, &l_Lean_Meta_mkLabeledSorry___closed__11_once, _init_l_Lean_Meta_mkLabeledSorry___closed__11);
v___x_236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_236_, 0, v___x_235_);
lean_ctor_set(v___x_236_, 1, v___x_234_);
return v___x_236_;
}
}
static lean_object* _init_l_Lean_Meta_mkLabeledSorry___closed__14(void){
_start:
{
lean_object* v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_237_ = lean_obj_once(&l_Lean_Meta_mkLabeledSorry___closed__13, &l_Lean_Meta_mkLabeledSorry___closed__13_once, _init_l_Lean_Meta_mkLabeledSorry___closed__13);
v___x_238_ = ((lean_object*)(l_Lean_Meta_mkLabeledSorry___closed__10));
v___x_239_ = l_Lean_mkConst(v___x_238_, v___x_237_);
return v___x_239_;
}
}
static lean_object* _init_l_Lean_Meta_mkLabeledSorry___closed__15(void){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v___x_240_ = lean_box(0);
v___x_241_ = ((lean_object*)(l_Lean_Meta_mkLabeledSorry___closed__2));
v___x_242_ = l_Lean_mkConst(v___x_241_, v___x_240_);
return v___x_242_;
}
}
static lean_object* _init_l_Lean_Meta_mkLabeledSorry___closed__18(void){
_start:
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_247_ = lean_box(0);
v___x_248_ = ((lean_object*)(l_Lean_Meta_mkLabeledSorry___closed__17));
v___x_249_ = l_Lean_mkConst(v___x_248_, v___x_247_);
return v___x_249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkLabeledSorry(lean_object* v_type_250_, uint8_t v_synthetic_251_, uint8_t v_unique_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_){
_start:
{
lean_object* v___x_258_; lean_object* v_tag_260_; lean_object* v___y_261_; lean_object* v___y_262_; lean_object* v___y_263_; lean_object* v___y_264_; lean_object* v___y_288_; lean_object* v___y_289_; lean_object* v___y_290_; lean_object* v___y_291_; lean_object* v___y_297_; lean_object* v___y_298_; lean_object* v___y_299_; lean_object* v___y_300_; uint8_t v___x_336_; lean_object* v___y_337_; uint8_t v___y_338_; uint8_t v___x_339_; 
v___x_258_ = ((lean_object*)(l_Lean_Meta_mkLabeledSorry___closed__2));
v___x_336_ = 1;
{
struct lean_results_1 _res = l_Lean_hasConst___at___00Lean_Meta_mkSorry_spec__0___redArg(v___x_258_, v___x_336_, v_a_256_);
v___y_337_ = _res.v0;
v___y_338_ = _res.v1;
}
v___x_339_ = lean_unbox(v___y_337_);
lean_dec(v___y_337_);
if (v___x_339_ == 0)
{
lean_object* v___y_340_; uint8_t v___y_341_; uint8_t v_tag_342_; 
lean_dec_ref(v_type_250_);
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortCommand___at___00Lean_Meta_mkSorry_spec__1___redArg();
v___y_340_ = _res.v0;
v___y_341_ = _res.v1;
}
v_tag_342_ = 1;
struct lean_results_1 _res = {v___y_340_, v_tag_342_};
return _res;
}
else
{
v___y_297_ = v_a_253_;
v___y_298_ = v_a_254_;
v___y_299_ = v_a_255_;
v___y_300_ = v_a_256_;
goto v___jp_296_;
}
v___jp_259_:
{
if (v_unique_252_ == 0)
{
lean_object* v___x_265_; uint8_t v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___y_269_; uint8_t v___y_270_; 
v___x_265_ = ((lean_object*)(l_Lean_Meta_mkLabeledSorry___closed__4));
v___x_266_ = 0;
v___x_267_ = lean_obj_once(&l_Lean_Meta_mkLabeledSorry___closed__7, &l_Lean_Meta_mkLabeledSorry___closed__7_once, _init_l_Lean_Meta_mkLabeledSorry___closed__7);
v___x_268_ = l_Lean_mkForall(v___x_265_, v___x_266_, v___x_267_, v_type_250_);
{
struct lean_results_1 _res = l_Lean_Meta_mkSorry(v___x_268_, v_synthetic_251_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
v___y_269_ = _res.v0;
v___y_270_ = _res.v1;
}
if (v___y_270_ == 0)
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; uint8_t v_tag_277_; 
v___x_271_ = lean_obj_once(&l_Lean_Meta_mkLabeledSorry___closed__14, &l_Lean_Meta_mkLabeledSorry___closed__14_once, _init_l_Lean_Meta_mkLabeledSorry___closed__14);
v___x_272_ = lean_obj_once(&l_Lean_Meta_mkLabeledSorry___closed__15, &l_Lean_Meta_mkLabeledSorry___closed__15_once, _init_l_Lean_Meta_mkLabeledSorry___closed__15);
v___x_273_ = lean_obj_once(&l_Lean_Meta_mkLabeledSorry___closed__18, &l_Lean_Meta_mkLabeledSorry___closed__18_once, _init_l_Lean_Meta_mkLabeledSorry___closed__18);
v___x_274_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_tag_260_);
v___x_275_ = l_Lean_mkApp4(v___x_271_, v___x_267_, v___x_272_, v___x_273_, v___x_274_);
v___x_276_ = l_Lean_Expr_app___override(v___y_269_, v___x_275_);
v_tag_277_ = 0;
struct lean_results_1 _res = {v___x_276_, v_tag_277_};
return _res;
}
else
{
lean_dec(v_tag_260_);
struct lean_results_1 _res = {v___y_269_, v___y_270_};
return _res;
}
}
else
{
lean_object* v___x_278_; uint8_t v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___y_282_; uint8_t v___y_283_; 
v___x_278_ = ((lean_object*)(l_Lean_Meta_mkLabeledSorry___closed__4));
v___x_279_ = 0;
v___x_280_ = lean_obj_once(&l_Lean_Meta_mkLabeledSorry___closed__15, &l_Lean_Meta_mkLabeledSorry___closed__15_once, _init_l_Lean_Meta_mkLabeledSorry___closed__15);
v___x_281_ = l_Lean_mkForall(v___x_278_, v___x_279_, v___x_280_, v_type_250_);
{
struct lean_results_1 _res = l_Lean_Meta_mkSorry(v___x_281_, v_synthetic_251_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
v___y_282_ = _res.v0;
v___y_283_ = _res.v1;
}
if (v___y_283_ == 0)
{
lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v_tag_286_; 
v___x_284_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_tag_260_);
v___x_285_ = l_Lean_Expr_app___override(v___y_282_, v___x_284_);
v_tag_286_ = 0;
struct lean_results_1 _res = {v___x_285_, v_tag_286_};
return _res;
}
else
{
lean_dec(v_tag_260_);
struct lean_results_1 _res = {v___y_282_, v___y_283_};
return _res;
}
}
}
v___jp_287_:
{
lean_object* v___x_292_; lean_object* v___y_293_; uint8_t v___y_294_; 
v___x_292_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_SorryLabelView_encode(v___x_292_, v___y_290_, v___y_291_);
v___y_293_ = _res.v0;
v___y_294_ = _res.v1;
}
if (v___y_294_ == 0)
{
v_tag_260_ = v___y_293_;
v___y_261_ = v___y_288_;
v___y_262_ = v___y_289_;
v___y_263_ = v___y_290_;
v___y_264_ = v___y_291_;
goto v___jp_259_;
}
else
{
uint8_t v_tag_295_; 
lean_dec_ref(v_type_250_);
v_tag_295_ = 1;
struct lean_results_1 _res = {v___y_293_, v_tag_295_};
return _res;
}
}
v___jp_296_:
{
lean_object* v_toCold_301_; lean_object* v_ref_302_; uint8_t v___x_303_; lean_object* v___x_304_; 
v_toCold_301_ = lean_ctor_get(v___y_299_, 0);
v_ref_302_ = lean_ctor_get(v___y_299_, 2);
v___x_303_ = 0;
v___x_304_ = l_Lean_Syntax_getPos_x3f(v_ref_302_, v___x_303_);
if (lean_obj_tag(v___x_304_) == 1)
{
lean_object* v_val_305_; lean_object* v___x_306_; 
v_val_305_ = lean_ctor_get(v___x_304_, 0);
lean_inc(v_val_305_);
lean_dec_ref_known(v___x_304_, 1);
v___x_306_ = l_Lean_Syntax_getTailPos_x3f(v_ref_302_, v___x_303_);
if (lean_obj_tag(v___x_306_) == 1)
{
lean_object* v_val_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_335_; 
v_val_307_ = lean_ctor_get(v___x_306_, 0);
v_isSharedCheck_335_ = !lean_is_exclusive(v___x_306_);
if (v_isSharedCheck_335_ == 0)
{
v___x_309_ = v___x_306_;
v_isShared_310_ = v_isSharedCheck_335_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_val_307_);
lean_dec(v___x_306_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_335_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
lean_object* v_fileMap_311_; lean_object* v___y_312_; uint8_t v___y_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v_character_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v_character_319_; lean_object* v___x_321_; uint8_t v_isShared_322_; uint8_t v_isSharedCheck_333_; 
v_fileMap_311_ = lean_ctor_get(v_toCold_301_, 1);
{
struct lean_results_1 _res = l_Lean_getMainModule___at___00Lean_Meta_mkLabeledSorry_spec__0___redArg(v___y_300_);
v___y_312_ = _res.v0;
v___y_313_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_311_, 4);
v___x_314_ = l_Lean_FileMap_toPosition(v_fileMap_311_, v_val_305_);
v___x_315_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_311_, v_val_305_);
lean_dec(v_val_305_);
v_character_316_ = lean_ctor_get(v___x_315_, 1);
lean_inc(v_character_316_);
lean_dec_ref(v___x_315_);
v___x_317_ = l_Lean_FileMap_toPosition(v_fileMap_311_, v_val_307_);
v___x_318_ = l_Lean_FileMap_utf8PosToLspPos(v_fileMap_311_, v_val_307_);
lean_dec(v_val_307_);
v_character_319_ = lean_ctor_get(v___x_318_, 1);
v_isSharedCheck_333_ = !lean_is_exclusive(v___x_318_);
if (v_isSharedCheck_333_ == 0)
{
lean_object* v_unused_334_; 
v_unused_334_ = lean_ctor_get(v___x_318_, 0);
lean_dec(v_unused_334_);
v___x_321_ = v___x_318_;
v_isShared_322_ = v_isSharedCheck_333_;
goto v_resetjp_320_;
}
else
{
lean_inc(v_character_319_);
lean_dec(v___x_318_);
v___x_321_ = lean_box(0);
v_isShared_322_ = v_isSharedCheck_333_;
goto v_resetjp_320_;
}
v_resetjp_320_:
{
lean_object* v___x_323_; lean_object* v___x_325_; 
v___x_323_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_323_, 0, v___x_314_);
lean_ctor_set(v___x_323_, 1, v_character_316_);
lean_ctor_set(v___x_323_, 2, v___x_317_);
lean_ctor_set(v___x_323_, 3, v_character_319_);
if (v_isShared_322_ == 0)
{
lean_ctor_set(v___x_321_, 1, v___x_323_);
lean_ctor_set(v___x_321_, 0, v___y_312_);
v___x_325_ = v___x_321_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v___y_312_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v___x_323_);
v___x_325_ = v_reuseFailAlloc_332_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
lean_object* v___x_327_; 
if (v_isShared_310_ == 0)
{
lean_ctor_set(v___x_309_, 0, v___x_325_);
v___x_327_ = v___x_309_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v___x_325_);
v___x_327_ = v_reuseFailAlloc_331_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
lean_object* v___y_328_; uint8_t v___y_329_; 
{
struct lean_results_1 _res = l_Lean_Meta_SorryLabelView_encode(v___x_327_, v___y_299_, v___y_300_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
if (v___y_329_ == 0)
{
v_tag_260_ = v___y_328_;
v___y_261_ = v___y_297_;
v___y_262_ = v___y_298_;
v___y_263_ = v___y_299_;
v___y_264_ = v___y_300_;
goto v___jp_259_;
}
else
{
uint8_t v_tag_330_; 
lean_dec_ref(v_type_250_);
v_tag_330_ = 1;
struct lean_results_1 _res = {v___y_328_, v_tag_330_};
return _res;
}
}
}
}
}
}
else
{
lean_dec(v___x_306_);
lean_dec(v_val_305_);
v___y_288_ = v___y_297_;
v___y_289_ = v___y_298_;
v___y_290_ = v___y_299_;
v___y_291_ = v___y_300_;
goto v___jp_287_;
}
}
else
{
lean_dec(v___x_304_);
v___y_288_ = v___y_297_;
v___y_289_ = v___y_298_;
v___y_290_ = v___y_299_;
v___y_291_ = v___y_300_;
goto v___jp_287_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkLabeledSorry___boxed(lean_object* v_type_343_, lean_object* v_synthetic_344_, lean_object* v_unique_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_){
_start:
{
uint8_t v_synthetic_boxed_351_; uint8_t v_unique_boxed_352_; lean_object* v_res_353_; 
v_synthetic_boxed_351_ = lean_unbox(v_synthetic_344_);
v_unique_boxed_352_ = lean_unbox(v_unique_345_);
{
struct lean_results_1 _res = l_Lean_Meta_mkLabeledSorry(v_type_343_, v_synthetic_boxed_351_, v_unique_boxed_352_, v_a_346_, v_a_347_, v_a_348_, v_a_349_);
v_res_353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_353_, 0, _res.v0);
}
lean_dec(v_a_349_);
lean_dec_ref(v_a_348_);
lean_dec(v_a_347_);
lean_dec_ref(v_a_346_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isLabeledSorry_x3f(lean_object* v_e_354_){
_start:
{
lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_355_ = ((lean_object*)(l_Lean_Meta_mkSorry___closed__1));
v___x_356_ = l_Lean_Expr_isAppOf(v_e_354_, v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; 
v___x_357_ = lean_box(0);
return v___x_357_;
}
else
{
lean_object* v___x_358_; lean_object* v___x_359_; uint8_t v___x_360_; 
v___x_358_ = l_Lean_Expr_getAppNumArgs(v_e_354_);
v___x_359_ = lean_unsigned_to_nat(3u);
v___x_360_ = lean_nat_dec_le(v___x_359_, v___x_358_);
if (v___x_360_ == 0)
{
lean_object* v___x_361_; 
lean_dec(v___x_358_);
v___x_361_ = lean_box(0);
return v___x_361_;
}
else
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_362_ = lean_unsigned_to_nat(2u);
v___x_363_ = lean_nat_sub(v___x_358_, v___x_362_);
lean_dec(v___x_358_);
v___x_364_ = lean_unsigned_to_nat(1u);
v___x_365_ = lean_nat_sub(v___x_363_, v___x_364_);
lean_dec(v___x_363_);
v___x_366_ = l_Lean_Expr_getRevArg_x21(v_e_354_, v___x_365_);
lean_inc_ref(v___x_366_);
v___x_367_ = l_Lean_Expr_name_x3f(v___x_366_);
if (lean_obj_tag(v___x_367_) == 1)
{
lean_object* v_val_368_; lean_object* v___x_369_; 
lean_dec_ref(v___x_366_);
v_val_368_ = lean_ctor_get(v___x_367_, 0);
lean_inc(v_val_368_);
lean_dec_ref_known(v___x_367_, 1);
v___x_369_ = l_Lean_Meta_SorryLabelView_decode_x3f(v_val_368_);
lean_dec(v_val_368_);
return v___x_369_;
}
else
{
lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
lean_dec(v___x_367_);
v___x_370_ = ((lean_object*)(l_Lean_Meta_mkLabeledSorry___closed__10));
v___x_371_ = lean_unsigned_to_nat(4u);
v___x_372_ = l_Lean_Expr_isAppOfArity(v___x_366_, v___x_370_, v___x_371_);
if (v___x_372_ == 0)
{
lean_object* v___x_373_; 
lean_dec_ref(v___x_366_);
v___x_373_ = lean_box(0);
return v___x_373_;
}
else
{
lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; uint8_t v___x_378_; 
v___x_374_ = l_Lean_Expr_appFn_x21(v___x_366_);
v___x_375_ = l_Lean_Expr_appArg_x21(v___x_374_);
lean_dec_ref(v___x_374_);
v___x_376_ = ((lean_object*)(l_Lean_Meta_mkLabeledSorry___closed__17));
v___x_377_ = lean_unsigned_to_nat(0u);
v___x_378_ = l_Lean_Expr_isAppOfArity(v___x_375_, v___x_376_, v___x_377_);
lean_dec_ref(v___x_375_);
if (v___x_378_ == 0)
{
lean_object* v___x_379_; 
lean_dec_ref(v___x_366_);
v___x_379_ = lean_box(0);
return v___x_379_;
}
else
{
lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_380_ = l_Lean_Expr_appArg_x21(v___x_366_);
lean_dec_ref(v___x_366_);
v___x_381_ = l_Lean_Expr_name_x3f(v___x_380_);
if (!lean_is_scalar(v___x_381_))
{
lean_object* v_val_383_; lean_object* v___x_384_; 
v_val_383_ = lean_ctor_get(v___x_381_, 0);
lean_inc(v_val_383_);
lean_dec_ref_known(v___x_381_, 1);
v___x_384_ = l_Lean_Meta_SorryLabelView_decode_x3f(v_val_383_);
lean_dec(v_val_383_);
return v___x_384_;
}
else
{
lean_object* v___x_382_; 
v___x_382_ = lean_box(0);
return v___x_382_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isLabeledSorry_x3f___boxed(lean_object* v_e_385_){
_start:
{
lean_object* v_res_386_; 
v_res_386_ = l_Lean_Meta_isLabeledSorry_x3f(v_e_385_);
lean_dec_ref(v_e_385_);
return v_res_386_;
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getSorry_x3f(lean_object* v_e_387_){
_start:
{
uint8_t v___x_388_; 
v___x_388_ = l_Lean_Expr_isSorry(v_e_387_);
if (v___x_388_ == 0)
{
lean_object* v___x_389_; 
v___x_389_ = lean_box(0);
return v___x_389_;
}
else
{
lean_object* v___x_390_; 
v___x_390_ = l_Lean_Meta_isLabeledSorry_x3f(v_e_387_);
if (!lean_is_scalar(v___x_390_))
{
lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_406_; 
v_isSharedCheck_406_ = !lean_is_exclusive(v___x_390_);
if (v_isSharedCheck_406_ == 0)
{
lean_object* v_unused_407_; 
v_unused_407_ = lean_ctor_get(v___x_390_, 0);
lean_dec(v_unused_407_);
v___x_397_ = v___x_390_;
v_isShared_398_ = v_isSharedCheck_406_;
goto v_resetjp_396_;
}
else
{
lean_dec(v___x_390_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_406_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_404_; 
v___x_399_ = l_Lean_Expr_getAppNumArgs(v_e_387_);
v___x_400_ = lean_unsigned_to_nat(3u);
v___x_401_ = lean_nat_sub(v___x_399_, v___x_400_);
lean_dec(v___x_399_);
v___x_402_ = l_Lean_Expr_getBoundedAppFn(v___x_401_, v_e_387_);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 0, v___x_402_);
v___x_404_ = v___x_397_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_402_);
v___x_404_ = v_reuseFailAlloc_405_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
return v___x_404_;
}
}
}
else
{
lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_391_ = l_Lean_Expr_getAppNumArgs(v_e_387_);
v___x_392_ = lean_unsigned_to_nat(2u);
v___x_393_ = lean_nat_sub(v___x_391_, v___x_392_);
lean_dec(v___x_391_);
v___x_394_ = l_Lean_Expr_getBoundedAppFn(v___x_393_, v_e_387_);
v___x_395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_395_, 0, v___x_394_);
return v___x_395_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Expr_getSorry_x3f___boxed(lean_object* v_e_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Lean_Expr_getSorry_x3f(v_e_408_);
lean_dec_ref(v_e_408_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___redArg___lam__0(lean_object* v_toPure_410_, lean_object* v_____r_411_){
_start:
{
uint8_t v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_412_ = 0;
v___x_413_ = lean_box(v___x_412_);
v___x_414_ = lean_apply_2(v_toPure_410_, lean_box(0), v___x_413_);
return v___x_414_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___redArg___lam__1(lean_object* v_fn_415_, lean_object* v_toBind_416_, lean_object* v___f_417_, lean_object* v_toPure_418_, lean_object* v_e_419_){
_start:
{
lean_object* v___x_420_; 
v___x_420_ = l_Lean_Expr_getSorry_x3f(v_e_419_);
if (lean_obj_tag(v___x_420_) == 1)
{
lean_object* v_val_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
lean_dec(v_toPure_418_);
v_val_421_ = lean_ctor_get(v___x_420_, 0);
lean_inc(v_val_421_);
lean_dec_ref_known(v___x_420_, 1);
v___x_422_ = lean_apply_1(v_fn_415_, v_val_421_);
v___x_423_ = lean_apply_4(v_toBind_416_, lean_box(0), lean_box(0), v___x_422_, v___f_417_);
return v___x_423_;
}
else
{
uint8_t v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
lean_dec(v___x_420_);
lean_dec(v___f_417_);
lean_dec(v_toBind_416_);
lean_dec(v_fn_415_);
v___x_424_ = 1;
v___x_425_ = lean_box(v___x_424_);
v___x_426_ = lean_apply_2(v_toPure_418_, lean_box(0), v___x_425_);
return v___x_426_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___redArg___lam__1___boxed(lean_object* v_fn_427_, lean_object* v_toBind_428_, lean_object* v___f_429_, lean_object* v_toPure_430_, lean_object* v_e_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Lean_Meta_forEachSorryM___redArg___lam__1(v_fn_427_, v_toBind_428_, v___f_429_, v_toPure_430_, v_e_431_);
lean_dec_ref(v_e_431_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM___redArg(lean_object* v_inst_433_, lean_object* v_inst_434_, lean_object* v_inst_435_, lean_object* v_input_436_, lean_object* v_fn_437_){
_start:
{
lean_object* v_toApplicative_438_; lean_object* v_toBind_439_; lean_object* v_toPure_440_; lean_object* v___f_441_; lean_object* v___f_442_; lean_object* v___x_443_; 
v_toApplicative_438_ = lean_ctor_get(v_inst_433_, 0);
v_toBind_439_ = lean_ctor_get(v_inst_433_, 1);
v_toPure_440_ = lean_ctor_get(v_toApplicative_438_, 1);
lean_inc_n(v_toPure_440_, 2);
v___f_441_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachSorryM___redArg___lam__0), 2, 1);
lean_closure_set(v___f_441_, 0, v_toPure_440_);
lean_inc(v_toBind_439_);
v___f_442_ = lean_alloc_closure((void*)(l_Lean_Meta_forEachSorryM___redArg___lam__1___boxed), 5, 4);
lean_closure_set(v___f_442_, 0, v_fn_437_);
lean_closure_set(v___f_442_, 1, v_toBind_439_);
lean_closure_set(v___f_442_, 2, v___f_441_);
lean_closure_set(v___f_442_, 3, v_toPure_440_);
v___x_443_ = l_Lean_Meta_forEachExpr_x27___redArg(v_inst_433_, v_inst_434_, v_inst_435_, v_input_436_, v___f_442_);
return v___x_443_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forEachSorryM(lean_object* v_m_444_, lean_object* v_inst_445_, lean_object* v_inst_446_, lean_object* v_inst_447_, lean_object* v_input_448_, lean_object* v_fn_449_){
_start:
{
lean_object* v___x_450_; 
v___x_450_ = l_Lean_Meta_forEachSorryM___redArg(v_inst_445_, v_inst_446_, v_inst_447_, v_input_448_, v_fn_449_);
return v___x_450_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___redArg___lam__0(lean_object* v_inst_451_, lean_object* v_inst_452_, lean_object* v_inst_453_, lean_object* v_fn_454_, lean_object* v_x_455_, lean_object* v_a_456_){
_start:
{
lean_object* v___x_457_; 
v___x_457_ = l_Lean_Meta_forEachSorryM___redArg(v_inst_451_, v_inst_452_, v_inst_453_, v_a_456_, v_fn_454_);
return v___x_457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM___redArg(lean_object* v_inst_458_, lean_object* v_inst_459_, lean_object* v_inst_460_, lean_object* v_decl_461_, lean_object* v_fn_462_){
_start:
{
lean_object* v___f_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
lean_inc_ref(v_inst_458_);
v___f_463_ = lean_alloc_closure((void*)(l_Lean_Declaration_forEachSorryM___redArg___lam__0), 6, 4);
lean_closure_set(v___f_463_, 0, v_inst_458_);
lean_closure_set(v___f_463_, 1, v_inst_459_);
lean_closure_set(v___f_463_, 2, v_inst_460_);
lean_closure_set(v___f_463_, 3, v_fn_462_);
v___x_464_ = lean_box(0);
v___x_465_ = l_Lean_Declaration_foldExprM___redArg(v_inst_458_, v_decl_461_, v___f_463_, v___x_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Declaration_forEachSorryM(lean_object* v_m_466_, lean_object* v_inst_467_, lean_object* v_inst_468_, lean_object* v_inst_469_, lean_object* v_decl_470_, lean_object* v_fn_471_){
_start:
{
lean_object* v___x_472_; 
v___x_472_ = l_Lean_Declaration_forEachSorryM___redArg(v_inst_467_, v_inst_468_, v_inst_469_, v_decl_470_, v_fn_471_);
return v___x_472_;
}
}
lean_object* runtime_initialize_Lean_Data_Lsp_Utf16(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_ForEachExpr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_Recognizers(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sorry(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Data_Lsp_Utf16(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Recognizers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sorry(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Data_Lsp_Utf16(uint8_t builtin);
lean_object* initialize_Lean_Meta_ForEachExpr(uint8_t builtin);
lean_object* initialize_Lean_Meta_InferType(uint8_t builtin);
lean_object* initialize_Lean_Util_Recognizers(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sorry(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Data_Lsp_Utf16(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_ForEachExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_Recognizers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sorry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sorry(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sorry(builtin);
}
#ifdef __cplusplus
}
#endif
