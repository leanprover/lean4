// Lean compiler output
// Module: Lean.Elab.Deriving.Meta.ToExpr
// Imports: public import Lean.Elab.Deriving.Meta.Util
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
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_decLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Deriving_synthInstanceDeriving(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofLevel(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_getDecLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
size_t lean_array_size(lean_object*);
lean_object* l___private_Lean_ToExpr_0__Lean_Name_toExprAux(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Array_instInhabited___redArg();
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkListLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(uint64_t, uint64_t, lean_object*);
struct lean_results_1 l_Lean_Meta_Deriving_FieldHelperProvider_cases___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Deriving_makeInstancesUsingCtor___redArg(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Deriving_mkInductiveDerivingHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_registerDerivingHandler(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ToLevel"};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__1 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(120, 83, 23, 100, 237, 86, 220, 93)}};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__2 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "toLevel"};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__3 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(120, 83, 23, 100, 237, 86, 220, 93)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__3_value),LEAN_SCALAR_PTR_LITERAL(72, 79, 140, 234, 59, 98, 175, 182)}};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__4 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ToExpr"};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__0 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 154, 161, 209, 228, 24, 88, 219)}};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "toTypeExpr"};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__2 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 154, 161, 209, 228, 24, 88, 219)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__2_value),LEAN_SCALAR_PTR_LITERAL(33, 208, 59, 56, 123, 20, 70, 1)}};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__3 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Can't decrement level "};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__4 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__4_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5;
static const lean_string_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " for type"};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__6 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__6_value;
static lean_once_cell_t l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7;
static const lean_string_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toExpr"};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__8 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__8_value;
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(221, 154, 161, 209, 228, 24, 88, 219)}};
static const lean_ctor_object l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__8_value),LEAN_SCALAR_PTR_LITERAL(22, 159, 230, 112, 213, 72, 142, 157)}};
static const lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__9 = (const lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__9_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Expr"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__2_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(84, 208, 74, 211, 93, 83, 88, 82)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__2_value_aux_1),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(134, 107, 4, 185, 254, 245, 50, 185)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Deriving_deriveToExpr___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "const"};
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveToExpr___lam__0(size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__0___boxed(lean_object**);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1;
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__2 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0;
static const lean_string_object l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Lean.Expr"};
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__1_value;
static const lean_string_object l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Lean.Expr.getAppArgsN"};
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__2 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__2_value;
static const lean_string_object l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "too few arguments at"};
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__3 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__4;
static const lean_array_object l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__5 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveToExpr___lam__1(lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveToExpr___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Level"};
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__0_value;
static const lean_closure_object l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Deriving_deriveToExpr___lam__2___boxed, .m_arity = 10, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveToExpr___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Deriving_deriveToExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed, .m_arity = 11, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0_value),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__0_value)} };
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___closed__0 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveToExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr(lean_object* v_u_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___y_25_; uint8_t v___y_26_; 
v___x_21_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__2));
v___x_22_ = lean_box(0);
v___x_23_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_23_, 0, v_u_11_);
lean_ctor_set(v___x_23_, 1, v___x_22_);
lean_inc_ref(v___x_23_);
v___x_24_ = l_Lean_Expr_const___override(v___x_21_, v___x_23_);
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_synthInstanceDeriving(v___x_24_, v_a_12_, v_a_13_, v_a_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_, v_a_19_);
v___y_25_ = _res.v0;
v___y_26_ = _res.v1;
}
if (v___y_26_ == 0)
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; uint8_t v_tag_30_; 
v___x_27_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__4));
v___x_28_ = l_Lean_Expr_const___override(v___x_27_, v___x_23_);
v___x_29_ = l_Lean_Expr_app___override(v___x_28_, v___y_25_);
v_tag_30_ = 0;
struct lean_results_1 _res = {v___x_29_, v_tag_30_};
return _res;
}
else
{
lean_dec_ref_known(v___x_23_, 2);
struct lean_results_1 _res = {v___y_25_, v___y_26_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___boxed(lean_object* v_u_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr(v_u_31_, v_a_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
lean_dec(v_a_39_);
lean_dec_ref(v_a_38_);
lean_dec(v_a_37_);
lean_dec_ref(v_a_36_);
lean_dec(v_a_35_);
lean_dec_ref(v_a_34_);
lean_dec(v_a_33_);
lean_dec_ref(v_a_32_);
return v_res_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0(lean_object* v_msgData_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_){
_start:
{
lean_object* v___x_48_; lean_object* v_env_49_; uint8_t v___x_50_; lean_object* v_env_51_; lean_object* v___x_52_; lean_object* v_toCold_53_; lean_object* v_mctx_54_; lean_object* v_lctx_55_; lean_object* v_options_56_; lean_object* v___x_57_; lean_object* v___x_58_; uint8_t v_tag_59_; 
v___x_48_ = lean_st_ref_get(v___y_46_);
v_env_49_ = lean_ctor_get(v___x_48_, 0);
lean_inc_ref(v_env_49_);
lean_dec(v___x_48_);
v___x_50_ = 0;
v_env_51_ = l_Lean_Environment_setRecordingDeps(v_env_49_, v___x_50_);
v___x_52_ = lean_st_ref_get(v___y_44_);
v_toCold_53_ = lean_ctor_get(v___y_45_, 0);
v_mctx_54_ = lean_ctor_get(v___x_52_, 0);
lean_inc_ref(v_mctx_54_);
lean_dec(v___x_52_);
v_lctx_55_ = lean_ctor_get(v___y_43_, 2);
v_options_56_ = lean_ctor_get(v_toCold_53_, 2);
lean_inc_ref(v_options_56_);
lean_inc_ref(v_lctx_55_);
v___x_57_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_57_, 0, v_env_51_);
lean_ctor_set(v___x_57_, 1, v_mctx_54_);
lean_ctor_set(v___x_57_, 2, v_lctx_55_);
lean_ctor_set(v___x_57_, 3, v_options_56_);
v___x_58_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_58_, 0, v___x_57_);
lean_ctor_set(v___x_58_, 1, v_msgData_42_);
v_tag_59_ = 0;
struct lean_results_1 _res = {v___x_58_, v_tag_59_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0___boxed(lean_object* v_msgData_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_){
_start:
{
lean_object* v_res_66_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0(v_msgData_60_, v___y_61_, v___y_62_, v___y_63_, v___y_64_);
v_res_66_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_66_, 0, _res.v0);
}
lean_dec(v___y_64_);
lean_dec_ref(v___y_63_);
lean_dec(v___y_62_);
lean_dec_ref(v___y_61_);
return v_res_66_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(lean_object* v_msg_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v_ref_73_; lean_object* v___y_74_; uint8_t v___y_75_; lean_object* v___x_76_; uint8_t v_tag_77_; 
v_ref_73_ = lean_ctor_get(v___y_70_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0(v_msg_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_);
v___y_74_ = _res.v0;
v___y_75_ = _res.v1;
}
lean_inc(v_ref_73_);
v___x_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_76_, 0, v_ref_73_);
lean_ctor_set(v___x_76_, 1, v___y_74_);
v_tag_77_ = 1;
struct lean_results_1 _res = {v___x_76_, v_tag_77_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg___boxed(lean_object* v_msg_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_){
_start:
{
lean_object* v_res_84_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v_msg_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_);
v_res_84_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_84_, 0, _res.v0);
}
lean_dec(v___y_82_);
lean_dec_ref(v___y_81_);
lean_dec(v___y_80_);
lean_dec_ref(v___y_79_);
return v_res_84_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5(void){
_start:
{
lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_95_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__4));
v___x_96_ = l_Lean_stringToMessageData(v___x_95_);
return v___x_96_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7(void){
_start:
{
lean_object* v___x_98_; lean_object* v___x_99_; 
v___x_98_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__6));
v___x_99_ = l_Lean_stringToMessageData(v___x_98_);
return v___x_99_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr(lean_object* v_param_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_){
_start:
{
lean_object* v___x_115_; 
lean_inc_ref(v_param_105_);
v___x_115_ = lean_infer_type(v_param_105_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
if (lean_ptr_tag(v___x_115_) == 0)
{
lean_object* v_a_116_; lean_object* v___y_117_; uint8_t v___y_118_; 
v_a_116_ = lean_ctor_get(v___x_115_, 0);
lean_inc_n(v_a_116_, 2);
lean_dec_ref_known(v___x_115_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfR(v_a_116_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
v___y_117_ = _res.v0;
v___y_118_ = _res.v1;
}
if (v___y_118_ == 0)
{
if (lean_obj_tag(v___y_117_) == 3)
{
lean_object* v_u_119_; lean_object* v___y_120_; uint8_t v___y_121_; 
v_u_119_ = lean_ctor_get(v___y_117_, 0);
lean_inc_n(v_u_119_, 2);
lean_dec_ref_known(v___y_117_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_decLevel_x3f(v_u_119_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
v___y_120_ = _res.v0;
v___y_121_ = _res.v1;
}
if (v___y_121_ == 0)
{
if (lean_obj_tag(v___y_120_) == 1)
{
lean_object* v_val_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___y_128_; uint8_t v___y_129_; 
lean_dec(v_u_119_);
lean_dec(v_a_116_);
v_val_122_ = lean_ctor_get(v___y_120_, 0);
lean_inc(v_val_122_);
lean_dec_ref_known(v___y_120_, 1);
v___x_123_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1));
v___x_124_ = lean_box(0);
v___x_125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_125_, 0, v_val_122_);
lean_ctor_set(v___x_125_, 1, v___x_124_);
lean_inc_ref(v___x_125_);
v___x_126_ = l_Lean_Expr_const___override(v___x_123_, v___x_125_);
lean_inc_ref(v_param_105_);
v___x_127_ = l_Lean_Expr_app___override(v___x_126_, v_param_105_);
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_synthInstanceDeriving(v___x_127_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
v___y_128_ = _res.v0;
v___y_129_ = _res.v1;
}
if (v___y_129_ == 0)
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; uint8_t v_tag_133_; 
v___x_130_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__3));
v___x_131_ = l_Lean_Expr_const___override(v___x_130_, v___x_125_);
v___x_132_ = l_Lean_mkAppB(v___x_131_, v_param_105_, v___y_128_);
v_tag_133_ = 0;
struct lean_results_1 _res = {v___x_132_, v_tag_133_};
return _res;
}
else
{
lean_dec_ref_known(v___x_125_, 2);
lean_dec_ref(v_param_105_);
struct lean_results_1 _res = {v___y_128_, v___y_129_};
return _res;
}
}
else
{
lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
lean_dec(v___y_120_);
lean_dec_ref(v_param_105_);
v___x_134_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5, &l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5_once, _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5);
v___x_135_ = l_Lean_MessageData_ofLevel(v_u_119_);
v___x_136_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_136_, 0, v___x_134_);
lean_ctor_set(v___x_136_, 1, v___x_135_);
v___x_137_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7, &l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7_once, _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7);
v___x_138_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_138_, 0, v___x_136_);
lean_ctor_set(v___x_138_, 1, v___x_137_);
v___x_139_ = l_Lean_indentExpr(v_a_116_);
v___x_140_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_140_, 0, v___x_138_);
lean_ctor_set(v___x_140_, 1, v___x_139_);
return l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v___x_140_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
}
}
else
{
uint8_t v_tag_143_; 
lean_dec(v_u_119_);
lean_dec(v_a_116_);
lean_dec_ref(v_param_105_);
v_tag_143_ = 1;
struct lean_results_1 _res = {v___y_120_, v_tag_143_};
return _res;
}
}
else
{
lean_object* v___y_144_; uint8_t v___y_145_; 
lean_dec(v___y_117_);
lean_inc(v_a_116_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel_x3f(v_a_116_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
v___y_144_ = _res.v0;
v___y_145_ = _res.v1;
}
if (v___y_145_ == 0)
{
if (lean_obj_tag(v___y_144_) == 1)
{
lean_object* v_val_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___y_152_; uint8_t v___y_153_; 
v_val_146_ = lean_ctor_get(v___y_144_, 0);
lean_inc(v_val_146_);
lean_dec_ref_known(v___y_144_, 1);
v___x_147_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1));
v___x_148_ = lean_box(0);
v___x_149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_149_, 0, v_val_146_);
lean_ctor_set(v___x_149_, 1, v___x_148_);
lean_inc_ref(v___x_149_);
v___x_150_ = l_Lean_Expr_const___override(v___x_147_, v___x_149_);
lean_inc(v_a_116_);
v___x_151_ = l_Lean_Expr_app___override(v___x_150_, v_a_116_);
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_synthInstanceDeriving(v___x_151_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
v___y_152_ = _res.v0;
v___y_153_ = _res.v1;
}
if (v___y_153_ == 0)
{
lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; uint8_t v_tag_157_; 
v___x_154_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__9));
v___x_155_ = l_Lean_Expr_const___override(v___x_154_, v___x_149_);
v___x_156_ = l_Lean_mkApp3(v___x_155_, v_a_116_, v___y_152_, v_param_105_);
v_tag_157_ = 0;
struct lean_results_1 _res = {v___x_156_, v_tag_157_};
return _res;
}
else
{
lean_dec_ref_known(v___x_149_, 2);
lean_dec(v_a_116_);
lean_dec_ref(v_param_105_);
struct lean_results_1 _res = {v___y_152_, v___y_153_};
return _res;
}
}
else
{
lean_object* v___y_158_; uint8_t v___y_159_; 
lean_dec(v___y_144_);
lean_dec_ref(v_param_105_);
lean_inc(v_a_116_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_116_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
v___y_158_ = _res.v0;
v___y_159_ = _res.v1;
}
if (v___y_159_ == 0)
{
lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v___x_160_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5, &l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5_once, _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5);
v___x_161_ = l_Lean_MessageData_ofLevel(v___y_158_);
v___x_162_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_162_, 0, v___x_160_);
lean_ctor_set(v___x_162_, 1, v___x_161_);
v___x_163_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7, &l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7_once, _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7);
v___x_164_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_164_, 0, v___x_162_);
lean_ctor_set(v___x_164_, 1, v___x_163_);
v___x_165_ = l_Lean_indentExpr(v_a_116_);
v___x_166_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_166_, 0, v___x_164_);
lean_ctor_set(v___x_166_, 1, v___x_165_);
return l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v___x_166_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
}
else
{
uint8_t v_tag_169_; 
lean_dec(v_a_116_);
v_tag_169_ = 1;
struct lean_results_1 _res = {v___y_158_, v_tag_169_};
return _res;
}
}
}
else
{
uint8_t v_tag_170_; 
lean_dec(v_a_116_);
lean_dec_ref(v_param_105_);
v_tag_170_ = 1;
struct lean_results_1 _res = {v___y_144_, v_tag_170_};
return _res;
}
}
}
else
{
lean_dec(v_a_116_);
lean_dec_ref(v_param_105_);
struct lean_results_1 _res = {v___y_117_, v___y_118_};
return _res;
}
}
else
{
lean_dec_ref(v_param_105_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_115_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_115_);
lean_dec_ref(v___x_115_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___boxed(lean_object* v_param_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_){
_start:
{
lean_object* v_res_181_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr(v_param_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
v_res_181_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_181_, 0, _res.v0);
}
lean_dec(v_a_179_);
lean_dec_ref(v_a_178_);
lean_dec(v_a_177_);
lean_dec_ref(v_a_176_);
lean_dec(v_a_175_);
lean_dec_ref(v_a_174_);
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
return v_res_181_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0(lean_object* v_00_u03b1_182_, lean_object* v_msg_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v_msg_183_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___boxed(lean_object* v_00_u03b1_195_, lean_object* v_msg_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0(v_00_u03b1_195_, v_msg_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_);
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec(v___y_200_);
lean_dec_ref(v___y_199_);
lean_dec(v___y_198_);
lean_dec_ref(v___y_197_);
return v_res_206_;
}
}
static lean_object* _init_l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0(void){
_start:
{
lean_object* v___x_207_; 
v___x_207_ = l_Array_instInhabited___redArg();
return v___x_207_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4(lean_object* v_msg_208_){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; 
v___x_209_ = lean_obj_once(&l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0, &l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0_once, _init_l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0);
v___x_210_ = lean_panic_fn_borrowed(v___x_209_, v_msg_208_);
return v___x_210_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(size_t v_sz_211_, size_t v_i_212_, lean_object* v_bs_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_){
_start:
{
uint8_t v___x_223_; 
v___x_223_ = lean_usize_dec_lt(v_i_212_, v_sz_211_);
if (v___x_223_ == 0)
{
uint8_t v_tag_224_; 
v_tag_224_ = 0;
struct lean_results_1 _res = {v_bs_213_, v_tag_224_};
return _res;
}
else
{
lean_object* v_v_225_; lean_object* v___x_226_; lean_object* v_bs_x27_227_; lean_object* v___y_228_; uint8_t v___y_229_; 
v_v_225_ = lean_array_uget(v_bs_213_, v_i_212_);
v___x_226_ = lean_unsigned_to_nat(0u);
v_bs_x27_227_ = lean_array_uset(v_bs_213_, v_i_212_, v___x_226_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr(v_v_225_, v___y_214_, v___y_215_, v___y_216_, v___y_217_, v___y_218_, v___y_219_, v___y_220_, v___y_221_);
v___y_228_ = _res.v0;
v___y_229_ = _res.v1;
}
if (v___y_229_ == 0)
{
size_t v___x_230_; size_t v___x_231_; lean_object* v___x_232_; 
v___x_230_ = ((size_t)1ULL);
v___x_231_ = lean_usize_add(v_i_212_, v___x_230_);
v___x_232_ = lean_array_uset(v_bs_x27_227_, v_i_212_, v___y_228_);
v_i_212_ = v___x_231_;
v_bs_213_ = v___x_232_;
goto _start;
}
else
{
uint8_t v_tag_235_; 
lean_dec_ref(v_bs_x27_227_);
v_tag_235_ = 1;
struct lean_results_1 _res = {v___y_228_, v_tag_235_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1___boxed(lean_object* v_sz_236_, lean_object* v_i_237_, lean_object* v_bs_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_){
_start:
{
size_t v_sz_boxed_248_; size_t v_i_boxed_249_; lean_object* v_res_250_; 
v_sz_boxed_248_ = lean_unbox_usize(v_sz_236_);
lean_dec(v_sz_236_);
v_i_boxed_249_ = lean_unbox_usize(v_i_237_);
lean_dec(v_i_237_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_boxed_248_, v_i_boxed_249_, v_bs_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_);
v_res_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_250_, 0, _res.v0);
}
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
return v_res_250_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3(void){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; 
v___x_257_ = lean_box(0);
v___x_258_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__2));
v___x_259_ = l_Lean_Expr_const___override(v___x_258_, v___x_257_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(lean_object* v_as_260_, size_t v_i_261_, size_t v_stop_262_, lean_object* v_b_263_){
_start:
{
uint8_t v___x_264_; 
v___x_264_ = lean_usize_dec_eq(v_i_261_, v_stop_262_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; size_t v___x_268_; size_t v___x_269_; 
v___x_265_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3);
v___x_266_ = lean_array_uget_borrowed(v_as_260_, v_i_261_);
lean_inc(v___x_266_);
v___x_267_ = l_Lean_mkAppB(v___x_265_, v_b_263_, v___x_266_);
v___x_268_ = ((size_t)1ULL);
v___x_269_ = lean_usize_add(v_i_261_, v___x_268_);
v_i_261_ = v___x_269_;
v_b_263_ = v___x_267_;
goto _start;
}
else
{
return v_b_263_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___boxed(lean_object* v_as_271_, lean_object* v_i_272_, lean_object* v_stop_273_, lean_object* v_b_274_){
_start:
{
size_t v_i_boxed_275_; size_t v_stop_boxed_276_; lean_object* v_res_277_; 
v_i_boxed_275_ = lean_unbox_usize(v_i_272_);
lean_dec(v_i_272_);
v_stop_boxed_276_ = lean_unbox_usize(v_stop_273_);
lean_dec(v_stop_273_);
v_res_277_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(v_as_271_, v_i_boxed_275_, v_stop_boxed_276_, v_b_274_);
lean_dec_ref(v_as_271_);
return v_res_277_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveToExpr___lam__0(size_t v___x_279_, lean_object* v___x_280_, lean_object* v___x_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_x_284_, lean_object* v_cval_285_, lean_object* v_fields_286_, lean_object* v_x_287_, lean_object* v_x_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_){
_start:
{
size_t v_sz_298_; lean_object* v___y_299_; uint8_t v___y_300_; 
v_sz_298_ = lean_array_size(v_fields_286_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_298_, v___x_279_, v_fields_286_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
v___y_299_ = _res.v0;
v___y_300_ = _res.v1;
}
if (v___y_300_ == 0)
{
lean_object* v_toConstantVal_301_; lean_object* v_name_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v_toConstantVal_301_ = lean_ctor_get(v_cval_285_, 0);
lean_inc_ref(v_toConstantVal_301_);
lean_dec_ref(v_cval_285_);
v_name_302_ = lean_ctor_get(v_toConstantVal_301_, 0);
lean_inc(v_name_302_);
lean_dec_ref(v_toConstantVal_301_);
v___x_303_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__0));
v___x_304_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__0___closed__0));
v___x_305_ = l_Lean_Name_mkStr3(v___x_280_, v___x_303_, v___x_304_);
v___x_306_ = l_Lean_Expr_const___override(v___x_305_, v___x_281_);
v___x_307_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_name_302_);
v___x_308_ = l_Lean_mkAppB(v___x_306_, v___x_307_, v_a_282_);
v___x_309_ = l_Array_append___redArg(v_a_283_, v___y_299_);
lean_dec(v___y_299_);
v___x_310_ = lean_unsigned_to_nat(0u);
v___x_311_ = lean_array_get_size(v___x_309_);
v___x_312_ = lean_nat_dec_lt(v___x_310_, v___x_311_);
if (v___x_312_ == 0)
{
uint8_t v_tag_313_; 
lean_dec_ref(v___x_309_);
v_tag_313_ = 0;
struct lean_results_1 _res = {v___x_308_, v_tag_313_};
return _res;
}
else
{
size_t v___x_314_; lean_object* v___x_315_; uint8_t v_tag_316_; 
v___x_314_ = lean_usize_of_nat(v___x_311_);
v___x_315_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(v___x_309_, v___x_279_, v___x_314_, v___x_308_);
lean_dec_ref(v___x_309_);
v_tag_316_ = 0;
struct lean_results_1 _res = {v___x_315_, v_tag_316_};
return _res;
}
}
else
{
uint8_t v_tag_317_; 
lean_dec_ref(v_cval_285_);
lean_dec_ref(v_a_283_);
lean_dec_ref(v_a_282_);
lean_dec(v___x_281_);
lean_dec_ref(v___x_280_);
v_tag_317_ = 1;
struct lean_results_1 _res = {v___y_299_, v_tag_317_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__0___boxed(lean_object** _args){
lean_object* v___x_318_ = _args[0];
lean_object* v___x_319_ = _args[1];
lean_object* v___x_320_ = _args[2];
lean_object* v_a_321_ = _args[3];
lean_object* v_a_322_ = _args[4];
lean_object* v_x_323_ = _args[5];
lean_object* v_cval_324_ = _args[6];
lean_object* v_fields_325_ = _args[7];
lean_object* v_x_326_ = _args[8];
lean_object* v_x_327_ = _args[9];
lean_object* v___y_328_ = _args[10];
lean_object* v___y_329_ = _args[11];
lean_object* v___y_330_ = _args[12];
lean_object* v___y_331_ = _args[13];
lean_object* v___y_332_ = _args[14];
lean_object* v___y_333_ = _args[15];
lean_object* v___y_334_ = _args[16];
lean_object* v___y_335_ = _args[17];
lean_object* v___y_336_ = _args[18];
_start:
{
size_t v___x_11607__boxed_337_; lean_object* v_res_338_; 
v___x_11607__boxed_337_ = lean_unbox_usize(v___x_318_);
lean_dec(v___x_318_);
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_deriveToExpr___lam__0(v___x_11607__boxed_337_, v___x_319_, v___x_320_, v_a_321_, v_a_322_, v_x_323_, v_cval_324_, v_fields_325_, v_x_326_, v_x_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_);
v_res_338_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_338_, 0, _res.v0);
}
lean_dec(v___y_335_);
lean_dec_ref(v___y_334_);
lean_dec(v___y_333_);
lean_dec_ref(v___y_332_);
lean_dec(v___y_331_);
lean_dec_ref(v___y_330_);
lean_dec(v___y_329_);
lean_dec_ref(v___y_328_);
lean_dec_ref(v_x_326_);
lean_dec_ref(v_x_323_);
return v_res_338_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_340_; lean_object* v___x_341_; 
v___x_340_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__0));
v___x_341_ = l_Lean_stringToMessageData(v___x_340_);
return v___x_341_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_343_; lean_object* v___x_344_; 
v___x_343_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__2));
v___x_344_ = l_Lean_stringToMessageData(v___x_343_);
return v___x_344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(lean_object* v_constName_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_){
_start:
{
lean_object* v___x_351_; lean_object* v_env_352_; lean_object* v___x_353_; 
v___x_351_ = lean_st_ref_get(v___y_349_);
v_env_352_ = lean_ctor_get(v___x_351_, 0);
lean_inc_ref(v_env_352_);
lean_dec(v___x_351_);
v___x_353_ = l_Lean_isInductiveCore_x3f(v_env_352_, v_constName_345_);
lean_dec_ref(v_env_352_);
if (!lean_is_scalar(v___x_353_))
{
lean_object* v_val_362_; uint8_t v_tag_363_; 
lean_dec(v_constName_345_);
v_val_362_ = lean_ctor_get(v___x_353_, 0);
lean_inc(v_val_362_);
lean_dec_ref_known(v___x_353_, 1);
v_tag_363_ = 0;
struct lean_results_1 _res = {v_val_362_, v_tag_363_};
return _res;
}
else
{
lean_object* v___x_354_; uint8_t v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; 
v___x_354_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1);
v___x_355_ = 0;
v___x_356_ = l_Lean_MessageData_ofConstName(v_constName_345_, v___x_355_);
v___x_357_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_357_, 0, v___x_354_);
lean_ctor_set(v___x_357_, 1, v___x_356_);
v___x_358_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3, &l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3);
v___x_359_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_359_, 0, v___x_357_);
lean_ctor_set(v___x_359_, 1, v___x_358_);
return l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v___x_359_, v___y_346_, v___y_347_, v___y_348_, v___y_349_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___boxed(lean_object* v_constName_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_){
_start:
{
lean_object* v_res_370_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(v_constName_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_);
v_res_370_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_370_, 0, _res.v0);
}
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
return v_res_370_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0(void){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = lean_cstr_to_nat("18446744073709551616");
return v___x_371_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__4(void){
_start:
{
lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v___x_375_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__3));
v___x_376_ = lean_unsigned_to_nat(4u);
v___x_377_ = lean_unsigned_to_nat(1290u);
v___x_378_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__2));
v___x_379_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__1));
v___x_380_ = l_mkPanicMessageWithDecl(v___x_379_, v___x_378_, v___x_377_, v___x_376_, v___x_375_);
return v___x_380_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveToExpr___lam__1(lean_object* v___x_383_, lean_object* v___x_384_, size_t v___x_385_, lean_object* v___x_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v___f_389_, lean_object* v_x_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
lean_object* v___y_402_; 
if (lean_obj_tag(v_x_390_) == 1)
{
lean_object* v_pre_405_; 
v_pre_405_ = lean_ctor_get(v_x_390_, 0);
if (lean_obj_tag(v_pre_405_) == 1)
{
lean_object* v_pre_406_; 
v_pre_406_ = lean_ctor_get(v_pre_405_, 0);
if (lean_obj_tag(v_pre_406_) == 1)
{
lean_object* v_pre_407_; 
v_pre_407_ = lean_ctor_get(v_pre_406_, 0);
if (lean_obj_tag(v_pre_407_) == 0)
{
lean_object* v_str_408_; lean_object* v_str_409_; lean_object* v_str_410_; uint8_t v___x_411_; 
v_str_408_ = lean_ctor_get(v_x_390_, 1);
v_str_409_ = lean_ctor_get(v_pre_405_, 1);
v_str_410_ = lean_ctor_get(v_pre_406_, 1);
v___x_411_ = lean_string_dec_eq(v_str_410_, v___x_383_);
if (v___x_411_ == 0)
{
lean_dec_ref(v___f_389_);
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_383_);
return l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_391_, v___y_392_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
}
else
{
uint8_t v___x_414_; 
v___x_414_ = lean_string_dec_eq(v_str_409_, v___x_384_);
if (v___x_414_ == 0)
{
lean_dec_ref(v___f_389_);
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_383_);
return l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_391_, v___y_392_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
}
else
{
lean_object* v___x_417_; uint8_t v___x_418_; 
v___x_417_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__8));
v___x_418_ = lean_string_dec_eq(v_str_408_, v___x_417_);
if (v___x_418_ == 0)
{
lean_object* v___x_419_; uint8_t v___x_420_; 
lean_dec_ref(v___f_389_);
v___x_419_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__2));
v___x_420_ = lean_string_dec_eq(v_str_408_, v___x_419_);
if (v___x_420_ == 0)
{
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_383_);
return l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_391_, v___y_392_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
}
else
{
lean_object* v_typeApp_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___y_426_; uint8_t v___y_427_; 
v_typeApp_423_ = lean_ctor_get(v___y_391_, 2);
lean_inc_ref(v_typeApp_423_);
lean_dec_ref(v___y_391_);
v___x_424_ = l_Lean_Expr_getAppFn(v_typeApp_423_);
v___x_425_ = l_Lean_Expr_constName_x21(v___x_424_);
lean_dec_ref(v___x_424_);
lean_inc(v___x_425_);
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(v___x_425_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
v___y_426_ = _res.v0;
v___y_427_ = _res.v1;
}
if (v___y_427_ == 0)
{
lean_object* v___y_429_; lean_object* v_numIndices_446_; lean_object* v___x_447_; uint8_t v___x_448_; 
v_numIndices_446_ = lean_ctor_get(v___y_426_, 2);
lean_inc(v_numIndices_446_);
lean_dec(v___y_426_);
v___x_447_ = lean_unsigned_to_nat(0u);
v___x_448_ = lean_nat_dec_eq(v_numIndices_446_, v___x_447_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; uint8_t v___x_450_; 
v___x_449_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0, &l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0_once, _init_l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0);
v___x_450_ = lean_nat_dec_lt(v_numIndices_446_, v___x_449_);
if (v___x_450_ == 0)
{
lean_object* v___x_451_; lean_object* v___x_452_; 
lean_dec(v_numIndices_446_);
lean_dec_ref(v_typeApp_423_);
v___x_451_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__4, &l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__4_once, _init_l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__4);
v___x_452_ = l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4(v___x_451_);
v___y_429_ = v___x_452_;
goto v___jp_428_;
}
else
{
uint64_t v_n_453_; lean_object* v___x_454_; 
v_n_453_ = lean_uint64_of_nat(v_numIndices_446_);
lean_dec(v_numIndices_446_);
v___x_454_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_453_, v_n_453_, v_typeApp_423_);
lean_dec_ref(v_typeApp_423_);
v___y_429_ = v___x_454_;
goto v___jp_428_;
}
}
else
{
lean_object* v___x_455_; 
lean_dec(v_numIndices_446_);
lean_dec_ref(v_typeApp_423_);
v___x_455_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__5));
v___y_429_ = v___x_455_;
goto v___jp_428_;
}
v___jp_428_:
{
size_t v_sz_430_; lean_object* v___y_431_; uint8_t v___y_432_; 
v_sz_430_ = lean_array_size(v___y_429_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_430_, v___x_385_, v___y_429_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
v___y_431_ = _res.v0;
v___y_432_ = _res.v1;
}
if (v___y_432_ == 0)
{
lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; uint8_t v___x_442_; 
v___x_433_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__0));
v___x_434_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__0___closed__0));
v___x_435_ = l_Lean_Name_mkStr3(v___x_383_, v___x_433_, v___x_434_);
v___x_436_ = l_Lean_Expr_const___override(v___x_435_, v___x_386_);
v___x_437_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v___x_425_);
v___x_438_ = l_Lean_mkAppB(v___x_436_, v___x_437_, v_a_387_);
v___x_439_ = l_Array_append___redArg(v_a_388_, v___y_431_);
lean_dec(v___y_431_);
v___x_440_ = lean_unsigned_to_nat(0u);
v___x_441_ = lean_array_get_size(v___x_439_);
v___x_442_ = lean_nat_dec_lt(v___x_440_, v___x_441_);
if (v___x_442_ == 0)
{
lean_dec_ref(v___x_439_);
v___y_402_ = v___x_438_;
goto v___jp_401_;
}
else
{
size_t v___x_443_; lean_object* v___x_444_; 
v___x_443_ = lean_usize_of_nat(v___x_441_);
v___x_444_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(v___x_439_, v___x_385_, v___x_443_, v___x_438_);
lean_dec_ref(v___x_439_);
v___y_402_ = v___x_444_;
goto v___jp_401_;
}
}
else
{
uint8_t v_tag_445_; 
lean_dec(v___x_425_);
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_383_);
v_tag_445_ = 1;
struct lean_results_1 _res = {v___y_431_, v_tag_445_};
return _res;
}
}
}
else
{
uint8_t v_tag_456_; 
lean_dec(v___x_425_);
lean_dec_ref(v_typeApp_423_);
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_383_);
v_tag_456_ = 1;
struct lean_results_1 _res = {v___y_426_, v_tag_456_};
return _res;
}
}
}
else
{
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_383_);
return l_Lean_Meta_Deriving_FieldHelperProvider_cases___redArg(v___f_389_, v___y_391_);
}
}
}
}
else
{
lean_dec_ref(v___f_389_);
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_383_);
return l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_391_, v___y_392_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
}
}
else
{
lean_dec_ref(v___f_389_);
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_383_);
return l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_391_, v___y_392_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
}
}
else
{
lean_dec_ref(v___f_389_);
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_383_);
return l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_391_, v___y_392_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
}
}
else
{
lean_dec_ref(v___f_389_);
lean_dec_ref(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v___x_386_);
lean_dec_ref(v___x_383_);
return l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_391_, v___y_392_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
}
v___jp_401_:
{
lean_object* v___x_403_; uint8_t v_tag_404_; 
v___x_403_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_403_, 0, v___y_402_);
v_tag_404_ = 0;
struct lean_results_1 _res = {v___x_403_, v_tag_404_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___boxed(lean_object** _args){
lean_object* v___x_467_ = _args[0];
lean_object* v___x_468_ = _args[1];
lean_object* v___x_469_ = _args[2];
lean_object* v___x_470_ = _args[3];
lean_object* v_a_471_ = _args[4];
lean_object* v_a_472_ = _args[5];
lean_object* v___f_473_ = _args[6];
lean_object* v_x_474_ = _args[7];
lean_object* v___y_475_ = _args[8];
lean_object* v___y_476_ = _args[9];
lean_object* v___y_477_ = _args[10];
lean_object* v___y_478_ = _args[11];
lean_object* v___y_479_ = _args[12];
lean_object* v___y_480_ = _args[13];
lean_object* v___y_481_ = _args[14];
lean_object* v___y_482_ = _args[15];
lean_object* v___y_483_ = _args[16];
lean_object* v___y_484_ = _args[17];
_start:
{
size_t v___x_11806__boxed_485_; lean_object* v_res_486_; 
v___x_11806__boxed_485_ = lean_unbox_usize(v___x_469_);
lean_dec(v___x_469_);
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_deriveToExpr___lam__1(v___x_467_, v___x_468_, v___x_11806__boxed_485_, v___x_470_, v_a_471_, v_a_472_, v___f_473_, v_x_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
v_res_486_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_486_, 0, _res.v0);
}
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec(v_x_474_);
lean_dec_ref(v___x_468_);
return v_res_486_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveToExpr___lam__2(lean_object* v___x_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_){
_start:
{
uint8_t v_tag_497_; 
v_tag_497_ = 0;
struct lean_results_1 _res = {v___x_487_, v_tag_497_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__2___boxed(lean_object* v___x_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_){
_start:
{
lean_object* v_res_508_; 
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_deriveToExpr___lam__2(v___x_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_, v___y_503_, v___y_504_, v___y_505_, v___y_506_);
v_res_508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_508_, 0, _res.v0);
}
lean_dec(v___y_506_);
lean_dec_ref(v___y_505_);
lean_dec(v___y_504_);
lean_dec_ref(v___y_503_);
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
return v_res_508_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(lean_object* v_x_509_, lean_object* v_x_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_){
_start:
{
if (!lean_is_scalar(v_x_509_))
{
lean_object* v_head_522_; lean_object* v_tail_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_535_; 
v_head_522_ = lean_ctor_get(v_x_509_, 0);
v_tail_523_ = lean_ctor_get(v_x_509_, 1);
v_isSharedCheck_535_ = !lean_is_exclusive(v_x_509_);
if (v_isSharedCheck_535_ == 0)
{
v___x_525_ = v_x_509_;
v_isShared_526_ = v_isSharedCheck_535_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_tail_523_);
lean_inc(v_head_522_);
lean_dec(v_x_509_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_535_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
lean_object* v___y_527_; uint8_t v___y_528_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr(v_head_522_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
v___y_527_ = _res.v0;
v___y_528_ = _res.v1;
}
if (v___y_528_ == 0)
{
lean_object* v___x_530_; 
if (v_isShared_526_ == 0)
{
lean_ctor_set(v___x_525_, 1, v_x_510_);
lean_ctor_set(v___x_525_, 0, v___y_527_);
v___x_530_ = v___x_525_;
goto v_reusejp_529_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v___y_527_);
lean_ctor_set(v_reuseFailAlloc_533_, 1, v_x_510_);
v___x_530_ = v_reuseFailAlloc_533_;
goto v_reusejp_529_;
}
v_reusejp_529_:
{
v_x_509_ = v_tail_523_;
v_x_510_ = v___x_530_;
goto _start;
}
}
else
{
uint8_t v_tag_534_; 
lean_del_object(v___x_525_);
lean_dec(v_tail_523_);
lean_dec(v_x_510_);
v_tag_534_ = 1;
struct lean_results_1 _res = {v___y_527_, v_tag_534_};
return _res;
}
}
}
else
{
lean_object* v___x_520_; uint8_t v_tag_521_; 
v___x_520_ = l_List_reverse___redArg(v_x_510_);
v_tag_521_ = 0;
struct lean_results_1 _res = {v___x_520_, v_tag_521_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0___boxed(lean_object* v_x_536_, lean_object* v_x_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_){
_start:
{
lean_object* v_res_547_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(v_x_536_, v_x_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_);
v_res_547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_547_, 0, _res.v0);
}
lean_dec(v___y_545_);
lean_dec_ref(v___y_544_);
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
return v_res_547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveToExpr___lam__3(lean_object* v___x_553_, lean_object* v___x_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_){
_start:
{
lean_object* v_indLParams_564_; lean_object* v_indParams_565_; lean_object* v___x_566_; lean_object* v___y_567_; uint8_t v___y_568_; 
v_indLParams_564_ = lean_ctor_get(v___y_555_, 6);
v_indParams_565_ = lean_ctor_get(v___y_555_, 7);
v___x_566_ = lean_box(0);
lean_inc(v_indLParams_564_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(v_indLParams_564_, v___x_566_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___y_572_; uint8_t v___y_573_; 
v___x_569_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__0));
lean_inc_ref(v___x_553_);
v___x_570_ = l_Lean_Name_mkStr2(v___x_553_, v___x_569_);
v___x_571_ = l_Lean_Expr_const___override(v___x_570_, v___x_566_);
{
struct lean_results_1 _res = l_Lean_Meta_mkListLit(v___x_571_, v___y_567_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
size_t v_sz_574_; size_t v___x_575_; lean_object* v___y_576_; uint8_t v___y_577_; 
v_sz_574_ = lean_array_size(v_indParams_565_);
v___x_575_ = ((size_t)0ULL);
lean_inc_ref(v_indParams_565_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_574_, v___x_575_, v_indParams_565_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
v___y_576_ = _res.v0;
v___y_577_ = _res.v1;
}
if (v___y_577_ == 0)
{
lean_object* v___x_578_; lean_object* v___f_579_; lean_object* v___x_580_; lean_object* v___f_581_; uint8_t v___x_582_; uint8_t v___x_583_; lean_object* v___f_584_; lean_object* v___y_585_; uint8_t v___y_586_; 
v___x_578_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1));
lean_inc(v___y_576_);
lean_inc(v___y_572_);
lean_inc_ref(v___x_553_);
v___f_579_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveToExpr___lam__0___boxed), 19, 5);
lean_closure_set(v___f_579_, 0, v___x_578_);
lean_closure_set(v___f_579_, 1, v___x_553_);
lean_closure_set(v___f_579_, 2, v___x_566_);
lean_closure_set(v___f_579_, 3, v___y_572_);
lean_closure_set(v___f_579_, 4, v___y_576_);
v___x_580_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1));
v___f_581_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___boxed), 18, 7);
lean_closure_set(v___f_581_, 0, v___x_553_);
lean_closure_set(v___f_581_, 1, v___x_554_);
lean_closure_set(v___f_581_, 2, v___x_580_);
lean_closure_set(v___f_581_, 3, v___x_566_);
lean_closure_set(v___f_581_, 4, v___y_572_);
lean_closure_set(v___f_581_, 5, v___y_576_);
lean_closure_set(v___f_581_, 6, v___f_579_);
v___x_582_ = 1;
v___x_583_ = 0;
v___f_584_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__1));
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_makeInstancesUsingCtor___redArg(v___f_581_, v___x_582_, v___x_582_, v___x_583_, v___f_584_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_);
v___y_585_ = _res.v0;
v___y_586_ = _res.v1;
}
if (v___y_586_ == 0)
{
uint8_t v_tag_587_; lean_object* v___x_588_; 
lean_dec(v___y_585_);
v_tag_587_ = 0;
v___x_588_ = lean_box(v___x_582_);
struct lean_results_1 _res = {v___x_588_, v_tag_587_};
return _res;
}
else
{
uint8_t v_tag_589_; 
v_tag_589_ = 1;
struct lean_results_1 _res = {v___y_585_, v_tag_589_};
return _res;
}
}
else
{
uint8_t v_tag_590_; 
lean_dec(v___y_572_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
v_tag_590_ = 1;
struct lean_results_1 _res = {v___y_576_, v_tag_590_};
return _res;
}
}
else
{
uint8_t v_tag_591_; 
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
v_tag_591_ = 1;
struct lean_results_1 _res = {v___y_572_, v_tag_591_};
return _res;
}
}
else
{
uint8_t v_tag_592_; 
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
v_tag_592_ = 1;
struct lean_results_1 _res = {v___y_567_, v_tag_592_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed(lean_object* v___x_593_, lean_object* v___x_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_){
_start:
{
lean_object* v_res_604_; 
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_deriveToExpr___lam__3(v___x_593_, v___x_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v_res_604_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_604_, 0, _res.v0);
}
lean_dec(v___y_602_);
lean_dec_ref(v___y_601_);
lean_dec(v___y_600_);
lean_dec_ref(v___y_599_);
lean_dec(v___y_598_);
lean_dec_ref(v___y_597_);
lean_dec(v___y_596_);
lean_dec_ref(v___y_595_);
return v_res_604_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Deriving_deriveToExpr(lean_object* v_typeNames_608_, lean_object* v_a_609_, lean_object* v_a_610_){
_start:
{
lean_object* v___f_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v___f_612_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___closed__0));
v___x_613_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1));
v___x_614_ = lean_box(0);
return l_Lean_Meta_Deriving_mkInductiveDerivingHandler(v___x_613_, v___f_612_, v___x_614_, v_typeNames_608_, v_a_609_, v_a_610_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___boxed(lean_object* v_typeNames_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_){
_start:
{
lean_object* v_res_621_; 
{
struct lean_results_1 _res = l_Lean_Meta_Deriving_deriveToExpr(v_typeNames_617_, v_a_618_, v_a_619_);
v_res_621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_621_, 0, _res.v0);
}
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
lean_dec_ref(v_typeNames_617_);
return v_res_621_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3(lean_object* v_constName_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_){
_start:
{
return l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(v_constName_622_, v___y_627_, v___y_628_, v___y_629_, v___y_630_);
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___boxed(lean_object* v_constName_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
lean_object* v_res_644_; 
{
struct lean_results_1 _res = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3(v_constName_634_, v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
v_res_644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_644_, 0, _res.v0);
}
lean_dec(v___y_642_);
lean_dec_ref(v___y_641_);
lean_dec(v___y_640_);
lean_dec_ref(v___y_639_);
lean_dec(v___y_638_);
lean_dec_ref(v___y_637_);
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
return v_res_644_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_646_; lean_object* v___x_647_; 
v___x_646_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1));
v___x_647_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveToExpr___boxed), 4, 0);
return l_Lean_Elab_registerDerivingHandler(v___x_646_, v___x_647_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2____boxed(lean_object* v_a_650_){
_start:
{
lean_object* v_res_651_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2_();
v_res_651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_651_, 0, _res.v0);
}
return v_res_651_;
}
}
lean_object* runtime_initialize_Lean_Elab_Deriving_Meta_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Deriving_Meta_ToExpr(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Deriving_Meta_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Deriving_Meta_ToExpr(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Deriving_Meta_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Deriving_Meta_ToExpr(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Deriving_Meta_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Deriving_Meta_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Deriving_Meta_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Deriving_Meta_ToExpr(builtin);
}
#ifdef __cplusplus
}
#endif
