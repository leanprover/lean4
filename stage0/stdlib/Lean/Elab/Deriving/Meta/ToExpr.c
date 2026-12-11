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
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_isInductiveCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_decLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Deriving_synthInstanceDeriving(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofLevel(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Meta_getDecLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Expr_sort___override(lean_object*);
lean_object* l_Lean_Meta_mkListLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Deriving_FieldHelperProvider_cases___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Deriving_makeInstancesUsingCtor___redArg(lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Deriving_mkInductiveDerivingHandler(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_registerDerivingHandler(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__0(size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__0___boxed(lean_object**);
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1;
static const lean_string_object l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "` is not an inductive type"};
static const lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__2 = (const lean_object*)&l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__2_value;
static lean_once_cell_t l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1(lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Level"};
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__0_value;
static const lean_closure_object l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Deriving_deriveToExpr___lam__2___boxed, .m_arity = 10, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Deriving_deriveToExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed, .m_arity = 11, .m_num_fixed = 2, .m_objs = {((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__0_value),((lean_object*)&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__0_value)} };
static const lean_object* l_Lean_Meta_Deriving_deriveToExpr___closed__0 = (const lean_object*)&l_Lean_Meta_Deriving_deriveToExpr___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr(lean_object* v_u_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v___x_21_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__2));
v___x_22_ = lean_box(0);
v___x_23_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_23_, 0, v_u_11_);
lean_ctor_set(v___x_23_, 1, v___x_22_);
lean_inc_ref(v___x_23_);
v___x_24_ = l_Lean_Expr_const___override(v___x_21_, v___x_23_);
v___x_25_ = l_Lean_Meta_Deriving_synthInstanceDeriving(v___x_24_, v_a_12_, v_a_13_, v_a_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_, v_a_19_);
if (lean_obj_tag(v___x_25_) == 0)
{
lean_object* v_a_26_; lean_object* v___x_28_; uint8_t v_isShared_29_; uint8_t v_isSharedCheck_36_; 
v_a_26_ = lean_ctor_get(v___x_25_, 0);
v_isSharedCheck_36_ = !lean_is_exclusive(v___x_25_);
if (v_isSharedCheck_36_ == 0)
{
v___x_28_ = v___x_25_;
v_isShared_29_ = v_isSharedCheck_36_;
goto v_resetjp_27_;
}
else
{
lean_inc(v_a_26_);
lean_dec(v___x_25_);
v___x_28_ = lean_box(0);
v_isShared_29_ = v_isSharedCheck_36_;
goto v_resetjp_27_;
}
v_resetjp_27_:
{
lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_34_; 
v___x_30_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___closed__4));
v___x_31_ = l_Lean_Expr_const___override(v___x_30_, v___x_23_);
v___x_32_ = l_Lean_Expr_app___override(v___x_31_, v_a_26_);
if (v_isShared_29_ == 0)
{
lean_ctor_set(v___x_28_, 0, v___x_32_);
v___x_34_ = v___x_28_;
goto v_reusejp_33_;
}
else
{
lean_object* v_reuseFailAlloc_35_; 
v_reuseFailAlloc_35_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_35_, 0, v___x_32_);
v___x_34_ = v_reuseFailAlloc_35_;
goto v_reusejp_33_;
}
v_reusejp_33_:
{
return v___x_34_;
}
}
}
else
{
lean_dec_ref_known(v___x_23_, 2);
return v___x_25_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr___boxed(lean_object* v_u_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_){
_start:
{
lean_object* v_res_47_; 
v_res_47_ = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr(v_u_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_);
lean_dec(v_a_45_);
lean_dec_ref(v_a_44_);
lean_dec(v_a_43_);
lean_dec_ref(v_a_42_);
lean_dec(v_a_41_);
lean_dec_ref(v_a_40_);
lean_dec(v_a_39_);
lean_dec_ref(v_a_38_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0(lean_object* v_msgData_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
lean_object* v___x_54_; lean_object* v_env_55_; uint8_t v___x_56_; lean_object* v_env_57_; lean_object* v___x_58_; lean_object* v_toCold_59_; lean_object* v_mctx_60_; lean_object* v_lctx_61_; lean_object* v_options_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_54_ = lean_st_ref_get(v___y_52_);
v_env_55_ = lean_ctor_get(v___x_54_, 0);
lean_inc_ref(v_env_55_);
lean_dec(v___x_54_);
v___x_56_ = 0;
v_env_57_ = l_Lean_Environment_setRecordingDeps(v_env_55_, v___x_56_);
v___x_58_ = lean_st_ref_get(v___y_50_);
v_toCold_59_ = lean_ctor_get(v___y_51_, 0);
v_mctx_60_ = lean_ctor_get(v___x_58_, 0);
lean_inc_ref(v_mctx_60_);
lean_dec(v___x_58_);
v_lctx_61_ = lean_ctor_get(v___y_49_, 2);
v_options_62_ = lean_ctor_get(v_toCold_59_, 2);
lean_inc_ref(v_options_62_);
lean_inc_ref(v_lctx_61_);
v___x_63_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_63_, 0, v_env_57_);
lean_ctor_set(v___x_63_, 1, v_mctx_60_);
lean_ctor_set(v___x_63_, 2, v_lctx_61_);
lean_ctor_set(v___x_63_, 3, v_options_62_);
v___x_64_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
lean_ctor_set(v___x_64_, 1, v_msgData_48_);
v___x_65_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_65_, 0, v___x_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0___boxed(lean_object* v_msgData_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0(v_msgData_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(lean_object* v_msg_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_){
_start:
{
lean_object* v_ref_79_; lean_object* v___x_80_; lean_object* v_a_81_; lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_89_; 
v_ref_79_ = lean_ctor_get(v___y_76_, 2);
v___x_80_ = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0_spec__0(v_msg_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_);
v_a_81_ = lean_ctor_get(v___x_80_, 0);
v_isSharedCheck_89_ = !lean_is_exclusive(v___x_80_);
if (v_isSharedCheck_89_ == 0)
{
v___x_83_ = v___x_80_;
v_isShared_84_ = v_isSharedCheck_89_;
goto v_resetjp_82_;
}
else
{
lean_inc(v_a_81_);
lean_dec(v___x_80_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_89_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v___x_85_; lean_object* v___x_87_; 
lean_inc(v_ref_79_);
v___x_85_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_85_, 0, v_ref_79_);
lean_ctor_set(v___x_85_, 1, v_a_81_);
if (v_isShared_84_ == 0)
{
lean_ctor_set_tag(v___x_83_, 1);
lean_ctor_set(v___x_83_, 0, v___x_85_);
v___x_87_ = v___x_83_;
goto v_reusejp_86_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v___x_85_);
v___x_87_ = v_reuseFailAlloc_88_;
goto v_reusejp_86_;
}
v_reusejp_86_:
{
return v___x_87_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg___boxed(lean_object* v_msg_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v_msg_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_);
lean_dec(v___y_94_);
lean_dec_ref(v___y_93_);
lean_dec(v___y_92_);
lean_dec_ref(v___y_91_);
return v_res_96_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5(void){
_start:
{
lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_107_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__4));
v___x_108_ = l_Lean_stringToMessageData(v___x_107_);
return v___x_108_;
}
}
static lean_object* _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7(void){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__6));
v___x_111_ = l_Lean_stringToMessageData(v___x_110_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr(lean_object* v_param_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_){
_start:
{
lean_object* v___x_127_; 
lean_inc(v_a_125_);
lean_inc_ref(v_a_124_);
lean_inc(v_a_123_);
lean_inc_ref(v_a_122_);
lean_inc_ref(v_param_117_);
v___x_127_ = lean_infer_type(v_param_117_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
if (lean_obj_tag(v___x_127_) == 0)
{
lean_object* v_a_128_; lean_object* v___x_129_; 
v_a_128_ = lean_ctor_get(v___x_127_, 0);
lean_inc_n(v_a_128_, 2);
lean_dec_ref_known(v___x_127_, 1);
v___x_129_ = l_Lean_Meta_whnfR(v_a_128_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
if (lean_obj_tag(v___x_129_) == 0)
{
lean_object* v_a_130_; 
v_a_130_ = lean_ctor_get(v___x_129_, 0);
lean_inc(v_a_130_);
lean_dec_ref_known(v___x_129_, 1);
if (lean_obj_tag(v_a_130_) == 3)
{
lean_object* v_u_131_; lean_object* v___x_132_; 
v_u_131_ = lean_ctor_get(v_a_130_, 0);
lean_inc_n(v_u_131_, 2);
lean_dec_ref_known(v_a_130_, 1);
v___x_132_ = l_Lean_Meta_decLevel_x3f(v_u_131_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
if (lean_obj_tag(v___x_132_) == 0)
{
lean_object* v_a_133_; 
v_a_133_ = lean_ctor_get(v___x_132_, 0);
lean_inc(v_a_133_);
lean_dec_ref_known(v___x_132_, 1);
if (lean_obj_tag(v_a_133_) == 1)
{
lean_object* v_val_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
lean_dec(v_u_131_);
lean_dec(v_a_128_);
v_val_134_ = lean_ctor_get(v_a_133_, 0);
lean_inc(v_val_134_);
lean_dec_ref_known(v_a_133_, 1);
v___x_135_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1));
v___x_136_ = lean_box(0);
v___x_137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_137_, 0, v_val_134_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
lean_inc_ref(v___x_137_);
v___x_138_ = l_Lean_Expr_const___override(v___x_135_, v___x_137_);
lean_inc_ref(v_param_117_);
v___x_139_ = l_Lean_Expr_app___override(v___x_138_, v_param_117_);
v___x_140_ = l_Lean_Meta_Deriving_synthInstanceDeriving(v___x_139_, v_a_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
if (lean_obj_tag(v___x_140_) == 0)
{
lean_object* v_a_141_; lean_object* v___x_143_; uint8_t v_isShared_144_; uint8_t v_isSharedCheck_151_; 
v_a_141_ = lean_ctor_get(v___x_140_, 0);
v_isSharedCheck_151_ = !lean_is_exclusive(v___x_140_);
if (v_isSharedCheck_151_ == 0)
{
v___x_143_ = v___x_140_;
v_isShared_144_ = v_isSharedCheck_151_;
goto v_resetjp_142_;
}
else
{
lean_inc(v_a_141_);
lean_dec(v___x_140_);
v___x_143_ = lean_box(0);
v_isShared_144_ = v_isSharedCheck_151_;
goto v_resetjp_142_;
}
v_resetjp_142_:
{
lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_149_; 
v___x_145_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__3));
v___x_146_ = l_Lean_Expr_const___override(v___x_145_, v___x_137_);
v___x_147_ = l_Lean_mkAppB(v___x_146_, v_param_117_, v_a_141_);
if (v_isShared_144_ == 0)
{
lean_ctor_set(v___x_143_, 0, v___x_147_);
v___x_149_ = v___x_143_;
goto v_reusejp_148_;
}
else
{
lean_object* v_reuseFailAlloc_150_; 
v_reuseFailAlloc_150_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_150_, 0, v___x_147_);
v___x_149_ = v_reuseFailAlloc_150_;
goto v_reusejp_148_;
}
v_reusejp_148_:
{
return v___x_149_;
}
}
}
else
{
lean_dec_ref_known(v___x_137_, 2);
lean_dec_ref(v_param_117_);
return v___x_140_;
}
}
else
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
lean_dec(v_a_133_);
lean_dec_ref(v_param_117_);
v___x_152_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5, &l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5_once, _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5);
v___x_153_ = l_Lean_MessageData_ofLevel(v_u_131_);
v___x_154_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_154_, 0, v___x_152_);
lean_ctor_set(v___x_154_, 1, v___x_153_);
v___x_155_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7, &l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7_once, _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7);
v___x_156_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_156_, 0, v___x_154_);
lean_ctor_set(v___x_156_, 1, v___x_155_);
v___x_157_ = l_Lean_indentExpr(v_a_128_);
v___x_158_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_158_, 0, v___x_156_);
lean_ctor_set(v___x_158_, 1, v___x_157_);
v___x_159_ = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v___x_158_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
return v___x_159_;
}
}
else
{
lean_object* v_a_160_; lean_object* v___x_162_; uint8_t v_isShared_163_; uint8_t v_isSharedCheck_167_; 
lean_dec(v_u_131_);
lean_dec(v_a_128_);
lean_dec_ref(v_param_117_);
v_a_160_ = lean_ctor_get(v___x_132_, 0);
v_isSharedCheck_167_ = !lean_is_exclusive(v___x_132_);
if (v_isSharedCheck_167_ == 0)
{
v___x_162_ = v___x_132_;
v_isShared_163_ = v_isSharedCheck_167_;
goto v_resetjp_161_;
}
else
{
lean_inc(v_a_160_);
lean_dec(v___x_132_);
v___x_162_ = lean_box(0);
v_isShared_163_ = v_isSharedCheck_167_;
goto v_resetjp_161_;
}
v_resetjp_161_:
{
lean_object* v___x_165_; 
if (v_isShared_163_ == 0)
{
v___x_165_ = v___x_162_;
goto v_reusejp_164_;
}
else
{
lean_object* v_reuseFailAlloc_166_; 
v_reuseFailAlloc_166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_166_, 0, v_a_160_);
v___x_165_ = v_reuseFailAlloc_166_;
goto v_reusejp_164_;
}
v_reusejp_164_:
{
return v___x_165_;
}
}
}
}
else
{
lean_object* v___x_168_; 
lean_dec(v_a_130_);
lean_inc(v_a_128_);
v___x_168_ = l_Lean_Meta_getDecLevel_x3f(v_a_128_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
if (lean_obj_tag(v___x_168_) == 0)
{
lean_object* v_a_169_; 
v_a_169_ = lean_ctor_get(v___x_168_, 0);
lean_inc(v_a_169_);
lean_dec_ref_known(v___x_168_, 1);
if (lean_obj_tag(v_a_169_) == 1)
{
lean_object* v_val_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v_val_170_ = lean_ctor_get(v_a_169_, 0);
lean_inc(v_val_170_);
lean_dec_ref_known(v_a_169_, 1);
v___x_171_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1));
v___x_172_ = lean_box(0);
v___x_173_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_173_, 0, v_val_170_);
lean_ctor_set(v___x_173_, 1, v___x_172_);
lean_inc_ref(v___x_173_);
v___x_174_ = l_Lean_Expr_const___override(v___x_171_, v___x_173_);
lean_inc(v_a_128_);
v___x_175_ = l_Lean_Expr_app___override(v___x_174_, v_a_128_);
v___x_176_ = l_Lean_Meta_Deriving_synthInstanceDeriving(v___x_175_, v_a_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
if (lean_obj_tag(v___x_176_) == 0)
{
lean_object* v_a_177_; lean_object* v___x_179_; uint8_t v_isShared_180_; uint8_t v_isSharedCheck_187_; 
v_a_177_ = lean_ctor_get(v___x_176_, 0);
v_isSharedCheck_187_ = !lean_is_exclusive(v___x_176_);
if (v_isSharedCheck_187_ == 0)
{
v___x_179_ = v___x_176_;
v_isShared_180_ = v_isSharedCheck_187_;
goto v_resetjp_178_;
}
else
{
lean_inc(v_a_177_);
lean_dec(v___x_176_);
v___x_179_ = lean_box(0);
v_isShared_180_ = v_isSharedCheck_187_;
goto v_resetjp_178_;
}
v_resetjp_178_:
{
lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_181_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__9));
v___x_182_ = l_Lean_Expr_const___override(v___x_181_, v___x_173_);
v___x_183_ = l_Lean_mkApp3(v___x_182_, v_a_128_, v_a_177_, v_param_117_);
if (v_isShared_180_ == 0)
{
lean_ctor_set(v___x_179_, 0, v___x_183_);
v___x_185_ = v___x_179_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v___x_183_);
v___x_185_ = v_reuseFailAlloc_186_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
return v___x_185_;
}
}
}
else
{
lean_dec_ref_known(v___x_173_, 2);
lean_dec(v_a_128_);
lean_dec_ref(v_param_117_);
return v___x_176_;
}
}
else
{
lean_object* v___x_188_; 
lean_dec(v_a_169_);
lean_dec_ref(v_param_117_);
lean_inc(v_a_128_);
v___x_188_ = l_Lean_Meta_getLevel(v_a_128_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
if (lean_obj_tag(v___x_188_) == 0)
{
lean_object* v_a_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; 
v_a_189_ = lean_ctor_get(v___x_188_, 0);
lean_inc(v_a_189_);
lean_dec_ref_known(v___x_188_, 1);
v___x_190_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5, &l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5_once, _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__5);
v___x_191_ = l_Lean_MessageData_ofLevel(v_a_189_);
v___x_192_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_192_, 0, v___x_190_);
lean_ctor_set(v___x_192_, 1, v___x_191_);
v___x_193_ = lean_obj_once(&l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7, &l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7_once, _init_l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__7);
v___x_194_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_192_);
lean_ctor_set(v___x_194_, 1, v___x_193_);
v___x_195_ = l_Lean_indentExpr(v_a_128_);
v___x_196_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_196_, 0, v___x_194_);
lean_ctor_set(v___x_196_, 1, v___x_195_);
v___x_197_ = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v___x_196_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
return v___x_197_;
}
else
{
lean_object* v_a_198_; lean_object* v___x_200_; uint8_t v_isShared_201_; uint8_t v_isSharedCheck_205_; 
lean_dec(v_a_128_);
v_a_198_ = lean_ctor_get(v___x_188_, 0);
v_isSharedCheck_205_ = !lean_is_exclusive(v___x_188_);
if (v_isSharedCheck_205_ == 0)
{
v___x_200_ = v___x_188_;
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
else
{
lean_inc(v_a_198_);
lean_dec(v___x_188_);
v___x_200_ = lean_box(0);
v_isShared_201_ = v_isSharedCheck_205_;
goto v_resetjp_199_;
}
v_resetjp_199_:
{
lean_object* v___x_203_; 
if (v_isShared_201_ == 0)
{
v___x_203_ = v___x_200_;
goto v_reusejp_202_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v_a_198_);
v___x_203_ = v_reuseFailAlloc_204_;
goto v_reusejp_202_;
}
v_reusejp_202_:
{
return v___x_203_;
}
}
}
}
}
else
{
lean_object* v_a_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_213_; 
lean_dec(v_a_128_);
lean_dec_ref(v_param_117_);
v_a_206_ = lean_ctor_get(v___x_168_, 0);
v_isSharedCheck_213_ = !lean_is_exclusive(v___x_168_);
if (v_isSharedCheck_213_ == 0)
{
v___x_208_ = v___x_168_;
v_isShared_209_ = v_isSharedCheck_213_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_a_206_);
lean_dec(v___x_168_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_213_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v___x_211_; 
if (v_isShared_209_ == 0)
{
v___x_211_ = v___x_208_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v_a_206_);
v___x_211_ = v_reuseFailAlloc_212_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
return v___x_211_;
}
}
}
}
}
else
{
lean_dec(v_a_128_);
lean_dec_ref(v_param_117_);
return v___x_129_;
}
}
else
{
lean_dec_ref(v_param_117_);
return v___x_127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___boxed(lean_object* v_param_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr(v_param_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_, v_a_222_);
lean_dec(v_a_222_);
lean_dec_ref(v_a_221_);
lean_dec(v_a_220_);
lean_dec_ref(v_a_219_);
lean_dec(v_a_218_);
lean_dec_ref(v_a_217_);
lean_dec(v_a_216_);
lean_dec_ref(v_a_215_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0(lean_object* v_00_u03b1_225_, lean_object* v_msg_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_){
_start:
{
lean_object* v___x_236_; 
v___x_236_ = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v_msg_226_, v___y_231_, v___y_232_, v___y_233_, v___y_234_);
return v___x_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___boxed(lean_object* v_00_u03b1_237_, lean_object* v_msg_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_){
_start:
{
lean_object* v_res_248_; 
v_res_248_ = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0(v_00_u03b1_237_, v_msg_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_);
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
return v_res_248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(size_t v_sz_249_, size_t v_i_250_, lean_object* v_bs_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_){
_start:
{
uint8_t v___x_261_; 
v___x_261_ = lean_usize_dec_lt(v_i_250_, v_sz_249_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; 
v___x_262_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_262_, 0, v_bs_251_);
return v___x_262_;
}
else
{
lean_object* v_v_263_; lean_object* v___x_264_; lean_object* v_bs_x27_265_; lean_object* v___x_266_; 
v_v_263_ = lean_array_uget(v_bs_251_, v_i_250_);
v___x_264_ = lean_unsigned_to_nat(0u);
v_bs_x27_265_ = lean_array_uset(v_bs_251_, v_i_250_, v___x_264_);
v___x_266_ = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr(v_v_263_, v___y_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_);
if (lean_obj_tag(v___x_266_) == 0)
{
lean_object* v_a_267_; size_t v___x_268_; size_t v___x_269_; lean_object* v___x_270_; 
v_a_267_ = lean_ctor_get(v___x_266_, 0);
lean_inc(v_a_267_);
lean_dec_ref_known(v___x_266_, 1);
v___x_268_ = ((size_t)1ULL);
v___x_269_ = lean_usize_add(v_i_250_, v___x_268_);
v___x_270_ = lean_array_uset(v_bs_x27_265_, v_i_250_, v_a_267_);
v_i_250_ = v___x_269_;
v_bs_251_ = v___x_270_;
goto _start;
}
else
{
lean_object* v_a_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_279_; 
lean_dec_ref(v_bs_x27_265_);
v_a_272_ = lean_ctor_get(v___x_266_, 0);
v_isSharedCheck_279_ = !lean_is_exclusive(v___x_266_);
if (v_isSharedCheck_279_ == 0)
{
v___x_274_ = v___x_266_;
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_a_272_);
lean_dec(v___x_266_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_279_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_277_; 
if (v_isShared_275_ == 0)
{
v___x_277_ = v___x_274_;
goto v_reusejp_276_;
}
else
{
lean_object* v_reuseFailAlloc_278_; 
v_reuseFailAlloc_278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_278_, 0, v_a_272_);
v___x_277_ = v_reuseFailAlloc_278_;
goto v_reusejp_276_;
}
v_reusejp_276_:
{
return v___x_277_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1___boxed(lean_object* v_sz_280_, lean_object* v_i_281_, lean_object* v_bs_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_){
_start:
{
size_t v_sz_boxed_292_; size_t v_i_boxed_293_; lean_object* v_res_294_; 
v_sz_boxed_292_ = lean_unbox_usize(v_sz_280_);
lean_dec(v_sz_280_);
v_i_boxed_293_ = lean_unbox_usize(v_i_281_);
lean_dec(v_i_281_);
v_res_294_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_boxed_292_, v_i_boxed_293_, v_bs_282_, v___y_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_);
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
lean_dec(v___y_286_);
lean_dec_ref(v___y_285_);
lean_dec(v___y_284_);
lean_dec_ref(v___y_283_);
return v_res_294_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3(void){
_start:
{
lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_301_ = lean_box(0);
v___x_302_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__2));
v___x_303_ = l_Lean_Expr_const___override(v___x_302_, v___x_301_);
return v___x_303_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(lean_object* v_as_304_, size_t v_i_305_, size_t v_stop_306_, lean_object* v_b_307_){
_start:
{
uint8_t v___x_308_; 
v___x_308_ = lean_usize_dec_eq(v_i_305_, v_stop_306_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; size_t v___x_312_; size_t v___x_313_; 
v___x_309_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3);
v___x_310_ = lean_array_uget_borrowed(v_as_304_, v_i_305_);
lean_inc(v___x_310_);
v___x_311_ = l_Lean_mkAppB(v___x_309_, v_b_307_, v___x_310_);
v___x_312_ = ((size_t)1ULL);
v___x_313_ = lean_usize_add(v_i_305_, v___x_312_);
v_i_305_ = v___x_313_;
v_b_307_ = v___x_311_;
goto _start;
}
else
{
return v_b_307_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___boxed(lean_object* v_as_315_, lean_object* v_i_316_, lean_object* v_stop_317_, lean_object* v_b_318_){
_start:
{
size_t v_i_boxed_319_; size_t v_stop_boxed_320_; lean_object* v_res_321_; 
v_i_boxed_319_ = lean_unbox_usize(v_i_316_);
lean_dec(v_i_316_);
v_stop_boxed_320_ = lean_unbox_usize(v_stop_317_);
lean_dec(v_stop_317_);
v_res_321_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(v_as_315_, v_i_boxed_319_, v_stop_boxed_320_, v_b_318_);
lean_dec_ref(v_as_315_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__0(size_t v___x_323_, lean_object* v___x_324_, lean_object* v___x_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_x_328_, lean_object* v_cval_329_, lean_object* v_fields_330_, lean_object* v_x_331_, lean_object* v_x_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_){
_start:
{
size_t v_sz_342_; lean_object* v___x_343_; 
v_sz_342_ = lean_array_size(v_fields_330_);
v___x_343_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_342_, v___x_323_, v_fields_330_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_);
if (lean_obj_tag(v___x_343_) == 0)
{
lean_object* v_toConstantVal_344_; lean_object* v_a_345_; lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_368_; 
v_toConstantVal_344_ = lean_ctor_get(v_cval_329_, 0);
lean_inc_ref(v_toConstantVal_344_);
lean_dec_ref(v_cval_329_);
v_a_345_ = lean_ctor_get(v___x_343_, 0);
v_isSharedCheck_368_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_368_ == 0)
{
v___x_347_ = v___x_343_;
v_isShared_348_ = v_isSharedCheck_368_;
goto v_resetjp_346_;
}
else
{
lean_inc(v_a_345_);
lean_dec(v___x_343_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_368_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v_name_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; uint8_t v___x_359_; 
v_name_349_ = lean_ctor_get(v_toConstantVal_344_, 0);
lean_inc(v_name_349_);
lean_dec_ref(v_toConstantVal_344_);
v___x_350_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__0));
v___x_351_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__0___closed__0));
v___x_352_ = l_Lean_Name_mkStr3(v___x_324_, v___x_350_, v___x_351_);
v___x_353_ = l_Lean_Expr_const___override(v___x_352_, v___x_325_);
v___x_354_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_name_349_);
v___x_355_ = l_Lean_mkAppB(v___x_353_, v___x_354_, v_a_326_);
v___x_356_ = l_Array_append___redArg(v_a_327_, v_a_345_);
lean_dec(v_a_345_);
v___x_357_ = lean_unsigned_to_nat(0u);
v___x_358_ = lean_array_get_size(v___x_356_);
v___x_359_ = lean_nat_dec_lt(v___x_357_, v___x_358_);
if (v___x_359_ == 0)
{
lean_object* v___x_361_; 
lean_dec_ref(v___x_356_);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 0, v___x_355_);
v___x_361_ = v___x_347_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_355_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
else
{
size_t v___x_363_; lean_object* v___x_364_; lean_object* v___x_366_; 
v___x_363_ = lean_usize_of_nat(v___x_358_);
v___x_364_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(v___x_356_, v___x_323_, v___x_363_, v___x_355_);
lean_dec_ref(v___x_356_);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 0, v___x_364_);
v___x_366_ = v___x_347_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_367_; 
v_reuseFailAlloc_367_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_367_, 0, v___x_364_);
v___x_366_ = v_reuseFailAlloc_367_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
return v___x_366_;
}
}
}
}
else
{
lean_object* v_a_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_376_; 
lean_dec_ref(v_cval_329_);
lean_dec_ref(v_a_327_);
lean_dec_ref(v_a_326_);
lean_dec(v___x_325_);
lean_dec_ref(v___x_324_);
v_a_369_ = lean_ctor_get(v___x_343_, 0);
v_isSharedCheck_376_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_376_ == 0)
{
v___x_371_ = v___x_343_;
v_isShared_372_ = v_isSharedCheck_376_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_a_369_);
lean_dec(v___x_343_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_376_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_374_; 
if (v_isShared_372_ == 0)
{
v___x_374_ = v___x_371_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v_a_369_);
v___x_374_ = v_reuseFailAlloc_375_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
return v___x_374_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__0___boxed(lean_object** _args){
lean_object* v___x_377_ = _args[0];
lean_object* v___x_378_ = _args[1];
lean_object* v___x_379_ = _args[2];
lean_object* v_a_380_ = _args[3];
lean_object* v_a_381_ = _args[4];
lean_object* v_x_382_ = _args[5];
lean_object* v_cval_383_ = _args[6];
lean_object* v_fields_384_ = _args[7];
lean_object* v_x_385_ = _args[8];
lean_object* v_x_386_ = _args[9];
lean_object* v___y_387_ = _args[10];
lean_object* v___y_388_ = _args[11];
lean_object* v___y_389_ = _args[12];
lean_object* v___y_390_ = _args[13];
lean_object* v___y_391_ = _args[14];
lean_object* v___y_392_ = _args[15];
lean_object* v___y_393_ = _args[16];
lean_object* v___y_394_ = _args[17];
lean_object* v___y_395_ = _args[18];
_start:
{
size_t v___x_12170__boxed_396_; lean_object* v_res_397_; 
v___x_12170__boxed_396_ = lean_unbox_usize(v___x_377_);
lean_dec(v___x_377_);
v_res_397_ = l_Lean_Meta_Deriving_deriveToExpr___lam__0(v___x_12170__boxed_396_, v___x_378_, v___x_379_, v_a_380_, v_a_381_, v_x_382_, v_cval_383_, v_fields_384_, v_x_385_, v_x_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
lean_dec(v___y_390_);
lean_dec_ref(v___y_389_);
lean_dec(v___y_388_);
lean_dec_ref(v___y_387_);
lean_dec_ref(v_x_385_);
lean_dec_ref(v_x_382_);
return v_res_397_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_399_; lean_object* v___x_400_; 
v___x_399_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__0));
v___x_400_ = l_Lean_stringToMessageData(v___x_399_);
return v___x_400_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_402_; lean_object* v___x_403_; 
v___x_402_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__2));
v___x_403_ = l_Lean_stringToMessageData(v___x_402_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(lean_object* v_constName_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
lean_object* v___x_410_; lean_object* v_env_411_; lean_object* v___x_412_; 
v___x_410_ = lean_st_ref_get(v___y_408_);
v_env_411_ = lean_ctor_get(v___x_410_, 0);
lean_inc_ref(v_env_411_);
lean_dec(v___x_410_);
lean_inc(v_constName_404_);
v___x_412_ = l_Lean_isInductiveCore_x3f(v_env_411_, v_constName_404_);
if (lean_obj_tag(v___x_412_) == 0)
{
lean_object* v___x_413_; uint8_t v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_413_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1);
v___x_414_ = 0;
v___x_415_ = l_Lean_MessageData_ofConstName(v_constName_404_, v___x_414_);
v___x_416_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_416_, 0, v___x_413_);
lean_ctor_set(v___x_416_, 1, v___x_415_);
v___x_417_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3, &l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3);
v___x_418_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_418_, 0, v___x_416_);
lean_ctor_set(v___x_418_, 1, v___x_417_);
v___x_419_ = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v___x_418_, v___y_405_, v___y_406_, v___y_407_, v___y_408_);
return v___x_419_;
}
else
{
lean_object* v_val_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_427_; 
lean_dec(v_constName_404_);
v_val_420_ = lean_ctor_get(v___x_412_, 0);
v_isSharedCheck_427_ = !lean_is_exclusive(v___x_412_);
if (v_isSharedCheck_427_ == 0)
{
v___x_422_ = v___x_412_;
v_isShared_423_ = v_isSharedCheck_427_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_val_420_);
lean_dec(v___x_412_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_427_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___x_425_; 
if (v_isShared_423_ == 0)
{
lean_ctor_set_tag(v___x_422_, 0);
v___x_425_ = v___x_422_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_val_420_);
v___x_425_ = v_reuseFailAlloc_426_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
return v___x_425_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___boxed(lean_object* v_constName_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_){
_start:
{
lean_object* v_res_434_; 
v_res_434_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(v_constName_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_);
lean_dec(v___y_432_);
lean_dec_ref(v___y_431_);
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
return v_res_434_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0(void){
_start:
{
lean_object* v___x_435_; lean_object* v_dummy_436_; 
v___x_435_ = lean_box(0);
v_dummy_436_ = l_Lean_Expr_sort___override(v___x_435_);
return v_dummy_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1(lean_object* v___x_437_, lean_object* v___x_438_, size_t v___x_439_, lean_object* v___x_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v___f_443_, lean_object* v_x_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
if (lean_obj_tag(v_x_444_) == 1)
{
lean_object* v_pre_455_; 
v_pre_455_ = lean_ctor_get(v_x_444_, 0);
if (lean_obj_tag(v_pre_455_) == 1)
{
lean_object* v_pre_456_; 
v_pre_456_ = lean_ctor_get(v_pre_455_, 0);
if (lean_obj_tag(v_pre_456_) == 1)
{
lean_object* v_pre_457_; 
v_pre_457_ = lean_ctor_get(v_pre_456_, 0);
if (lean_obj_tag(v_pre_457_) == 0)
{
lean_object* v_str_458_; lean_object* v_str_459_; lean_object* v_str_460_; uint8_t v___x_461_; 
v_str_458_ = lean_ctor_get(v_x_444_, 1);
v_str_459_ = lean_ctor_get(v_pre_455_, 1);
v_str_460_ = lean_ctor_get(v_pre_456_, 1);
v___x_461_ = lean_string_dec_eq(v_str_460_, v___x_437_);
if (v___x_461_ == 0)
{
lean_object* v___x_462_; 
lean_dec_ref(v___f_443_);
lean_dec_ref(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_437_);
v___x_462_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_445_, v___y_446_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
return v___x_462_;
}
else
{
uint8_t v___x_463_; 
v___x_463_ = lean_string_dec_eq(v_str_459_, v___x_438_);
if (v___x_463_ == 0)
{
lean_object* v___x_464_; 
lean_dec_ref(v___f_443_);
lean_dec_ref(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_437_);
v___x_464_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_445_, v___y_446_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
return v___x_464_;
}
else
{
lean_object* v___x_465_; uint8_t v___x_466_; 
v___x_465_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__8));
v___x_466_ = lean_string_dec_eq(v_str_458_, v___x_465_);
if (v___x_466_ == 0)
{
lean_object* v___x_467_; uint8_t v___x_468_; 
lean_dec_ref(v___f_443_);
v___x_467_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__2));
v___x_468_ = lean_string_dec_eq(v_str_458_, v___x_467_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; 
lean_dec_ref(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_437_);
v___x_469_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_445_, v___y_446_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
return v___x_469_;
}
else
{
lean_object* v_typeApp_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v_typeApp_470_ = lean_ctor_get(v___y_445_, 2);
lean_inc_ref(v_typeApp_470_);
lean_dec_ref(v___y_445_);
v___x_471_ = l_Lean_Expr_getAppFn(v_typeApp_470_);
v___x_472_ = l_Lean_Expr_constName_x21(v___x_471_);
lean_dec_ref(v___x_471_);
lean_inc(v___x_472_);
v___x_473_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(v___x_472_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
if (lean_obj_tag(v___x_473_) == 0)
{
lean_object* v_a_474_; lean_object* v_numIndices_475_; lean_object* v_dummy_476_; lean_object* v___x_477_; lean_object* v___x_478_; size_t v_sz_479_; lean_object* v___x_480_; 
v_a_474_ = lean_ctor_get(v___x_473_, 0);
lean_inc(v_a_474_);
lean_dec_ref_known(v___x_473_, 1);
v_numIndices_475_ = lean_ctor_get(v_a_474_, 2);
lean_inc_n(v_numIndices_475_, 2);
lean_dec(v_a_474_);
v_dummy_476_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0, &l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0_once, _init_l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0);
v___x_477_ = lean_mk_array(v_numIndices_475_, v_dummy_476_);
v___x_478_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_numIndices_475_, v_typeApp_470_, v___x_477_);
v_sz_479_ = lean_array_size(v___x_478_);
v___x_480_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_479_, v___x_439_, v___x_478_, v___y_446_, v___y_447_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
if (lean_obj_tag(v___x_480_) == 0)
{
lean_object* v_a_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_503_; 
v_a_481_ = lean_ctor_get(v___x_480_, 0);
v_isSharedCheck_503_ = !lean_is_exclusive(v___x_480_);
if (v_isSharedCheck_503_ == 0)
{
v___x_483_ = v___x_480_;
v_isShared_484_ = v_isSharedCheck_503_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_a_481_);
lean_dec(v___x_480_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_503_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v___y_486_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; uint8_t v___x_500_; 
v___x_491_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__0));
v___x_492_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__0___closed__0));
v___x_493_ = l_Lean_Name_mkStr3(v___x_437_, v___x_491_, v___x_492_);
v___x_494_ = l_Lean_Expr_const___override(v___x_493_, v___x_440_);
v___x_495_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v___x_472_);
v___x_496_ = l_Lean_mkAppB(v___x_494_, v___x_495_, v_a_441_);
v___x_497_ = l_Array_append___redArg(v_a_442_, v_a_481_);
lean_dec(v_a_481_);
v___x_498_ = lean_unsigned_to_nat(0u);
v___x_499_ = lean_array_get_size(v___x_497_);
v___x_500_ = lean_nat_dec_lt(v___x_498_, v___x_499_);
if (v___x_500_ == 0)
{
lean_dec_ref(v___x_497_);
v___y_486_ = v___x_496_;
goto v___jp_485_;
}
else
{
size_t v___x_501_; lean_object* v___x_502_; 
v___x_501_ = lean_usize_of_nat(v___x_499_);
v___x_502_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(v___x_497_, v___x_439_, v___x_501_, v___x_496_);
lean_dec_ref(v___x_497_);
v___y_486_ = v___x_502_;
goto v___jp_485_;
}
v___jp_485_:
{
lean_object* v___x_487_; lean_object* v___x_489_; 
v___x_487_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_487_, 0, v___y_486_);
if (v_isShared_484_ == 0)
{
lean_ctor_set(v___x_483_, 0, v___x_487_);
v___x_489_ = v___x_483_;
goto v_reusejp_488_;
}
else
{
lean_object* v_reuseFailAlloc_490_; 
v_reuseFailAlloc_490_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_490_, 0, v___x_487_);
v___x_489_ = v_reuseFailAlloc_490_;
goto v_reusejp_488_;
}
v_reusejp_488_:
{
return v___x_489_;
}
}
}
}
else
{
lean_object* v_a_504_; lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_511_; 
lean_dec(v___x_472_);
lean_dec_ref(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_437_);
v_a_504_ = lean_ctor_get(v___x_480_, 0);
v_isSharedCheck_511_ = !lean_is_exclusive(v___x_480_);
if (v_isSharedCheck_511_ == 0)
{
v___x_506_ = v___x_480_;
v_isShared_507_ = v_isSharedCheck_511_;
goto v_resetjp_505_;
}
else
{
lean_inc(v_a_504_);
lean_dec(v___x_480_);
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
lean_dec(v___x_472_);
lean_dec_ref(v_typeApp_470_);
lean_dec_ref(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_437_);
v_a_512_ = lean_ctor_get(v___x_473_, 0);
v_isSharedCheck_519_ = !lean_is_exclusive(v___x_473_);
if (v_isSharedCheck_519_ == 0)
{
v___x_514_ = v___x_473_;
v_isShared_515_ = v_isSharedCheck_519_;
goto v_resetjp_513_;
}
else
{
lean_inc(v_a_512_);
lean_dec(v___x_473_);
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
}
else
{
lean_object* v___x_520_; 
lean_dec_ref(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_437_);
v___x_520_ = l_Lean_Meta_Deriving_FieldHelperProvider_cases___redArg(v___f_443_, v___y_445_);
return v___x_520_;
}
}
}
}
else
{
lean_object* v___x_521_; 
lean_dec_ref(v___f_443_);
lean_dec_ref(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_437_);
v___x_521_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_445_, v___y_446_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
return v___x_521_;
}
}
else
{
lean_object* v___x_522_; 
lean_dec_ref(v___f_443_);
lean_dec_ref(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_437_);
v___x_522_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_445_, v___y_446_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
return v___x_522_;
}
}
else
{
lean_object* v___x_523_; 
lean_dec_ref(v___f_443_);
lean_dec_ref(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_437_);
v___x_523_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_445_, v___y_446_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
return v___x_523_;
}
}
else
{
lean_object* v___x_524_; 
lean_dec_ref(v___f_443_);
lean_dec_ref(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v___x_440_);
lean_dec_ref(v___x_437_);
v___x_524_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_445_, v___y_446_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
return v___x_524_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___boxed(lean_object** _args){
lean_object* v___x_525_ = _args[0];
lean_object* v___x_526_ = _args[1];
lean_object* v___x_527_ = _args[2];
lean_object* v___x_528_ = _args[3];
lean_object* v_a_529_ = _args[4];
lean_object* v_a_530_ = _args[5];
lean_object* v___f_531_ = _args[6];
lean_object* v_x_532_ = _args[7];
lean_object* v___y_533_ = _args[8];
lean_object* v___y_534_ = _args[9];
lean_object* v___y_535_ = _args[10];
lean_object* v___y_536_ = _args[11];
lean_object* v___y_537_ = _args[12];
lean_object* v___y_538_ = _args[13];
lean_object* v___y_539_ = _args[14];
lean_object* v___y_540_ = _args[15];
lean_object* v___y_541_ = _args[16];
lean_object* v___y_542_ = _args[17];
_start:
{
size_t v___x_12361__boxed_543_; lean_object* v_res_544_; 
v___x_12361__boxed_543_ = lean_unbox_usize(v___x_527_);
lean_dec(v___x_527_);
v_res_544_ = l_Lean_Meta_Deriving_deriveToExpr___lam__1(v___x_525_, v___x_526_, v___x_12361__boxed_543_, v___x_528_, v_a_529_, v_a_530_, v___f_531_, v_x_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
lean_dec(v___y_537_);
lean_dec_ref(v___y_536_);
lean_dec(v___y_535_);
lean_dec_ref(v___y_534_);
lean_dec(v_x_532_);
lean_dec_ref(v___x_526_);
return v_res_544_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__2(lean_object* v___x_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_555_, 0, v___x_545_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__2___boxed(lean_object* v___x_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_){
_start:
{
lean_object* v_res_566_; 
v_res_566_ = l_Lean_Meta_Deriving_deriveToExpr___lam__2(v___x_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_);
lean_dec(v___y_564_);
lean_dec_ref(v___y_563_);
lean_dec(v___y_562_);
lean_dec_ref(v___y_561_);
lean_dec(v___y_560_);
lean_dec_ref(v___y_559_);
lean_dec(v___y_558_);
lean_dec_ref(v___y_557_);
return v_res_566_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(lean_object* v_x_567_, lean_object* v_x_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
if (lean_obj_tag(v_x_567_) == 0)
{
lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_578_ = l_List_reverse___redArg(v_x_568_);
v___x_579_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_579_, 0, v___x_578_);
return v___x_579_;
}
else
{
lean_object* v_head_580_; lean_object* v_tail_581_; lean_object* v___x_583_; uint8_t v_isShared_584_; uint8_t v_isSharedCheck_599_; 
v_head_580_ = lean_ctor_get(v_x_567_, 0);
v_tail_581_ = lean_ctor_get(v_x_567_, 1);
v_isSharedCheck_599_ = !lean_is_exclusive(v_x_567_);
if (v_isSharedCheck_599_ == 0)
{
v___x_583_ = v_x_567_;
v_isShared_584_ = v_isSharedCheck_599_;
goto v_resetjp_582_;
}
else
{
lean_inc(v_tail_581_);
lean_inc(v_head_580_);
lean_dec(v_x_567_);
v___x_583_ = lean_box(0);
v_isShared_584_ = v_isSharedCheck_599_;
goto v_resetjp_582_;
}
v_resetjp_582_:
{
lean_object* v___x_585_; 
v___x_585_ = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr(v_head_580_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_);
if (lean_obj_tag(v___x_585_) == 0)
{
lean_object* v_a_586_; lean_object* v___x_588_; 
v_a_586_ = lean_ctor_get(v___x_585_, 0);
lean_inc(v_a_586_);
lean_dec_ref_known(v___x_585_, 1);
if (v_isShared_584_ == 0)
{
lean_ctor_set(v___x_583_, 1, v_x_568_);
lean_ctor_set(v___x_583_, 0, v_a_586_);
v___x_588_ = v___x_583_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_590_; 
v_reuseFailAlloc_590_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_590_, 0, v_a_586_);
lean_ctor_set(v_reuseFailAlloc_590_, 1, v_x_568_);
v___x_588_ = v_reuseFailAlloc_590_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
v_x_567_ = v_tail_581_;
v_x_568_ = v___x_588_;
goto _start;
}
}
else
{
lean_object* v_a_591_; lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_598_; 
lean_del_object(v___x_583_);
lean_dec(v_tail_581_);
lean_dec(v_x_568_);
v_a_591_ = lean_ctor_get(v___x_585_, 0);
v_isSharedCheck_598_ = !lean_is_exclusive(v___x_585_);
if (v_isSharedCheck_598_ == 0)
{
v___x_593_ = v___x_585_;
v_isShared_594_ = v_isSharedCheck_598_;
goto v_resetjp_592_;
}
else
{
lean_inc(v_a_591_);
lean_dec(v___x_585_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_598_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
lean_object* v___x_596_; 
if (v_isShared_594_ == 0)
{
v___x_596_ = v___x_593_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_597_; 
v_reuseFailAlloc_597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_597_, 0, v_a_591_);
v___x_596_ = v_reuseFailAlloc_597_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
return v___x_596_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0___boxed(lean_object* v_x_600_, lean_object* v_x_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_){
_start:
{
lean_object* v_res_611_; 
v_res_611_ = l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(v_x_600_, v_x_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_);
lean_dec(v___y_609_);
lean_dec_ref(v___y_608_);
lean_dec(v___y_607_);
lean_dec_ref(v___y_606_);
lean_dec(v___y_605_);
lean_dec_ref(v___y_604_);
lean_dec(v___y_603_);
lean_dec_ref(v___y_602_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3(lean_object* v___x_617_, lean_object* v___x_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_){
_start:
{
lean_object* v_indLParams_628_; lean_object* v_indParams_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v_indLParams_628_ = lean_ctor_get(v___y_619_, 6);
v_indParams_629_ = lean_ctor_get(v___y_619_, 7);
v___x_630_ = lean_box(0);
lean_inc(v_indLParams_628_);
v___x_631_ = l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(v_indLParams_628_, v___x_630_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_);
if (lean_obj_tag(v___x_631_) == 0)
{
lean_object* v_a_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
v_a_632_ = lean_ctor_get(v___x_631_, 0);
lean_inc(v_a_632_);
lean_dec_ref_known(v___x_631_, 1);
v___x_633_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__0));
lean_inc_ref(v___x_617_);
v___x_634_ = l_Lean_Name_mkStr2(v___x_617_, v___x_633_);
v___x_635_ = l_Lean_Expr_const___override(v___x_634_, v___x_630_);
v___x_636_ = l_Lean_Meta_mkListLit(v___x_635_, v_a_632_, v___y_623_, v___y_624_, v___y_625_, v___y_626_);
if (lean_obj_tag(v___x_636_) == 0)
{
lean_object* v_a_637_; size_t v_sz_638_; size_t v___x_639_; lean_object* v___x_640_; 
v_a_637_ = lean_ctor_get(v___x_636_, 0);
lean_inc(v_a_637_);
lean_dec_ref_known(v___x_636_, 1);
v_sz_638_ = lean_array_size(v_indParams_629_);
v___x_639_ = ((size_t)0ULL);
lean_inc_ref(v_indParams_629_);
v___x_640_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_638_, v___x_639_, v_indParams_629_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_);
if (lean_obj_tag(v___x_640_) == 0)
{
lean_object* v_a_641_; lean_object* v___x_642_; lean_object* v___f_643_; lean_object* v___x_644_; lean_object* v___f_645_; uint8_t v___x_646_; uint8_t v___x_647_; lean_object* v___f_648_; lean_object* v___x_649_; 
v_a_641_ = lean_ctor_get(v___x_640_, 0);
lean_inc_n(v_a_641_, 2);
lean_dec_ref_known(v___x_640_, 1);
v___x_642_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1));
lean_inc(v_a_637_);
lean_inc_ref(v___x_617_);
v___f_643_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveToExpr___lam__0___boxed), 19, 5);
lean_closure_set(v___f_643_, 0, v___x_642_);
lean_closure_set(v___f_643_, 1, v___x_617_);
lean_closure_set(v___f_643_, 2, v___x_630_);
lean_closure_set(v___f_643_, 3, v_a_637_);
lean_closure_set(v___f_643_, 4, v_a_641_);
v___x_644_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1));
v___f_645_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___boxed), 18, 7);
lean_closure_set(v___f_645_, 0, v___x_617_);
lean_closure_set(v___f_645_, 1, v___x_618_);
lean_closure_set(v___f_645_, 2, v___x_644_);
lean_closure_set(v___f_645_, 3, v___x_630_);
lean_closure_set(v___f_645_, 4, v_a_637_);
lean_closure_set(v___f_645_, 5, v_a_641_);
lean_closure_set(v___f_645_, 6, v___f_643_);
v___x_646_ = 1;
v___x_647_ = 0;
v___f_648_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__1));
v___x_649_ = l_Lean_Meta_Deriving_makeInstancesUsingCtor___redArg(v___f_645_, v___x_646_, v___x_646_, v___x_647_, v___f_648_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_);
if (lean_obj_tag(v___x_649_) == 0)
{
lean_object* v___x_651_; uint8_t v_isShared_652_; uint8_t v_isSharedCheck_657_; 
v_isSharedCheck_657_ = !lean_is_exclusive(v___x_649_);
if (v_isSharedCheck_657_ == 0)
{
lean_object* v_unused_658_; 
v_unused_658_ = lean_ctor_get(v___x_649_, 0);
lean_dec(v_unused_658_);
v___x_651_ = v___x_649_;
v_isShared_652_ = v_isSharedCheck_657_;
goto v_resetjp_650_;
}
else
{
lean_dec(v___x_649_);
v___x_651_ = lean_box(0);
v_isShared_652_ = v_isSharedCheck_657_;
goto v_resetjp_650_;
}
v_resetjp_650_:
{
lean_object* v___x_653_; lean_object* v___x_655_; 
v___x_653_ = lean_box(v___x_646_);
if (v_isShared_652_ == 0)
{
lean_ctor_set(v___x_651_, 0, v___x_653_);
v___x_655_ = v___x_651_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v___x_653_);
v___x_655_ = v_reuseFailAlloc_656_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
return v___x_655_;
}
}
}
else
{
lean_object* v_a_659_; lean_object* v___x_661_; uint8_t v_isShared_662_; uint8_t v_isSharedCheck_666_; 
v_a_659_ = lean_ctor_get(v___x_649_, 0);
v_isSharedCheck_666_ = !lean_is_exclusive(v___x_649_);
if (v_isSharedCheck_666_ == 0)
{
v___x_661_ = v___x_649_;
v_isShared_662_ = v_isSharedCheck_666_;
goto v_resetjp_660_;
}
else
{
lean_inc(v_a_659_);
lean_dec(v___x_649_);
v___x_661_ = lean_box(0);
v_isShared_662_ = v_isSharedCheck_666_;
goto v_resetjp_660_;
}
v_resetjp_660_:
{
lean_object* v___x_664_; 
if (v_isShared_662_ == 0)
{
v___x_664_ = v___x_661_;
goto v_reusejp_663_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v_a_659_);
v___x_664_ = v_reuseFailAlloc_665_;
goto v_reusejp_663_;
}
v_reusejp_663_:
{
return v___x_664_;
}
}
}
}
else
{
lean_object* v_a_667_; lean_object* v___x_669_; uint8_t v_isShared_670_; uint8_t v_isSharedCheck_674_; 
lean_dec(v_a_637_);
lean_dec_ref(v___x_618_);
lean_dec_ref(v___x_617_);
v_a_667_ = lean_ctor_get(v___x_640_, 0);
v_isSharedCheck_674_ = !lean_is_exclusive(v___x_640_);
if (v_isSharedCheck_674_ == 0)
{
v___x_669_ = v___x_640_;
v_isShared_670_ = v_isSharedCheck_674_;
goto v_resetjp_668_;
}
else
{
lean_inc(v_a_667_);
lean_dec(v___x_640_);
v___x_669_ = lean_box(0);
v_isShared_670_ = v_isSharedCheck_674_;
goto v_resetjp_668_;
}
v_resetjp_668_:
{
lean_object* v___x_672_; 
if (v_isShared_670_ == 0)
{
v___x_672_ = v___x_669_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_673_; 
v_reuseFailAlloc_673_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_673_, 0, v_a_667_);
v___x_672_ = v_reuseFailAlloc_673_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
return v___x_672_;
}
}
}
}
else
{
lean_object* v_a_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_682_; 
lean_dec_ref(v___x_618_);
lean_dec_ref(v___x_617_);
v_a_675_ = lean_ctor_get(v___x_636_, 0);
v_isSharedCheck_682_ = !lean_is_exclusive(v___x_636_);
if (v_isSharedCheck_682_ == 0)
{
v___x_677_ = v___x_636_;
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_a_675_);
lean_dec(v___x_636_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v___x_680_; 
if (v_isShared_678_ == 0)
{
v___x_680_ = v___x_677_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_a_675_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
return v___x_680_;
}
}
}
}
else
{
lean_object* v_a_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
lean_dec_ref(v___x_618_);
lean_dec_ref(v___x_617_);
v_a_683_ = lean_ctor_get(v___x_631_, 0);
v_isSharedCheck_690_ = !lean_is_exclusive(v___x_631_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___x_631_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_dec(v___x_631_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_688_; 
if (v_isShared_686_ == 0)
{
v___x_688_ = v___x_685_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_a_683_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed(lean_object* v___x_691_, lean_object* v___x_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_){
_start:
{
lean_object* v_res_702_; 
v_res_702_ = l_Lean_Meta_Deriving_deriveToExpr___lam__3(v___x_691_, v___x_692_, v___y_693_, v___y_694_, v___y_695_, v___y_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_);
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec(v___y_696_);
lean_dec_ref(v___y_695_);
lean_dec(v___y_694_);
lean_dec_ref(v___y_693_);
return v_res_702_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr(lean_object* v_typeNames_706_, lean_object* v_a_707_, lean_object* v_a_708_){
_start:
{
lean_object* v___f_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; 
v___f_710_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___closed__0));
v___x_711_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1));
v___x_712_ = lean_box(0);
v___x_713_ = l_Lean_Meta_Deriving_mkInductiveDerivingHandler(v___x_711_, v___f_710_, v___x_712_, v_typeNames_706_, v_a_707_, v_a_708_);
return v___x_713_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___boxed(lean_object* v_typeNames_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_){
_start:
{
lean_object* v_res_718_; 
v_res_718_ = l_Lean_Meta_Deriving_deriveToExpr(v_typeNames_714_, v_a_715_, v_a_716_);
lean_dec(v_a_716_);
lean_dec_ref(v_a_715_);
lean_dec_ref(v_typeNames_714_);
return v_res_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3(lean_object* v_constName_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(v_constName_719_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___boxed(lean_object* v_constName_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3(v_constName_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_);
lean_dec(v___y_738_);
lean_dec_ref(v___y_737_);
lean_dec(v___y_736_);
lean_dec_ref(v___y_735_);
lean_dec(v___y_734_);
lean_dec_ref(v___y_733_);
lean_dec(v___y_732_);
lean_dec_ref(v___y_731_);
return v_res_740_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; 
v___x_742_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1));
v___x_743_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveToExpr___boxed), 4, 0);
v___x_744_ = l_Lean_Elab_registerDerivingHandler(v___x_742_, v___x_743_);
return v___x_744_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2____boxed(lean_object* v_a_745_){
_start:
{
lean_object* v_res_746_; 
v_res_746_ = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2_();
return v_res_746_;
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
res = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2_();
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
