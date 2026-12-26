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
lean_object* l_Array_instInhabited___redArg();
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkListLit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Expr_constName_x21(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(uint64_t, uint64_t, lean_object*);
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
static lean_once_cell_t l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4(lean_object*);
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
static lean_object* _init_l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0(void){
_start:
{
lean_object* v___x_249_; 
v___x_249_ = l_Array_instInhabited___redArg();
return v___x_249_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4(lean_object* v_msg_250_){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = lean_obj_once(&l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0, &l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0_once, _init_l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4___closed__0);
v___x_252_ = lean_panic_fn_borrowed(v___x_251_, v_msg_250_);
return v___x_252_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(size_t v_sz_253_, size_t v_i_254_, lean_object* v_bs_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_){
_start:
{
uint8_t v___x_265_; 
v___x_265_ = lean_usize_dec_lt(v_i_254_, v_sz_253_);
if (v___x_265_ == 0)
{
lean_object* v___x_266_; 
v___x_266_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_266_, 0, v_bs_255_);
return v___x_266_;
}
else
{
lean_object* v_v_267_; lean_object* v___x_268_; lean_object* v_bs_x27_269_; lean_object* v___x_270_; 
v_v_267_ = lean_array_uget(v_bs_255_, v_i_254_);
v___x_268_ = lean_unsigned_to_nat(0u);
v_bs_x27_269_ = lean_array_uset(v_bs_255_, v_i_254_, v___x_268_);
v___x_270_ = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr(v_v_267_, v___y_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_);
if (lean_obj_tag(v___x_270_) == 0)
{
lean_object* v_a_271_; size_t v___x_272_; size_t v___x_273_; lean_object* v___x_274_; 
v_a_271_ = lean_ctor_get(v___x_270_, 0);
lean_inc(v_a_271_);
lean_dec_ref_known(v___x_270_, 1);
v___x_272_ = ((size_t)1ULL);
v___x_273_ = lean_usize_add(v_i_254_, v___x_272_);
v___x_274_ = lean_array_uset(v_bs_x27_269_, v_i_254_, v_a_271_);
v_i_254_ = v___x_273_;
v_bs_255_ = v___x_274_;
goto _start;
}
else
{
lean_object* v_a_276_; lean_object* v___x_278_; uint8_t v_isShared_279_; uint8_t v_isSharedCheck_283_; 
lean_dec_ref(v_bs_x27_269_);
v_a_276_ = lean_ctor_get(v___x_270_, 0);
v_isSharedCheck_283_ = !lean_is_exclusive(v___x_270_);
if (v_isSharedCheck_283_ == 0)
{
v___x_278_ = v___x_270_;
v_isShared_279_ = v_isSharedCheck_283_;
goto v_resetjp_277_;
}
else
{
lean_inc(v_a_276_);
lean_dec(v___x_270_);
v___x_278_ = lean_box(0);
v_isShared_279_ = v_isSharedCheck_283_;
goto v_resetjp_277_;
}
v_resetjp_277_:
{
lean_object* v___x_281_; 
if (v_isShared_279_ == 0)
{
v___x_281_ = v___x_278_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_282_; 
v_reuseFailAlloc_282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_282_, 0, v_a_276_);
v___x_281_ = v_reuseFailAlloc_282_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
return v___x_281_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1___boxed(lean_object* v_sz_284_, lean_object* v_i_285_, lean_object* v_bs_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_){
_start:
{
size_t v_sz_boxed_296_; size_t v_i_boxed_297_; lean_object* v_res_298_; 
v_sz_boxed_296_ = lean_unbox_usize(v_sz_284_);
lean_dec(v_sz_284_);
v_i_boxed_297_ = lean_unbox_usize(v_i_285_);
lean_dec(v_i_285_);
v_res_298_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_boxed_296_, v_i_boxed_297_, v_bs_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_);
lean_dec(v___y_294_);
lean_dec_ref(v___y_293_);
lean_dec(v___y_292_);
lean_dec_ref(v___y_291_);
lean_dec(v___y_290_);
lean_dec_ref(v___y_289_);
lean_dec(v___y_288_);
lean_dec_ref(v___y_287_);
return v_res_298_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3(void){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
v___x_305_ = lean_box(0);
v___x_306_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__2));
v___x_307_ = l_Lean_Expr_const___override(v___x_306_, v___x_305_);
return v___x_307_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(lean_object* v_as_308_, size_t v_i_309_, size_t v_stop_310_, lean_object* v_b_311_){
_start:
{
uint8_t v___x_312_; 
v___x_312_ = lean_usize_dec_eq(v_i_309_, v_stop_310_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; size_t v___x_316_; size_t v___x_317_; 
v___x_313_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__3);
v___x_314_ = lean_array_uget_borrowed(v_as_308_, v_i_309_);
lean_inc(v___x_314_);
v___x_315_ = l_Lean_mkAppB(v___x_313_, v_b_311_, v___x_314_);
v___x_316_ = ((size_t)1ULL);
v___x_317_ = lean_usize_add(v_i_309_, v___x_316_);
v_i_309_ = v___x_317_;
v_b_311_ = v___x_315_;
goto _start;
}
else
{
return v_b_311_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___boxed(lean_object* v_as_319_, lean_object* v_i_320_, lean_object* v_stop_321_, lean_object* v_b_322_){
_start:
{
size_t v_i_boxed_323_; size_t v_stop_boxed_324_; lean_object* v_res_325_; 
v_i_boxed_323_ = lean_unbox_usize(v_i_320_);
lean_dec(v_i_320_);
v_stop_boxed_324_ = lean_unbox_usize(v_stop_321_);
lean_dec(v_stop_321_);
v_res_325_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(v_as_319_, v_i_boxed_323_, v_stop_boxed_324_, v_b_322_);
lean_dec_ref(v_as_319_);
return v_res_325_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__0(size_t v___x_327_, lean_object* v___x_328_, lean_object* v___x_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_x_332_, lean_object* v_cval_333_, lean_object* v_fields_334_, lean_object* v_x_335_, lean_object* v_x_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_){
_start:
{
size_t v_sz_346_; lean_object* v___x_347_; 
v_sz_346_ = lean_array_size(v_fields_334_);
v___x_347_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_346_, v___x_327_, v_fields_334_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_, v___y_344_);
if (lean_obj_tag(v___x_347_) == 0)
{
lean_object* v_toConstantVal_348_; lean_object* v_a_349_; lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_372_; 
v_toConstantVal_348_ = lean_ctor_get(v_cval_333_, 0);
lean_inc_ref(v_toConstantVal_348_);
lean_dec_ref(v_cval_333_);
v_a_349_ = lean_ctor_get(v___x_347_, 0);
v_isSharedCheck_372_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_372_ == 0)
{
v___x_351_ = v___x_347_;
v_isShared_352_ = v_isSharedCheck_372_;
goto v_resetjp_350_;
}
else
{
lean_inc(v_a_349_);
lean_dec(v___x_347_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_372_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
lean_object* v_name_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; uint8_t v___x_363_; 
v_name_353_ = lean_ctor_get(v_toConstantVal_348_, 0);
lean_inc(v_name_353_);
lean_dec_ref(v_toConstantVal_348_);
v___x_354_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__0));
v___x_355_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__0___closed__0));
v___x_356_ = l_Lean_Name_mkStr3(v___x_328_, v___x_354_, v___x_355_);
v___x_357_ = l_Lean_Expr_const___override(v___x_356_, v___x_329_);
v___x_358_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v_name_353_);
v___x_359_ = l_Lean_mkAppB(v___x_357_, v___x_358_, v_a_330_);
v___x_360_ = l_Array_append___redArg(v_a_331_, v_a_349_);
lean_dec(v_a_349_);
v___x_361_ = lean_unsigned_to_nat(0u);
v___x_362_ = lean_array_get_size(v___x_360_);
v___x_363_ = lean_nat_dec_lt(v___x_361_, v___x_362_);
if (v___x_363_ == 0)
{
lean_object* v___x_365_; 
lean_dec_ref(v___x_360_);
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 0, v___x_359_);
v___x_365_ = v___x_351_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_366_; 
v_reuseFailAlloc_366_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_366_, 0, v___x_359_);
v___x_365_ = v_reuseFailAlloc_366_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
return v___x_365_;
}
}
else
{
size_t v___x_367_; lean_object* v___x_368_; lean_object* v___x_370_; 
v___x_367_ = lean_usize_of_nat(v___x_362_);
v___x_368_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(v___x_360_, v___x_327_, v___x_367_, v___x_359_);
lean_dec_ref(v___x_360_);
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 0, v___x_368_);
v___x_370_ = v___x_351_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v___x_368_);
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
else
{
lean_object* v_a_373_; lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_380_; 
lean_dec_ref(v_cval_333_);
lean_dec_ref(v_a_331_);
lean_dec_ref(v_a_330_);
lean_dec(v___x_329_);
lean_dec_ref(v___x_328_);
v_a_373_ = lean_ctor_get(v___x_347_, 0);
v_isSharedCheck_380_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_380_ == 0)
{
v___x_375_ = v___x_347_;
v_isShared_376_ = v_isSharedCheck_380_;
goto v_resetjp_374_;
}
else
{
lean_inc(v_a_373_);
lean_dec(v___x_347_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_380_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
lean_object* v___x_378_; 
if (v_isShared_376_ == 0)
{
v___x_378_ = v___x_375_;
goto v_reusejp_377_;
}
else
{
lean_object* v_reuseFailAlloc_379_; 
v_reuseFailAlloc_379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_379_, 0, v_a_373_);
v___x_378_ = v_reuseFailAlloc_379_;
goto v_reusejp_377_;
}
v_reusejp_377_:
{
return v___x_378_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__0___boxed(lean_object** _args){
lean_object* v___x_381_ = _args[0];
lean_object* v___x_382_ = _args[1];
lean_object* v___x_383_ = _args[2];
lean_object* v_a_384_ = _args[3];
lean_object* v_a_385_ = _args[4];
lean_object* v_x_386_ = _args[5];
lean_object* v_cval_387_ = _args[6];
lean_object* v_fields_388_ = _args[7];
lean_object* v_x_389_ = _args[8];
lean_object* v_x_390_ = _args[9];
lean_object* v___y_391_ = _args[10];
lean_object* v___y_392_ = _args[11];
lean_object* v___y_393_ = _args[12];
lean_object* v___y_394_ = _args[13];
lean_object* v___y_395_ = _args[14];
lean_object* v___y_396_ = _args[15];
lean_object* v___y_397_ = _args[16];
lean_object* v___y_398_ = _args[17];
lean_object* v___y_399_ = _args[18];
_start:
{
size_t v___x_12891__boxed_400_; lean_object* v_res_401_; 
v___x_12891__boxed_400_ = lean_unbox_usize(v___x_381_);
lean_dec(v___x_381_);
v_res_401_ = l_Lean_Meta_Deriving_deriveToExpr___lam__0(v___x_12891__boxed_400_, v___x_382_, v___x_383_, v_a_384_, v_a_385_, v_x_386_, v_cval_387_, v_fields_388_, v_x_389_, v_x_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_);
lean_dec(v___y_398_);
lean_dec_ref(v___y_397_);
lean_dec(v___y_396_);
lean_dec_ref(v___y_395_);
lean_dec(v___y_394_);
lean_dec_ref(v___y_393_);
lean_dec(v___y_392_);
lean_dec_ref(v___y_391_);
lean_dec_ref(v_x_389_);
lean_dec_ref(v_x_386_);
return v_res_401_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_403_; lean_object* v___x_404_; 
v___x_403_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__0));
v___x_404_ = l_Lean_stringToMessageData(v___x_403_);
return v___x_404_;
}
}
static lean_object* _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_406_ = ((lean_object*)(l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__2));
v___x_407_ = l_Lean_stringToMessageData(v___x_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(lean_object* v_constName_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_){
_start:
{
lean_object* v___x_414_; lean_object* v_env_415_; lean_object* v___x_416_; 
v___x_414_ = lean_st_ref_get(v___y_412_);
v_env_415_ = lean_ctor_get(v___x_414_, 0);
lean_inc_ref(v_env_415_);
lean_dec(v___x_414_);
v___x_416_ = l_Lean_isInductiveCore_x3f(v_env_415_, v_constName_408_);
lean_dec_ref(v_env_415_);
if (lean_obj_tag(v___x_416_) == 0)
{
lean_object* v___x_417_; uint8_t v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v___x_417_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1, &l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__1);
v___x_418_ = 0;
v___x_419_ = l_Lean_MessageData_ofConstName(v_constName_408_, v___x_418_);
v___x_420_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_420_, 0, v___x_417_);
lean_ctor_set(v___x_420_, 1, v___x_419_);
v___x_421_ = lean_obj_once(&l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3, &l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3_once, _init_l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___closed__3);
v___x_422_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_420_);
lean_ctor_set(v___x_422_, 1, v___x_421_);
v___x_423_ = l_Lean_throwError___at___00__private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr_spec__0___redArg(v___x_422_, v___y_409_, v___y_410_, v___y_411_, v___y_412_);
return v___x_423_;
}
else
{
lean_object* v_val_424_; lean_object* v___x_426_; uint8_t v_isShared_427_; uint8_t v_isSharedCheck_431_; 
lean_dec(v_constName_408_);
v_val_424_ = lean_ctor_get(v___x_416_, 0);
v_isSharedCheck_431_ = !lean_is_exclusive(v___x_416_);
if (v_isSharedCheck_431_ == 0)
{
v___x_426_ = v___x_416_;
v_isShared_427_ = v_isSharedCheck_431_;
goto v_resetjp_425_;
}
else
{
lean_inc(v_val_424_);
lean_dec(v___x_416_);
v___x_426_ = lean_box(0);
v_isShared_427_ = v_isSharedCheck_431_;
goto v_resetjp_425_;
}
v_resetjp_425_:
{
lean_object* v___x_429_; 
if (v_isShared_427_ == 0)
{
lean_ctor_set_tag(v___x_426_, 0);
v___x_429_ = v___x_426_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_430_; 
v_reuseFailAlloc_430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_430_, 0, v_val_424_);
v___x_429_ = v_reuseFailAlloc_430_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
return v___x_429_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg___boxed(lean_object* v_constName_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_){
_start:
{
lean_object* v_res_438_; 
v_res_438_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(v_constName_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_);
lean_dec(v___y_436_);
lean_dec_ref(v___y_435_);
lean_dec(v___y_434_);
lean_dec_ref(v___y_433_);
return v_res_438_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0(void){
_start:
{
lean_object* v___x_439_; 
v___x_439_ = lean_cstr_to_nat("18446744073709551616");
return v___x_439_;
}
}
static lean_object* _init_l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__4(void){
_start:
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_443_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__3));
v___x_444_ = lean_unsigned_to_nat(4u);
v___x_445_ = lean_unsigned_to_nat(1290u);
v___x_446_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__2));
v___x_447_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__1));
v___x_448_ = l_mkPanicMessageWithDecl(v___x_447_, v___x_446_, v___x_445_, v___x_444_, v___x_443_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1(lean_object* v___x_451_, lean_object* v___x_452_, size_t v___x_453_, lean_object* v___x_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v___f_457_, lean_object* v_x_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_){
_start:
{
lean_object* v___y_470_; 
if (lean_obj_tag(v_x_458_) == 1)
{
lean_object* v_pre_473_; 
v_pre_473_ = lean_ctor_get(v_x_458_, 0);
if (lean_obj_tag(v_pre_473_) == 1)
{
lean_object* v_pre_474_; 
v_pre_474_ = lean_ctor_get(v_pre_473_, 0);
if (lean_obj_tag(v_pre_474_) == 1)
{
lean_object* v_pre_475_; 
v_pre_475_ = lean_ctor_get(v_pre_474_, 0);
if (lean_obj_tag(v_pre_475_) == 0)
{
lean_object* v_str_476_; lean_object* v_str_477_; lean_object* v_str_478_; uint8_t v___x_479_; 
v_str_476_ = lean_ctor_get(v_x_458_, 1);
v_str_477_ = lean_ctor_get(v_pre_473_, 1);
v_str_478_ = lean_ctor_get(v_pre_474_, 1);
v___x_479_ = lean_string_dec_eq(v_str_478_, v___x_451_);
if (v___x_479_ == 0)
{
lean_object* v___x_480_; 
lean_dec_ref(v___f_457_);
lean_dec_ref(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v___x_480_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_459_, v___y_460_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
return v___x_480_;
}
else
{
uint8_t v___x_481_; 
v___x_481_ = lean_string_dec_eq(v_str_477_, v___x_452_);
if (v___x_481_ == 0)
{
lean_object* v___x_482_; 
lean_dec_ref(v___f_457_);
lean_dec_ref(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v___x_482_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_459_, v___y_460_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
return v___x_482_;
}
else
{
lean_object* v___x_483_; uint8_t v___x_484_; 
v___x_483_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__8));
v___x_484_ = lean_string_dec_eq(v_str_476_, v___x_483_);
if (v___x_484_ == 0)
{
lean_object* v___x_485_; uint8_t v___x_486_; 
lean_dec_ref(v___f_457_);
v___x_485_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__2));
v___x_486_ = lean_string_dec_eq(v_str_476_, v___x_485_);
if (v___x_486_ == 0)
{
lean_object* v___x_487_; 
lean_dec_ref(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v___x_487_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_459_, v___y_460_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
return v___x_487_;
}
else
{
lean_object* v_typeApp_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v_typeApp_488_ = lean_ctor_get(v___y_459_, 2);
lean_inc_ref(v_typeApp_488_);
lean_dec_ref(v___y_459_);
v___x_489_ = l_Lean_Expr_getAppFn(v_typeApp_488_);
v___x_490_ = l_Lean_Expr_constName_x21(v___x_489_);
lean_dec_ref(v___x_489_);
lean_inc(v___x_490_);
v___x_491_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(v___x_490_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
if (lean_obj_tag(v___x_491_) == 0)
{
lean_object* v_a_492_; lean_object* v___y_494_; lean_object* v_numIndices_518_; lean_object* v___x_519_; uint8_t v___x_520_; 
v_a_492_ = lean_ctor_get(v___x_491_, 0);
lean_inc(v_a_492_);
lean_dec_ref_known(v___x_491_, 1);
v_numIndices_518_ = lean_ctor_get(v_a_492_, 2);
lean_inc(v_numIndices_518_);
lean_dec(v_a_492_);
v___x_519_ = lean_unsigned_to_nat(0u);
v___x_520_ = lean_nat_dec_eq(v_numIndices_518_, v___x_519_);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_521_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0, &l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0_once, _init_l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__0);
v___x_522_ = lean_nat_dec_lt(v_numIndices_518_, v___x_521_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; lean_object* v___x_524_; 
lean_dec(v_numIndices_518_);
lean_dec_ref(v_typeApp_488_);
v___x_523_ = lean_obj_once(&l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__4, &l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__4_once, _init_l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__4);
v___x_524_ = l_panic___at___00Lean_Meta_Deriving_deriveToExpr_spec__4(v___x_523_);
v___y_494_ = v___x_524_;
goto v___jp_493_;
}
else
{
uint64_t v_n_525_; lean_object* v___x_526_; 
v_n_525_ = lean_uint64_of_nat(v_numIndices_518_);
lean_dec(v_numIndices_518_);
v___x_526_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsN_loop(v_n_525_, v_n_525_, v_typeApp_488_);
lean_dec_ref(v_typeApp_488_);
v___y_494_ = v___x_526_;
goto v___jp_493_;
}
}
else
{
lean_object* v___x_527_; 
lean_dec(v_numIndices_518_);
lean_dec_ref(v_typeApp_488_);
v___x_527_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___closed__5));
v___y_494_ = v___x_527_;
goto v___jp_493_;
}
v___jp_493_:
{
size_t v_sz_495_; lean_object* v___x_496_; 
v_sz_495_ = lean_array_size(v___y_494_);
v___x_496_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_495_, v___x_453_, v___y_494_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
if (lean_obj_tag(v___x_496_) == 0)
{
lean_object* v_a_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v___x_507_; 
v_a_497_ = lean_ctor_get(v___x_496_, 0);
lean_inc(v_a_497_);
lean_dec_ref_known(v___x_496_, 1);
v___x_498_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2___closed__0));
v___x_499_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__0___closed__0));
v___x_500_ = l_Lean_Name_mkStr3(v___x_451_, v___x_498_, v___x_499_);
v___x_501_ = l_Lean_Expr_const___override(v___x_500_, v___x_454_);
v___x_502_ = l___private_Lean_ToExpr_0__Lean_Name_toExprAux(v___x_490_);
v___x_503_ = l_Lean_mkAppB(v___x_501_, v___x_502_, v_a_455_);
v___x_504_ = l_Array_append___redArg(v_a_456_, v_a_497_);
lean_dec(v_a_497_);
v___x_505_ = lean_unsigned_to_nat(0u);
v___x_506_ = lean_array_get_size(v___x_504_);
v___x_507_ = lean_nat_dec_lt(v___x_505_, v___x_506_);
if (v___x_507_ == 0)
{
lean_dec_ref(v___x_504_);
v___y_470_ = v___x_503_;
goto v___jp_469_;
}
else
{
size_t v___x_508_; lean_object* v___x_509_; 
v___x_508_ = lean_usize_of_nat(v___x_506_);
v___x_509_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Deriving_deriveToExpr_spec__2(v___x_504_, v___x_453_, v___x_508_, v___x_503_);
lean_dec_ref(v___x_504_);
v___y_470_ = v___x_509_;
goto v___jp_469_;
}
}
else
{
lean_object* v_a_510_; lean_object* v___x_512_; uint8_t v_isShared_513_; uint8_t v_isSharedCheck_517_; 
lean_dec(v___x_490_);
lean_dec_ref(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v_a_510_ = lean_ctor_get(v___x_496_, 0);
v_isSharedCheck_517_ = !lean_is_exclusive(v___x_496_);
if (v_isSharedCheck_517_ == 0)
{
v___x_512_ = v___x_496_;
v_isShared_513_ = v_isSharedCheck_517_;
goto v_resetjp_511_;
}
else
{
lean_inc(v_a_510_);
lean_dec(v___x_496_);
v___x_512_ = lean_box(0);
v_isShared_513_ = v_isSharedCheck_517_;
goto v_resetjp_511_;
}
v_resetjp_511_:
{
lean_object* v___x_515_; 
if (v_isShared_513_ == 0)
{
v___x_515_ = v___x_512_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_a_510_);
v___x_515_ = v_reuseFailAlloc_516_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
return v___x_515_;
}
}
}
}
}
else
{
lean_object* v_a_528_; lean_object* v___x_530_; uint8_t v_isShared_531_; uint8_t v_isSharedCheck_535_; 
lean_dec(v___x_490_);
lean_dec_ref(v_typeApp_488_);
lean_dec_ref(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v_a_528_ = lean_ctor_get(v___x_491_, 0);
v_isSharedCheck_535_ = !lean_is_exclusive(v___x_491_);
if (v_isSharedCheck_535_ == 0)
{
v___x_530_ = v___x_491_;
v_isShared_531_ = v_isSharedCheck_535_;
goto v_resetjp_529_;
}
else
{
lean_inc(v_a_528_);
lean_dec(v___x_491_);
v___x_530_ = lean_box(0);
v_isShared_531_ = v_isSharedCheck_535_;
goto v_resetjp_529_;
}
v_resetjp_529_:
{
lean_object* v___x_533_; 
if (v_isShared_531_ == 0)
{
v___x_533_ = v___x_530_;
goto v_reusejp_532_;
}
else
{
lean_object* v_reuseFailAlloc_534_; 
v_reuseFailAlloc_534_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_534_, 0, v_a_528_);
v___x_533_ = v_reuseFailAlloc_534_;
goto v_reusejp_532_;
}
v_reusejp_532_:
{
return v___x_533_;
}
}
}
}
}
else
{
lean_object* v___x_536_; 
lean_dec_ref(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v___x_536_ = l_Lean_Meta_Deriving_FieldHelperProvider_cases___redArg(v___f_457_, v___y_459_);
return v___x_536_;
}
}
}
}
else
{
lean_object* v___x_537_; 
lean_dec_ref(v___f_457_);
lean_dec_ref(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v___x_537_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_459_, v___y_460_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
return v___x_537_;
}
}
else
{
lean_object* v___x_538_; 
lean_dec_ref(v___f_457_);
lean_dec_ref(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v___x_538_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_459_, v___y_460_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
return v___x_538_;
}
}
else
{
lean_object* v___x_539_; 
lean_dec_ref(v___f_457_);
lean_dec_ref(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v___x_539_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_459_, v___y_460_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
return v___x_539_;
}
}
else
{
lean_object* v___x_540_; 
lean_dec_ref(v___f_457_);
lean_dec_ref(v_a_456_);
lean_dec_ref(v_a_455_);
lean_dec(v___x_454_);
lean_dec_ref(v___x_451_);
v___x_540_ = l_Lean_Meta_Deriving_FieldHelperProvider_unhandled___redArg(v___y_459_, v___y_460_, v___y_464_, v___y_465_, v___y_466_, v___y_467_);
return v___x_540_;
}
v___jp_469_:
{
lean_object* v___x_471_; lean_object* v___x_472_; 
v___x_471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_471_, 0, v___y_470_);
v___x_472_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
return v___x_472_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__1___boxed(lean_object** _args){
lean_object* v___x_541_ = _args[0];
lean_object* v___x_542_ = _args[1];
lean_object* v___x_543_ = _args[2];
lean_object* v___x_544_ = _args[3];
lean_object* v_a_545_ = _args[4];
lean_object* v_a_546_ = _args[5];
lean_object* v___f_547_ = _args[6];
lean_object* v_x_548_ = _args[7];
lean_object* v___y_549_ = _args[8];
lean_object* v___y_550_ = _args[9];
lean_object* v___y_551_ = _args[10];
lean_object* v___y_552_ = _args[11];
lean_object* v___y_553_ = _args[12];
lean_object* v___y_554_ = _args[13];
lean_object* v___y_555_ = _args[14];
lean_object* v___y_556_ = _args[15];
lean_object* v___y_557_ = _args[16];
lean_object* v___y_558_ = _args[17];
_start:
{
size_t v___x_13104__boxed_559_; lean_object* v_res_560_; 
v___x_13104__boxed_559_ = lean_unbox_usize(v___x_543_);
lean_dec(v___x_543_);
v_res_560_ = l_Lean_Meta_Deriving_deriveToExpr___lam__1(v___x_541_, v___x_542_, v___x_13104__boxed_559_, v___x_544_, v_a_545_, v_a_546_, v___f_547_, v_x_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_);
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
lean_dec(v___y_555_);
lean_dec_ref(v___y_554_);
lean_dec(v___y_553_);
lean_dec_ref(v___y_552_);
lean_dec(v___y_551_);
lean_dec_ref(v___y_550_);
lean_dec(v_x_548_);
lean_dec_ref(v___x_542_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__2(lean_object* v___x_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_){
_start:
{
lean_object* v___x_571_; 
v___x_571_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_571_, 0, v___x_561_);
return v___x_571_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__2___boxed(lean_object* v___x_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_){
_start:
{
lean_object* v_res_582_; 
v_res_582_ = l_Lean_Meta_Deriving_deriveToExpr___lam__2(v___x_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_);
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
lean_dec(v___y_574_);
lean_dec_ref(v___y_573_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(lean_object* v_x_583_, lean_object* v_x_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_){
_start:
{
if (lean_obj_tag(v_x_583_) == 0)
{
lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_594_ = l_List_reverse___redArg(v_x_584_);
v___x_595_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_595_, 0, v___x_594_);
return v___x_595_;
}
else
{
lean_object* v_head_596_; lean_object* v_tail_597_; lean_object* v___x_599_; uint8_t v_isShared_600_; uint8_t v_isSharedCheck_615_; 
v_head_596_ = lean_ctor_get(v_x_583_, 0);
v_tail_597_ = lean_ctor_get(v_x_583_, 1);
v_isSharedCheck_615_ = !lean_is_exclusive(v_x_583_);
if (v_isSharedCheck_615_ == 0)
{
v___x_599_ = v_x_583_;
v_isShared_600_ = v_isSharedCheck_615_;
goto v_resetjp_598_;
}
else
{
lean_inc(v_tail_597_);
lean_inc(v_head_596_);
lean_dec(v_x_583_);
v___x_599_ = lean_box(0);
v_isShared_600_ = v_isSharedCheck_615_;
goto v_resetjp_598_;
}
v_resetjp_598_:
{
lean_object* v___x_601_; 
v___x_601_ = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToLevelExpr(v_head_596_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
if (lean_obj_tag(v___x_601_) == 0)
{
lean_object* v_a_602_; lean_object* v___x_604_; 
v_a_602_ = lean_ctor_get(v___x_601_, 0);
lean_inc(v_a_602_);
lean_dec_ref_known(v___x_601_, 1);
if (v_isShared_600_ == 0)
{
lean_ctor_set(v___x_599_, 1, v_x_584_);
lean_ctor_set(v___x_599_, 0, v_a_602_);
v___x_604_ = v___x_599_;
goto v_reusejp_603_;
}
else
{
lean_object* v_reuseFailAlloc_606_; 
v_reuseFailAlloc_606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_606_, 0, v_a_602_);
lean_ctor_set(v_reuseFailAlloc_606_, 1, v_x_584_);
v___x_604_ = v_reuseFailAlloc_606_;
goto v_reusejp_603_;
}
v_reusejp_603_:
{
v_x_583_ = v_tail_597_;
v_x_584_ = v___x_604_;
goto _start;
}
}
else
{
lean_object* v_a_607_; lean_object* v___x_609_; uint8_t v_isShared_610_; uint8_t v_isSharedCheck_614_; 
lean_del_object(v___x_599_);
lean_dec(v_tail_597_);
lean_dec(v_x_584_);
v_a_607_ = lean_ctor_get(v___x_601_, 0);
v_isSharedCheck_614_ = !lean_is_exclusive(v___x_601_);
if (v_isSharedCheck_614_ == 0)
{
v___x_609_ = v___x_601_;
v_isShared_610_ = v_isSharedCheck_614_;
goto v_resetjp_608_;
}
else
{
lean_inc(v_a_607_);
lean_dec(v___x_601_);
v___x_609_ = lean_box(0);
v_isShared_610_ = v_isSharedCheck_614_;
goto v_resetjp_608_;
}
v_resetjp_608_:
{
lean_object* v___x_612_; 
if (v_isShared_610_ == 0)
{
v___x_612_ = v___x_609_;
goto v_reusejp_611_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v_a_607_);
v___x_612_ = v_reuseFailAlloc_613_;
goto v_reusejp_611_;
}
v_reusejp_611_:
{
return v___x_612_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0___boxed(lean_object* v_x_616_, lean_object* v_x_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_){
_start:
{
lean_object* v_res_627_; 
v_res_627_ = l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(v_x_616_, v_x_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
lean_dec(v___y_625_);
lean_dec_ref(v___y_624_);
lean_dec(v___y_623_);
lean_dec_ref(v___y_622_);
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
return v_res_627_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3(lean_object* v___x_633_, lean_object* v___x_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_){
_start:
{
lean_object* v_indLParams_644_; lean_object* v_indParams_645_; lean_object* v___x_646_; lean_object* v___x_647_; 
v_indLParams_644_ = lean_ctor_get(v___y_635_, 6);
v_indParams_645_ = lean_ctor_get(v___y_635_, 7);
v___x_646_ = lean_box(0);
lean_inc(v_indLParams_644_);
v___x_647_ = l_List_mapM_loop___at___00Lean_Meta_Deriving_deriveToExpr_spec__0(v_indLParams_644_, v___x_646_, v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
if (lean_obj_tag(v___x_647_) == 0)
{
lean_object* v_a_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; 
v_a_648_ = lean_ctor_get(v___x_647_, 0);
lean_inc(v_a_648_);
lean_dec_ref_known(v___x_647_, 1);
v___x_649_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__0));
lean_inc_ref(v___x_633_);
v___x_650_ = l_Lean_Name_mkStr2(v___x_633_, v___x_649_);
v___x_651_ = l_Lean_Expr_const___override(v___x_650_, v___x_646_);
v___x_652_ = l_Lean_Meta_mkListLit(v___x_651_, v_a_648_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
if (lean_obj_tag(v___x_652_) == 0)
{
lean_object* v_a_653_; size_t v_sz_654_; size_t v___x_655_; lean_object* v___x_656_; 
v_a_653_ = lean_ctor_get(v___x_652_, 0);
lean_inc(v_a_653_);
lean_dec_ref_known(v___x_652_, 1);
v_sz_654_ = lean_array_size(v_indParams_645_);
v___x_655_ = ((size_t)0ULL);
lean_inc_ref(v_indParams_645_);
v___x_656_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_Deriving_deriveToExpr_spec__1(v_sz_654_, v___x_655_, v_indParams_645_, v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
if (lean_obj_tag(v___x_656_) == 0)
{
lean_object* v_a_657_; lean_object* v___x_658_; lean_object* v___f_659_; lean_object* v___x_660_; lean_object* v___f_661_; uint8_t v___x_662_; uint8_t v___x_663_; lean_object* v___f_664_; lean_object* v___x_665_; 
v_a_657_ = lean_ctor_get(v___x_656_, 0);
lean_inc_n(v_a_657_, 2);
lean_dec_ref_known(v___x_656_, 1);
v___x_658_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1));
lean_inc(v_a_653_);
lean_inc_ref(v___x_633_);
v___f_659_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveToExpr___lam__0___boxed), 19, 5);
lean_closure_set(v___f_659_, 0, v___x_658_);
lean_closure_set(v___f_659_, 1, v___x_633_);
lean_closure_set(v___f_659_, 2, v___x_646_);
lean_closure_set(v___f_659_, 3, v_a_653_);
lean_closure_set(v___f_659_, 4, v_a_657_);
v___x_660_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed__const__1));
v___f_661_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveToExpr___lam__1___boxed), 18, 7);
lean_closure_set(v___f_661_, 0, v___x_633_);
lean_closure_set(v___f_661_, 1, v___x_634_);
lean_closure_set(v___f_661_, 2, v___x_660_);
lean_closure_set(v___f_661_, 3, v___x_646_);
lean_closure_set(v___f_661_, 4, v_a_653_);
lean_closure_set(v___f_661_, 5, v_a_657_);
lean_closure_set(v___f_661_, 6, v___f_659_);
v___x_662_ = 1;
v___x_663_ = 0;
v___f_664_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___lam__3___closed__1));
v___x_665_ = l_Lean_Meta_Deriving_makeInstancesUsingCtor___redArg(v___f_661_, v___x_662_, v___x_662_, v___x_663_, v___f_664_, v___y_635_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_);
if (lean_obj_tag(v___x_665_) == 0)
{
lean_object* v___x_667_; uint8_t v_isShared_668_; uint8_t v_isSharedCheck_673_; 
v_isSharedCheck_673_ = !lean_is_exclusive(v___x_665_);
if (v_isSharedCheck_673_ == 0)
{
lean_object* v_unused_674_; 
v_unused_674_ = lean_ctor_get(v___x_665_, 0);
lean_dec(v_unused_674_);
v___x_667_ = v___x_665_;
v_isShared_668_ = v_isSharedCheck_673_;
goto v_resetjp_666_;
}
else
{
lean_dec(v___x_665_);
v___x_667_ = lean_box(0);
v_isShared_668_ = v_isSharedCheck_673_;
goto v_resetjp_666_;
}
v_resetjp_666_:
{
lean_object* v___x_669_; lean_object* v___x_671_; 
v___x_669_ = lean_box(v___x_662_);
if (v_isShared_668_ == 0)
{
lean_ctor_set(v___x_667_, 0, v___x_669_);
v___x_671_ = v___x_667_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v___x_669_);
v___x_671_ = v_reuseFailAlloc_672_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
return v___x_671_;
}
}
}
else
{
lean_object* v_a_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_682_; 
v_a_675_ = lean_ctor_get(v___x_665_, 0);
v_isSharedCheck_682_ = !lean_is_exclusive(v___x_665_);
if (v_isSharedCheck_682_ == 0)
{
v___x_677_ = v___x_665_;
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_a_675_);
lean_dec(v___x_665_);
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
lean_dec(v_a_653_);
lean_dec_ref(v___x_634_);
lean_dec_ref(v___x_633_);
v_a_683_ = lean_ctor_get(v___x_656_, 0);
v_isSharedCheck_690_ = !lean_is_exclusive(v___x_656_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___x_656_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_dec(v___x_656_);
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
else
{
lean_object* v_a_691_; lean_object* v___x_693_; uint8_t v_isShared_694_; uint8_t v_isSharedCheck_698_; 
lean_dec_ref(v___x_634_);
lean_dec_ref(v___x_633_);
v_a_691_ = lean_ctor_get(v___x_652_, 0);
v_isSharedCheck_698_ = !lean_is_exclusive(v___x_652_);
if (v_isSharedCheck_698_ == 0)
{
v___x_693_ = v___x_652_;
v_isShared_694_ = v_isSharedCheck_698_;
goto v_resetjp_692_;
}
else
{
lean_inc(v_a_691_);
lean_dec(v___x_652_);
v___x_693_ = lean_box(0);
v_isShared_694_ = v_isSharedCheck_698_;
goto v_resetjp_692_;
}
v_resetjp_692_:
{
lean_object* v___x_696_; 
if (v_isShared_694_ == 0)
{
v___x_696_ = v___x_693_;
goto v_reusejp_695_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_a_691_);
v___x_696_ = v_reuseFailAlloc_697_;
goto v_reusejp_695_;
}
v_reusejp_695_:
{
return v___x_696_;
}
}
}
}
else
{
lean_object* v_a_699_; lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_706_; 
lean_dec_ref(v___x_634_);
lean_dec_ref(v___x_633_);
v_a_699_ = lean_ctor_get(v___x_647_, 0);
v_isSharedCheck_706_ = !lean_is_exclusive(v___x_647_);
if (v_isSharedCheck_706_ == 0)
{
v___x_701_ = v___x_647_;
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
else
{
lean_inc(v_a_699_);
lean_dec(v___x_647_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_706_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v___x_704_; 
if (v_isShared_702_ == 0)
{
v___x_704_ = v___x_701_;
goto v_reusejp_703_;
}
else
{
lean_object* v_reuseFailAlloc_705_; 
v_reuseFailAlloc_705_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_705_, 0, v_a_699_);
v___x_704_ = v_reuseFailAlloc_705_;
goto v_reusejp_703_;
}
v_reusejp_703_:
{
return v___x_704_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___lam__3___boxed(lean_object* v___x_707_, lean_object* v___x_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_, lean_object* v___y_716_, lean_object* v___y_717_){
_start:
{
lean_object* v_res_718_; 
v_res_718_ = l_Lean_Meta_Deriving_deriveToExpr___lam__3(v___x_707_, v___x_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_, v___y_715_, v___y_716_);
lean_dec(v___y_716_);
lean_dec_ref(v___y_715_);
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
lean_dec(v___y_710_);
lean_dec_ref(v___y_709_);
return v_res_718_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr(lean_object* v_typeNames_722_, lean_object* v_a_723_, lean_object* v_a_724_){
_start:
{
lean_object* v___f_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; 
v___f_726_ = ((lean_object*)(l_Lean_Meta_Deriving_deriveToExpr___closed__0));
v___x_727_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1));
v___x_728_ = lean_box(0);
v___x_729_ = l_Lean_Meta_Deriving_mkInductiveDerivingHandler(v___x_727_, v___f_726_, v___x_728_, v_typeNames_722_, v_a_723_, v_a_724_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Deriving_deriveToExpr___boxed(lean_object* v_typeNames_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_Lean_Meta_Deriving_deriveToExpr(v_typeNames_730_, v_a_731_, v_a_732_);
lean_dec(v_a_732_);
lean_dec_ref(v_a_731_);
lean_dec_ref(v_typeNames_730_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3(lean_object* v_constName_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___redArg(v_constName_735_, v___y_740_, v___y_741_, v___y_742_, v___y_743_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3___boxed(lean_object* v_constName_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_){
_start:
{
lean_object* v_res_756_; 
v_res_756_ = l_Lean_getConstInfoInduct___at___00Lean_Meta_Deriving_deriveToExpr_spec__3(v_constName_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_);
lean_dec(v___y_754_);
lean_dec_ref(v___y_753_);
lean_dec(v___y_752_);
lean_dec_ref(v___y_751_);
lean_dec(v___y_750_);
lean_dec_ref(v___y_749_);
lean_dec(v___y_748_);
lean_dec_ref(v___y_747_);
return v_res_756_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; 
v___x_758_ = ((lean_object*)(l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_deriveToExpr_toToExprExpr___closed__1));
v___x_759_ = lean_alloc_closure((void*)(l_Lean_Meta_Deriving_deriveToExpr___boxed), 4, 0);
v___x_760_ = l_Lean_Elab_registerDerivingHandler(v___x_758_, v___x_759_);
return v___x_760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2____boxed(lean_object* v_a_761_){
_start:
{
lean_object* v_res_762_; 
v_res_762_ = l___private_Lean_Elab_Deriving_Meta_ToExpr_0__Lean_Meta_Deriving_initFn_00___x40_Lean_Elab_Deriving_Meta_ToExpr_1126842831____hygCtx___hyg_2_();
return v_res_762_;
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
